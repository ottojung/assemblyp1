#!/usr/bin/env python3
"""Verify the frozen Lean links and revision metadata in a built PDF."""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path

PREFIX = "https://github.com/ottojung/assemblyp1/blob/"
COMMIT_PREFIX = "https://github.com/ottojung/assemblyp1/commit/"
PATTERN = re.compile(re.escape(PREFIX) + r"[0-9a-f]{40}/AssemblyP1/[A-Za-z0-9_/]+\.lean#L[1-9][0-9]*")
EDITION_PATTERN = re.compile(r"Development revision|paper-v[0-9]+\.[0-9]+\.[0-9]+")


def pdf_url_pages(path: Path) -> dict[str, set[int]]:
    pages: dict[str, set[int]] = {}
    if shutil.which("pdfinfo"):
        output = subprocess.check_output(["pdfinfo", "-url", str(path)], text=True)
        for line in output.splitlines():
            fields = line.split(maxsplit=2)
            if len(fields) == 3 and fields[0].isdigit() and fields[2].startswith((PREFIX, COMMIT_PREFIX)):
                pages.setdefault(fields[2], set()).add(int(fields[0]))
    else:
        # Convenient local alternative; CI uses Poppler.
        import pymupdf
        with pymupdf.open(path) as doc:
            for page_number, page in enumerate(doc, 1):
                for link in page.get_links():
                    uri = link.get("uri", "")
                    if uri.startswith((PREFIX, COMMIT_PREFIX)):
                        pages.setdefault(uri, set()).add(page_number)
    return pages


def pdf_link_fragments(path: Path, url_pages: dict[str, set[int]]) -> dict[str, list[str]]:
    """Collect visible text attached to each relevant PDF target, in reading order."""
    pages = set().union(*url_pages.values())
    fragments: dict[str, list[str]] = defaultdict(list)
    if not pages:
        return fragments
    if shutil.which("pdftohtml"):
        output = subprocess.check_output([
            "pdftohtml", "-f", str(min(pages)), "-l", str(max(pages)),
            "-xml", "-i", "-stdout", str(path),
        ], text=True)
        for page in ET.fromstring(output).findall("page"):
            number = int(page.attrib["number"])
            for link in page.iter("a"):
                url = link.get("href", "")
                if url in url_pages and number in url_pages[url]:
                    fragments[url].append("".join(link.itertext()))
    else:
        import pymupdf
        with pymupdf.open(path) as doc:
            for number in sorted(pages):
                page = doc[number - 1]
                links = sorted(page.get_links(), key=lambda link: (link["from"].y0, link["from"].x0))
                # A link rectangle can overlap glyph edges of adjacent prose.
                # Use glyph centers so that prose is excluded from the label.
                glyphs = []
                for block in page.get_text("rawdict")["blocks"]:
                    for line in block.get("lines", []):
                        for span in line["spans"]:
                            for char in span["chars"]:
                                left, top, right, bottom = char["bbox"]
                                glyphs.append(((left + right) / 2, (top + bottom) / 2, char["c"]))
                for link in links:
                    url = link.get("uri", "")
                    if url in url_pages and number in url_pages[url]:
                        box = link["from"]
                        fragments[url].append("".join(
                            char for x, y, char in glyphs if box.x0 <= x <= box.x1 and box.y0 <= y <= box.y1
                        ))
    return fragments


def verify_clickable_commit(fragments: list[str], url: str) -> None:
    """Check the printed URL itself is linked to the exact source revision."""
    # PDF tools may expose separate annotations for a URL that wraps.
    normalized = ["".join(fragment.split()) for fragment in fragments]
    if url not in normalized and "".join(normalized) != url:
        raise ValueError("The printed source revision URL does not link to the exact source revision")


def declaration_labels(frozen: str) -> dict[str, set[str]]:
    labels: dict[str, set[str]] = defaultdict(set)
    for target, label in re.findall(r"\\href\{([^}]+)\}\{\\nolinkurl\{([^}]+)\}\}", frozen):
        labels[target.replace(r"\#", "#")].add(label)
    if not labels or len(re.findall(r"\\href\{", frozen)) != sum(map(len, labels.values())):
        raise ValueError("Invalid or absent frozen source links")
    if any(not PATTERN.fullmatch(url) for url in labels):
        raise ValueError("Invalid or absent frozen source links")
    return labels


def verify_declaration_labels(
    expected: dict[str, set[str]], fragments: dict[str, list[str]],
) -> None:
    # Wrapped identifiers have several fragments. Poppler may also attach
    # adjacent punctuation to an annotation, so allow it between occurrences.
    punctuation = re.compile(r"[,.;:()\[\]]*")
    for target, labels in expected.items():
        text = "".join("".join(fragment.split()) for fragment in fragments.get(target, []))
        alternatives = sorted(labels, key=lambda label: (-len(label), label))
        pattern = re.compile("|".join(map(re.escape, alternatives)))
        found = set()
        offset = 0
        for match in pattern.finditer(text):
            if not punctuation.fullmatch(text[offset:match.start()]):
                break
            found.add(match[0])
            offset = match.end()
        else:
            if found == labels and punctuation.fullmatch(text[offset:]):
                continue
        raise ValueError(f"Wrong clickable declaration text at {target}: expected {sorted(labels)}, found {text[:240]!r}")


def verify_commit_location(text: str, link_pages: set[int], url: str) -> set[int]:
    first_page = text.partition("\f")[0]
    if 1 in link_pages or url in re.sub(r"\s+", "", first_page):
        raise ValueError("Source revision URL appears on the title page")

    headings = list(re.finditer(
        r"(?m)(?:^|(?<=\f))[ \t]*([A-Z])\s+Reproducing the results[ \t]*(?=$|\f)",
        text,
    ))
    if not headings:
        raise ValueError("Missing reproducibility appendix")
    # The table of contents can also print the same heading.
    appendix = headings[-1]
    next_label = chr(ord(appendix[1]) + 1)
    tail = text[appendix.end():]
    next_appendix = re.search(rf"(?m)(?:^|(?<=\f))[ \t]*{next_label}\s+(?=\S)", tail)
    scope = tail[:next_appendix.start()] if next_appendix else tail
    wrapped_url = r"\s*".join(map(re.escape, url))
    # The manuscript prints the URL on its own line, with possible line wraps.
    block = re.search(
        r"Exact\s+source\s+revision:\s*(" + wrapped_url + r")(?=[ \t]*(?:\r?\n|\f|\Z))",
        scope,
    )
    if block is None:
        raise ValueError("Full source revision URL is missing from the reproducibility appendix")
    start = appendix.end() + block.start(1)
    end = appendix.end() + block.end(1)
    visible_pages = set(range(text.count("\f", 0, start) + 1, text.count("\f", 0, end) + 2))
    if not link_pages or not link_pages <= visible_pages:
        raise ValueError("Source revision URL annotation does not match its visible appendix location")
    return visible_pages


def verify_visible_revision(text: str, date: str, edition: str, lean: str, mathlib: str) -> None:
    revision = f"Revision date: {date}. Version: {edition}."
    _, found, dependencies = " ".join(text.split()).partition(revision)
    if not found:
        raise ValueError(f"PDF revision block does not show the expected edition: {edition}")
    lean_field = f" Lean: {lean}."
    if not dependencies.startswith(lean_field):
        raise ValueError(f"PDF revision block does not show the expected Lean toolchain: {lean}")
    # PyMuPDF can retain the line-break hyphens in "Mathlib commit".
    # Text extraction can also insert spaces inside a wrapped hash.
    match = re.match(r" Math(?:- )?lib com(?:- )?mit: ([0-9a-f ]+)\.", dependencies[len(lean_field):])
    if match is None or match[1].replace(" ", "") != mathlib:
        raise ValueError(f"PDF revision block does not show the expected Mathlib commit: {mathlib}")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("pdf", type=Path)
    p.add_argument("--expected-edition", help="require the frozen metadata to name this edition")
    p.add_argument("--expected-revision", help="require the frozen metadata to name this full commit SHA")
    args = p.parse_args()
    frozen = args.source.read_text(encoding="utf-8")
    labels = declaration_labels(frozen)
    commit = re.search(r"\\newcommand\{\\AssemblyCommitURL\}\{([^}]+)\}", frozen)
    date = re.search(r"\\newcommand\{\\AssemblyRevisionDate\}\{([^}]+)\}", frozen)
    edition = re.search(r"\\newcommand\{\\AssemblyPaperTag\}\{([^}]+)\}", frozen)
    if commit is None or not re.fullmatch(re.escape(COMMIT_PREFIX) + r"[0-9a-f]{40}", commit[1]) or date is None:
        raise ValueError("Missing frozen revision metadata")
    if edition is None or not EDITION_PATTERN.fullmatch(edition[1]):
        raise ValueError("Invalid or absent frozen paper edition")
    if args.expected_edition is not None and edition[1] != args.expected_edition:
        raise ValueError(f"Frozen edition {edition[1]} differs from requested edition {args.expected_edition}")
    sha = commit[1].rsplit("/", 1)[1]
    if args.expected_revision is not None and sha != args.expected_revision:
        raise ValueError(f"Frozen revision {sha} differs from requested revision {args.expected_revision}")
    if any(not url.startswith(PREFIX + sha + "/") for url in labels):
        raise ValueError("Declaration links disagree with manuscript revision")
    lean = re.search(r"\\newcommand\{\\AssemblyLeanToolchain\}\{([A-Za-z0-9.\-]+)\}", frozen)
    mathlib = re.search(r"\\newcommand\{\\AssemblyMathlibRevision\}\{([0-9a-f]{40})\}", frozen)
    if lean is None or mathlib is None:
        raise ValueError("Invalid or absent frozen Lean and Mathlib metadata")
    expected = {*labels, commit[1]}
    url_pages = pdf_url_pages(args.pdf)
    actual = set(url_pages)
    if expected != actual:
        raise ValueError(f"Missing links: {sorted(expected-actual)}; unexpected links: {sorted(actual-expected)}")
    if shutil.which("pdftotext"):
        all_text = subprocess.check_output(["pdftotext", str(args.pdf), "-"], text=True)
    else:
        import pymupdf
        with pymupdf.open(args.pdf) as doc:
            all_text = "\f".join(p.get_text() for p in doc)
    page1 = all_text.partition("\f")[0]
    if date[1] not in " ".join(page1.split()):
        raise ValueError("Full revision date missing from title page")
    visible_pages = verify_commit_location(all_text, url_pages.get(commit[1], set()), commit[1])
    fragments = pdf_link_fragments(args.pdf, {**url_pages, commit[1]: visible_pages})
    verify_clickable_commit(fragments.get(commit[1], []), commit[1])
    verify_visible_revision(all_text, date[1], edition[1], lean[1], mathlib[1])
    verify_declaration_labels(labels, fragments)
    print(f"{args.pdf}: verified {len(labels)} declaration links, visible revision and toolchain for {edition[1]}")


if __name__ == "__main__":
    main()
