#!/usr/bin/env python3
"""Verify the frozen Lean links and revision metadata in a built PDF."""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
from pathlib import Path

PREFIX = "https://github.com/ottojung/assemblyp1/blob/"
COMMIT_PREFIX = "https://github.com/ottojung/assemblyp1/commit/"
PATTERN = re.compile(re.escape(PREFIX) + r"[0-9a-f]{40}/AssemblyP1/[A-Za-z0-9_/]+\.lean#L[1-9][0-9]*")
EDITION_PATTERN = re.compile(r"Development revision|paper-v[0-9]+\.[0-9]+\.[0-9]+")


def pdf_urls(path: Path) -> set[str]:
    if shutil.which("pdfinfo"):
        output = subprocess.check_output(["pdfinfo", "-url", str(path)], text=True)
        return set(re.findall(r"(?:" + re.escape(PREFIX) + "|" + re.escape(COMMIT_PREFIX) + r")\S+", output))
    # Convenient local alternative; CI uses Poppler.
    import pymupdf
    with pymupdf.open(path) as doc:
        return {link["uri"] for page in doc for link in page.get_links()
                if link.get("uri", "").startswith((PREFIX, COMMIT_PREFIX))}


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
    expected = {url.replace(r"\#", "#") for url in re.findall(r"\\href\{([^}]+)\}", frozen)}
    if not expected or any(not PATTERN.fullmatch(url) for url in expected):
        raise ValueError("Invalid or absent frozen source links")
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
    if any(not url.startswith(PREFIX + sha + "/") for url in expected):
        raise ValueError("Declaration links disagree with manuscript revision")
    lean = re.search(r"\\newcommand\{\\AssemblyLeanToolchain\}\{([A-Za-z0-9.\-]+)\}", frozen)
    mathlib = re.search(r"\\newcommand\{\\AssemblyMathlibRevision\}\{([0-9a-f]{40})\}", frozen)
    if lean is None or mathlib is None:
        raise ValueError("Invalid or absent frozen Lean and Mathlib metadata")
    expected.add(commit[1])
    actual = pdf_urls(args.pdf)
    # Verify visible source URL and date, not merely a hidden PDF annotation.
    if shutil.which("pdftotext"):
        page1 = subprocess.check_output(["pdftotext", "-f", "1", "-l", "1", str(args.pdf), "-"], text=True)
        all_text = subprocess.check_output(["pdftotext", str(args.pdf), "-"], text=True)
    else:
        import pymupdf
        with pymupdf.open(args.pdf) as doc:
            page1 = doc[0].get_text()
            all_text = "\n".join(p.get_text() for p in doc)
    if date[1] not in " ".join(page1.split()):
        raise ValueError("Full revision date missing from title page")
    if commit[1] not in re.sub(r"\s+", "", all_text):
        raise ValueError("Full source URL is not visibly printed")
    if "Exact source revision:" not in all_text:
        raise ValueError("Missing source revision caption")
    verify_visible_revision(all_text, date[1], edition[1], lean[1], mathlib[1])
    if expected != actual:
        raise ValueError(f"Missing links: {sorted(expected-actual)}; unexpected links: {sorted(actual-expected)}")
    print(f"{args.pdf}: verified {len(expected)-1} declaration links, visible revision and toolchain for {edition[1]}")


if __name__ == "__main__":
    main()
