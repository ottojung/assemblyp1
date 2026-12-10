#!/usr/bin/env python3
"""Freeze Appendix B's Lean source links at the exact checked-out Git revision.

The generated TeX is ordinary manuscript input, included in the standalone
source archive. Only generation, never TeX compilation, needs Git or Python.
"""
from __future__ import annotations

import argparse
import json
from datetime import datetime
from itertools import groupby
import re
import subprocess
from pathlib import Path

from tex_source import strip_comments

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
TABLE = PAPER / "sections/b-epistemic-ledger.tex"
OUTPUT = PAPER / "lean-proof-links.tex"
BASE = "https://github.com/ottojung/assemblyp1/blob/"
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
REF = re.compile(r"\\LeanProof\{(" + IDENT + r")\}\{(" + IDENT + r")\}")
DECL = re.compile(r"^\s*(?:(?:protected|noncomputable|unsafe|private)\s+)*(?:theorem|lemma|def|abbrev)\s+(" + IDENT + r")(?![\w'.])")
SCOPE = re.compile(r"^\s*(namespace|section|end)(?:\s+(" + IDENT + r"))?\s*$")


def git(*args: str) -> str:
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True)


def source_lines(text: str):
    """Mask nested Lean block comments, line comments and strings; retain lines."""
    depth = 0
    quoted = False
    escaped = False
    for number, line in enumerate(text.splitlines(), 1):
        i = 0
        code = ""
        while i < len(line):
            pair = line[i:i+2]
            c = line[i]
            if depth:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif quoted:
                if escaped:
                    escaped = False
                elif c == "\\":
                    escaped = True
                elif c == '"':
                    quoted = False
                i += 1
            elif pair == "--":
                break
            elif pair == "/-":
                code += " "
                depth = 1
                i += 2
            elif c == '"':
                code += " "
                quoted = True
                i += 1
            else:
                code += c
                i += 1
        yield number, code


def declarations(text: str):
    stack: list[tuple[str, str]] = []
    for number, line in source_lines(text):
        match = SCOPE.fullmatch(line)
        if match:
            kind, name = match.groups()
            if kind == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((kind, name or ""))
        match = DECL.match(line)
        if match:
            name = match.group(1)
            if re.match(r"^\s*private\s", line):
                continue
            prefix = ".".join(n for kind, n in stack if kind == "namespace")
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(filter(None, [prefix, name]))
            yield full, number


def resolve(index: list[tuple[str, int]], name: str) -> tuple[str, int]:
    matches = [(full, line) for full, line in index
               if full == name or full.endswith("." + name)]
    if len(matches) != 1:
        raise ValueError(f"{name}: expected exactly one public declaration, found {matches}")
    return matches[0]


STATUS_LABELS = {
    "kernel": "Kernel-checked",
    "conditional": "Conditional kernel-checked",
    "partial": "Partially kernel-checked",
    "paper": "Paper proof",
    "external": "Published theorem",
    "open": "Open question",
    "sketch": "Proof sketch",
    "conjecture": "Conjecture",
    "computation": "Verified computation",
}
ROW_START = re.compile(r"^\\addlinespace(?:\[[^\n]*\])?[ \t]*(?:\n|$)", re.M)
ROW_END = re.compile(r"\\\\[ \t]*$", re.M)
STATUS_CELL = re.compile(r"^&[ \t]+", re.M)
STATUS = re.compile(r"\\LedgerStatus\{([a-zA-Z0-9-]+)\}\{([a-z]+)\}")
STATUS_REF = re.compile(r"\\ClaimStatus\{([a-zA-Z0-9-]+)\}")


def claim_statuses(table: str) -> dict[str, str]:
    """The table owns status labels; the body consumes the same generated values."""
    result = {}
    # Match each marked result independently so malformed rows cannot
    # disappear into an adjacent result or the table footer.
    for block in ROW_START.split(table)[1:]:
        end = ROW_END.search(block)
        if end is None:
            raise ValueError(f"Unterminated verification-table row: {block[:100]}")
        row = block[:end.start()]
        separator = STATUS_CELL.search(row)
        if separator is None:
            raise ValueError(f"Missing status cell in verification-table row: {row[:100]}")
        cell = row[separator.end():]
        statuses = STATUS.findall(cell)
        if len(statuses) != 1:
            raise ValueError(f"Each result row needs one status: {row[:100]}")
        key, kind = statuses[0]
        if key in result or kind not in STATUS_LABELS:
            raise ValueError(f"Duplicate claim or unknown status: {key}, {kind}")
        linked = bool(REF.search(cell))
        if linked != (kind in {"kernel", "conditional", "partial"}):
            raise ValueError(f"Proof links disagree with status: {key}, {kind}")
        result[key] = STATUS_LABELS[kind]
    if len(result) != len(STATUS.findall(table)) or not result:
        raise ValueError("Malformed verification-table rows")
    return result


def section_sources(revision: str | None) -> dict[Path, str]:
    if revision is None:
        return {path: path.read_text(encoding="utf-8")
                for path in (PAPER / "sections").glob("*.tex")}
    names = git("ls-tree", "--name-only", "-z", revision, "--", "paper/sections/")
    return {ROOT / name: git("show", f"{revision}:{name}")
            for name in names.split("\0") if name.endswith(".tex")}


def generate(revision: str | None = None) -> tuple[str, str]:
    commit = revision if revision is not None else git("rev-parse", "HEAD").strip()
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError(f"Unexpected Git commit: {commit}")
    sections = section_sources(revision)
    table = strip_comments(sections[TABLE])
    statuses = claim_statuses(table)
    for section, contents in sections.items():
        for key in STATUS_REF.findall(strip_comments(contents)):
            if key not in statuses:
                raise ValueError(f"Unknown claim status in {section}: {key}")
    refs = sorted(set(REF.findall(table)))
    if not refs or table.count(r"\LeanProof{") != len(REF.findall(table)):
        raise ValueError("Missing or malformed LeanProof reference")
    lines = ["% Generated by generate-proof-links.py; do not edit.",
             f"% Lean source revision: {commit}"]
    date = datetime.fromisoformat(git("show", "-s", "--format=%cI", commit).strip())
    # Use the committed revision date, not the wall clock, so the archive is reproducible.
    months = ("January", "February", "March", "April", "May", "June",
              "July", "August", "September", "October", "November", "December")
    revision_date = f"{date.day} {months[date.month - 1]} {date.year}"
    lean = git("show", f"{commit}:lean-toolchain").strip().split(":")[-1]
    manifest = json.loads(git("show", f"{commit}:lake-manifest.json"))
    mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if not re.fullmatch(r"[0-9a-f]{40}", mathlib) or not re.fullmatch(r"[A-Za-z0-9.\-]+", lean):
        raise ValueError("Unexpected dependency metadata")
    tags = [tag for tag in git("tag", "--points-at", commit).splitlines()
            if re.fullmatch(r"paper-v[0-9]+\.[0-9]+\.[0-9]+", tag)]
    version = ", ".join(tags) if tags else "Development revision"
    lines += [r"\newcommand{\AssemblyPaperTag}{" + version + "}",
              r"\newcommand{\AssemblyRevisionDate}{" + revision_date + "}",
              r"\newcommand{\AssemblyCommitURL}{https://github.com/ottojung/assemblyp1/commit/" + commit + "}",
              r"\newcommand{\AssemblyLeanToolchain}{" + lean + "}",
              r"\newcommand{\AssemblyMathlibRevision}{" + mathlib + "}"]
    for key, label in sorted(statuses.items()):
        lines.append(r"\expandafter\def\csname claimstatus:" + key +
                     r"\endcsname{" + label + "}")
    checks = []
    imports = []
    for module, group in groupby(refs, key=lambda ref: ref[0]):
        path = f"AssemblyP1/{module.replace('.', '/')}.lean"
        source = git("show", f"{commit}:{path}")
        if (ROOT / path).read_text(encoding="utf-8") != source:
            raise ValueError(f"Uncommitted Lean source at {path}; cannot pin exact lines")
        index = list(declarations(source))
        imports.append(f"import AssemblyP1.{module}")
        for _, name in group:
            full, line = resolve(index, name)
            url = f"{BASE}{commit}/{path}\\#L{line}"
            key = f"leanproof:{module}:{name}"
            # The escaped hash is expanded by hyperref into the URI fragment.
            lines.append(r"\expandafter\def\csname " + key + r"\endcsname{%"
                         + "\n  " + r"\href{" + url + "}{" + r"\nolinkurl{" + name + "}}}")
            checks.append(f"#check _root_.{full}")
    checks = sorted(imports) + [""] + checks
    return "\n".join(lines) + "\n", "\n".join(checks) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--lean-checks", type=Path, help="also emit a Lean file checking every linked name")
    parser.add_argument("--revision", help="read manuscript sections from this exact Git commit")
    args = parser.parse_args()
    tex, checks = generate(args.revision)
    args.output.write_text(tex, encoding="utf-8")
    if args.lean_checks:
        args.lean_checks.write_text(checks, encoding="utf-8")
    print("Lean source links:", tex.count(r"\href{"), "exact declaration locations")


if __name__ == "__main__":
    main()
