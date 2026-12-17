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
import os
import re
import subprocess
from pathlib import Path

from tex_source import ledger_rows, strip_comments

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
TABLE = PAPER / "sections/b-epistemic-ledger.tex"
OUTPUT = PAPER / "lean-proof-links.tex"
BASE = "https://github.com/ottojung/assemblyp1/blob/"
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
PROOF_COMMAND = re.compile(r"(?<!\\)(?:\\\\)*\\LeanProof(?![A-Za-z])")
PROOF_ARGUMENTS = re.compile(r"\s*\{(" + IDENT + r")\}\s*\{(" + IDENT + r")\}")
PROOF_REFERENCE = re.compile(PROOF_COMMAND.pattern + PROOF_ARGUMENTS.pattern)
DECL = re.compile(r"^\s*(?:(?:protected|noncomputable|unsafe|private)\s+)*(?:theorem|lemma|def|abbrev)\s+(" + IDENT + r")(?![\w'.])")
SCOPE = re.compile(r"^\s*(namespace|section|end)(?:\s+(" + IDENT + r"))?\s*$")

LEAN_CHECKS = """\
open Lean Elab Command

private def proofLinks : Array (Name × Name × Nat) := #[
{links}
]

run_cmd do
  let env ← getEnv
  for (moduleName, declaration, line) in proofLinks do
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError m!"Proof link module {{moduleName}} is missing"
    unless env.getModuleIdxFor? declaration == some moduleIndex do
      throwError m!"Proof link {{moduleName}}:{{line}} names {{declaration}}, which is not declared in that module"
    let some ranges ← findDeclarationRanges? declaration
      | throwError m!"No source location for proof link {{declaration}}"
    let actualLine := ranges.selectionRange.pos.line
    unless actualLine == line do
      throwError m!"Proof link {{moduleName}}:{{line}} names {{declaration}} at line {{actualLine}}"
"""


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
STATUS = re.compile(r"\\LedgerStatus\{([a-zA-Z0-9-]+)\}\{([a-z]+)\}")
STATUS_REF = re.compile(r"\\ClaimStatus\{([a-zA-Z0-9-]+)\}")


def claim_statuses(table: str) -> dict[str, str]:
    """The table owns status labels; the body consumes the same generated values."""
    result = {}
    for statement, cell in ledger_rows(table):
        statuses = STATUS.findall(cell)
        if len(statuses) != 1:
            raise ValueError(f"Each result row needs one status: {statement[:100]}")
        key, kind = statuses[0]
        if key in result or kind not in STATUS_LABELS:
            raise ValueError(f"Duplicate claim or unknown status: {key}, {kind}")
        linked = bool(PROOF_REFERENCE.search(cell))
        if linked != (kind in {"kernel", "conditional", "partial"}):
            raise ValueError(f"Proof links disagree with status: {key}, {kind}")
        result[key] = STATUS_LABELS[kind]
    if len(result) != len(STATUS.findall(table)) or not result:
        raise ValueError("Malformed verification-table rows")
    return result


def manuscript_sources(revision: str | None) -> dict[Path, str]:
    if revision is None:
        paths = [PAPER / "main.tex", *sorted((PAPER / "sections").glob("*.tex"))]
        return {path: path.read_text(encoding="utf-8") for path in paths}
    names = git("ls-tree", "--name-only", "-z", revision, "--", "paper/main.tex", "paper/sections/")
    return {ROOT / name: git("show", f"{revision}:{name}")
            for name in names.split("\0") if name.endswith(".tex")}


def proof_references(text: str, path: Path) -> dict[tuple[str, str], int]:
    references = {}
    for command in PROOF_COMMAND.finditer(text):
        line = text.count("\n", 0, command.start()) + 1
        arguments = PROOF_ARGUMENTS.match(text, command.end())
        if arguments is None:
            raise ValueError(f"{path.relative_to(ROOT)}:{line}: malformed Lean proof reference")
        references.setdefault(arguments.groups(), line)
    return references


def paper_edition(commit: str) -> str:
    tag = os.environ.get("ASSEMBLYP1_PAPER_TAG")
    if not tag:
        return "Development revision"
    if not re.fullmatch(r"paper-v[0-9]+\.[0-9]+\.[0-9]+", tag):
        raise ValueError(f"Unexpected paper edition tag: {tag}")
    try:
        target = git("rev-parse", "--verify", "--quiet", f"refs/tags/{tag}^{{commit}}").strip()
    except subprocess.CalledProcessError as error:
        raise ValueError(f"Paper edition tag {tag} is unavailable; fetch the tag before building") from error
    if target != commit:
        raise ValueError(f"Paper edition tag {tag} must name the manuscript revision {commit}; found {target}")
    return tag


def generate(revision: str | None = None) -> tuple[str, str]:
    commit = revision if revision is not None else git("rev-parse", "HEAD").strip()
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError(f"Unexpected Git commit: {commit}")
    sources = {path: strip_comments(text) for path, text in manuscript_sources(revision).items()}
    table = sources[TABLE]
    refs = proof_references(table, TABLE)
    if not refs:
        raise ValueError("Missing Lean proof references in the ledger")
    statuses = claim_statuses(table)
    for path, text in sources.items():
        for key in STATUS_REF.findall(text):
            if key not in statuses:
                raise ValueError(f"Unknown claim status in {path}: {key}")
        if path == TABLE:
            continue
        for (module, name), line in proof_references(text, path).items():
            if (module, name) not in refs:
                raise ValueError(f"{path.relative_to(ROOT)}:{line}: unlisted Lean proof {module}.{name}")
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
    lines += [r"\newcommand{\AssemblyPaperTag}{" + paper_edition(commit) + "}",
              r"\newcommand{\AssemblyRevisionDate}{" + revision_date + "}",
              r"\newcommand{\AssemblyCommitURL}{https://github.com/ottojung/assemblyp1/commit/" + commit + "}",
              r"\newcommand{\AssemblyLeanToolchain}{" + lean + "}",
              r"\newcommand{\AssemblyMathlibRevision}{" + mathlib + "}"]
    for key, label in sorted(statuses.items()):
        lines.append(r"\expandafter\def\csname claimstatus:" + key +
                     r"\endcsname{" + label + "}")
    checks = []
    imports = ["import Lean"]
    for module, group in groupby(sorted(refs), key=lambda ref: ref[0]):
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
            checks.append(f"  (`AssemblyP1.{module}, `{full}, {line})")
    lean_checks = "\n".join(imports) + "\n\n" + LEAN_CHECKS.format(links=",\n".join(checks))
    return "\n".join(lines) + "\n", lean_checks


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--lean-checks", type=Path, help="also check each linked declaration's module and line in Lean")
    parser.add_argument("--revision", help="read manuscript sections from this exact Git commit")
    args = parser.parse_args()
    tex, checks = generate(args.revision)
    args.output.write_text(tex, encoding="utf-8")
    if args.lean_checks:
        args.lean_checks.write_text(checks, encoding="utf-8")
    print("Lean source links:", tex.count(r"\href{"), "exact declaration locations")


if __name__ == "__main__":
    main()
