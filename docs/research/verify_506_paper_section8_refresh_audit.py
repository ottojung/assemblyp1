#!/usr/bin/env python3
"""Finite verifier for the Section 8 refresh pointer audit (#506).

Checks the factual claims made by docs/research/paper-section8-refresh-506-audit.md:
- the four cited M2 boundary notes exist on the audited base
- each cited note contains the key evidence phrases the paper pointer relies on
- the target paper section (from the audited branch/ref) contains the conservative
  pointer block and no closure-claim wording in that block

Stdlib only, deterministic. No Lean, no D29.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NOTES = [
    "docs/research/bl-balanced-residual-506.md",
    "docs/research/contest-residual-certificate-506.md",
    "docs/research/km-hygiene-row29-506.md",
    "docs/research/spread-nearperiodic-hL-506.md",
]
# Key evidence phrases that must appear in each cited note.
NOTE_EVIDENCE: dict[str, list[str]] = {
    "docs/research/bl-balanced-residual-506.md": [
        "B = L` balanced residual",
        "equal-composition",
        "BAL-BL-SEP",
        "beta(g,S) <= 0.40",
        "e_(2)(g,S) >= d2_{log}(L)",
        "No closure of Family I, the B=L residual, or milestone 2.",
        "No claim that balanced non-SEP* pairs do not exist.",
    ],
    "docs/research/contest-residual-certificate-506.md": [
        "small exact checklist/certificate note",
        "discharge a pair from the remaining `B>L` near-twin contest residual `R_{B>L}`",
        "It is a certificate format",
        "that every residual pair admits such a certificate, or that milestone 2 is closed.",
        "Discharging one pair does not discharge `R_{B>L}`.",
    ],
    "docs/research/km-hygiene-row29-506.md": [
        "No new mathematical claim is introduced.",
        "Row-29 / K_M dependency",
        "Explicit quantified K_M",
        "B-independence / word-RAM dependence",
        "B-independence (Lemma M / K_M)",
        "word-RAM dependence",
        "no closure claim",
    ],
    "docs/research/spread-nearperiodic-hL-506.md": [
        "isolates the exact `h = L`",
        "near-periodic boundary left by the direct-correlation note",
        "No leaf label is changed and milestone 2 is not",
        "does not close the unrestricted h=L near-periodic case.",
        "not audited; not Lean-checked",
    ],
}
PAPER_PATH = "paper/sections/08-algorithmic-complexity.tex"
PAPER_POINTER_STRINGS = [
    r"Additional merged M2 boundary notes (all $\varepsilon=1/20$; pointers only,",
    r"no closure claim)",
    r"\texttt{docs/research/bl-balanced-residual-506.md}",
    r"\texttt{docs/research/contest-residual-certificate-506.md}",
    r"\texttt{docs/research/km-hygiene-row29-506.md}",
    r"\texttt{docs/research/spread-nearperiodic-hL-506.md}",
    r"BAL-BL-SEP",
    r"R_{B>L}",
    r"proof hygiene, no new mathematics",
    "does not close the\nsubcase.",
]
# Strings that must NOT appear in the added pointer block (scope/closure drift guards).
FORBIDDEN_IN_POINTER_BLOCK = [
    "closes milestone 2",
    "milestone 2 is closed",
    "completes milestone 2",
    "for all noise rates",
    "general lower bound proved",
]


def read_git_show(ref: str, path: str) -> str:
    out = subprocess.check_output(
        ["git", "show", f"{ref}:{path}"],
        cwd=ROOT,
        text=True,
        stderr=subprocess.STDOUT,
    )
    return out


def check_notes() -> list[str]:
    errors: list[str] = []
    for rel in NOTES:
        p = ROOT / rel
        if not p.exists():
            errors.append(f"missing note file: {rel}")
            continue
        text = p.read_text(encoding="utf-8")
        for needle in NOTE_EVIDENCE[rel]:
            if needle not in text:
                errors.append(f"{rel}: missing evidence phrase: {needle!r}")
    return errors


def check_paper(text: str, source: str) -> list[str]:
    errors: list[str] = []
    for needle in PAPER_POINTER_STRINGS:
        if needle not in text:
            errors.append(f"{source}: missing pointer string: {needle!r}")
    # isolate the added block for forbidden checks
    marker = r"Additional merged M2 boundary notes"
    idx = text.find(marker)
    if idx == -1:
        errors.append(f"{source}: pointer block marker not found")
        return errors
    block = text[idx : idx + 1200]
    for bad in FORBIDDEN_IN_POINTER_BLOCK:
        if bad.lower() in block.lower():
            errors.append(f"{source}: forbidden closure/scope phrase in pointer block: {bad!r}")
    # brace balance on whole file
    if text.count("{") != text.count("}"):
        errors.append(
            f"{source}: unbalanced braces {text.count('{')} != {text.count('}')}"
        )
    return errors


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--paper-ref",
        default="origin/m4-sec8-note-pointers-506",
        help="git ref whose paper section is audited (default: target branch)",
    )
    ap.add_argument("--mutate", action="store_true", help="self-test: expect failure")
    args = ap.parse_args()

    errors = check_notes()

    try:
        paper_text = read_git_show(args.paper_ref, PAPER_PATH)
    except subprocess.CalledProcessError as e:
        print(f"MUTATION FAIL" if args.mutate else f"FAIL: cannot read {args.paper_ref}:{PAPER_PATH}")
        print(e.output)
        return 1 if not args.mutate else 0

    if args.mutate:
        # Mutation: drop the no-closure marker from the block; verifier must catch it.
        paper_text = paper_text.replace(r"no closure claim)", "closure follows)", 1)
        errors.extend(check_paper(paper_text, f"{args.paper_ref}:{PAPER_PATH} (mutated)"))
        if errors:
            print("MUTATION FAIL")
            for err in errors:
                print(f" - {err}")
            return 1
        print("ERROR: mutation was not detected")
        return 2

    errors.extend(check_paper(paper_text, f"{args.paper_ref}:{PAPER_PATH}"))

    if errors:
        print("FAIL")
        for err in errors:
            print(f" - {err}")
        return 1

    print("OK")
    print(f"checked notes: {len(NOTES)}")
    print(f"checked paper ref: {args.paper_ref}:{PAPER_PATH}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
