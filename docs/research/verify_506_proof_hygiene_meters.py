#!/usr/bin/env python3
"""Factual verifier for 506-proof-hygiene-meters-506.md.

Checks only file existence and presence of cited labels/strings.
No mathematical claim is verified.
"""
from __future__ import annotations

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parent

REQUIRED_FILES = [
    "506-proof-hygiene-meters-506.md",
    "list-completeness-map-v2-506.md",
    "spread-obstruction-506.md",
    "spread-obstruction-506-review.md",
    "two-meter-506.md",
    "two-meter-506-review.md",
    "band-two-block-506.md",
    "band-two-block-506-review.md",
    "three-block-o3-506.md",
    "three-block-o3-506-review.md",
    "joint-input-linear-goal-506.md",
]

MUST_CONTAIN = {
    "506-proof-hygiene-meters-506.md": [
        "No closure claim for milestone 2",
        "spread-obstruction-506.md",
        "two-meter-506.md",
        "band-two-block-506.md",
        "three-block-o3-506.md",
        "no BAL/pair-meter note found",
        "R-SPDO-1",
        "R-2M-1..R-2M-2",
        "R-B2B-1",
        "R-3BO3-1..R-3BO3-3",
    ],
    "spread-obstruction-506.md": [
        "Lemma NF (noise floor)",
        "Proposition O (uniform obstruction for the SNC route)",
        "Corollary R-LOG",
    ],
    "two-meter-506.md": [
        "Lemma WM (weighted multi-run meter)",
        "Proposition WM-COST",
        "Proposition TWO-WM",
        "Obstruction O-TWO-LCM",
        "Obstruction O-TWO-BAL",
        "R1,R2",
        "branch m",
        "branch s",
    ],
    "band-two-block-506.md": [
        "Lemma B1 (band forces the end regime at the truth scale)",
        "Witness B2 (band SHADOW)",
        "Corollary B3",
        "D_end",
        "H_0(h) = 2L",
    ],
    "three-block-o3-506.md": [
        "Lemma 1 (block lower bound, MB specialization)",
        "Lemma 2 (three-block certificate for an O3-type window)",
        "O3-type",
    ],
    "list-completeness-map-v2-506.md": [
        "SPREAD2",
        "U(a)",
        "U(b)",
        "BAL",
        "TWO",
        "O2",
        "HIGH-P",
        "SHADOW",
        "SAMECTX",
    ],
}

ABSENT_FILES = [
    "bal-meter-506.md",
]


def check() -> list[str]:
    errors: list[str] = []
    for name in REQUIRED_FILES:
        p = ROOT / name
        if not p.is_file():
            errors.append(f"missing file: {name}")
    for name in ABSENT_FILES:
        p = ROOT / name
        if p.exists():
            errors.append(f"expected absent but exists: {name}")
    for name, needles in MUST_CONTAIN.items():
        p = ROOT / name
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8")
        for needle in needles:
            if needle not in text:
                errors.append(f"{name}: missing string: {needle!r}")
    # Cross-link sanity: map-v2 should not already contain these note names
    # (hygiene note is the cross-link; this is informationally asserted there).
    map_text = (ROOT / "list-completeness-map-v2-506.md").read_text(encoding="utf-8")
    for note in ["spread-obstruction-506.md", "two-meter-506.md", "band-two-block-506.md", "three-block-o3-506.md"]:
        if note in map_text:
            errors.append(f"map-v2 unexpectedly already references {note}; hygiene note assumption stale")
    return errors


def mutate() -> int:
    # Mutation: pretend BAL meter exists. The checker must catch it.
    errors = check()
    fake = (ROOT / "bal-meter-506.md")
    try:
        fake.write_text("fake\n", encoding="utf-8")
        mutated_errors = check()
    finally:
        if fake.exists():
            fake.unlink()
    if any("expected absent but exists: bal-meter-506.md" in e for e in mutated_errors):
        print("MUTATION DETECTED: fake bal-meter-506.md caught")
        return 0
    print("MUTATION MISSED")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        return mutate()
    errors = check()
    if errors:
        for e in errors:
            print(f"ERROR: {e}")
        return 1
    print("OK: 506 proof-hygiene meters cross-links/notation factual checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
