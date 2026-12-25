#!/usr/bin/env python3
"""Factual verifier for 506-proof-hygiene-notation-506.md.

Checks only file existence and presence of cited labels/strings.
No mathematical claim is verified.
"""
from __future__ import annotations

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parent

REQUIRED_FILES = [
    "506-proof-hygiene-notation-506.md",
    "506-proof-hygiene-meters-506.md",
    "list-completeness-map-v2-506.md",
    "spread-obstruction-506.md",
    "bal-meter-506.md",
    "two-meter-506.md",
    "band-two-block-506.md",
    "three-block-o3-506.md",
    "medium-and-dominant-runs-506.md",
    "periodic-run-counts-506.md",
    "joint-input-linear-goal-506.md",
]

MUST_CONTAIN = {
    "506-proof-hygiene-notation-506.md": [
        "Unified notation table",
        "D_v",
        "D_end",
        "D_S",
        "branch `m`",
        "branch `s`",
        "R1",
        "R2",
        "No closure claim",
        "506-proof-hygiene-meters-506.md",
        "two-meter-506.md",
        "band-two-block-506.md",
        "bal-meter-506.md",
        "spread-obstruction-506.md",
        "three-block-o3-506.md",
    ],
    "two-meter-506.md": [
        "D_v",
        "branch m",
        "branch s",
        "R1,R2",
        "Lemma WM (weighted multi-run meter)",
    ],
    "band-two-block-506.md": [
        "D_end",
        "D_S",
        "D_full",
        "D(H)",
        "Lemma B1 (band forces the end regime at the truth scale)",
    ],
    "bal-meter-506.md": [
        "Lemma PM (pair meter)",
        "delta_q",
    ],
    "spread-obstruction-506.md": [
        "Lemma NF (noise floor)",
        "Proposition O (uniform obstruction for the SNC route)",
    ],
    "three-block-o3-506.md": [
        "O3-type",
    ],
    "list-completeness-map-v2-506.md": [
        "U(a)",
        "U(b)",
        "BAL",
        "TWO",
        "O2",
        "HIGH-P",
        "SHADOW",
        "SAMECTX",
    ],
    "medium-and-dominant-runs-506.md": [
        "branch `m`",
        "branch `s`",
    ],
}

ABSENT_FILES = [
    "definitely-not-a-real-notation-506.md",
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
    return errors


def mutate() -> int:
    errors = check()
    if errors:
        print("MUTATION SETUP FAILED:")
        for e in errors:
            print(e)
        return 1
    target = ROOT / "506-proof-hygiene-notation-506.md"
    real = target.read_text(encoding="utf-8")
    needle = "Unified notation table"
    assert needle in real
    try:
        target.write_text(real.replace(needle, "Unified notation TABLE"), encoding="utf-8")
        mutated_errors = check()
    finally:
        target.write_text(real, encoding="utf-8")
    if any("Unified notation table" in e and "missing string" in e for e in mutated_errors):
        print("MUTATION DETECTED: removed unified-notation heading caught")
        return 0
    print("MUTATION MISSED:", mutated_errors)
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
    print("OK: 506 proof-hygiene notation cross-links/notation factual checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
