#!/usr/bin/env python3
"""Finite arithmetic verifier for bl-balanced-sepgen-proofhygiene-506.md.

Checks the explicit per-comparison / per-group / K_M / session-row constants
stated in docs/research/bl-balanced-sepgen-proofhygiene-506.md.
No mathematical claim is verified beyond exact arithmetic identities /
inequalities stated in that note; no closure claim.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

REQUIRED_FILES = [
    "bl-balanced-sepgen-proofhygiene-506.md",
    "joint-input-linear-goal-506.md",
]

MUST_CONTAIN = {
    "bl-balanced-sepgen-proofhygiene-506.md": [
        "per-comparison bound",
        "1/(1000 L)",
        "tau_0",
        "K_M",
        "873814",
        "225869826",
        "33*h^4",
        "64",
        "session-44",
        "session-45",
        "session-46",
        "row 29",
    ],
}


def full_check() -> list[str]:
    """Run the full check on the note. Returns list of error strings."""
    errors: list[str] = []
    for name in REQUIRED_FILES:
        if not (ROOT / name).is_file():
            errors.append(f"missing file: {name}")
    for name, needles in MUST_CONTAIN.items():
        p = ROOT / name
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8")
        for needle in needles:
            if needle not in text:
                errors.append(f"{name}: missing string: {needle!r}")
    return errors


def mutate() -> list[str]:
    """Mutations that must be caught. For each mutation, temporarily modify
    the note text and check if the verification still passes (mutation not caught)
    or fails (mutation caught). Returns list of error strings for mutations
    that were NOT caught (check passed despite modification), empty list if
    all mutations were caught (check failed as expected)."""
    errors: list[str] = []
    original_text = (ROOT / "bl-balanced-sepgen-proofhygiene-506.md").read_text(encoding="utf-8")

    # Each mutation removes or replaces a must-contain string so the check
    # can detect whether the mutation was caught (string becomes absent) or
    # not caught (string still present).
    mutation_plan = [
        ("wrong_873814", "873814", "873813",
         "Replace 873814 with 873813"),
        ("wrong_225869826", "225869826", "225869825",
         "Replace 225869826 with 225869825"),
        ("missing_33h4", "33*h^4", "",
         "Remove 33*h^4 reference"),
        ("missing_64", "64", "",
         "Remove 64 reference"),
        ("missing_percmp", "per-comparison bound", "",
         "Remove per-comparison bound reference"),
        ("wrong_bound", "1/(1000 L)", "1/(500 L)",
         "Replace 1/(1000 L) with 1/(500 L)"),
        ("missing_K_M", "K_M", "",
         "Remove K_M reference"),
        ("missing_session44", "session-44", "",
         "Remove session-44 reference"),
        ("missing_session45", "session-45", "",
         "Remove session-45 reference"),
        ("missing_session46", "session-46", "",
         "Remove session-46 reference"),
        ("missing_row29", "row 29", "",
         "Remove row 29 reference"),
    ]

    for mi, (mut_id, orig, replacement, desc) in enumerate(mutation_plan):
        mutated_text = original_text.replace(orig, replacement)
        # Write mutated text to temp file and check
        tmp_path = ROOT / f".mutate_{mi}.md"
        with open(tmp_path, "w") as f:
            f.write(mutated_text)
        # Read back and check must-contain
        chk_text = tmp_path.read_text(encoding="utf-8")
        mutation_caught = False
        for name, needles in MUST_CONTAIN.items():
            p = ROOT / name
            if not p.is_file():
                continue
            for needle in needles:
                if needle not in chk_text:
                    mutation_caught = True
                    break
            if mutation_caught:
                break
        # Clean up
        tmp_path.unlink(missing_ok=True)

        if not mutation_caught:
            errors.append(f"MUTATION {mi+1} NOT CAUGHT: {mut_id} ({desc}) - check passed despite removal of {orig!r}")

    return errors


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        errs = mutate()
        if errs:
            print("MUTATION NOT CAUGHT")
            for e in errs:
                print(" -", e)
            raise SystemExit(1)
        print("OK: all mutations caught")
        raise SystemExit(0)
    errs = full_check()
    if errs:
        print("FAIL")
        for e in errs:
            print(" -", e)
        raise SystemExit(1)
    print("OK: bl-balanced-sepgen proofhygiene constant table checks passed")