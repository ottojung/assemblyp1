#!/usr/bin/env python3
"""Check research docs integrity for M2 #506 proof hygiene.

Validates that all required files exist, are non-empty, and that
the proof-hygiene note and verifier are consistent with each other.
"""

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs" / "research"
VERIFIER = DOCS / "verify_506_bl_proof_hygiene.py"
NOTE = DOCS / "bl-proof-hygiene-506.md"

REQUIRED_FILES = [
    DOCS / "bl-proof-hygiene-506.md",
    VERIFIER,
    ROOT / "scripts" / "check-research-docs.py",  # self-reference
]

CITED_FILES = [
    "sepgen-r4-506.md",
    "km-quantified-506.md",
    "const-rows-44-46-506.md",
]


def main() -> int:
    exit_code = 0
    missing: list[Path] = []
    empty: list[Path] = []

    # Check required files exist and are non-empty
    for f in REQUIRED_FILES:
        if not f.is_file():
            missing.append(f)
            exit_code = 1
        elif f.stat().st_size == 0:
            empty.append(f)
            exit_code = 1

    # Check cited files exist
    for name in CITED_FILES:
        cited = DOCS / name
        if not cited.is_file():
            print(f"WARNING: Cited file not found: {cited}", file=sys.stderr)
            # Not a hard failure; note it

    # Check the note contains required sections
    if NOTE.is_file():
        text = NOTE.read_text()
        required_sections = [
            "R-SEPG-4",
            "Row 44",
            "Row 45",
            "Row 46",
            "Row 29",
            "K_M",
            "1/20",
        ]
        for section in required_sections:
            if section not in text:
                print(f"WARNING: Note missing section: {section}", file=sys.stderr)
                exit_code = 1

    # Run the verifier and check exit code
    import subprocess
    result = subprocess.run(
        [sys.executable, str(VERIFIER)],
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        print(f"VERIFIER FAILED: exit {result.returncode}", file=sys.stderr)
        print(result.stderr)
        exit_code = 1
    else:
        print(f"VERIFIER PASSED: {result.stdout.strip()}")

    if missing:
        for f in missing:
            print(f"MISSING: {f}", file=sys.stderr)
    if empty:
        for f in empty:
            print(f"EMPTY: {f}", file=sys.stderr)

    if exit_code == 0:
        print("All research docs checks pass.")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())