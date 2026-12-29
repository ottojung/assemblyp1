#!/usr/bin/env python3
"""Finite verifier for paper Section 8 Lean link audit (D29) (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"

required_section = [
    "Verification note (factual, no closure claim)",
    "D29",
    "checklean.out",
    "BUILD-OK",
    "PROOFLINKS-OK",
    "LEANCHECKER-OK",
    "AXIOMS-OK",
    "all lean",
    "checks done",
    "propext",
    "Classical.choice",
    "Quot.sound",
]

errors = []
section_text = SECTION.read_text(encoding="utf-8")
for needle in required_section:
    if needle not in section_text:
        errors.append(f"missing in section: {needle}")

result = subprocess.run(
    [sys.executable, str(ROOT / "scripts/check-research-docs.py")],
    capture_output=True,
    text=True,
)
if result.returncode != 0:
    errors.append("check-research-docs.py failed:\n" + (result.stdout or "") + (result.stderr or ""))

if errors:
    for e in errors:
        print("ERROR:", e, file=sys.stderr)
    sys.exit(1)
print("paper Section 8 Lean link audit verification: OK")