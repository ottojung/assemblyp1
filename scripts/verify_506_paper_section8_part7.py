#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 7 gap-map merge/pending + row-constants hygiene (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"docs/research/list-completeness-map-506.md",
    r"Update:",
    r"merge/pending record",
    r"merges 577",
    r"bookkeeping only",
    r"changes no leaf label",
    r"makes no milestone-2 closure",
    r"scope lock remains intact",
    r"row-constants hygiene",
    r"documentation-only",
    r"proof-hygiene",
]

required_ledger = [
    r"gap-map-merge-pending-bookkeeping",
    r"\LedgerStatus{gap-map-merge-pending-bookkeeping}{partial}",
    r"docs/research/list-completeness-map-506.md",
    r"docs/research/row-constants-506.md",
    r"merged gap-map updates",
    r"row-constants hygiene",
    r"bookkeeping only",
    r"changes no leaf label",
    r"makes no milestone-2",
    r"closure claim and no",
    r"lower-bound claim",
    r"Scope lock intact",
]

errors = []
section_text = SECTION.read_text(encoding="utf-8")
ledger_text = LEDGER.read_text(encoding="utf-8")
for needle in required_section:
    if needle not in section_text:
        errors.append(f"missing in section: {needle}")
for needle in required_ledger:
    if needle not in ledger_text:
        errors.append(f"missing in ledger: {needle}")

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
print("paper Section 8 part 7 gap-map merge/pending + row-constants hygiene reference verification: OK")