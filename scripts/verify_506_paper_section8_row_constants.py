#!/usr/bin/env python3
"""Finite verifier for paper Section 8 row-constants/K_M hygiene reference (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"docs/research/row-constants-506.md",
    r"docs/research/verify\_506\_row\_constants.py",
    "proof-hygiene constants note",
    "session-44/45/46 rows",
    "quantified Lemma~M modular-operation bound",
    r"K_M \le 33\,C_{\mathrm{word}}(c_0)",
    "not an",
    "independent audit of those notes, not Lean-checked",
    "changes no",
    "theorem or leaf label and makes no milestone-2 closure claim",
]

required_ledger = [
    "row-constants-km-hygiene",
    r"\LedgerStatus{row-constants-km-hygiene}{partial}",
    r"docs/research/row-constants-506.md",
    r"docs/research/verify\_506\_row\_constants.py",
    "proof-hygiene",
    "constant extraction from cited audited notes",
    "not an independent audit of",
    "those notes and not Lean-checked",
    r"K_M \le 33\,C_{\mathrm{word}}(c_0)",
    "No theorem or leaf label changed; no milestone-2 closure and no",
    "lower-bound claim.",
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
print("paper Section 8 row-constants/K_M hygiene reference verification: OK")
