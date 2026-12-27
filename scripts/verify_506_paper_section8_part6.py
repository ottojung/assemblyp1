#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 6 primary-regime-next refs (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"docs/research/primary-regime-next-506.md",
    r"docs/research/primary-regime-next-506-audit.md",
    r"docs/research/verify\_506\_primary\_regime\_next.py",
    r"PASS-audited",
    r"Lemma~PR1",
    r"Corollary~PR2",
    r"Corollary~PR3",
    r"c(U)=1",
    r"c(R(U))\le 2",
    r"one-break dominant-run exit head",
    r"two-separator band word is EA-certified",
    r"single-right-shadow / two-separator dominant one-break EA obstruction",
    r"multi-shadow end anchors with $c(R(U))\ge 3$",
    r"collective left-offset cover",
    r"no completeness theorem for",
    r"\mathrm{EA}_k",
    r"no closure of band $L<h<2L$",
    r"lower-bound claim",
    r"no change to $\mathcal U_a$ or $\mathcal U_b$",
]

required_ledger = [
    r"primary-regime-next-o2-dominant-ea",
    r"docs/research/primary-regime-next-506.md",
    r"docs/research/primary-regime-next-506-audit.md",
    r"docs/research/verify\_506\_primary\_regime\_next.py",
    r"audited PASS",
    r"no milestone-2 closure and no lower-bound claim",
    r"Lemma~PR1",
    r"Corollary~PR2",
    r"Corollary~PR3",
    r"c(R(U))\ge 3",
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
print("paper Section 8 part 6 primary-regime-next refs verification: OK")
