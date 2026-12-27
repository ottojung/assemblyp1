#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 8 band-end-anchor-next refs (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"docs/research/band-end-anchor-next-506.md",
    r"docs/research/band-end-anchor-next-506-audit.md",
    r"docs/research/verify\_506\_band\_end\_anchor\_next.py",
    r"PASS-audited",
    r"Witness BEA-OBS",
    r"Proposition BEA-OBS",
    r"Corollary (narrowing)",
    r"S = A^{1000} C A^{300} C A^{200} C",
    r"U = A^{998} C",
    r"c(U)=1",
    r"c(R(U))=3",
    r"\mathrm{EA}_k(U)",
    r"zero certificates",
    r"966",
    r"multi-shadow",
    r"collective left-offset cover",
    r"no completeness theorem for",
    r"\mathrm{EA}_k",
    r"no closure of band $L<h<2L$",
    r"lower-bound claim",
    r"no change to $\mathcal U_a$ or $\mathcal U_b$",
]

required_ledger = [
    r"band-end-anchor-next-o2-multi-shadow-ea",
    r"\LedgerStatus{band-end-anchor-next-o2-multi-shadow-ea}{partial}",
    r"docs/research/band-end-anchor-next-506.md",
    r"docs/research/band-end-anchor-next-506-audit.md",
    r"docs/research/verify\_506\_band\_end\_anchor\_next.py",
    r"audited PASS",
    r"no milestone-2 closure and no lower-bound claim",
    r"Witness BEA-OBS",
    r"Proposition BEA-OBS",
    r"c(R(U))=3",
    r"966",
    r"zero certificates",
    r"multi-shadow",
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
print("paper Section 8 part 8 band-end-anchor-next refs verification: OK")
