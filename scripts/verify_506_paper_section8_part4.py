#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 4 M2 support refs (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"\subsection{Merged M2 support notes and Lean support modules}",
    r"\label{subsec:noisy-m2-support-notes}",
    r"docs/research/bal-two-meters-506.md",
    r"docs/research/verify\_506\_bal\_two\_meters.py",
    r"AssemblyP1.leanm3lemma-pc-506",
    r"AssemblyP1.leanm3lemmaPC506",
    r"positions\_N",
    r"count\_formula",
    r"necessity\_no\_gap",
    r"end\_patterns",
    r"start\_patterns",
    r"AssemblyP1.LeanM3UnitEuler506",
    r"\LeanProof{LeanM3UnitEuler506}{lemma_UNIT_euler_circuit_half}",
    r"do not close milestones~2--4",
]

required_ledger = [
    r"bal-two-meters-synthesis",
    r"lean-m3-support-modules",
    r"docs/research/bal-two-meters-506.md",
    r"docs/research/verify\_506\_bal\_two\_meters.py",
    r"AssemblyP1.leanm3lemma-pc-506",
    r"\LeanProof{LeanM3UnitEuler506}{lemma_UNIT_euler_circuit_half}",
    r"no XREP-RM closure and no milestone-2 completion",
    r"no algorithm, noisy-read model, sample-complexity",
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
print("paper Section 8 part 4 noisy M2 support refs verification: OK")
