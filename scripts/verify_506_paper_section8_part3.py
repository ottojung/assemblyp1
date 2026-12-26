#!/usr/bin/env python3
"""Finite verifier for the paper Section 8 part 3 noisy formal guard (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"\subsection{Formalized word-RAM guard at $\varepsilon=1/20$, $B=L$}",
    r"\label{subsec:noisy-formal-guard}",
    r"\label{thm:noisy-formal-guard}",
    r"\LeanProof{Noisy5BLGuardCapstone}{e43_guardSampleSize_general}",
    r"\LeanProof{Noisy5BLGuardSampleSize}{sampleSize_le_const_mul_Nstar5}",
    r"\LeanProof{Noisy5BLGuardSampleSize}{guardSample_le_const_mul_Nstar5}",
    r"\LeanProof{Noisy5BLGuardSampleSize}{feasible5_sampleSize}",
    r"\LeanProof{Noisy5BLGuardSampleSize}{exists_feasible5}",
]

required_ledger = [
    r"\ref{thm:noisy-formal-guard}",
    r"\LedgerStatus{thm-noisy-formal-guard}{kernel}",
    r"\LeanProof{Noisy5BLGuardCapstone}{e43_guardSampleSize_general}",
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
    capture_output=True, text=True,
)
if result.returncode != 0:
    errors.append("check-research-docs.py failed:\n" + result.stderr)

if errors:
    for e in errors:
        print("ERROR:", e, file=sys.stderr)
    sys.exit(1)
print("paper Section 8 part 3 noisy formal guard verification: OK")
