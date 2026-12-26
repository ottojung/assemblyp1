#!/usr/bin/env python3
"""Finite verifier for the paper Section 8 noisy continuation (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"\subsection{Input-linear optimal reconstruction at $\varepsilon=1/20$ substitution noise}",
    r"\label{thm:noisy-linear-optimal-conditional}",
    r"\LeanProof{LengthOrderedRule}{shortest_unbeaten_eq_truth}",
    r"\LeanProof{LengthOrderedRule}{equiv_of_unbeaten_minimal}",
    r"\LeanProof{LengthOrderedErrorBound}{good_imp_truth}",
    r"\LeanProof{LengthOrderedErrorBound}{error_le_sum}",
    r"\LeanProof{LikelihoodRatioMarkov}{lr_markov}",
    r"\LeanProof{MainResults}{noisy_maximum_likelihood_optimal}",
    r"\LeanProof{CleanRAMResults}{clean_length_blind_linear_competitive}",
]

required_ledger = [
    r"\ref{thm:noisy-linear-optimal-conditional}",
    r"\LedgerStatus{thm-noisy-linear-optimal-conditional}{conditional}",
    r"\LeanProof{LengthOrderedRule}{shortest_unbeaten_eq_truth}",
    r"\LeanProof{LikelihoodRatioMarkov}{lr_markov}",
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

# research-doc integrity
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
print("paper Section 8 noisy continuation verification: OK")