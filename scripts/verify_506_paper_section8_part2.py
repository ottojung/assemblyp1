#!/usr/bin/env python3
"""Finite verifier for the paper Section 8 part 2 noisy Lean endpoint index (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"

required_section = [
    r"\subsection{Lean endpoints and proof links for the noisy result}",
    r"\label{subsec:noisy-lean-endpoints}",
    r"\label{tab:noisy-lean-endpoints}",
    r"\LeanProof{LengthOrderedRule}{shortest_unbeaten_eq_truth}",
    r"\LeanProof{LengthOrderedErrorBound}{error_le_sum}",
    r"\LeanProof{LikelihoodRatioMarkov}{lr_markov}",
    r"\LeanProof{MainResults}{noisy_maximum_likelihood_optimal_randomized}",
    r"\LeanProof{Headlines}{noisy_maximum_likelihood_optimal}",
    r"\LeanProof{CleanRAMMinimax}{uniform_clean_machine}",
    r"leantc",
    r"leanunit",
]

errors = []
section_text = SECTION.read_text(encoding="utf-8")
for needle in required_section:
    if needle not in section_text:
        errors.append(f"missing in section: {needle}")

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
print("paper Section 8 part 2 noisy Lean endpoint index verification: OK")
