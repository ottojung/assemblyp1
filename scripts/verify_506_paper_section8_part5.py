#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 5 three-block-next refs (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"
LEDGER = ROOT / "paper/sections/b-epistemic-ledger.tex"

required_section = [
    r"docs/research/three-block-next-506.md",
    r"docs/research/three-block-next-506-repair-audit.md",
    r"docs/research/verify\_506\_three\_block\_next.py",
    r"PASS-audited repair",
    r"Lemma~3",
    r"Proposition~3C",
    r"Lemma~4",
    r"Lemma~5",
    r"C(N+2,2)=\Theta(L^2)",
    r"\mathrm{Full}_3(H)",
    r"O(L)$ doubly-anchored 3-block subfamily",
    r"extreme variant columns avoid the fixed end anchors",
    r"no milestone-2 closure, no",
    r"lower-bound claim",
    r"no change to $\mathcal U_a$ or $\mathcal U_b$",
]

required_ledger = [
    r"three-block-next-o3-narrowing",
    r"docs/research/three-block-next-506.md",
    r"docs/research/three-block-next-506-repair-audit.md",
    r"docs/research/verify\_506\_three\_block\_next.py",
    r"audited PASS",
    r"no milestone-2 closure and no",
    r"lower-bound claim",
    r"C(N+2,2)",
    r"\mathrm{Full}_3(H)",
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
print("paper Section 8 part 5 three-block-next refs verification: OK")
