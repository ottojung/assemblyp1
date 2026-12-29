#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 9 merged-note refs (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"

required_section = [
    r"docs/research/bl-balanced-d2-orbit-506.md",
    r"docs/research/bl-balanced-d2-orbit-506-audit.md",
    r"docs/research/verify\_506\_bl\_balanced\_d2\_orbit.py",
    r"Lemma~1 (closed form",
    r"Proposition~2",
    r"B_2(L,1)=4",
    r"Corollary~3",
    r"does not force certificate C-e2",
    r"docs/research/bl-neartwin-g01-generalk-506.md",
    r"docs/research/bl-neartwin-g01-generalk-506-audit.md",
    r"docs/research/verify\_506\_bl\_neartwin\_g01\_generalk.py",
    r"\beta_T(f_*)\le \mathrm{Drift}_{T,J,\mathrm{Sel}}(L)",
    r"g_0=1\Rightarrow k(S,g)=1",
    r"no $g_0=1$",
    r"docs/research/logdet-crosslength-506.md",
    r"docs/research/logdet-crosslength-506-audit.md",
    r"docs/research/verify\_506\_logdet\_crosslength.py",
    r"Lemma~Q",
    r"Proposition~X",
    r"\mathrm{KL}(q_S\|q_g)\ge \tfrac12(4\lambda^2)^{m(D)}/\mathrm{lcm}(h,h')^2",
    r"Proposition~O",
    r"A^{h-1}C",
    r"docs/research/logdet-equalL-506.md",
    r"docs/research/logdet-equalL-506-reaudit.md",
    r"docs/research/verify\_506\_logdet\_equalL.py",
    r"Lemma~G",
    r"Proposition~B",
    r"\mathrm{TV}(q_S,q_g)\ge \lambda/L",
    r"\mathrm{D}_{\mathrm{Bh}}(q_S,q_g)\ge \lambda^2/(2L^2)=98/225/L^2",
    r"Corollary~N",
    r"no change to $\mathcal U_a$ or $\mathcal U_b$",
    r"claims milestone~2/3/4 closure",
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
print("paper Section 8 part 9 merged-note refs verification: OK")
