#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 11 merged-note refs (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"

required_section = [
    r"docs/research/bl-balanced-fullprofile-polar-506.md",
    r"bl-balanced-fullprofile-polar-506-reaudit.md",
    r"verify\_506\_bl\_balanced\_fullprofile\_polar.py",
    r"R-BBFP-1",
    r"R-BBFP-5",
    r"e_1\ge2",
    r"\Phi(L,e_1,e_2)",
    r"\sum_\rho e_\rho=3L^2/4",
    r"docs/research/bl-balanced-orbit-polar-506.md",
    r"bl-balanced-orbit-polar-506-audit.md",
    r"bl-balanced-orbit-polar-506-reaudit.md",
    r"verify\_506\_bl\_balanced\_orbit\_polar.py",
    r"R-BBOP-1",
    r"R-BBOP-4",
    r"R_{\mathrm{ub}}(m,D,e_1)\le L^2/4+a-2L",
    r"R_{\mathrm{full}}(D,e_1)",
    r"D\ge2",
    r"vacuous for primitive pairs",
    r"does not add a C-e2 exclusion",
    r"no change to $\mathcal U_a$ or",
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

for v in [
    "verify_506_bl_balanced_d2_orbit.py",
    "verify_506_bl_neartwin_g01_generalk.py",
    "verify_506_logdet_crosslength.py",
    "verify_506_logdet_equalL.py",
    "verify_506_bl_balanced_fullprofile_polar.py",
    "verify_506_bl_balanced_orbit_polar.py",
]:
    r = subprocess.run(
        [sys.executable, "-I", str(ROOT / "docs/research" / v)],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        errors.append(f"{v} failed:\n" + (r.stdout or "") + (r.stderr or ""))

if errors:
    for e in errors:
        print("ERROR:", e, file=sys.stderr)
    sys.exit(1)
print("paper Section 8 part 11 merged-note refs verification: OK")
