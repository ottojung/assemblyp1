#!/usr/bin/env python3
"""Finite verifier for paper Section 8 part 10 pending full-profile pointer (#506, M4)."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTION = ROOT / "paper/sections/08-algorithmic-complexity.tex"

required_section = [
    r"bl-balanced-fullprofile-polar-506.md",
    r"packet-506-bl-balanced-fullprofile-polar-s51",
    r"packet-506-bl-balanced-fullprofile-polar-repair-s51",
    r"R-BBFP-1",
    r"R-BBFP-5",
    r"e_1=1",
    r"infeasible",
    r"forced non-SEP*",
    r"vacuous",
    r"repair is pending",
    r"not merged into",
    r"origin/optimal-noisy",
    r"proves no",
    r"C-e2",
    r"BAL-BL-SEP",
    r"no change to $\mathcal U_a$ or",
    r"\Phi(L,e_1,e_2)",
    r"\sum_\rho e_\rho=3L^2/4",
    r"verify\_506\_bl\_balanced\_fullprofile\_polar.py",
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

# merged note verifiers must still pass on base
for v in [
    "verify_506_bl_balanced_d2_orbit.py",
    "verify_506_bl_neartwin_g01_generalk.py",
    "verify_506_logdet_crosslength.py",
    "verify_506_logdet_equalL.py",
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
print("paper Section 8 part 10 pending full-profile pointer verification: OK")
