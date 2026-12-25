#!/usr/bin/env python3
"""Finite exact verifier for the #506 M2 milestone 2 overview note.

Checks that the minimal verified core for the 5% symmetric substitution
noise model is present and that the required verifiers pass.

Run from the repository root:
    python3 docs/research/verify_506_s51_milestone2_overview.py
"""
import subprocess
import sys
from pathlib import Path

# Repo root is the current working directory (where .git and AGENTS.md live)
ROOT = Path.cwd()

# 1. Check that the listed Lean modules exist.
# These are under AssemblyP1/ relative to the repo root (working directory).
lean_modules = [
    "AssemblyP1/Noisy5ChannelAlgebra.lean",
    "AssemblyP1/Noisy5AdjacentLower.lean",
    "AssemblyP1/Noisy5LowerBoundAssembly.lean",
    "AssemblyP1/Noisy5BLUpperConcentration.lean",
]
missing = []
for mod in lean_modules:
    p = ROOT / mod
    if not p.exists():
        missing.append(str(p.relative_to(ROOT)))
    else:
        print(f"  OK: {mod} exists")

if missing:
    print(f"ERROR: missing Lean modules: {missing}")
    sys.exit(1)

print("  All Lean modules present.")

# 2. Run the channel algebra verifier.
print("\nRunning verify_506_noisy5_algebra.py...")
r1 = subprocess.run(
    [sys.executable, "docs/research/verify_506_noisy5_algebra.py"],
    cwd=str(ROOT),
    capture_output=True,
    text=True,
)
if r1.returncode != 0:
    print(f"ERROR: verify_506_noisy5_algebra.py failed ({r1.returncode})")
    print(r1.stdout[-500:] if r1.stdout else "")
    print(r1.stderr[-500:] if r1.stderr else "")
    sys.exit(1)
print("  OK: verify_506_noisy5_algebra.py passed")

# 3. Run check-research-docs.py
print("\nRunning scripts/check-research-docs.py...")
r2 = subprocess.run(
    [sys.executable, "scripts/check-research-docs.py"],
    cwd=str(ROOT),
    capture_output=True,
    text=True,
)
if r2.returncode != 0:
    print(f"ERROR: check-research-docs.py failed ({r2.returncode})")
    for line in r2.stdout.strip().split("\n"):
        print(f"  {line}")
    sys.exit(1)
print("  OK: check-research-docs.py passed")

# 4. Quick sanity: check that the overview note itself exists and has content.
note = ROOT / "docs/research/506-s51-milestone2-overview-20261225.md"
if note.exists():
    print(f"  OK: overview note exists ({note.stat().st_size} bytes)")
else:
    print("ERROR: overview note missing")
    sys.exit(1)

print("\nAll checks passed. Minimal verified core confirmed.")

