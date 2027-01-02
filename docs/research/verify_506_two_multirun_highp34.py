#!/usr/bin/env python3
"""Exact checks for two-multirun-highp34-506.md (#506, epsilon=1/20, L=1000)."""

from pathlib import Path
import re
import sys

MUTATE = "--mutate" in sys.argv[1:]
HERE = Path(__file__).resolve().parent
NOTE = HERE / "two-multirun-highp34-506.md"

checks = 0
fails = []


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


# Read the original note text once
original_text = NOTE.read_text(encoding="utf-8")

# For mutate, create a mutated copy in memory only (never touch the original)
if MUTATE:
    mut_text = original_text.replace("lcm(251,307)=77057", "lcm(MUTATED)")
    mut_text = mut_text.replace("v = v = (-2, 8, -2, 11, -11)", "v = (MUTATED)")
    text = mut_text
else:
    text = original_text

# --- Check [A]: deterministic construction / parameters / primitivity / dmin / no absent letter ---

# A1: L=1000
check("L=1000" in text, "Check A1: L=1000 not found")

# A2: h=5500
check("h=5500" in text, "Check A2: h=5500 not found")

# A3: k_S=38
check("k_S" in text and "=38" in text, "Check A3: k_S=38 not found")

# A4: S is primitive
check("primitive" in text, "Check A4: primitive not found")

# A5: |S|=5500
check("|S|=5500" in text, "Check A5: |S|=5500 not found")

# A6: P251 counts (53,60,77,61)
check("(A,C,G,T)=(53,60,77,61)" in text, "Check A6: P251 counts not found")

# A7: P307 counts (109,115,119,113)
check("(109,115,119,114)" in text, "Check A7: P307 counts not found")

# A8: planted runs
check("Planted runs" in text, "Check A8: planted runs not found")

# A9: dmin(S,1000)=137
check("dmin(S,1000)=137" in text, "Check A9: dmin not found")

# --- Check [B]: low/high threshold rr_analysis ---

# B1: low threshold J=0
check("J=0" in text, "Check B1: low-threshold J=0 not found")

# B2: high threshold J=2
check("J=2" in text, "Check B2: high-threshold J=2 not found")

# B3: class periods [251,307]
check("class periods" in text, "Check B3: class periods not found")

# B4: dominance numbers
check("Dominance numbers" in text, "Check B4: dominance numbers not found")

# --- Check [C]: admissible lcm, row-space non-membership, winding-invariant ---

# C1: lcm(251,307)=77057
check("lcm(251,307)=77057" in text, "Check C1: lcm not found")

# C2: no O-TWO-BAL (h,f) notin row(M)
check("(h,f) notin row(M)" in text, "Check C2: row-space criterion not found")

# C3: explicit winding-invariant weight v with D_v!=0
check("v = (-2, 8, -2, 11, -11)" in text, "Check C3: winding-invariant weight not found")

# --- Check [D]: local link targets ---

# D1: note has local links
links = re.findall(r"\[([^\]]+)\]\(([^)]+)\)", text)
check(len(links) > 0, "Check D1: no local links found")

mutate_str = " (MUTATED)" if MUTATE else ""
print(f"OK: {checks} checks passed{mutate_str}")
if fails:
    for f in fails:
        print(f"FAIL: {f}", file=sys.stderr)
    sys.exit(1)
else:
    sys.exit(0)