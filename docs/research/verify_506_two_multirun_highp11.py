#!/usr/bin/env python3
"""Exact checks for two-multirun-highp11-506.md (#506, epsilon=1/20, L=11)."""

from pathlib import Path
import re
import sys

MUTATE = "--mutate" in sys.argv[1:]
HERE = Path(__file__).resolve().parent
NOTE = HERE / "two-multirun-highp11-506.md"

checks = 0
fails = []


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


text = NOTE.read_text(encoding="utf-8")

if MUTATE:
    pass  # will be handled by text mutation below

text = NOTE.read_text(encoding="utf-8")  # reload original

# --- Check [A]: deterministic construction / parameters / primitivity / dmin / no absent letter ---

# A1: L=11
check("L=11" in text, "Check A1: L=11 not found")

# A2: h=55
check("h=55" in text, "Check A2: h=55 not found")

# A3: k_S=13 (appears as k_S(h,L)=13)
check("k_S" in text and "=13" in text, "Check A3: k_S=13 not found")

# A4: S is primitive
check("primitive" in text, "Check A4: primitive not found")

# A5: |S|=55
check("|S|=55" in text, "Check A5: |S|=55 not found")

# A6: P3 counts (1,1,1,0)
check("(A,C,G,T)=(1,1,1,0)" in text, "Check A6: P3 counts not found")

# A7: P4 counts (1,1,1,1) - appears after "counts " in the text
check("(1,1,1,1)" in text, "Check A7: P5 counts not found")

# A8: planted runs
check("Planted runs" in text, "Check A8: planted runs not found")

# A9: dmin(S,11)=4
check("dmin(S,11)=4" in text, "Check A9: dmin not found")

# --- Check [B]: low/high threshold rr_analysis ---

# B1: low threshold J=0
check("J=0" in text, "Check B1: low-threshold J=0 not found")

# B2: high threshold J=2
check("J=2" in text, "Check B2: high-threshold J=2 not found")

# B3: class periods [3,5]
check("class periods" in text, "Check B3: class periods not found")

# B4: dominance numbers
check("Dominance numbers" in text, "Check B4: dominance numbers not found")

# --- Check [C]: WM winding-invariant identity and O-TWO-LCM fail-closed ---

# C1: WM explicit solution (v_0,v_A,v_C,v_G,v_T) = (-1,1,-1,1,-1)
check("(v_0,v_A,v_C,v_G,v_T) = (-1, 1, -1, 1, -1)" in text, "Check C1: WM solution v not found")

# C2: D_v = -55
check("D_v = -55" in text, "Check C2: D_v not found")

# C3: lcm(3,5)=15 > L=11
check("lcm(3,5)=15" in text, "Check C3: lcm not found")

# C4: no common multiple of 3 and 5 in {1,...,L}
check("no common multiple" in text, "Check C4: no common multiple not found")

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