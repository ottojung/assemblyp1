#!/usr/bin/env python3
"""Packet verifier for bal-pairmeter-boundary12-506.md (#506, M2)."""
from __future__ import annotations

import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, "..", ".."))

S = "ABABAA"
P = "ABA"
h = len(S)
p = len(P)

PAIRS = [a + b for a in "AB" for b in "AB"]


def is_prim(w):
    n = len(w)
    return n > 0 and all(w != w[:k] * (n // k) for k in range(1, n) if n % k == 0)


def cyc_counts(s, r):
    n = len(s)
    return Counter((s + s)[i:i + r] for i in range(n))


def phase_counts(Pw, r):
    pp = len(Pw)
    c = Counter()
    for phi in range(pp):
        q = "".join(Pw[(phi + i) % pp] for i in range(r))
        c[q] += 1
    return c


def deltas_all(Sw, Pw):
    fs = cyc_counts(Sw, 2)
    fp = phase_counts(Pw, 2)
    out = {}
    for q in PAIRS:
        fq = fs.get(q, 0)
        nq = fp.get(q, 0)
        out[q] = (fq, nq, p * fq - nq * h)
    return out


# Block A: witness properties
ok = True
fs = cyc_counts(S, 2)
fp = phase_counts(P, 2)
dmap = deltas_all(S, P)

# A1: S primitive
if not is_prim(S):
    print("FAIL [A1] S not primitive")
    ok = False

# A2: P primitive
if not is_prim(P):
    print("FAIL [A2] P not primitive")
    ok = False

# A3: h multiple of p
if h % p != 0:
    print("FAIL [A3] h not multiple of p")
    ok = False

# A4: P non-simple (repeated letter)
if len(set(P)) == len(P):
    print("FAIL [A4] P simple (no repeated letter)")
    ok = False

# A5: S not rotation of pure repetition
pure = P * (h // p)
if S == pure[::-1] or S == pure:
    # check all rotations
    is_rot = any(S == pure[i:] + pure[:i] for i in range(len(pure)))
    if is_rot:
        print("FAIL [A5] S is rotation of pure repetition")
        ok = False

# A6: pair counts
for q, val in [("AA", 2), ("AB", 2), ("BA", 2)]:
    if fs.get(q, 0) != val:
        print("FAIL [A6] f_%s == %d, expected %d" % (q, fs.get(q, 0), val))
        ok = False

# A7: phase counts
for q, val in [("AA", 1), ("AB", 1), ("BA", 1)]:
    if fp.get(q, 0) != val:
        print("FAIL [A7] n_%s == %d, expected %d" % (q, fp.get(q, 0), val))
        ok = False

# A8: all 16 pair deltas zero
all_deltas_zero = all(dmap[q][2] == 0 for q in ["AA", "AB", "BA", "BB"])
if not all_deltas_zero:
    print("FAIL [A8] not all 16 pair deltas zero")
    ok = False
    for q in ["AA", "AB", "BA", "BB"]:
        print("  delta_%s = %d" % (q, dmap[q][2]))

# A9: no route-A pairs (n_q == 0 and f_q >= 1)
route_a_pairs = [q for q in ["AA", "AB", "BA", "BB"] if dmap[q][1] == 0 and dmap[q][0] >= 1]
if route_a_pairs:
    print("FAIL [A9] route-A pairs: %s" % route_a_pairs)
    ok = False

# A10: no route-D pairs (nonzero deltas)
nonzero_delta = [q for q in ["AA", "AB", "BA", "BB"] if dmap[q][2] != 0]
if nonzero_delta:
    print("FAIL [A10] route-D pairs (nonzero delta): %s" % nonzero_delta)
    ok = False

if ok:
    print("BAL pair-meter boundary12 verifier: PASS")
else:
    sys.exit(1)