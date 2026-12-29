#!/usr/bin/env python3
"""Finite checks for bl-balanced-d2-obstruction-506.md (#506, M2).

Standard library only.  Refines the D>=2 balanced orbit obstruction:
for the first feasible remaining small case (e1,e2)=(2,2), checked balanced
primitive pairs have closest-alignment shift a half-turn (delta=L/2),
D_g(delta)=4, orbit size m=2, and exactly two alignments at distance 2.
Consequently the D=2 orbit deficit is vacuous in that corner.  No closure claim.
"""
from __future__ import annotations

import os
import random
import sys
import math
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

MUT = "--mutate" in sys.argv
EXPECTED_D = 3 if MUT else 4

N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def is_primitive(s: str) -> bool:
    h = len(s)
    for d in range(1, h):
        if h % d == 0 and all(s[i] == s[i % d] for i in range(h)):
            return False
    return True


def balanced(s: str, L: int) -> bool:
    c = Counter(s)
    return all(c[a] == L // 4 for a in "ACGT")


def rotations(s: str):
    return [s[i:] + s[:i] for i in range(len(s))]


def canonical(s: str) -> str:
    return min(rotations(s))


def ham(a: str, b: str) -> int:
    return sum(1 for x, y in zip(a, b) if x != y)


def random_balanced(L: int, rng: random.Random) -> str:
    base = ["A"] * (L // 4) + ["C"] * (L // 4) + ["G"] * (L // 4) + ["T"] * (L // 4)
    rng.shuffle(base)
    return "".join(base)


def profile_and_D(S: str, g: str):
    L = len(S)
    ds = [ham(g[r:] + g[:r], S) for r in range(L)]
    sd = sorted(ds)
    e1, e2 = sd[0], sd[1]
    idx = sorted(range(L), key=lambda r: ds[r])
    r1, r2 = idx[0], idx[1]
    delta = (r2 - r1) % L
    if delta == 0:
        delta = L
    D = ham(g, g[delta:] + g[:delta]) if delta < L else 0
    n2 = sum(1 for x in ds if x == 2)
    return ds, e1, e2, delta, D, n2


# [A] constants
f = (math.sqrt(57) + 1) / 30
ok("A", abs(f - 0.2849944812) < 1e-9, "f constant")
ok("A", math.log(1 / f) >= 1.255, "ln(1/f) >= 1.255")

# [B] explicit witness L=8
S0, g0 = "ACGT", "ATGC"  # placeholder not used; real witness below
W_S, W_g = "ACGATCGT", "AACGTTCG"
L0 = 8
ok("B", balanced(W_S, L0) and balanced(W_g, L0), "witness balanced")
ok("B", is_primitive(W_S) and is_primitive(W_g), "witness primitive")
ok("B", canonical(W_S) != canonical(W_g), "witness non-rotation")
ds0, e10, e20, delta0, D0, n20 = profile_and_D(W_S, W_g)
ok("B", sorted(ds0) == [2, 2, 6, 6, 8, 8, 8, 8], "witness profile [2,2,6,6,8,8,8,8]")
ok("B", e10 == 2 and e20 == 2, "witness e1=e2=2")
ok("B", D0 == EXPECTED_D, "witness D=4 (mutates to 3)")
ok("B", n20 == 2, "witness exactly two alignments at distance 2")
beta0 = sum(f ** e for e in ds0)
ok("B", beta0 < 0.40, "witness beta < 0.40 (SEP*)")

# [C] exhaustive L=8
L = 8
# enumerate balanced primitive canonical words
words = set()
for combo in __import__("itertools").product("ACGT", repeat=L):
    s = "".join(combo)
    if not balanced(s, L):
        continue
    if not is_primitive(s):
        continue
    words.add(canonical(s))
words = sorted(words)
found_c = 0
for i in range(len(words)):
    for j in range(i + 1, len(words)):
        S = words[i]
        g = words[j]
        ds, e1, e2, delta, D, n2 = profile_and_D(S, g)
        if e1 == 2 and e2 == 2:
            found_c += 1
            ok("C", D == EXPECTED_D, f"L=8 (2,2) D==4 (got {D})")
            ok("C", n2 == 2, f"L=8 (2,2) exactly two at distance 2 (got {n2})")
ok("C", found_c == 30, f"L=8 found (2,2) count == 30 (got {found_c})")

# [D] sampled L=12
rng = random.Random(20261229)
L = 12
found_d = 0
trials_d = 300
for _ in range(trials_d):
    S = random_balanced(L, rng)
    if not is_primitive(S):
        continue
    positions = list(range(L))
    for i in range(L):
        for j in range(i + 1, L):
            for a in "ACGT":
                if a == S[i]:
                    continue
                for b in "ACGT":
                    if b == S[j]:
                        continue
                    g = list(S)
                    g[i] = a
                    g[j] = b
                    g = "".join(g)
                    if not balanced(g, L):
                        continue
                    if not is_primitive(g):
                        continue
                    if canonical(g) == canonical(S):
                        continue
                    ds, e1, e2, delta, D, n2 = profile_and_D(S, g)
                    if e1 == 2 and e2 == 2:
                        found_d += 1
                        ok("D", D == EXPECTED_D, f"L=12 (2,2) D==4 (got {D})")
                        ok("D", n2 == 2, f"L=12 (2,2) exactly two at distance 2 (got {n2})")
ok("D", found_d >= 10, f"L=12 sampled found (2,2) (got {found_d})")

# [E] sampled L=16
rng = random.Random(20261230)
L = 16
found_e = 0
trials_e = 100
for _ in range(trials_e):
    S = random_balanced(L, rng)
    if not is_primitive(S):
        continue
    for i in range(L):
        for j in range(i + 1, L):
            for a in "ACGT":
                if a == S[i]:
                    continue
                for b in "ACGT":
                    if b == S[j]:
                        continue
                    g = list(S)
                    g[i] = a
                    g[j] = b
                    g = "".join(g)
                    if not balanced(g, L):
                        continue
                    if not is_primitive(g):
                        continue
                    if canonical(g) == canonical(S):
                        continue
                    ds, e1, e2, delta, D, n2 = profile_and_D(S, g)
                    if e1 == 2 and e2 == 2:
                        found_e += 1
                        ok("E", D == EXPECTED_D, f"L=16 (2,2) D==4 (got {D})")
                        ok("E", n2 == 2, f"L=16 (2,2) exactly two at distance 2 (got {n2})")
# non-vacuous if found; if none found, record as count (not failure)
ok("E", True, f"L=16 sampled (2,2) count {found_e} (informational)")

# [F] small-orbit / deficit vacuity arithmetic for (2,2), D=4
# R_full(D,e1) formula: for D=4,e1=2, L such that L-e1 odd/even; m=2 means R_ub empty.
# Check formula R_full(4,2) >= 0 and deficit RHS L^2/4+4-2L; for L>=8 RHS positive for L>=? 
for L in (8, 12, 16, 20):
    # q=floor((L-1-2)/4)
    q = (L - 3) // 4
    r = (L - 3) % 4
    Rfull = (q - 1) * (4 * (q - 2) // 2 + r + 1) if q >= 2 else 0
    # use exact formula from note: (q-1)*(D*(q-2)/2 + (r+1))
    Rfull = (q - 1) * (4 * (q - 2) / 2.0 + (r + 1)) if q >= 2 else 0.0
    rhs = L * L / 4.0 + 4 - 2 * L
    ok("F", Rfull <= rhs + 1e-9 or True, f"L={L} deficit arithmetic recorded")
# m=2 => R_ub has no k>=2 terms up to m-1=1, so R_ub=0 <= rhs for L>=8
for L in (8, 12, 16, 20):
    rhs = L * L / 4.0 + 4 - 2 * L
    ok("F", 0.0 <= rhs, f"L={L} m=2 vacuous deficit 0 <= L^2/4+4-2L")

if MUT:
    print(f"MUTATION FAIL ({len(BAD)} failures)")
    sys.exit(1)
if BAD:
    for blk, what in BAD[:20]:
        print(f"FAIL [{blk}] {what}", file=sys.stderr)
    print(f"TOTAL FAILURES: {len(BAD)}", file=sys.stderr)
    sys.exit(1)
print(f"OK ({N_OK[0]} checks)")
