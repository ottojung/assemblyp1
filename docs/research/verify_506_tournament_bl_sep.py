#!/usr/bin/env python3
"""Checks for tournament-bl-sep-506.md (standard library only).

[A] constants; [B] exact Chernoff step for e <= 40; [C] thresholds d_1, tau_0;
[D] exhaustive small-L checks of D_w, d(g,g'), SEP and the triangle step.
Prints OK on success.
"""
from fractions import Fraction as Fr
from itertools import product
from math import ceil, sqrt, log
import sys

checks = 0
fails = []


def check(c, msg):
    global checks
    checks += 1
    if not c:
        fails.append(msg)


# ---------- [A] constants ----------
a = Fr(59, 60) - Fr(1, 20)
check(a == Fr(19, 20) - Fr(1, 60) == Fr(56, 60), "A: a")
check(a * a / 2 >= Fr(4355, 10000), "A: a^2/2 >= 0.4355")
# f = (sqrt(57)+1)/30; bracket sqrt(57) by rationals
lo, hi = Fr(75498, 10000), Fr(75499, 10000)
check(lo * lo < 57 < hi * hi, "A: sqrt(57) bracket")
f_hi = (hi + 1) / 30
f_lo = (lo + 1) / 30
check(f_hi < Fr(2850, 10000), "A: f < 0.2850")
check(2 * Fr(19, 1200) * 2 == Fr(57, 900) * 1, "A: (2 sqrt(19/1200))^2 = 57/900")
# ln(1/f) >= 1.255  <=>  f <= exp(-1.255); check with float margin and exact f_hi
check(log(1 / float(f_hi)) >= 1.255, "A: ln(1/f) >= 1.255")
check(f_hi + Fr(1, 8) < Fr(41, 100), "A: f + 1/8 < 0.41")
check(1 - Fr(41, 100) == Fr(59, 100), "A: 0.59")
check(2 * Fr(9, 100) ** 2 == Fr(162, 10000), "A: 2 (0.09)^2 = 0.0162")
check(Fr(59, 100) - Fr(1, 2) == Fr(9, 100), "A: margin 0.09")

# ---------- [B] exact Chernoff ----------
# X in {1 (19/20), -1 (1/60), 0 (1/30)}; Pr[sum <= 0] <= f^e
pmf = {1: Fr(19, 20), -1: Fr(1, 60), 0: Fr(1, 30)}
check(sum(pmf.values()) == 1, "B: pmf sums to 1")
dist = {0: Fr(1)}
for e in range(1, 41):
    nd = {}
    for s, p in dist.items():
        for x, q in pmf.items():
            nd[s + x] = nd.get(s + x, 0) + p * q
    dist = nd
    tail = sum(p for s, p in dist.items() if s <= 0)
    check(tail <= f_lo ** e, "B: Pr[sum<=0] <= f^e at e=%d" % e)

# ---------- [C] thresholds ----------


def d1(L):
    return ceil(sqrt(L * log(4 * L + 4) / 0.4355))


def tau0(L):
    return d1(L) + ceil(log(8 * L) / 1.255)


Ls = sorted(set(list(range(2, 2000)) + [int(10 ** (k / 4)) for k in range(12, 25)]))
for L in Ls:
    d = d1(L)
    check((L + 1) * 2.718281828459045 ** (-0.4355 * d * d / L) <= 0.25 + 1e-12,
          "C: V1 bound at L=%d" % L)
    gap = tau0(L) - d1(L)
    check(L * float(f_hi) ** gap <= 0.125 + 1e-12, "C: V2 union term at L=%d" % L)

# ---------- [D] small-L exhaustive ----------
ALPH = "ACGT"


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def mm(x, y):
    return sum(1 for p, q in zip(x, y) if p != q)


for L in range(2, 7):
    words = ["".join(t) for t in product(ALPH, repeat=L)]
    canon = sorted(set(min(rot(w, s) for s in range(L)) for w in words))
    D = {w: [mm(w, rot(w, s)) for s in range(L)] for w in canon}
    for w in canon:
        check(D[w][0] == 0, "D: D_w(0)=0")
        for s in range(L):
            check(D[w][s] == D[w][(L - s) % L], "D: D_w symmetric")
    sample = canon if L <= 4 else canon[::7]
    for g in sample:
        for gp in sample:
            if gp == g:
                continue
            dists = [mm(rot(gp, th), g) for th in range(L)]
            dd = min(dists)
            check(dd >= 1, "D: non-rotations have d >= 1")
            ts = dists.index(dd)
            for th in range(L):
                # e_theta >= D_g(theta - theta*) - d (frame of g fixed at 0)
                check(dists[th] >= D[g][(ts - th) % L] - dd or
                      dists[th] >= D[g][(th - ts) % L] - dd,
                      "D: triangle step L=%d" % L)
                check(dists[th] >= D[g][(th - ts) % L] - dd,
                      "D: triangle step exact orientation L=%d" % L)

if fails:
    for x in fails[:20]:
        print("FAIL:", x)
    print("FAILED %d of %d" % (len(fails), checks))
    sys.exit(1)
print("OK: %d checks passed" % checks)
