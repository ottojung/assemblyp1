#!/usr/bin/env python3
"""Finite exact checks for the 5% channel algebra and adjacent one-C
chi-square bound formalized in AssemblyP1/Noisy5ChannelAlgebra.lean and
AssemblyP1/Noisy5AdjacentLower.lean (issue #506, milestone 3).

All claimed equalities are checked with exact rational arithmetic
(fractions.Fraction). The KL values printed for small cases are float
sanity only; the proved bound is the rational chi-square comparison.

Run from the repository root:
    python3 docs/research/verify_506_noisy5_algebra.py
"""
import math
from fractions import Fraction as F
from itertools import product

K = lambda a, b: F(19, 20) if a == b else F(1, 60)
M = lambda a, b: F(59, 56) if a == b else F(-1, 56)
V = F(3307, 3136)
U = F(59, 3136)
V5 = F(45472, 855)
RATIO = [F(1, 57), F(57), F(1), F(1)]  # a = 0,1,2,3

checks = 0


def chk(cond, msg):
    global checks
    checks += 1
    assert cond, msg


# K * M = M * K = I, row sums.
for a in range(4):
    chk(sum(K(a, y) for y in range(4)) == 1, "K row sum")
    for b in range(4):
        chk(sum(K(a, y) * M(y, b) for y in range(4)) == (1 if a == b else 0),
            "K*M=I")
        chk(sum(M(a, y) * K(y, b) for y in range(4)) == (1 if a == b else 0),
            "M*K=I")

# One-position debiased indicator: unbiasedness, second moment, variance.
for c in range(4):
    for a in range(4):
        e1 = sum(K(c, y) * M(a, y) for y in range(4))
        e2 = sum(K(c, y) * M(a, y) ** 2 for y in range(4))
        chk(e1 == (1 if c == a else 0), "unbiasedness")
        chk(e2 == (V if c == a else U), "second moment")
        chk(e2 - e1 ** 2 == (F(171, 3136) if c == a else U), "variance")

# Read level, L = 2: product unbiasedness and second-moment factorisation.
words2 = list(product(range(4), repeat=2))


def readK(x, y):
    out = F(1)
    for i in range(2):
        out *= K(x[i], y[i])
    return out


def score(w, y):
    out = F(1)
    for i in range(2):
        out *= M(w[i], y[i])
    return out


for x in words2:
    for w in words2:
        chk(sum(readK(x, y) * score(w, y) for y in words2) ==
            (1 if x == w else 0), "read unbiasedness")
for z in words2:
    for x in words2:
        expect = F(1)
        for i in range(2):
            expect *= (V if z[i] == x[i] else U)
        chk(sum(readK(z, y) * score(x, y) ** 2 for y in words2) == expect,
            "read second moment")

# Single-coordinate centred increments under the all-A law.
chk(sum(K(0, a) * (RATIO[a] - 1) for a in range(4)) == 0, "increment mean")
chk(sum(K(0, a) * (RATIO[a] - 1) ** 2 for a in range(4)) == V5,
    "increment variance v5")
chk(684 * V5 == F(181888, 5), "packaged constant 684*v5")


def noisy_law(j, L, y):
    """Noisy law of A^(j-1)C (length j), all-A start average, exact."""
    S = [0] * (j - 1) + [1]
    total = F(0)
    for t in range(j):
        p = F(1)
        for i in range(L):
            p *= K(S[(t + i) % j], y[i])
        total += p / j
    return total


def base_law(L, y):
    out = F(1)
    for i in range(L):
        out *= K(0, y[i])
    return out


def Zval(y):
    return sum(RATIO[a] - 1 for a in y)


# Adjacent one-C pair: density formula, exact chi-square <= bound,
# float KL sanity <= bound.
for (L, g) in [(2, 2), (2, 3), (3, 3), (3, 4)]:
    h = g + 1
    words = list(product(range(4), repeat=L))
    chi = F(0)
    kl = 0.0
    for y in words:
        qg = noisy_law(g, L, y)
        qh = noisy_law(h, L, y)
        p0 = base_law(L, y)
        chk(p0 > 0 and qg > 0 and qh > 0, "positivity")
        chk(qg == p0 * (1 + Zval(y) / g), "density formula g")
        chk(qh == p0 * (1 + Zval(y) / h), "density formula h")
        chk(1 + Zval(y) / h >= F(1, 57), "density factor >= 1/57")
        chi += (qg - qh) ** 2 / qh
        kl += float(qg) * math.log(float(qg) / float(qh))
    bound = 57 * L * V5 / (g * g * h * h)
    chk(chi <= bound, f"chi-square bound L={L} g={g}")
    chk(kl <= float(bound) + 1e-9, f"KL sanity L={L} g={g}")
    print(f"L={L} g={g}: chi={chi} <= bound={bound} (KL~{kl:.6f})")

print(f"OK: {checks} checks passed")
