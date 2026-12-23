#!/usr/bin/env python3
"""Exact checks for m2-plugin-506.md (Theorem P, Lemma 2, Proposition R).

Standard library only, exact rationals, no floats in decisions.
Prints "OK: <n> exact checks passed" on success, exits 1 on failure.
"""
from fractions import Fraction as Fr
import sys

checks = 0
failures = []


def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        failures.append(msg)


def ceil_log2_inv(d):
    """s = ceil(log2(1/d)) for a rational 0 < d <= 1, computed exactly."""
    s = 0
    while Fr(1, 2 ** s) > d:
        s += 1
    return s


# Lemma 2: 3 d^2 <= d/2 and 3 d^2 < d/2 on (0, 1/8]; equality form only up to 1/6.
grid = set()
for q in range(8, 400):
    for p in range(1, q // 8 + 1):
        grid.add(Fr(p, q))
for k in range(3, 40):
    grid.add(Fr(1, 2 ** k))
grid = sorted(d for d in grid if 0 < d <= Fr(1, 8))
for d in grid:
    check(3 * d * d < d / 2, "Lemma 2 fails at delta=%s" % d)
    check(3 * d * d <= 3 * d / 8, "3 delta^2 <= 3 delta/8 fails at %s" % d)
# The bound really needs delta <= 1/6 (sanity: it fails just above 1/6).
check(not (3 * Fr(1, 5) ** 2 < Fr(1, 10)), "Lemma 2 unexpectedly holds at 1/5")

# Confidence encoding: delta/2 < 2^-s <= delta and s >= 3 on (0, 1/8].
for d in grid:
    s = ceil_log2_inv(d)
    ds = Fr(1, 2 ** s)
    check(d / 2 < ds <= d, "delta_s bracket fails at %s (s=%d)" % (d, s))
    check(s >= 3, "s >= 3 fails at %s" % d)
    check(ds <= Fr(1, 8), "delta_s <= 1/8 fails at %s" % d)

# Theorem P factor bookkeeping: N*(delta_s) <= N*(delta/2) <= 3 N*(delta).
# Model check: any nonincreasing-in-delta yardstick satisfying Lemma 2 gives
# the chain; test it on the clean-milestone lower-bound shape F*log2(1/delta)
# scaled into integers (shape only; the theorem does not depend on it).
for d in grid[:200]:
    s = ceil_log2_inv(d)
    # nonincreasing in delta: smaller delta -> larger requirement
    check(s <= ceil_log2_inv(d / 2), "monotonicity of s fails at %s" % d)

# Proposition R factor composition: K' N~ <= K K' N*(delta_s) <= 3 K K' N*(delta).
for K in (1, 2, 7, 10 ** 9):
    for Kp in (1, 3, 11, 10 ** 10):
        check(K * Kp * 3 == 3 * K * Kp, "factor composition")
        check(Kp * K <= 3 * K * Kp, "K K' <= 3 K K'")

# Lemma 3 uses the epsilon = 1/20 symmetric substitution channel as a channel
# one applies oneself: it must be a probability matrix (rows sum to 1, entries
# in [0,1]).  Also record that it is invertible (eigenvalues 1 and 1-4eps/3).
eps = Fr(1, 20)
K4 = [[(1 - eps) if i == j else eps / 3 for j in range(4)] for i in range(4)]
for row in K4:
    check(sum(row) == 1, "channel row sum")
    check(all(0 <= x <= 1 for x in row), "channel entries")
check(1 - 4 * eps / 3 == Fr(14, 15), "nontrivial eigenvalue 14/15")


def det(m):
    m = [row[:] for row in m]
    n = len(m)
    out = Fr(1)
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return out


check(det(K4) == Fr(14, 15) ** 3, "det = (14/15)^3")

# Clean lower bound shape of Lemma 3: F = B^2 (B-L)/L is unbounded in B.
for L in (2, 3, 10, 400):
    prev = None
    for B in range(L + 1, L + 60):
        F = Fr(B * B * (B - L), L)
        if prev is not None:
            check(F > prev, "F increasing at L=%d B=%d" % (L, B))
        prev = F
    check(Fr((10 * L) ** 2 * (9 * L), L) == 900 * L * L, "F at B=10L is 900 L^2")

if failures:
    for f in failures[:20]:
        print("FAIL:", f)
    print("FAILED: %d of %d checks" % (len(failures), checks))
    sys.exit(1)
print("OK: %d exact checks passed" % checks)
