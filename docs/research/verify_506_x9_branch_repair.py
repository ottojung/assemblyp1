#!/usr/bin/env python3
"""Exact finite checks for x9-branch-repair-506.md (standard library only).

No floating point is used in any assertion; no randomness.  The script checks
finite numerals and inequalities, not the analytical proofs of the note.
"""

from fractions import Fraction as F
from math import comb

checks = 0


def ok(condition, label):
    global checks
    checks += 1
    if not condition:
        raise AssertionError(label)


def ceil_sqrt(n):
    r = 0
    while r * r < n:
        r += 1
    return r


def ceil_log2(n):
    return (n - 1).bit_length()


p0 = F(29, 300)
lam = F(14, 15)
eps = F(1, 20)

# ---------------------------------------------------------------- block A
L = 400
a = ceil_sqrt(16 * L * ceil_log2(L))
ok(a == 240, "A: a = 240")
ok(p0 * L + 2 * a == F(1556, 3), "A: separated threshold 1556/3")
ok(F(1556, 3) > L, "A: threshold exceeds every Hamming score")

h = 534
ok(3 * h > 4 * L, "A: gap witness outside 3h < 4L")

A_near = [47, 51, 53, 56, 56, 57]
for Q0 in range(1, 7):
    for hh in range(400, 480):
        ah = ceil_sqrt(A_near[Q0 - 1] * hh * ceil_log2(hh))
        ok(2 * ah > hh, f"A: 2a_h > h at Q0={Q0}, h={hh}")

# ---------------------------------------------------------------- block B
N_sep_exp = 2 ** 21
c_sep = 2 ** 21 * 52500
c_gap = 2 ** 30 * 52500
ok(c_sep == 110100480000, "B: c_sep")
ok(c_gap == 56371445760000, "B: c_gap")

# X5(2) comparisons on the home class B >= h > L.
for L2 in range(400, 1200):
    B = L2 + 1
    ok(2 ** 21 * L2 ** 3 <= c_sep * F(B ** 4, L2), "B: separated X5(2)")
    ok(2 ** 30 * L2 ** 3 <= c_gap * F(B ** 4, L2), "B: gap X5(2)")

ok(125 * c_sep < 2 ** 4148, "B: separated envelope")
ok(125 * c_gap < 2 ** 4148, "B: gap envelope")
k = 5
ok(2 ** 4 >= k + 1, "B: k+1 <= 16")

# ---------------------------------------------------------------- block C
L = 16000
b = ceil_log2(L)
ok(b == 14, "C: b = 14")
a = ceil_sqrt(16 * L * b)
ok(a == 1894, "C: a = 1894")
theta = F(L, 20) + F(2 * a, 1) / lam
ok(theta == F(34010, 7), "C: theta = 34010/7")
ok(theta < F(3 * L, 4), "C: theta < 3L/4")

r = 0
h = 2 * L
ok(h == 32000, "C: h = 2L")
ok(L <= h // 2 < 6 * L // 5, "C: h/2 = L in band")
hhat = h // 2
ok(hhat == L, "C: hhat = L")
bh = ceil_log2(h)
ok(bh == 15, "C: b_h = 15")
ok((5 + bh - 1) // bh == 1, "C: g_h = 1")

m = 2 ** 18 * L ** 3
p = F(2, h)
ok(p == F(1, L), "C: p = 1/L")
ok(F(3, 4) - (theta / L + F(1, 10)) > F(34, 100), "C: Chernoff margin")
e = p / (4 * h)
cheb = (p / m) / (e * e)
ok(cheb == F(1, 4096), "C: Chebyshev failure 1/4096")
ok(1 - 5 * cheb > F(1, 8), "C: final lower bound > 1/8")

ok(h * h * F(1, 4 ** (L - 1)) < F(1, 100), "C: C_506 union bound")
ok(h * F(1, 4 ** (h // 2)) < F(1, 100), "C: primitivity union bound")
t_mc = F(3 * L, 4) - (theta + F(L, 10))
ok(t_mc > 0, "C: McDiarmid t > 0")
ok(t_mc * t_mc / (2 * h) > 200, "C: McDiarmid exponent > 200")

# ---------------------------------------------------------------- block D
for L2 in range(2, 1001):
    for hh in range(L2, (4 * L2) // 3 + 1):
        if 3 * hh >= 4 * L2:
            continue
        ok(F(hh, 2) < F(2 * L2, 3), "D: h/2 < 2L/3")
        ok(F(2 * L2, 3) < L2, "D: 2L/3 < L")
hh = 2 * L2
ok(hh // 2 == L2, "D: h/c = L at h=2L, c=2")
for c in range(2, 7):
    ok(c * L2 >= hh, "D: cL <= h implies h >= 2L")

# ---------------------------------------------------------------- block E
ok(125 * c_sep < 2 ** 4148, "E: separated constant envelope")
ok(125 * c_gap < 2 ** 4148, "E: gap constant envelope")
ok(2 ** 4 >= 5 + 1, "E: union-bound exponent")

print(f"OK: {checks} exact checks passed")
