#!/usr/bin/env python3
"""Independent finite verifier for the two-defect B = L lower bound (#506).

Review companion for docs/research/noisy5-two-defect-lower-review-506.md.
Standard library only; exact Fractions throughout.

Checks, exhaustively over reads for small L:
  * the 5% channel constants v5, w5, K1, K2 and the exact density factor
    f_d = 1 + 2 Z / L + U_d / L = (1/L) sum_i R_i R_{i+d},
  * f_d >= (1/57)^2 pointwise,
  * E[U_d^2] = L v5^2, E[U_d U_e] = 0, E[(U_d - U_e)^2] = 2 L v5^2,
  * E[(f_d - f_e)^2] = 2 v5^2 / L,
and the arithmetic of the final constant:
  * K2 = 57^2 * 2 v5^2 = 4135405568/225,
  * K2 < 21875000 (so b/4 = 7/(32 K2) > 10^-8),
  * h(1/8) <= (7/16) ln 4 reduces to 2^17 <= 7^7,
  * the three-case split of the source note is exhaustive for L >= 2, t >= 3.
"""

from fractions import Fraction
from itertools import product
from math import log

# 5% symmetric substitution channel K(clean, observed), alphabet A,C,G,T.
ALPH = "ACGT"
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in ALPH] for a in ALPH]
A, C, G = 0, 1, 2
base = K[A]                                   # all-A product law P0
R = [[K[b][a] / K[A][a] for a in range(4)] for b in range(4)]   # R_b(a)
inc = [[R[b][a] - 1 for a in range(4)] for b in range(4)]       # Z_b(a)

v5 = sum(base[a] * inc[C][a] ** 2 for a in range(4))
w5 = sum(base[a] * (inc[C][a] - inc[G][a]) ** 2 for a in range(4))
K1 = 57 * w5
K2 = 57 ** 2 * 2 * v5 ** 2

checks = 0


def ok(cond, msg):
    global checks
    assert cond, msg
    checks += 1


ok(sum(base) == 1, "base pmf")
ok(v5 == Fraction(45472, 855), f"v5 = {v5}")
ok(w5 == Fraction(1568, 15), f"w5 = {w5}")
ok(K1 == Fraction(29792, 5), f"K1 = {K1}")
ok(K2 == Fraction(4135405568, 225), f"K2 = {K2}")
ok(K2 < 21875000, "K2 < 21875000")
ok(Fraction(7, 32) / K2 > Fraction(1, 100000000), "b/4 > 1e-8")
ok(2 ** 17 <= 7 ** 7, "2^17 <= 7^7 (h(1/8) <= (7/16) ln 4)")
h18 = -(Fraction(1, 8) * log(Fraction(1, 8)) + Fraction(7, 8) * log(Fraction(7, 8)))
ok(h18 <= 7 / 16 * log(4), "h(1/8) <= (7/16) ln 4 numerically")

for L in (5, 6, 7):
    M = (L - 1) // 2
    reads = list(product(range(4), repeat=L))

    def weight(y):
        p = Fraction(1)
        for a in y:
            p *= base[a]
        return p

    def Zc(y):
        return sum(inc[C][y[i]] for i in range(L))

    def Ud(y, d):
        return sum(inc[C][y[i]] * inc[C][y[(i + d) % L]] for i in range(L))

    def fd(y, d):
        return 1 + Fraction(2) * Zc(y) / L + Ud(y, d) / L

    def pair_ratio(y, d):
        return sum(R[C][y[i]] * R[C][y[(i + d) % L]] for i in range(L))

    for d in range(1, M + 1):
        eu2 = sum(weight(y) * Ud(y, d) ** 2 for y in reads)
        ok(eu2 == L * v5 ** 2, f"E[U_{d}^2] = L v^2, L={L}")
    for d in range(1, M + 1):
        for e in range(1, M + 1):
            if d == e:
                continue
            euue = sum(weight(y) * Ud(y, d) * Ud(y, e) for y in reads)
            ok(euue == 0, f"E[U_{d} U_{e}] = 0, L={L}")
            e2 = sum(weight(y) * (Ud(y, d) - Ud(y, e)) ** 2 for y in reads)
            ok(e2 == 2 * L * v5 ** 2, f"E[(U_d-U_e)^2] = 2Lv^2, L={L}")
            ef2 = sum(weight(y) * (fd(y, d) - fd(y, e)) ** 2 for y in reads)
            ok(ef2 == 2 * v5 ** 2 / L, f"E[(f_d-f_e)^2] = 2v^2/L, L={L}")
    for y in reads:
        for d in range(1, M + 1):
            ok(fd(y, d) == pair_ratio(y, d) / L, f"density factor form, L={L}")
            ok(fd(y, d) >= Fraction(1, 57) ** 2, f"f_d >= 1/57^2, L={L}")

# case split of the source note: L <= 64, or L > 64 and (t >= ln L or t < ln L)
for L in (2, 3, 5, 64, 65, 1000):
    for t in (3, Fraction(7, 2), 10):
        ok((L <= 64) or (t >= log(L)) or (t < log(L)), f"case split L={L}, t={t}")

print(f"OK: {checks} checks passed")
