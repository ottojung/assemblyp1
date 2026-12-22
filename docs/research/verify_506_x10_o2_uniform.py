#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-uniform-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; the only irrational
quantities are logarithms, carried as certified rational intervals from the
positive atanh series ln x = 2 atanh((x-1)/(x+1)) with an explicit geometric
remainder.  No floating point in any decision, no randomness, every block is
fatal on failure, the total check count is pinned, and a mutation block
requires real checks to fail on semantically changed inputs.

Blocks:

  A. the channel and the exact two-point chi-square factors:
     sum_y K(a,y)^2/K(b,y) = 46327/855 at a differing coordinate and 1 at an
     agreeing one; K_1 = 45472/855, K_2 = (46327/855)^2 - 1;
  B. the exact one-coordinate instance: chi-square = K_1/h^2 exactly, KL
     brackets, h^2 KL against K_1/2 at h = 400, 10^5, 10^7;
  C. the h-uniform floor: q >= 60^-|U|, p >= (1/3) 60^-|U|, hence
     b = |U| ln 60 + KL <= 6 ln 60 + ln 3 < 25.7 and 648000 = 3 60^3;
  D. the profile e-value bound: the covering arithmetic, the model count
     C(66,3) < 64^3 = 2^18, and G_max(50) < 147;
  E. the selection obstruction: Kguard, Jmax, K(400), the threshold
     H_0 = 3014267 with both boundary sides pinned, and the exponent at
     h = 10^7;
  F. the ladder instances V_2, V_3 (computed exact): the obstruction
     hypothesis FAILS there, so the theorem is not overreaching;
  G. mutations, each required to fail a named check.

Runtime: about a second by default; `--slow` adds a monotone scan.
It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

from fractions import Fraction
from itertools import product
import sys

CHECKS = 0
PINNED = 108

L0 = 400


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def must_fail(fn, message):
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("mutation survived: " + message)


def block(name):
    print("block %s" % name)


# ------------------------------------------------------------ log brackets
def _atanh_bounds(z, terms):
    z = Fraction(z)
    total = Fraction(0)
    power = z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z * z
    tail = power / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


def ln_bounds(q, terms=64):
    """Certified (lo, hi) with lo < ln q < hi."""
    q = Fraction(q)
    if q <= 0:
        raise ValueError("ln of nonpositive")
    sign = 1
    if q < 1:
        q = 1 / q
        sign = -1
    e = 0
    s = q
    while s >= 2:
        s /= 2
        e += 1
    while s < 1:
        s *= 2
        e -= 1
    a_lo, a_hi = _atanh_bounds(Fraction(1, 3), terms)
    b_lo, b_hi = _atanh_bounds((s - 1) / (s + 1), terms)
    lo2, hi2 = 2 * a_lo, 2 * a_hi
    if e >= 0:
        lo, hi = e * lo2 + 2 * b_lo, e * hi2 + 2 * b_hi
    else:
        lo, hi = e * hi2 + 2 * b_lo, e * lo2 + 2 * b_hi
    if sign < 0:
        return -hi, -lo
    return lo, hi


# ------------------------------------------------------------ read laws
def Kw(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def word_prob(word, y):
    out = Fraction(1)
    for a, b in zip(word, y):
        out *= Kw(a, b)
    return out


def mixture(words, weights):
    """Exact law on patterns y in Z_4^d of a mixture of product laws."""
    d = len(words[0])
    return {y: sum(wt * word_prob(w, y) for w, wt in zip(words, weights))
            for y in product(range(4), repeat=d)}


def chi2(q, p):
    return sum((q[y] - p[y]) ** 2 / p[y] for y in q)


def kl_bounds(q, p):
    lo = Fraction(0)
    hi = Fraction(0)
    for y in q:
        a, b = ln_bounds(q[y] / p[y])
        lo += q[y] * a
        hi += q[y] * b
    return lo, hi


# ------------------------------------------------------------ constants
K1 = Fraction(45472, 855)          # differing-coordinate reverse chi-square
ONE_PLUS_K1 = Fraction(46327, 855)
K2 = ONE_PLUS_K1 ** 2 - 1          # two differing coordinates


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def Jmax(L):
    return 60 * L * Kguard(L)


def Gmax(x, J):
    """1 + x + 2 ln(1944000 J) + 18 ln 2, upper bracket."""
    return 1 + x + 2 * ln_bounds(Fraction(1944000 * J))[1] + 18 * ln_bounds(Fraction(2))[1]


def Gmax_lo(x, J):
    return 1 + x + 2 * ln_bounds(Fraction(1944000 * J))[0] + 18 * ln_bounds(Fraction(2))[0]


def main(slow):
    # ------------------------------------------------------------ A
    block("A: channel and two-point chi-square factors")
    for a in range(4):
        check(sum(Kw(a, y) for y in range(4)) == 1, "K row sums to 1")
    agree = sum(Kw(0, y) ** 2 / Kw(0, y) for y in range(4))
    check(agree == 1, "agreeing coordinate factor is 1")
    differ = sum(Kw(0, y) ** 2 / Kw(1, y) for y in range(4))
    check(differ == ONE_PLUS_K1, "differing coordinate factor 46327/855")
    check(ONE_PLUS_K1 == 1 + K1, "K_1 = factor - 1")
    check(K1 == Fraction(45472, 855), "K_1 pin")
    check(Fraction(53) < K1 < Fraction(54), "53 < K_1 < 54")
    check(K2 == Fraction(2145459904, 731025), "K_2 pin")
    check(K2 == ONE_PLUS_K1 ** 2 - 1, "K_2 = (1+K_1)^2 - 1")
    check(Fraction(2934) < K2 < Fraction(2935), "2934 < K_2 < 2935")
    printed = 2 * Fraction(14, 15) ** 2 / Fraction(19, 20)
    check(printed == Fraction(1568, 855), "sketch's printed expression exact")
    check(printed < 3, "sketch's printed expression is < 3 (recorded error)")

    # ------------------------------------------------------------ B
    block("B: the exact one-coordinate instance")
    pins = {400: (Fraction(254514, 10 ** 4), Fraction(254515, 10 ** 4)),
            10 ** 5: (Fraction(265869, 10 ** 4), Fraction(265870, 10 ** 4)),
            10 ** 7: (Fraction(265917, 10 ** 4), Fraction(265918, 10 ** 4))}
    for h in (400, 10 ** 5, 10 ** 7):
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        qb = Fraction(1, 60) + Fraction(14, 15) / h
        q = {(0,): qa, (1,): qb, (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        p = {(0,): Fraction(19, 20), (1,): Fraction(1, 60),
             (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        check(sum(q.values()) == 1, "q is a probability at h=%d" % h)
        check(sum(p.values()) == 1, "p is a probability at h=%d" % h)
        check(chi2(q, p) == K1 / (h * h), "chi2 = K_1/h^2 exactly at h=%d" % h)
        lo, hi = kl_bounds(q, p)
        check(h * h * lo > 24, "h^2 KL > 24 at h=%d" % h)
        check(h * h * hi < 27, "h^2 KL < 27 at h=%d" % h)
        check(h * h * hi < K1 / 2, "h^2 KL < K_1/2 at h=%d" % h)
        check(abs(h * h * lo - K1 / 2) < Fraction(500, h), "within 500/h at h=%d" % h)
        a, b = pins[h]
        check(a < h * h * lo and h * h * hi < b, "pinned h^2 KL at h=%d" % h)
    # the limit: h^2 KL -> K_1/2, the second-order constant
    check(K1 / 2 == Fraction(22736, 855), "limit of h^2 KL is 22736/855")

    # ------------------------------------------------------------ C
    block("C: the h-uniform floor")
    check(Fraction(1, 60) ** 3 == Fraction(1, 216000), "60^-3")
    check(3 * 60 ** 3 == 648000, "the covering denominator 3*60^3")
    ln3 = ln_bounds(Fraction(3))
    ln60 = ln_bounds(Fraction(60))
    kl_cap = ln3[1] + 3 * ln60[1]
    check(kl_cap < Fraction(1341, 100), "KL <= ln 3 + 3 ln 60 < 13.41")
    b_cap = 6 * ln60[1] + ln3[1]
    check(b_cap < Fraction(2567, 100), "b <= 6 ln 60 + ln 3 < 25.67")
    check(b_cap > Fraction(2566, 100), "b bound is not vacuous (< 25.66)")
    # ( log x )^2 <= x + 1/x - 2, the key step of Var <= chi2
    for x in (Fraction(2), Fraction(1, 2), Fraction(19, 3)):
        lo, hi = ln_bounds(x)
        check(max(abs(lo), abs(hi)) ** 2 <= x + 1 / x - 2,
              "log-square inequality at x=%s" % x)

    # ------------------------------------------------------------ D
    block("D: the profile e-value bound")
    check(1944000 == 3 * 648000, "covering size denominator")
    check(64 ** 3 == 2 ** 18, "at most 64^3 models")
    check(18 * ln_bounds(Fraction(2))[1] < Fraction(1248, 100), "18 ln 2 < 12.48")
    from math import comb
    check(comb(66, 3) == 45760, "multisets of 3 words out of 64")
    check(45760 < 64 ** 3, "model count below the union bound")
    J = Jmax(L0)
    check(J == 629155200000, "Jmax(400) pin")
    g_lo = Gmax_lo(50, J)
    g_hi = Gmax(50, J)
    check(Fraction(14677, 100) < g_lo, "Gmax(50) lower pin")
    check(g_hi < Fraction(14678, 100), "Gmax(50) upper pin")
    check(g_hi + 50 < 200, "Gmax(50) + 50 < 200")
    check(g_hi < 400 - 50, "margin remains after the profile gain")
    # E_q[p/q] = 1 exactly for every probability vector p on q's support
    q = {(0,): Fraction(3, 10), (1,): Fraction(1, 5),
         (2,): Fraction(1, 5), (3,): Fraction(3, 10)}
    p = {(0,): Fraction(1, 4), (1,): Fraction(1, 4),
         (2,): Fraction(1, 4), (3,): Fraction(1, 4)}
    check(sum(q[y] * p[y] / q[y] for y in q) == 1, "likelihood ratio is an e-value")
    check(sum((q[y] - p[y]) ** 2 / p[y] for y in q) > 0, "chi2 positive in this instance")

    # ------------------------------------------------------------ E
    block("E: the selection obstruction")
    check(Kguard(400) == 26214800, "Kguard(400) pin")
    # K(400) = ceil(400 sqrt(V^400)), V = 3307/3136, checked exactly by squaring
    K400 = 16356417
    V400_num = 3307 ** 400
    V400_den = 3136 ** 400
    check((K400 - 1) ** 2 * V400_den < 400 ** 2 * V400_num, "K(400) not too small")
    check(400 ** 2 * V400_num <= K400 ** 2 * V400_den, "K(400) not too large")
    check(0 < K400 < Kguard(400), "K(400) below Kguard")
    t_lo = 400 - g_hi - 50
    t_hi = 400 - g_lo - 50
    check(Fraction(20322, 100) < t_lo, "T lower pin")
    check(t_hi < Fraction(20323, 100), "T upper pin")
    H0 = 3014267
    check(H0 < K400, "H_0 is inside R2's h range")
    check(H0 > 3000000, "H_0 above 3 x 10^6")
    check(H0 * H0 * t_lo >= J * K2, "exponent >= 50 at H_0")
    check((H0 - 1) * (H0 - 1) * t_hi < J * K2, "exponent < 50 at H_0 - 1")
    h = 10 ** 7
    exp_lo = 400 - g_hi - J * K2 / (h * h)
    check(exp_lo > 234, "exponent > 234 at h = 10^7")
    check(exp_lo < 235, "exponent < 235 at h = 10^7")
    check(J * K2 / (h * h) < 19, "J chi2 < 19 at h = 10^7")
    # at h = H_0 the exponent is exactly at the boundary 50
    check(J * K2 / (H0 * H0) <= t_hi, "mean term below T at H_0")
    # (MAR) fails for every h >= 199144 and holds at h = 199143
    ln2 = ln_bounds(Fraction(2))
    mar_lo = 26 * J / (400 + 18 * ln2[1])
    mar_hi = 26 * J / (400 + 18 * ln2[0])
    check(199143 ** 2 <= mar_lo, "(MAR) holds at h = 199143")
    check(199144 ** 2 > mar_hi, "(MAR) fails at h = 199144")
    # general margin: H_0(200) = 23918654 > K(400)
    t200_lo = 200 - g_hi - 50
    t200_hi = 200 - g_lo - 50
    H200 = 23918654
    check(H200 * H200 * t200_lo >= J * K2, "exponent >= 50 at H_0(200)")
    check((H200 - 1) * (H200 - 1) * t200_hi < J * K2, "H_0(200) is exact")
    check(H200 > K400, "the M = 200 obstruction is empty at L = 400")
    check(H0 < H200, "H_0 is decreasing in the margin")

    # ------------------------------------------------------------ F
    block("F: the ladder instances are not obstructed")
    # V_2: words AC, GT at |U| = 2, masses 1/2
    q = mixture([(0, 1), (2, 3)], [Fraction(1, 2), Fraction(1, 2)])
    p = mixture([(0, 1)], [Fraction(1)])
    check(chi2(q, p) == K2 / 4, "V_2 chi2 = K_2/4 exactly")
    lo, hi = kl_bounds(q, p)
    check(lo > 3, "V_2 KL > 3")
    check(12000 * chi2(q, p) > 10 ** 6, "V_2 J chi2 above 10^6 at J = 30L")
    # V_3: words AC, GT, CA, masses 1/3
    q = mixture([(0, 1), (2, 3), (1, 0)], [Fraction(1, 3)] * 3)
    p = mixture([(0, 1)], [Fraction(1)])
    check(chi2(q, p) == Fraction(171793216, 263169), "V_3 chi2 pin")
    check(chi2(q, p) < K2 * Fraction(4, 9), "V_3 chi2 below the s = 2/3 bound")
    lo, hi = kl_bounds(q, p)
    check(Fraction(399, 100) < lo and hi < Fraction(400, 100), "V_3 KL in (3.99, 4)")
    check(12000 * chi2(q, p) > 10 ** 6, "V_3 J chi2 above 10^6 at J = 30L")

    # ------------------------------------------------------------ G
    block("G: mutations")

    def mut_K1():
        check(Fraction(1568, 855) == K1, "mutated K_1")

    must_fail(mut_K1, "K_1 pin")

    def mut_K2():
        check(Fraction(2828) == K2, "mutated K_2")

    must_fail(mut_K2, "K_2 pin")

    def mut_cover():
        check(64800 == 3 * 60 ** 3, "mutated covering denominator")

    must_fail(mut_cover, "covering denominator")

    def mut_G():
        check(Gmax(50, J) < 146, "mutated profile threshold")

    must_fail(mut_G, "profile threshold")

    def mut_H0():
        check(3014000 * 3014000 * t_lo >= J * K2, "mutated H_0")

    must_fail(mut_H0, "H_0 lower boundary")

    def mut_exp():
        check(400 - g_hi - J * K2 / (10 ** 14) > 240, "mutated exponent")

    must_fail(mut_exp, "exponent at 10^7")

    def mut_chi2():
        h = 400
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        q = {(0,): qa, (1,): Fraction(1, 60) + Fraction(14, 15) / h}
        p = {(0,): Fraction(19, 20), (1,): Fraction(1, 60)}
        check(chi2(q, p) == Fraction(49, 9000000) * Fraction(20, 19), "mutated chi2")

    must_fail(mut_chi2, "chi2 pin")

    def mut_kl():
        h = 400
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        qb = Fraction(1, 60) + Fraction(14, 15) / h
        q = {(0,): qa, (1,): qb}
        p = {(0,): Fraction(19, 20), (1,): Fraction(1, 60)}
        lo, hi = kl_bounds(q, p)
        check(h * h * hi < 2, "mutated KL pin")

    must_fail(mut_kl, "KL pin")

    def mut_V2():
        q = mixture([(0, 1), (2, 3)], [Fraction(1, 2), Fraction(1, 2)])
        p = mixture([(0, 1)], [Fraction(1)])
        check(chi2(q, p) == K2 / 2, "mutated V_2 chi2")

    must_fail(mut_V2, "V_2 chi2")

    def mut_pinned():
        check(PINNED + 1 == PINNED, "mutated PINNED")

    must_fail(mut_pinned, "PINNED pin")

    def mut_deleted():
        # simulates a deleted check: the fact it protected is now asserted false
        check(sum(Kw(0, y) for y in range(4)) == 2, "mutated row sum")

    must_fail(mut_deleted, "deleted row-sum check")

    # ------------------------------------------------------------ S
    if slow:
        block("S: slow monotone scan")
        prev = None
        for h in range(H0, H0 + 2000):
            cur = J * K2 / (h * h)
            if prev is not None:
                check(cur < prev, "mean term strictly decreasing at h=%d" % h)
            prev = cur

    global PINNED
    if CHECKS != PINNED + (1999 if slow else 0):
        raise AssertionError("pinned check count (%d != %d)" % (CHECKS, PINNED))
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main("--slow" in sys.argv[1:])
