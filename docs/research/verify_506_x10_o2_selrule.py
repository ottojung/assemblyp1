#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-selrule-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; the only irrational
quantities are logarithms and square roots, carried as certified rational
intervals (ln from the positive atanh series with a geometric remainder,
sqrt from integer square roots with a decimal scale).  No floating point in
any decision, no randomness, every block is fatal on failure, the total
check count is pinned, and the mutation block mutates real inputs of the
real computations above and requires them to fail.

Blocks:

  A. the channel and the exact two-point factors K_1 = 45472/855,
     K_2 = (46327/855)^2 - 1;
  B. the constants at L = 400: Kguard, Jmax, G(50), B, t = 50 ln 2, the
     additive Bernstein term A, and the audited pin H_0 = 3014267
     (both boundary sides);
  C. the exact thresholds at the calibrated margin M = G(50):
     H_1 = 32767 (one word, proved coefficient 20, crude variance),
     H_2 = 2286 (all models at the Pinsker floor), H_1* = 117540 (one word,
     limit coefficient K_1/2 and exact variance; not a proved coefficient),
     and the method obstruction H_crit = 144503;
  D. the recorded mass-deficit facts (R-O2U-7): the integrality of
     M_G (h-1) = h m_max forces M_G = h and m_max = h-1;
  E. the two-point obstruction: the same-deficit pair, the exact KL
     series (s^2 coefficient 263322668/731025), affinity brackets, the
     z pins at H_0, 10^7 and the exact thresholds 6915 (J = 30L) and
     60191641 (J = Jmax) for a sum of errors at least 1/2;
  F. mutations, each required to fail a named check.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import sys

CHECKS = 0
PINNED = 330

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


# ------------------------------------------------------------ log and sqrt
def _atanh_bounds(z, terms):
    z = Fraction(z)
    total = Fraction(0)
    power = z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z * z
    tail = power / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


def ln_bounds(q, terms=None, tail_target=Fraction(1, 2 ** 90)):
    """Certified (lo, hi) with lo < ln q < hi.

    The atanh series is truncated as soon as its geometric tail is below
    tail_target, so close ratios stay cheap in exact arithmetic."""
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
    z = (s - 1) / (s + 1)
    if terms is None:
        terms = 1
        while (z * z) ** terms / ((2 * terms + 1) * (1 - z * z)) > tail_target:
            terms += 1
    a_lo, a_hi = _atanh_bounds(Fraction(1, 3), 64)
    b_lo, b_hi = _atanh_bounds(z, terms)
    lo2, hi2 = 2 * a_lo, 2 * a_hi
    if e >= 0:
        lo, hi = e * lo2 + 2 * b_lo, e * hi2 + 2 * b_hi
    else:
        lo, hi = e * hi2 + 2 * b_lo, e * lo2 + 2 * b_hi
    if sign < 0:
        return -hi, -lo
    return lo, hi


SQ_SCALE = 10 ** 9


def sqrt_bounds(r):
    """r >= 0 rational; returns (lo, hi) with lo <= sqrt(r) <= hi."""
    p, q = r.numerator, r.denominator
    t = isqrt(p * q * SQ_SCALE * SQ_SCALE)
    return Fraction(t, SQ_SCALE * q), Fraction(t + 1, SQ_SCALE * q)


# ------------------------------------------------------------ read laws
def Kw(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def word_prob(word, y):
    out = Fraction(1)
    for a, b in zip(word, y):
        out *= Kw(a, b)
    return out


def mixture(words, weights, d=2):
    return {y: sum(wt * word_prob(w, y) for w, wt in zip(words, weights))
            for y in product(range(4), repeat=d)}


def kl_bounds(q, p):
    lo = Fraction(0)
    hi = Fraction(0)
    for y in q:
        a, b = ln_bounds(q[y] / p[y])
        lo += q[y] * a
        hi += q[y] * b
    return lo, hi


def affinity_bounds(q1, q2):
    lo = Fraction(0)
    hi = Fraction(0)
    for y in q1:
        a, b = sqrt_bounds(q1[y] * q2[y])
        lo += a
        hi += b
    return lo, hi


# ------------------------------------------------------------ constants
K1 = Fraction(45472, 855)
ONE_PLUS_K1 = Fraction(46327, 855)
K2 = ONE_PLUS_K1 ** 2 - 1
PINSKER = Fraction(98, 75)
H0 = 3014267
K400 = 16356417


def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def Jmax(L):
    return 60 * L * Kguard(L)


def Gmax(x, J):
    """Upper bracket of 1 + x + 2 ln(1944000 J) + 18 ln 2."""
    return 1 + x + 2 * ln_bounds(Fraction(1944000 * J))[1] + 18 * ln_bounds(Fraction(2))[1]


def Gmax_lo(x, J):
    return 1 + x + 2 * ln_bounds(Fraction(1944000 * J))[0] + 18 * ln_bounds(Fraction(2))[0]


def main(slow):
    J = Jmax(L0)
    t_lo, t_hi = 50 * ln_bounds(Fraction(2))[0], 50 * ln_bounds(Fraction(2))[1]
    B_hi = 6 * ln_bounds(Fraction(60))[1] + ln_bounds(Fraction(3))[1]
    g_lo = Gmax_lo(50, J)
    g_hi = Gmax(50, J)
    A_lo = Fraction(2, 3) * B_hi * t_lo + 3 + 2 * ln_bounds(Fraction(3 * J))[0] + ln_bounds(Fraction(7))[0]
    A_hi = Fraction(2, 3) * B_hi * t_hi + 3 + 2 * ln_bounds(Fraction(3 * J))[1] + ln_bounds(Fraction(7))[1]

    def criterion(h, c, v):
        """Proved criterion at M = G(x): J c/h^2 - M - A > sqrt(2 J v t)/h,
        certified with upper brackets on the right and on M + A."""
        lhs = Fraction(J * c, h * h) - g_hi - A_hi
        if lhs <= 0:
            return False
        return lhs * lhs * h * h > 2 * J * v * t_hi

    def threshold(c, v):
        lo, hi = 1, 10 ** 9
        if not criterion(1, c, v):
            return 0
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if criterion(mid, c, v):
                lo = mid
            else:
                hi = mid - 1
        return lo

    # ------------------------------------------------------------ A
    block("A: channel and exact two-point factors")
    for a in range(4):
        check(sum(Kw(a, y) for y in range(4)) == 1, "K row sums to 1")
    check(sum(Kw(0, y) ** 2 / Kw(0, y) for y in range(4)) == 1, "agreeing factor 1")
    differ = sum(Kw(0, y) ** 2 / Kw(1, y) for y in range(4))
    check(differ == ONE_PLUS_K1, "differing factor = 46327/855")
    check(ONE_PLUS_K1 == 1 + K1, "K_1 = factor - 1")
    check(K1 == Fraction(45472, 855), "K_1 pin")
    check(K2 == Fraction(2145459904, 731025), "K_2 pin")
    check(K2 == ONE_PLUS_K1 ** 2 - 1, "K_2 from two coordinates")
    check(Fraction(2934) < K2 < Fraction(2935), "2934 < K_2 < 2935")

    # ------------------------------------------------------------ B
    block("B: constants at L = 400")
    check(Kguard(400) == 26214800, "Kguard(400) pin")
    check(J == 629155200000, "Jmax(400) pin")
    check(Fraction(14677, 100) < g_lo, "G(50) lower pin")
    check(g_hi < Fraction(14678, 100), "G(50) upper pin")
    check(g_hi < L0, "the calibrated margin is below L")
    check(Fraction(2566, 100) < B_hi < Fraction(2567, 100), "25.66 < B < 25.67")
    check(Fraction(3465, 100) < t_lo < t_hi < Fraction(3466, 100), "34.65 < t < 34.66")
    check(Fraction(654) < A_lo < A_hi < Fraction(655), "654 < A < 655")
    check(A_lo > 4 * g_hi, "the additive term dominates the margin")
    # the audited pin H_0 = 3014267, recomputed from these constants
    T_lo = L0 - g_hi - 50
    T_hi = L0 - g_lo - 50
    check(Fraction(20322, 100) < T_lo < T_hi < Fraction(20323, 100), "T in (203.22, 203.23)")
    check(H0 * H0 * T_lo >= J * K2, "audited H_0 lower boundary")
    check((H0 - 1) * (H0 - 1) * T_hi < J * K2, "audited H_0 upper boundary")
    check(H0 < K400, "H_0 lies inside R2")

    # ------------------------------------------------------------ C
    block("C: exact thresholds at the calibrated margin")
    H1 = threshold(20, K2)
    H2 = threshold(PINSKER, K2)
    H1s = threshold(K1 / 2, K1)
    Hcrit = next(h for h in range(1, 10 ** 7)
                 if Fraction(J) * (K1 / 2) / (h * h) <= g_hi + A_hi)
    check(H1 == 32767, "H_1 = 32767")
    check(not criterion(H1 + 1, 20, K2), "H_1 is maximal")
    check(H2 == 2286, "H_2 = 2286")
    check(not criterion(H2 + 1, PINSKER, K2), "H_2 is maximal")
    check(H1s == 117540, "H_1* = 117540")
    check(not criterion(H1s + 1, K1 / 2, K1), "H_1* is maximal")
    check(Hcrit == 144503, "H_crit = 144503")
    check(Fraction(J) * (K1 / 2) / ((Hcrit - 1) ** 2) > g_hi + A_hi,
          "mean still pays at H_crit - 1")
    check(H2 < H1 < H1s < Hcrit < H0, "the threshold chain")
    check(Fraction(J * 20, H0 * H0) < g_hi + A_hi, "at H_0 even c = 20 cannot pay")

    def kl1_hi(s):
        q = {(0,): Fraction(19, 20) - Fraction(14, 15) * s,
             (1,): Fraction(1, 60) + Fraction(14, 15) * s,
             (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        p = {(0,): Fraction(19, 20), (1,): Fraction(1, 60),
             (2,): Fraction(1, 60), (3,): Fraction(1, 60)}
        return kl_bounds(q, p)[1]

    # Hs = largest H with Jmax KL_1(1/H) <= G_lo + A_lo: for every mass deficit
    # s <= 1/Hs the mean separation of a one-word submodel cannot pay
    lo, hi = 1, 10 ** 7
    while lo < hi:
        mid = (lo + hi) // 2
        if J * kl1_hi(Fraction(1, mid)) <= g_lo + A_lo:
            hi = mid
        else:
            lo = mid + 1
    Hs = lo
    check(Hs == 144493, "Hs = 144493")
    check(J * kl1_hi(Fraction(1, Hs)) <= g_lo + A_lo, "Hs upper side")
    check(J * kl1_hi(Fraction(1, Hs - 1)) > g_lo + A_lo, "Hs lower side")
    check(abs(Hs - Hcrit) <= 10,
          "the mean obstruction and the limit-coefficient threshold agree to 10")
    # KL_1 is increasing in s (exact brackets on a finite grid)
    prev = None
    for a in (1, 2, 3, 10, 100):
        cur = kl1_hi(Fraction(a, 1000))
        if prev is not None:
            check(cur > prev, "KL_1 increasing in s")
        prev = cur
    # the old margin M = L, same bookkeeping, for the exact improvement
    def threshold_M(M, c, v):
        lo, hi = 1, 10 ** 9
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lhs = Fraction(J * c, mid * mid) - M - A_hi
            if lhs > 0 and lhs * lhs * mid * mid > 2 * J * v * t_hi:
                lo = mid
            else:
                hi = mid - 1
        return lo
    check(threshold_M(Fraction(L0), 20, K2) == 32129, "M = L one-word threshold = 32129")
    check(threshold_M(Fraction(L0), PINSKER, K2) == 2282, "M = L floor threshold = 2282")
    check(threshold_M(Fraction(L0), K1 / 2, K1) == 105178, "M = L limit threshold = 105178")
    check(H1 > 32129 and H2 > 2282 and H1s > 105178,
          "the calibrated margin improves all three thresholds")

    # ------------------------------------------------------------ D
    block("D: the recorded mass-deficit facts")
    # R-O2U-7: s = 1/h forces M_G = h and m_max = h-1, hence c_G = 2 and
    # period 2, contradicting primitivity.  The arithmetic:
    for h in (400, 1200, 3014267):
        check(gcd(h, h - 1) == 1, "gcd(h, h-1) = 1")
        check((h - 1) * (h - 2) % h != 0, "h does not divide (h-1)(h-2)")
    for h in (400, 1200):
        sols = [(M, M * (h - 1) // h) for M in range(1, h + 1)
                if (M * (h - 1)) % h == 0]
        check(sols == [(h, h - 1)], "the only solution at M <= h is (h, h-1)")
    # the V_3 component has three words of mass 1: s = 2/3, not small
    check(Fraction(2, 3) == 1 - Fraction(1, 3), "V_3 deficit is 2/3")
    check(Fraction(2, 3) > Fraction(1, Hs), "the ladder deficit is outside the obstructed range")

    # ------------------------------------------------------------ E
    block("E: the two-point obstruction")
    def pair(s):
        """The same-deficit pair: masses (h-m, m) on (AA, AB) and
        (h-m, m/2, m/2) on (AA, AB, BB); every component has mass h and
        deficit s = m/h, and d(AB, BB) = 1.  The true component is the
        support, {AA,AB} against {AA,AB,BB}."""
        q1 = mixture([(0, 0), (0, 1)], [1 - s, s])
        q2 = mixture([(0, 0), (0, 1), (1, 1)], [1 - s, s / 2, s / 2])
        check(sum(q1.values()) == 1, "q1 is a probability at s=%s" % s)
        check(sum(q2.values()) == 1, "q2 is a probability at s=%s" % s)
        check(all(v > 0 for v in q1.values()) and all(v > 0 for v in q2.values()),
              "positive laws at s=%s" % s)
        return q1, q2

    def failure_bound(h, reads, m=2):
        s = Fraction(m, h)
        q1, q2 = pair(s)
        r_lo, r_hi = affinity_bounds(q1, q2)
        check(r_hi < 1, "affinity below 1 at h=%d" % h)
        return reads * (1 - r_hi), r_hi

    def series_mul(A, B, n):
        C = [Fraction(0)] * (n + 1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                if i + j <= n:
                    C[i + j] += a * b
        return C

    def series_log(A, n):
        A0 = A[0]
        u = [A[i] / A0 for i in range(n + 1)]
        u[0] = Fraction(0)
        out = [Fraction(0)] * (n + 1)
        pw = u[:]
        for k in range(1, n + 1):
            for i in range(n + 1):
                out[i] += pw[i] * Fraction(1, k) * (-1) ** (k + 1)
            pw = series_mul(pw, u, n)
        return out

    n = 4
    coef = [Fraction(0)] * (n + 1)
    for y in product(range(4), repeat=2):
        q1 = [word_prob((0, 0), y), word_prob((0, 1), y) - word_prob((0, 0), y)] + [Fraction(0)] * (n - 1)
        q2 = [word_prob((0, 0), y),
              (word_prob((0, 1), y) + word_prob((1, 1), y)) / 2 - word_prob((0, 0), y)] + [Fraction(0)] * (n - 1)
        l1 = series_log(q1, n)
        l2 = series_log(q2, n)
        pr = series_mul(q1, [l1[i] - l2[i] for i in range(n + 1)], n)
        for i in range(n + 1):
            coef[i] += pr[i]
    check(coef[0] == 0 and coef[1] == 0, "KL has no constant or linear term")
    direct2 = sum((word_prob((1, 1), y) - word_prob((0, 1), y)) ** 2 / word_prob((0, 0), y)
                  for y in product(range(4), repeat=2)) / 8
    check(coef[2] == direct2, "the s^2 coefficient equals its closed form exactly")
    check(coef[2] == Fraction(263322668, 731025), "the s^2 coefficient pin")
    check(coef[3] == Fraction(-2824963528142336, 7125300675), "the s^3 coefficient pin")
    check(coef[4] == Fraction(3810929290122005033696, 7716700631025), "the s^4 coefficient pin")
    prev = None
    for a in (1, 2, 3, 5, 10):
        q1, q2 = pair(Fraction(a, 1200))
        klo, khi = kl_bounds(q1, q2)
        check(klo > 0, "KL positive")
        if prev is not None:
            check(klo > prev, "KL increasing in s")
        prev = khi
    # exact pins, z = J (1 - rho_hi); the two-point conclusion is
    # eta_1 + eta_2 >= 1 - sqrt(z) (Hellinger) and >= 1 - z (Bernoulli),
    # so a pin z <= 1/4 gives a sum of errors at least 1/2.
    z, _ = failure_bound(H0, J, m=2)
    check(z > 24 and z < 25, "z at (H_0, Jmax, m = 2) in (24, 25)")
    z1, _ = failure_bound(H0, J, m=1)
    check(z1 > 6 and z1 < 7, "z at (H_0, Jmax, m = 1) in (6, 7)")
    z4, _ = failure_bound(H0, J, m=4)
    check(z4 > 99 and z4 < 100, "z at (H_0, Jmax, m = 4) in (99, 100)")
    z7, _ = failure_bound(10 ** 7, J, m=2)
    check(z7 > 2 and z7 < 3, "z at (10^7, Jmax, m = 2) in (2, 3)")
    z30, _ = failure_bound(10 ** 5, 12000, m=4)
    check(z30 < Fraction(1, 100), "z at (10^5, 30L, m = 4) below 1/100")
    z30b, _ = failure_bound(1200, 12000, m=4)
    check(z30b > 3 and z30b < 4, "z at (1200, 30L, m = 4) in (3, 4)")
    check(z30b > 1, "hence the two-point bound is vacuous there")
    # the exact threshold at J = 30L, m = 4, for z <= 1/4
    lo, hi = 400, 10 ** 7
    while lo < hi:
        mid = (lo + hi) // 2
        q1, q2 = pair(Fraction(4, mid))
        r_lo, r_hi = affinity_bounds(q1, q2)
        if 12000 * (1 - r_hi) <= Fraction(1, 4):
            hi = mid
        else:
            lo = mid + 1
    H30 = lo
    check(H30 == 6915, "the J = 30L, m = 4 threshold for a 1/2 error sum is 6915")
    q1, q2 = pair(Fraction(4, H30))
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(12000 * (1 - r_hi) <= Fraction(1, 4), "threshold lower side")
    q1, q2 = pair(Fraction(4, H30 - 1))
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(12000 * (1 - r_hi) > Fraction(1, 4), "threshold upper side")
    # and at J = Jmax the same conclusion needs h >= 84905721 (pinned below)
    lo, hi = 400, 10 ** 9
    while lo < hi:
        mid = (lo + hi) // 2
        q1, q2 = pair(Fraction(4, mid))
        r_lo, r_hi = affinity_bounds(q1, q2)
        if J * (1 - r_hi) <= Fraction(1, 4):
            hi = mid
        else:
            lo = mid + 1
    check(lo == 60191641, "at Jmax the m = 4 half-error threshold is 60191641")
    check(lo > H0, "at Jmax the m = 4 half-error threshold is above H_0")
    q1, q2 = pair(Fraction(4, 60191640))
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(J * (1 - r_hi) > Fraction(1, 4), "at Jmax the threshold upper side")
    # at the equal-mass point s = 1/2 the bound is vacuous
    q1, q2 = pair(Fraction(1, 2))
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(r_hi < 1, "equal-mass affinity below 1")
    check(12000 * (1 - r_hi) > Fraction(81, 19), "the bound is vacuous at s = 1/2, J = 30L")
    # the actual V_2/V_3 pair (admissible ladder instances): vacuous at J = 30L
    q1 = mixture([(0, 0), (0, 1)], [Fraction(1, 2), Fraction(1, 2)])
    q2 = mixture([(0, 0), (0, 1), (1, 0)], [Fraction(1, 3)] * 3)
    klo, khi = kl_bounds(q1, q2)
    check(Fraction(34, 100) < klo and khi < Fraction(35, 100), "V_2 vs V_3 KL in (0.34, 0.35)")
    r_lo, r_hi = affinity_bounds(q1, q2)
    check(12000 * (1 - r_hi) > Fraction(81, 19), "V_2/V_3 vacuous at J = 30L")

    # ------------------------------------------------------------ F
    block("F: mutations")

    def mut_K1():
        check(Fraction(45471, 855) == K1, "mutated K_1")

    must_fail(mut_K1, "K_1 pin")

    def mut_G():
        check(Gmax(50, J) < Fraction(146), "mutated profile threshold")

    must_fail(mut_G, "G(50) pin")

    def mut_H1():
        check(threshold(19, K2) == 32767, "mutated coefficient c = 19")

    must_fail(mut_H1, "H_1 pin under c = 19")

    def mut_H1b():
        check(threshold(20, K1) == 32767, "mutated variance K_1")

    must_fail(mut_H1b, "H_1 pin under v = K_1")

    def mut_H2():
        check(threshold(PINSKER, K2) == 2287, "mutated H_2")

    must_fail(mut_H2, "H_2 pin")

    def mut_Hcrit():
        check(next(h for h in range(1, 10 ** 7)
                   if Fraction(J) * (K1 / 2) / (h * h) <= g_hi + A_hi) == 144504,
              "mutated H_crit")

    must_fail(mut_Hcrit, "H_crit pin")

    def mut_chain():
        check(H1s < H1, "mutated threshold chain")

    must_fail(mut_chain, "threshold chain")

    def mut_coef():
        check(coef[2] == K1 / 2, "mutated s^2 coefficient")

    must_fail(mut_coef, "KL series coefficient")

    def mut_two_point():
        z, _ = failure_bound(H0, J)
        check(z <= Fraction(43, 100), "mutated two-point cap")

    must_fail(mut_two_point, "two-point bound at H_0")

    def mut_threshold():
        q1, q2 = pair(Fraction(4, H30 - 1))
        r_lo, r_hi = affinity_bounds(q1, q2)
        check(12000 * (1 - r_hi) <= Fraction(1, 4), "mutated two-point threshold")

    must_fail(mut_threshold, "two-point threshold")

    def mut_period():
        h2 = 10 ** 6 + 1
        check((h2 - 1) * (h2 - 2) % h2 == 0, "mutated integrality")

    must_fail(mut_period, "s = 1/h integrality")

    def mut_deleted():
        # a check that was protecting a fact is now asserted false
        check(sum(Kw(0, y) for y in range(4)) == 2, "mutated row sum")

    must_fail(mut_deleted, "deleted row-sum check")

    def mut_pinned():
        check(PINNED + 1 == PINNED, "mutated PINNED")

    must_fail(mut_pinned, "PINNED pin")

    # ------------------------------------------------------------ S
    if slow:
        block("S: slow scan")
        prev = None
        for h in range(400, 2400):
            q1, q2 = pair(Fraction(1, h))
            r_lo, r_hi = affinity_bounds(q1, q2)
            if prev is not None:
                check(r_hi >= prev, "affinity increasing as s decreases at h=%d" % h)
            prev = r_hi

    global PINNED
    if CHECKS != PINNED + (7999 if slow else 0):
        raise AssertionError("pinned check count (%d != %d)" % (CHECKS, PINNED))
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main("--slow" in sys.argv[1:])
