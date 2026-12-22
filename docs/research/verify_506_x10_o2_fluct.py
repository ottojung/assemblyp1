#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-fluct-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; the only irrational
quantities are logarithms, handled through certified rational intervals
built from the positive atanh series ln x = 2 atanh((x-1)/(x+1)) with an
explicit geometric remainder.  No floating point in any decision, no
randomness, every block fatal, the total check count is pinned, and a
mutation block requires real checks to fail on semantically changed
inputs.

Blocks:

  A. the present-class constant: kappa(400) = 2689600000/1241 exactly,
     kappa increasing, (DET) implies the present-class inequality;
  B. (MAR) against the margin M = L under the sketch's KL = (3/2)/h^2;
  C. the exact one-coordinate instance: q, p, exact chi-square, certified
     KL brackets at h = 400 and h = 10^7;
  D. the chi-square arithmetic printed in the sketch versus the corrected
     one-coordinate value;
  E. the fluctuation-to-signal ratio at the pins and its threshold;
  F. the (MAR) boundary noncentrality against the margin;
  G. mutations, each required to fail a named check.

Runtime: fast by default; `--slow` adds a monotonicity scan.
It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

from fractions import Fraction
import sys

CHECKS = 0
PINNED = 63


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


# ---------------------------------------------------------------- logs
LN2 = None


def _ln_int_parts(n):
    """Return (e, s) with n = 2^e * s and 1 <= s < 2, n a positive int."""
    e = 0
    s = Fraction(n)
    while s >= 2:
        s /= 2
        e += 1
    return e, s


def _atanh_bounds(z, terms):
    """Bounds for atanh(z), z in [0, 1/3]: partial sum plus tail bracket."""
    z = Fraction(z)
    total = Fraction(0)
    power = z
    for k in range(terms):
        total += power / (2 * k + 1)
        power *= z * z
    # 0 <= tail <= z^{2N+1} / ((2N+1)(1-z^2))
    tail = power / ((2 * terms + 1) * (1 - z * z))
    return total, total + tail


def ln_bounds(q, terms=40):
    """Certified (lo, hi) for ln q, q a positive Fraction, lo < ln q < hi."""
    q = Fraction(q)
    if q <= 0:
        raise ValueError("ln of nonpositive")
    sign = 1
    if q < 1:
        q = 1 / q
        sign = -1
    e, s = _ln_int_parts(q.numerator)
    e2, s2 = _ln_int_parts(q.denominator)
    e -= e2
    s = s / s2  # 1/2 < s < 4; normalize into [1, 2)
    while s >= 2:
        s /= 2
        e += 1
    while s < 1:
        s *= 2
        e -= 1
    # ln q = e ln 2 + ln s, ln 2 = 2 atanh(1/3), ln s = 2 atanh((s-1)/(s+1))
    a_lo, a_hi = _atanh_bounds(Fraction(1, 3), terms)
    b_lo, b_hi = _atanh_bounds((s - 1) / (s + 1), terms)
    lo2, hi2 = 2 * a_lo, 2 * a_hi
    if e >= 0:
        lo = e * lo2 + 2 * b_lo
        hi = e * hi2 + 2 * b_hi
    else:
        lo = e * hi2 + 2 * b_lo
        hi = e * lo2 + 2 * b_hi
    if sign < 0:
        return -hi, -lo
    return lo, hi


def kappa(h):
    return Fraction(h) ** 2 * Fraction(41, 60) ** 2 / (Fraction(1, 30) + Fraction(41, 90 * h))


def main(slow):
    global LN2
    LN2 = ln_bounds(Fraction(2))
    assert Fraction(6931, 10000) < LN2[0] and LN2[1] < Fraction(6932, 10000)

    # ------------------------------------------------------------ A
    block("A: the present-class constant")
    k400 = kappa(400)
    check(k400 == Fraction(2689600000, 1241), "kappa(400) exact")
    check(k400 > 2000000, "kappa(400) > 2e6")
    check(kappa(401) > k400, "kappa increasing 400 -> 401")
    check(kappa(1000) > kappa(401), "kappa increasing 401 -> 1000")
    check(kappa(26214800) > kappa(1000), "kappa increasing 1000 -> Kguard")
    check(2 * k400 > 4300000, "factor over ln > 4.3e6")
    for h in (400, 1000, 26214800):
        # (DET) gives J/h^2 >= 2 ln; present class is kappa(h) J/h^2 >= ln
        check(2 * kappa(h) > 1, "2 kappa(h) > 1 at h=%d" % h)

    # ------------------------------------------------------------ B
    block("B: (MAR) against the margin")
    ln2_lo, ln2_hi = LN2
    check(Fraction(6931, 10000) < ln2_lo, "ln 2 lower pin")
    check(ln2_hi < Fraction(6932, 10000), "ln 2 upper pin")
    for L in (400, 1000, 4000, 10000):
        es_lo = Fraction(3, 2) * (L + 18 * ln2_lo) / 26
        es_hi = Fraction(3, 2) * (L + 18 * ln2_hi) / 26
        check(es_lo < L, "expected gap below margin at L=%d" % L)
        check(L - es_hi >= Fraction(94, 100) * L, "shortfall >= 0.94 L at L=%d" % L)
    check(18 * ln2_hi < 49 * 400, "18 ln 2 < 49 L at L=400")

    # ------------------------------------------------------------ C
    block("C: the exact one-coordinate instance")
    for h in (400, 10 ** 7):
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        qb = Fraction(1, 60) + Fraction(14, 15) / h
        pa, pb = Fraction(19, 20), Fraction(1, 60)
        check(qa + qb + 2 * Fraction(1, 60) == 1, "q is a probability at h=%d" % h)
        chi2 = (qa - pa) ** 2 / pa + (qb - pb) ** 2 / pb
        check(chi2 == Fraction(196, 225 * h * h) * Fraction(1160, 19),
              "chi2 exact at h=%d" % h)
        ka_lo, ka_hi = ln_bounds(qa / pa)
        kb_lo, kb_hi = ln_bounds(qb / pb)
        kl_lo = qa * ka_lo + qb * kb_lo
        kl_hi = qa * ka_hi + qb * kb_hi
        check(kl_lo > Fraction(24, h * h), "h^2 KL > 24 at h=%d" % h)
        check(kl_hi < Fraction(27, h * h), "h^2 KL < 27 at h=%d" % h)
        check(kl_lo > Fraction(3, 2) / (h * h), "KL beats the sketch's 3/2 at h=%d" % h)

    # ------------------------------------------------------------ D
    block("D: the sketch's chi-square arithmetic")
    term1 = 2 * Fraction(14, 15) ** 2 / Fraction(19, 20)
    check(term1 == Fraction(1568, 855), "printed expression exact")
    check(term1 < 2, "printed expression < 2")
    check(not (term1 >= 3), "printed expression fails its own >= 3")
    term2 = Fraction(14, 15) ** 2 * (Fraction(20, 19) + 60)
    check(term2 == Fraction(45472, 855), "corrected one-coordinate chi2 exact")
    check(term2 > 53, "corrected chi2 > 53")

    # ------------------------------------------------------------ E
    block("E: fluctuation-to-signal ratio")
    L = 400
    Kguard = L * 2 ** 16 + L
    check(Kguard == 26214800, "Kguard(400)")
    Jmax = 60 * L * Kguard
    check(Jmax == 629155200000, "60 L Kguard")
    t_lo, t_hi = ln_bounds(Fraction(1000))
    h = 10 ** 7
    r2_lo = 8 * t_lo * h * h / (9 * Jmax)
    check(r2_lo > 900, "R^2 > 900 at h=10^7 (R > 30)")
    # threshold: R > 1 for every h >= 321000, and not at h = 320000
    check(8 * t_lo * 321000 ** 2 > 9 * Jmax, "R > 1 at h=321000")
    check(8 * t_hi * 320000 ** 2 < 9 * Jmax, "R < 1 at h=320000")
    check(8 * t_hi * 800 ** 2 < 9 * Jmax, "R < 1 at h=800")
    # a fixed constant C in front of J/h^2 must exceed 122.8 at h=Kguard
    check(2 * t_lo * Kguard ** 2 > 122 ** 2 * Jmax, "C must exceed 122")
    check(2 * t_hi * Kguard ** 2 < 123 ** 2 * Jmax, "C = 123 suffices")
    check(2 * t_lo * Kguard ** 2 > 26 ** 2 * Jmax, "(MAR)'s C = 26 fails")

    # ------------------------------------------------------------ F
    block("F: the (MAR) boundary noncentrality")
    x = (400 + 18 * ln2_lo) / 26
    lam_lo = 52 * x
    check(lam_lo > 824, "lambda > 824")
    check(lam_lo < 826, "lambda < 826")
    gap_lo = 36 * ln2_lo
    check(gap_lo > 24, "36 ln 2 > 24")
    check(gap_lo ** 2 < 2 * lam_lo, "gap below one sd of noncentral chi2")  # 36ln2 < sqrt(2 lambda)
    check(gap_lo ** 2 < 4 * 400 + 72 * ln2_hi, "squared form")
    lam_sketch = 3 * x
    check(lam_sketch < 100, "sketch KL noncentrality < 100")
    check(lam_sketch < 800, "sketch KL noncentrality far below 2 L")

    # ------------------------------------------------------------ G
    block("G: mutations")

    def mut_kappa():
        check(kappa(400) + 1 == Fraction(2689600000, 1241), "mutated kappa")

    must_fail(mut_kappa, "kappa pin")

    def mut_chi2():
        h = 400
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        pa = Fraction(19, 20)
        check((qa - pa) ** 2 / pa == Fraction(49, 9000000) * Fraction(1160, 19),
              "mutated chi2 (first term only)")

    must_fail(mut_chi2, "chi2 pin")

    def mut_kl():
        h = 400
        qa = Fraction(19, 20) - Fraction(14, 15) / h
        qb = Fraction(1, 60) + Fraction(14, 15) / h
        ka_hi = ln_bounds(qa / Fraction(19, 20))[1]
        kb_hi = ln_bounds(qb / Fraction(1, 60))[1]
        check(h * h * (qa * ka_hi + qb * kb_hi) < 2, "mutated KL bound")

    must_fail(mut_kl, "KL upper bound")

    def mut_ratio():
        h = 10 ** 7
        check(8 * t_lo * h * h / (9 * Jmax) < 1, "mutated ratio")

    must_fail(mut_ratio, "ratio pin")

    def mut_margin():
        L0 = 400
        check(Fraction(3, 2) * (L0 + 18 * ln2_lo) / 26 >= L0, "mutated margin")

    must_fail(mut_margin, "margin pin")

    def mut_printed():
        check(2 * Fraction(14, 15) ** 2 / Fraction(19, 20) >= 3, "mutated printed")

    must_fail(mut_printed, "printed chi2")

    if slow:
        block("S: slow monotonicity scan")
        prev = kappa(400)
        for h in range(401, 5001):
            cur = kappa(h)
            check(cur > prev, "kappa monotone at h=%d" % h)
            prev = cur

    expected = PINNED + (4600 if slow else 0)
    if CHECKS != expected:
        raise AssertionError("pinned check count (%d != %d)" % (CHECKS, expected))
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main("--slow" in sys.argv[1:])
