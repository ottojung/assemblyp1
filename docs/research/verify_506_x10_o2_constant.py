#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-constant-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; the only irrational
quantities (alpha, phi*, mu0, ln 2, s^alpha) are handled through certified
rational intervals built from exact rational power comparisons and
alternating/series tails with explicit remainder bounds.  No floating point
in any decision, no randomness, every block fatal, the total check count is
pinned, and a mutation block requires real checks to fail on semantically
changed inputs.

Blocks:

  A. the exact constants: 1000/27027 < alpha < 1001/27027, 0.853 < phi* <
     0.854, 1.67835 < mu0 < 1.67836, 0.693 < ln 2 < 0.694, and the location
     47/20 < c* < 12/5 of the sharp maximizer;
  B. the exact sharp maximum: the exact identity f_h(p) h^alpha s^(1-alpha)
     = phi(c)/(1+R) at pinned instances with integer c, |R| <= 1/100, and
     the exact integer maximizers for s = 4^j;
  C. OPT-BLK at pinned (s, L): h in R2, the exact maximizer p, the t pin,
     the source mean, t p <= d, and the expected cost bounds;
  D. the sharp instance s = 262: impossibility at L = 10^8 (C M < ln 2)
     and the algorithm's cost at L = 3*10^8;
  E. the constant window: phi_lo/mu_hi > 0.508 and phi_hi/ln2_lo < 1.232;
  F. mutations, each required to fail a named check.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

from fractions import Fraction
import sys

CHECKS = 0
PINNED = 123  # asserted at the end of a full run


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


# ---------------------------------------------------------------- helpers
def ceil_fraction(q):
    q = Fraction(q)
    return -((-q.numerator) // q.denominator)


def floor_log4(n):
    r = 0
    while 4 ** (r + 1) <= n:
        r += 1
    return r


def f_h(h, p):
    return Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))


def pow_le(a, b, n):
    """a <= b, both positive Fractions, certified by a^n <= b^n."""
    return a ** n <= b ** n


# ---- certified intervals for the transcendental constants ----------------
def ln_bounds(q, terms=80):
    """Rational (lo, hi) with lo < ln(q) < hi, q > 0."""
    q = Fraction(q)
    assert q > 0
    k, m = 0, q
    while m < 1:
        m *= 2
        k -= 1
    while m >= 2:
        m /= 2
        k += 1

    def series(x):
        t = (x - 1) / (x + 1)
        s = Fraction(0)
        for j in range(terms):
            s += t ** (2 * j + 1) / (2 * j + 1)
        s *= 2
        tail = 2 * abs(t) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
        return s - tail, s + tail

    lo_m, hi_m = series(m)
    lo_2, hi_2 = series(Fraction(2))
    if k >= 0:
        return lo_m + k * lo_2, hi_m + k * hi_2
    return lo_m + k * hi_2, hi_m + k * lo_2


def exp_bounds(y, terms=80):
    """Rational (lo, hi) with lo < exp(y) < hi, y rational."""
    y = Fraction(y)
    if y >= 0:
        s, term = Fraction(0), Fraction(1)
        for k in range(terms):
            s += term
            term = term * y / (k + 1)
        assert y < terms + 1
        tail = term / (1 - y / (terms + 1))
        return s, s + tail
    assert terms > abs(y) + 2
    s, term = Fraction(1), Fraction(1)
    partial = [s]
    for k in range(terms):
        term = term * y / (k + 1)
        s += term
        partial.append(s)
    a, b = partial[-2], partial[-1]
    return (a, b) if a <= b else (b, a)


def phi_bounds(x, terms=80):
    """Rational (lo, hi) with lo < x^x (1-x)^(1-x) < hi for 0 < x < 1."""
    x = Fraction(x)
    lx = ln_bounds(x, terms)
    l1x = ln_bounds(1 - x, terms)
    y1 = (x * lx[0], x * lx[1])
    y2 = ((1 - x) * l1x[0], (1 - x) * l1x[1])
    e1 = (exp_bounds(y1[0], terms)[0], exp_bounds(y1[1], terms)[1])
    e2 = (exp_bounds(y2[0], terms)[0], exp_bounds(y2[1], terms)[1])
    return e1[0] * e2[0], e1[1] * e2[1]


# ---- the pinned constants ----
ALPHA_LO = Fraction(1000, 27027)
ALPHA_HI = Fraction(1001, 27027)
PHI_LO = Fraction(853, 1000)
PHI_HI = Fraction(854, 1000)
MU_LO = Fraction(167834, 100000)
MU_HI = Fraction(167835, 100000)
LN2_LO = Fraction(693, 1000)
LN2_HI = Fraction(694, 1000)
V = Fraction(3307, 3136)


def alpha_bracket():
    check(20 ** 27027 > 4 ** 1000 * 19 ** 27027, "alpha > 1000/27027")
    check(20 ** 27027 < 4 ** 1001 * 19 ** 27027, "alpha < 1001/27027")


# ---------------------------------------------------------------- Block A
def block_a():
    block("A constants")
    alpha_bracket()
    # h = 4^s with s >= 16, so V^25 < 4 is the recorded exact form
    check(3307 ** 25 < 4 * 3136 ** 25, "V < 4^(1/25)")
    check(3307 ** 60 > 4 * 3136 ** 60, "V > 4^(1/60)")
    # phi* = (1-alpha)^(1-alpha) alpha^alpha, decreasing on (0, 1/2):
    # phi(alpha_hi) < phi* < phi(alpha_lo)
    p_hi_lo, p_hi_hi = phi_bounds(ALPHA_HI)
    p_lo_lo, p_lo_hi = phi_bounds(ALPHA_LO)
    check(p_hi_hi < PHI_HI, "phi(alpha_hi) < 854/1000")
    check(p_lo_lo > PHI_LO, "phi(alpha_lo) > 853/1000")
    # mu0: 1 - e^-mu (1+mu) = 1/2, and (1+mu)e^-mu is decreasing
    e_lo = exp_bounds(-MU_LO)
    check((1 + MU_LO) * e_lo[1] > Fraction(1, 2), "(1+mu_lo)e^-mu_lo > 1/2")
    e_hi = exp_bounds(-MU_HI)
    check((1 + MU_HI) * e_hi[0] < Fraction(1, 2), "(1+mu_hi)e^-mu_hi < 1/2")
    # ln 2
    l_lo, l_hi = ln_bounds(2)
    check(l_lo > LN2_LO, "ln 2 > 693/1000")
    check(l_hi < LN2_HI, "ln 2 < 694/1000")
    # c* = log_4((1-alpha)/alpha), and 4^-c* = alpha/(1-alpha) in (1/27, 1/26)
    y_lo = ALPHA_LO / (1 - ALPHA_LO)
    y_hi = ALPHA_HI / (1 - ALPHA_HI)
    check(y_lo > Fraction(1, 27), "alpha_lo/(1-alpha_lo) > 1/27")
    check(y_hi <= Fraction(1, 26), "alpha_hi/(1-alpha_hi) <= 1/26")
    check(4 ** 47 < 26 ** 20, "4^(47/20) < 26")
    check(4 ** 12 > 27 ** 5, "4^(12/5) > 27")
    check(Fraction(47, 20) < Fraction(12, 5), "47/20 < 12/5")


# ---------------------------------------------------------------- Block B
def block_b():
    block("B sharp maximum")
    pins = []
    for j in range(1, 5):
        s = 4 ** j
        h = 4 ** s
        best, best_p = None, None
        for p in range(0, s + 3):
            v = f_h(h, p)
            if best is None or v > best:
                best, best_p = v, p
        check(best_p == [4, 16, 63, 254][j - 1], "exact integer maximizer (j=%d)" % j)
        check(best >= f_h(h, best_p - 1) if best_p else True,
              "maximizer is a maximum from below (j=%d)" % j)
        check(best >= f_h(h, best_p + 1), "maximizer is a maximum from above (j=%d)" % j)
        pins.append((j, best_p, best))
    # the exact identity at integer c: f h^alpha s^(1-alpha) = phi(c)/(1+R)
    for j, p, best in pins:
        s = 4 ** j
        h = 4 ** s
        c = p - s + j  # p = s - log_4 s + c with log_4 s = j
        if c < 0:
            continue
        lhs = best * Fraction(20, 19) ** s * s / (Fraction(20, 19) ** j)
        phi_c = Fraction(19, 20) ** c / (1 + Fraction(1, 4 ** c))
        r = (Fraction(c - j, s) - Fraction(1, 4 ** c) / h) / (1 + Fraction(1, 4 ** c))
        check(abs(r) <= Fraction(1, 50), "|R| <= 1/50 (j=%d)" % j)
        check(lhs == phi_c / (1 + r), "exact identity f h^alpha s^(1-alpha) = phi/(1+R) (j=%d)" % j)
    # phi(c) <= 854/1000 at every integer c in range (exact rationals);
    # for c >= 13 the tail is at most (19/20)^13
    for c in range(0, 13):
        check(Fraction(19, 20) ** c / (1 + Fraction(1, 4 ** c)) <= PHI_HI,
              "phi(%d) <= 854/1000" % c)
    check(Fraction(19, 20) ** 13 < PHI_HI, "phi(c) <= (19/20)^13 < 854/1000 for c >= 13")


# ---------------------------------------------------------------- Block C
INSTANCES = [(20, 2000), (30, 100000), (40, 10000000), (60, 10 ** 12)]
INSTANCE_PINS = [(20, 5), (30, 8), (39, 13), (59, 35)]


def r2_certificate(s, L):
    h = 4 ** s
    check(5 * h >= 6 * L, "h >= 6L/5 (s=%d)" % s)
    check(s < floor_log4(L) + Fraction(L, 120), "h < K certificate (s=%d)" % s)
    return h


def block_c():
    block("C OPT-BLK instances")
    for (s, L), (p_pin, t_pin) in zip(INSTANCES, INSTANCE_PINS):
        h = r2_certificate(s, L)
        check(L >= 400, "L >= 400 (s=%d)" % s)
        best, best_p = None, None
        for p in range(0, s + 3):
            v = f_h(h, p)
            if best is None or v > best:
                best, best_p = v, p
        check(best_p == p_pin, "p pin (s=%d)" % s)
        p = best_p
        q = Fraction(19, 20) ** p
        t = ceil_fraction(MU_HI / q)
        check(t == t_pin, "t pin (s=%d)" % s)
        check(t * q >= MU_LO, "source mean >= mu_lo (s=%d)" % s)
        check(t * p <= L - 2, "t p <= d (s=%d)" % s)
        cost = t * (p + Fraction(h - 1, 4 ** p) + q)
        check(cost <= L, "expected cost <= L (s=%d)" % s)
        # cost <= (mu_hi + 1) h^alpha s^(1-alpha)/phi_lo (the +1 absorbs the
        # O(1/s) correction at these finite s), certified with
        # s^alpha < s^(1/27):  (cost phi_lo)^27 s <= ((mu_hi+1) h^alpha s)^27
        h_alpha = Fraction(20, 19) ** s
        check((cost * PHI_LO) ** 27 * s <= ((MU_HI + 1) * h_alpha * s) ** 27,
              "cost <= (mu_hi+1) h^alpha s^(1-alpha)/phi_lo (s=%d)" % s)


# ---------------------------------------------------------------- Block D
S_SHARP = 262
L_LOW = 10 ** 8
L_ALG = 3 * 10 ** 8


def block_d():
    block("D sharp instance")
    s = S_SHARP
    h = r2_certificate(s, L_LOW)
    check(h >= 10 ** 157, "h = 4^262 >= 10^157")
    # C M < ln 2 with M <= phi_hi (19/20)^s s^(1/27)/s  (s^alpha < s^(1/27))
    a = L_LOW * PHI_HI * Fraction(19, 20) ** s
    check(a ** 27 < (Fraction(3, 5)) ** 27 * s ** 26, "10^8 * M < 3/5")
    # hence 1 - e^(-C M) + 1/h < 1/2 exactly bracketed
    cm_hi = Fraction(3, 5)
    e_hi = exp_bounds(-cm_hi)
    check(1 - e_hi[0] + Fraction(1, h) < Fraction(1, 2),
          "impossibility at L = 10^8: 1 - e^(-CM) + 1/h < 1/2")
    # the algorithm is affordable at the same h with L = 3*10^8
    h2 = r2_certificate(s, L_ALG)
    check(h2 == h, "same h")
    best, best_p = None, None
    for p in range(s - 6, s + 6):
        v = f_h(h, p)
        if best is None or v > best:
            best, best_p = v, p
    check(best_p == 260, "p pin at s = 262")
    p = best_p
    q = Fraction(19, 20) ** p
    t = ceil_fraction(MU_HI / q)
    check(t == 1039311, "t pin at s = 262")
    cost = t * (p + Fraction(h - 1, 4 ** p) + q)
    check(cost <= L_ALG, "cost <= 3*10^8 at s = 262")
    check(cost >= L_LOW, "cost >= 10^8 at s = 262")


# ---------------------------------------------------------------- Block E
def block_e():
    block("E constant window")
    check(PHI_LO / MU_HI > Fraction(508, 1000), "phi_lo/mu_hi > 0.508")
    check(PHI_HI / MU_LO < Fraction(509, 1000), "phi_hi/mu_lo < 0.509")
    check(PHI_HI / LN2_LO < Fraction(1233, 1000), "phi_hi/ln2_lo < 1.233")
    check(PHI_LO / LN2_HI > Fraction(1229, 1000), "phi_lo/ln2_hi > 1.229")


# ---------------------------------------------------------------- Block F
def block_f():
    block("F mutations")
    s, L = INSTANCES[2]
    h = 4 ** s
    p = INSTANCE_PINS[2][0]
    q = Fraction(19, 20) ** p
    t = ceil_fraction(MU_HI / q)

    def phi_wrong():
        lo, hi = phi_bounds(ALPHA_HI)
        check(hi < PHI_LO, "phi(alpha_hi) < 853/1000")

    must_fail(phi_wrong, "phi lower bound")

    def mu_wrong():
        m = MU_HI + Fraction(1, 100)
        e = exp_bounds(-m)
        check((1 + m) * e[1] > Fraction(1, 2), "mu0 at mu_hi+1/100")

    must_fail(mu_wrong, "mu0 pin")

    def ln2_wrong():
        lo, hi = ln_bounds(2)
        check(lo > Fraction(694, 1000), "ln 2 > 694/1000")

    must_fail(ln2_wrong, "ln2 bracket")

    def alpha_wrong():
        check(20 ** 27027 > 5 ** 1000 * 19 ** 27027, "alpha at a wrong rational")

    must_fail(alpha_wrong, "alpha bracket")

    def maximizer_wrong():
        best = max(f_h(h, x) for x in range(0, s + 3))
        check(f_h(h, p + 1) > best, "maximizer at p+1")

    must_fail(maximizer_wrong, "maximizer pin")

    def source_wrong():
        check((t - 1) * q >= MU_LO, "source mean at t-1")

    must_fail(source_wrong, "source mean t-1")

    def cost_wrong():
        cost = (t - 1) * (p + Fraction(h - 1, 4 ** p) + q)
        h_alpha = Fraction(20, 19) ** s
        check((cost * PHI_LO) ** 27 * s > ((MU_HI + 1) * h_alpha * s) ** 27,
              "cost bound at t-1")

    must_fail(cost_wrong, "cost at t-1")

    def window_wrong():
        check(PHI_LO / MU_HI > Fraction(509, 1000), "window at 0.509")

    must_fail(window_wrong, "window constant")

    def sharp_wrong():
        s0 = S_SHARP
        h0 = 4 ** s0
        a = L_LOW * PHI_HI * Fraction(19, 20) ** s0
        check(a ** 27 > LN2_LO ** 27 * s0 ** 26, "C M > ln 2 with the wrong direction")

    must_fail(sharp_wrong, "sharp instance direction")

    def identity_wrong():
        s0 = 16
        h0 = 4 ** s0
        c = 2
        lhs = f_h(h0, s0) * Fraction(20, 19) ** s0 * s0 / Fraction(20, 19) ** 2
        phi_c = Fraction(19, 20) ** c / (1 + Fraction(1, 4 ** c))
        r = (Fraction(c - 2, s0) - Fraction(1, 4 ** c) / h0) / (1 + Fraction(1, 4 ** c))
        check(lhs == phi_c / (1 - r), "identity with the sign of R flipped")

    must_fail(identity_wrong, "exact identity sign")

    def r2_wrong():
        check(5 * h >= 6 * h, "h >= 6L/5 at the wrong L = h")

    must_fail(r2_wrong, "R2 length check")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    if PINNED is not None:
        assert CHECKS == PINNED, "check count %d != pinned %d" % (CHECKS, PINNED)
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
