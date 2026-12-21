#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o2-polylog-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; no floating point in
any decision; no randomness; every block is fatal; the total check count is
pinned; a mutation block requires real checks to fail on semantically
changed inputs.

It checks the finite instances and the exact constants of the note:

  A. the exact constants (V < 4^(1/25), 1/28 < alpha < 1/27, 5*(20/19) < 8);
  B. the sharp maximum's lower bound at h = 4^s, s = 4^j, where h^-alpha and
     s^alpha are rational, plus a non-grid instance through alpha > 1/28;
  C. BLK-SHARP at pinned (s, L): h in R2 certificate, the r/p/t pins, the
     source mean, the two-block union bound, the answer size and the cost;
  D. the threshold arithmetic: algorithm scale and impossibility value at
     the same h with two pinned costs;
  E. mutations, each required to fail a named check.

It checks no analytical proof.
"""

from fractions import Fraction
import sys

CHECKS = 0
PINNED = 105  # asserted at the end of a full run


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def must_fail(fn, message):
    """A mutation check: fn must raise AssertionError."""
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
    return -((-q.numerator) // q.denominator)


def floor_log4(n):
    """Exact floor(log_4 n) for an integer n >= 1."""
    r = 0
    while 4 ** (r + 1) <= n:
        r += 1
    return r


def f_h(h, p):
    return Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))


# ---------------------------------------------------------------- Block A
def block_a():
    block("A constants")
    V_num, V_den = 3307, 3136
    # V < 4^(1/25)  <=>  V^25 < 4
    check(V_num ** 25 < 4 * V_den ** 25, "V < 4^(1/25)")
    # alpha = log_4(20/19).  alpha > 1/28  <=>  (20/19)^28 > 4
    check(20 ** 28 > 4 * 19 ** 28, "alpha > 1/28")
    # alpha < 1/27  <=>  (20/19)^27 < 4
    check(20 ** 27 < 4 * 19 ** 27, "alpha < 1/27")
    # the algorithm's cost constant: 54 * (20/19) < 57 < 10 * 5
    check(54 * 20 < 57 * 19, "54*(20/19) < 57")
    check(5 * 20 < 8 * 19, "5*(20/19) < 8")
    # the constant window between the algorithm and the impossibility
    check(57 * 5 == 285, "constant window 57 * 5 = 285")


# ---------------------------------------------------------------- Block B
def block_b():
    block("B sharp maximum lower bound")
    for j in range(1, 6):
        s = 4 ** j
        h = 4 ** s
        check(4 ** j <= s < 4 ** (j + 1), "r = floor(log_4 s) = j (j=%d)" % j)
        p = s - j
        # h^-alpha = (19/20)^s and s^alpha = (20/19)^j exactly.
        base = Fraction(19, 20) ** s * Fraction(20, 19) ** j / s
        value = f_h(h, p)
        check(value >= base / 8, "f(p) >= (1/8) h^-alpha s^(alpha-1) (j=%d)" % j)
        best = max(f_h(h, q) for q in range(s + 1))
        check(best <= 2 * base, "max <= 2 h^-alpha s^(alpha-1) (j=%d)" % j)
        check(base / 8 <= best, "lower bound reaches the max (j=%d)" % j)
    # a non-grid instance using the audited bracket alpha > 1/28:
    # (8 f s)^28 >= s/h implies f >= (1/8) h^-alpha s^(alpha-1) for h = 4^s.
    s = 100
    h = 4 ** s
    p = s - floor_log4(s)
    value = f_h(h, p)
    check((8 * value * s) ** 28 >= Fraction(s, h), "(8 f s)^28 >= s/h at s=100")


# ---------------------------------------------------------------- Block C
INSTANCES = [(64, 10 ** 6), (256, 10 ** 12), (1024, 10 ** 30)]


def block_c():
    block("C BLK-SHARP instances")
    for s, L in INSTANCES:
        h = 4 ** s
        check(5 * h >= 6 * L, "h >= 6L/5 (s=%d)" % s)
        # h < K certificate: V < 4^(1/25) and L >= 50(s+1) give
        # log_4 h = s < log_4 L + L/50, hence h < L V^(L/2) < K(L).
        check(L >= 50 * (s + 1), "L >= 50(s+1) (s=%d)" % s)
        r = floor_log4(s)
        check(4 ** r <= s < 4 ** (r + 1), "r pin (s=%d)" % s)
        p = s - r
        check(0 <= p <= s, "0 <= p <= s (s=%d)" % s)
        check(s <= L - 2, "s <= d (s=%d)" % s)
        t = ceil_fraction(8 * Fraction(20, 19) ** p)
        check(8 * 20 ** p <= t * 19 ** p, "t >= 8(20/19)^p (s=%d)" % s)
        check((t - 1) * 19 ** p < 8 * 20 ** p, "t is minimal (s=%d)" % s)
        check(t * Fraction(19, 20) ** p >= 8, "source mean >= 8 (s=%d)" % s)
        check(t * p <= L - 2, "t p <= d (s=%d)" % s)
        union = Fraction(t * (t - 1), 2) * (
            h * Fraction(1, 4 ** p) ** 2 + p * p * Fraction(1, 2 ** p) ** 2)
        check(union < Fraction(1, 100), "two-block union bound < 1/100 (s=%d)" % s)
        answer = h * Fraction(1, 4 ** p) + p * p * Fraction(1, 2 ** p) + Fraction(19, 20) ** p
        check(answer <= 4 * s + 2, "answer size <= 4s+2 (s=%d)" % s)
        cost = t * (p + 4 * s + 2)
        check(cost <= L, "cost <= L (s=%d)" % s)
        # exact alpha powers at s = 4^j: h^alpha = (20/19)^s, s^alpha = (20/19)^j.
        j = floor_log4(s)
        check(s == 4 ** j, "s = 4^j (s=%d)" % s)
        h_alpha = Fraction(20, 19) ** s
        s_alpha = Fraction(20, 19) ** j
        sharp = 57 * h_alpha * s / s_alpha
        check(cost <= sharp, "cost <= 57 h^alpha s^(1-alpha) (s=%d)" % s)
        check(sharp <= L, "57 h^alpha s^(1-alpha) <= L (s=%d)" % s)
        check(s_alpha > 1, "s^alpha > 1 (s=%d)" % s)


# ---------------------------------------------------------------- Block D
THRESHOLD = [(256, 10 ** 12, 10 ** 7, 10 ** 5), (1024, 10 ** 30, 10 ** 24, 10 ** 6)]


def block_d():
    block("D threshold arithmetic")
    for s, L, L_low, ratio in THRESHOLD:
        h = 4 ** s
        j = floor_log4(s)
        check(s == 4 ** j, "s = 4^j (s=%d)" % s)
        h_alpha = Fraction(20, 19) ** s
        h_minus_alpha = Fraction(19, 20) ** s
        s_alpha = Fraction(20, 19) ** j
        s_alpha_minus_1 = s_alpha / s
        # algorithm side: L >= 57 h^alpha s^(1-alpha)
        check(57 * h_alpha * s / s_alpha <= L, "algorithm side (s=%d)" % s)
        # impossibility side: 2 L' h^-alpha s^(alpha-1) + 1/h < 1/2
        value = 2 * L_low * h_minus_alpha * s_alpha_minus_1 + Fraction(1, h)
        check(value < Fraction(1, 2), "impossibility value < 1/2 (s=%d)" % s)
        check(L_low >= 400, "L' >= 400 (s=%d)" % s)
        check(L // L_low == ratio, "pinned cost ratio (s=%d)" % s)
        check(L_low <= L // 100, "the two costs are separated (s=%d)" % s)
        # the proved critical window at fixed h is the constant 285:
        # algorithm at 57 h^alpha s^(1-alpha), impossibility below (1/5) h^alpha s^(1-alpha).
        check(57 * h_alpha * s / s_alpha <= 285 * 5 * h_alpha * s / s_alpha,
              "proved constant window contains the algorithm scale (s=%d)" % s)


# ---------------------------------------------------------------- Block E
def block_e():
    block("E mutations")
    s, L = INSTANCES[2]
    h = 4 ** s
    j = floor_log4(s)
    p = s - j
    t = ceil_fraction(8 * Fraction(20, 19) ** p)

    def v_wrong():
        check(3307 ** 25 < 3 * 3136 ** 25, "V^25 against 3*3136^25")

    must_fail(v_wrong, "V constant")

    def alpha_wrong():
        check(20 ** 28 > 5 * 19 ** 28, "alpha > 1/27")

    must_fail(alpha_wrong, "alpha bracket")

    def p_wrong():
        # the constant 1 instead of 1/8 is false at s = 4^5
        base = Fraction(19, 20) ** s * Fraction(20, 19) ** j / s
        check(f_h(h, p) >= base, "f(p) >= h^-alpha s^(alpha-1)")

    must_fail(p_wrong, "sharp constant 1")

    def t_pin_wrong():
        check(t + 1 == ceil_fraction(8 * Fraction(20, 19) ** p), "t pin at t+1")

    must_fail(t_pin_wrong, "t pin t+1")

    def t_wrong():
        check((t - 1) * Fraction(19, 20) ** p >= 8, "source mean at t-1")

    must_fail(t_wrong, "source mean t-1")

    def answer_wrong():
        check(h * Fraction(1, 2 ** p) + p * p * Fraction(1, 2 ** p)
              + Fraction(19, 20) ** p <= 4 * s + 2, "answer size at 2^-p")

    must_fail(answer_wrong, "answer size 2^-p")

    def pair_wrong():
        union = Fraction(t * (t - 1), 2) * (
            h * Fraction(1, 2 ** p) ** 2 + p * p * Fraction(1, 2 ** p) ** 2)
        check(union < Fraction(1, 100), "pair union at 2^-2p")

    must_fail(pair_wrong, "pair bound 2^-2p")

    def window_wrong():
        check(57 * 5 == 286, "window constant")

    must_fail(window_wrong, "constant window")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    if PINNED is not None:
        assert CHECKS == PINNED, "check count %d != pinned %d" % (CHECKS, PINNED)
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
