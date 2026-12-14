#!/usr/bin/env python3
"""Exact finite checks for x10-r1-sound-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Finite
instances are evidence for the listed instances only.
"""

from fractions import Fraction
from math import ceil, floor


CHECKS = 0


def ok(condition, label):
    global CHECKS
    if not condition:
        raise AssertionError("FAILED: " + label)
    CHECKS += 1


def ln2_bracket():
    """Certified 69/100 < ln 2 < 7/10 by the atanh(1/3) series."""
    # ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^(2k+1)/(2k+1).
    def partial(n):
        return 2 * sum(Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
                       for k in range(n))

    def tail(n):
        # positive terms, decreasing; geometric majorant
        first = Fraction(1, 3) ** (2 * n + 1) / (2 * n + 1)
        return 2 * first / (1 - Fraction(1, 9))

    low = partial(8)
    high = low + tail(8)
    ok(low > Fraction(69, 100), "ln 2 > 69/100")
    ok(high < Fraction(7, 10), "ln 2 < 7/10")


def e_bracket():
    """Certified 5/2 < e < 68/25 from the exponential series."""
    def partial(n):
        total = Fraction(0)
        fact = 1
        for k in range(n + 1):
            if k > 0:
                fact *= k
            total += Fraction(1, fact)
        return total, fact

    low, _ = partial(8)
    high_partial, fact = partial(10)
    # tail after k=10: sum_{k>10} 1/k! <= (1/10!)*(1/11)/(1-1/11)
    high = high_partial + Fraction(1, fact) * Fraction(1, 11) / (1 - Fraction(1, 11))
    ok(low > Fraction(5, 2), "e > 5/2")
    ok(high < Fraction(68, 25), "e < 68/25")


def main():
    y0 = Fraction(1, 60)
    x0 = Fraction(19, 20)
    d0 = x0 - y0
    Delta = Fraction(98, 135)

    # [A] channel constants
    ok(d0 == Fraction(14, 15), "d0 = 14/15")
    ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135), "gap at b_max = 1")
    ok(d0 ** 3 - 12 * y0 * d0 ** 2 == Fraction(2156, 3375), "gap at b_max >= 2")
    ok(Fraction(2156, 3375) >= Fraction(3, 5), "2156/3375 >= 3/5")
    ok(Fraction(98, 135) >= Fraction(3, 5), "98/135 >= 3/5")
    ok(Delta ** 2 == Fraction(9604, 18225), "Delta^2")
    ok(6 * y0 * d0 ** 2 + d0 ** 3 == Fraction(3038, 3375), "signal upper endpoint")
    ok(4 * 500 == 2000, "sd triangle: (2 sqrt(500L))^2 = 2000L")

    # [B] certified brackets
    ln2_bracket()
    e_bracket()
    # e^8 < (68/25)^8 < 5000 hence 8 < ln 5000
    ok(Fraction(68, 25) ** 8 < 5000, "(68/25)^8 < 5000, so ln 5000 > 8")

    # [C] exact Bernstein coefficients
    gap_coeff = Fraction(9, 25) / (2 * (2000 + Fraction(2, 5)))
    ok(gap_coeff == Fraction(3, 33340), "gap Bernstein coefficient")
    ref_coeff = Delta ** 2 / (2 * (2000 + 2 * Delta / 3))
    ok(ref_coeff == Fraction(2401, 18229410), "refinement Bernstein coefficient")

    # [D] at C_s = 10^7
    cs = 10 ** 7
    gap_rate = gap_coeff * cs
    ref_rate = ref_coeff * cs
    ok(gap_rate >= 899, "gap rate >= 899")
    ok(ref_rate >= 1317, "refinement rate >= 1317")

    # [E] exponential domination at the worst point u = 3, lnL = 69/100
    def dominates(rate, u, s):
        # rate*(u+s) >= (u+4)*ln2 + ln4 + lnL, with ln2 < 7/10
        return rate * (u + s) - Fraction(7, 10) * (u + 4) - 2 * Fraction(7, 10) - s > 0

    ok(dominates(899, 3, Fraction(69, 100)), "899 domination")
    ok(dominates(1317, 3, Fraction(69, 100)), "1317 domination")

    # [F] peak domination: (6/235)*10^7 (u+lnL) >= ln 4000 + (u+4) ln 2
    peak_rate = Fraction(6, 235) * cs
    ok(peak_rate == Fraction(12000000, 47), "peak rate")
    ok(peak_rate * (3 + Fraction(69, 100)) >= 3999 + Fraction(7, 10) * 7,
       "peak exponent dominates ln 4000 + 7 ln 2")

    # [G] gate
    ok(Fraction(4, 3) * 10 ** 15 <= 2 * 10 ** 15, "(4/3)*10^15 <= 2*10^15")
    ok(2 ** 203 >= 10 ** 15, "2^203 >= 10^15")
    # n0 <= (4/3) C_s L(u+lnL) <= 2*10^15 b^2 N* under N* >= 1e-8 L(u+lnL):
    # the scale inequality is (4/3)*10^7 <= 2*10^15 * 10^-8.
    ok(Fraction(4, 3) * 10 ** 7 <= 2 * 10 ** 15 * Fraction(1, 10 ** 8),
       "gate scale (4/3)*10^7 <= 2*10^7")

    # [H] branch failure sums
    ok(Fraction(1, 16) + Fraction(1, 16) + Fraction(5, 8) == Fraction(3, 4),
       "branch failure 3/4")
    ok(Fraction(3, 4) <= 1, "branch failure <= 1")
    ok(Fraction(1, 8) + Fraction(1, 4) == Fraction(3, 8), "CHI soundness total")
    ok(Fraction(3, 8) <= 1, "CHI soundness total <= 1")
    ok(125 * 2 ** 203 == 5 ** 3 * 2 ** 203, "125*2^203 = 5^3*2^203")

    # [I] the length gate on exact small instances
    def length_gate(g_len, L):
        return g_len == L

    ok(length_gate(5, 4) is False, "length gate rejects |g|=5 at L=4")
    ok(length_gate(4, 4) is True, "length gate keeps |g|=4 at L=4")
    # a rotation preserves length: instance
    g = "AAAC"
    ok(len(g[2:] + g[:2]) == len(g), "rotation preserves length")

    # [J] partition facts on exact instances
    ok_all = True
    for L in range(3, 60):
        for b in range(1, 12):
            M = ceil((L - 2) / b)
            b_max = ceil((L - 2) / M)
            b_min = floor((L - 2) / M)
            ok_all = (ok_all and M >= 1 and b_max <= b and min(b, L - 2) <= L
                      and M - 1 <= L and (b_max < 2 or 2 * b_min >= b_max))
    ok(ok_all, "partition facts on L = 3..59, b = 1..11")

    print("OK: all x10-r1-sound checks passed (%d checks)" % CHECKS)


if __name__ == "__main__":
    main()
