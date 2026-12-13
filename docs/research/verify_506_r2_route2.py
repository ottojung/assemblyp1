#!/usr/bin/env python3
"""Exact finite checks for r2-route2-506.md.

Standard library only.  Every decision is made with int or
fractions.Fraction; no floating point is used.  No randomness.

Blocks:
  [A] the overlapping-block defect, the one-mismatch counterexample, and
      (19/20)^(L-D1) < 2^(-L/20);
  [B] (19/20)^(L-tau) < 2^(-L/20);
  [C] the barrier arithmetic at L = 400, the contradiction a < 1-p0,
      the corrected operator bound 1/(a+hq) > 10^5 and the variance
      ratio (which exceeds Delta but not 1000 Delta);
  [D] the exact-read kernel, the cross-term bounds, and the sample
      ratios for the rigorous constant 2 and the sufficient constant 144;
  [E] the bounded-support distance formula against brute force, the
      work inclusion, the c = 7 inclusion, and the L = 2 failure of the
      imported 6L+1 lemma.

These are finite instances and exact rational comparisons only; the
universal statements are the arguments in the note.
"""

from fractions import Fraction
from itertools import product
from math import comb

CHECKS = 0


def check(condition, label):
    global CHECKS
    assert condition, label
    CHECKS += 1


def hamming(s, t):
    assert len(s) == len(t)
    return sum(1 for a, b in zip(s, t) if a != b)


# ---------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------

def r2_constants(L):
    # D1 = floor((tau-1)/2) with tau = 8L/25 - 1 (the definitions of the
    # audited notes; exact rational arithmetic for the floor).
    tau = Fraction(8 * L, 25) - 1
    D1 = (tau - 1).numerator // (2 * (tau - 1).denominator)
    D3 = D1 - 2
    return tau, D1, D3


def q_exact(L, D1):
    """q = P(Bin(L,1/20) >= ceil(tau-2-D1)), as an exact Fraction."""
    tau = Fraction(8 * L, 25) - 1
    threshold = tau - 2 - D1
    k = -((-threshold.numerator) // threshold.denominator)  # ceil
    num = sum(comb(L, j) * 19 ** (L - j) for j in range(k, L + 1))
    return Fraction(num, 20 ** L)


def bin_tail(L, k):
    """P(Bin(L,1/20) >= k), exactly."""
    return Fraction(sum(comb(L, j) * 19 ** (L - j) for j in range(k, L + 1)),
                    20 ** L)


# ---------------------------------------------------------------------
# [A] overlapping-block defect
# ---------------------------------------------------------------------

def block_a():
    for L in (400, 401, 1000):
        tau, D1, D3 = r2_constants(L)
        check(D1 + 1 >= 1, f"A: D1({L})")
        # position D1 lies in every block [j, j+L-D1)
        for j in range(D1 + 1):
            check(j <= D1 < j + L - D1, f"A: common position L={L} j={j}")
        # one mismatch at D1 defeats every block
        w = "A" * L
        Y = "A" * D1 + "C" + "A" * (L - D1 - 1)
        check(hamming(Y, w) == 1, f"A: one mismatch L={L}")
        for j in range(D1 + 1):
            check(Y[j:j + L - D1] != w[j:j + L - D1],
                  f"A: no clean block L={L} j={j}")
        # (19/20)^(L-D1) < 2^(-L/20), raised to the 20th power
        k = L - D1
        check(19 ** (20 * k) * 2 ** L < 20 ** (20 * k),
              f"A: block exponent L={L}")


# ---------------------------------------------------------------------
# [B] the barrier exponent
# ---------------------------------------------------------------------

def block_b():
    for L in (400, 401, 1000):
        # L - tau = (17L+25)/25.  Raise both sides of the comparison to
        # the 100th power: (19/20)^(4(17L+25)) < 2^(-5L).
        m = 4 * (17 * L + 25)
        check(19 ** m * 2 ** (5 * L) < 20 ** m,
              f"B: (19/20)^(L-tau) < 2^(-L/20) L={L}")


# ---------------------------------------------------------------------
# [C] barrier arithmetic and the mass ratio
# ---------------------------------------------------------------------

def block_c():
    L = 400
    tau, D1, D3 = r2_constants(L)
    check((tau, D1, D3) == (127, 63, 61), "C: constants at 400")
    a = Fraction(3 * (D1 + 1) * 19 ** (L - D1), 20 ** (L - D1))
    check(a < Fraction(6, 10 ** 6), "C: a < 6e-6")
    q = q_exact(L, D1)
    check(a > q, "C: a > q")
    p0 = bin_tail(L, D3 + 1)
    # the two diagonal bounds are contradictory: A_GG <= a < 1-p0
    check(a < 1 - p0, "C: a < 1-p0")
    hq = Fraction(1, 2 ** (L // 20))
    h = 480
    check(h * q <= hq, "C: h q <= 2^-L/20")
    # the corrected operator bound: 1/(a+hq) > 10^5
    check((a + hq) * 10 ** 5 < 1, "C: 1/(a+hq) > 1e5")
    B = h
    n = Fraction(30000 * h ** 4 * 3, L)
    # the variance lower bound exceeds Delta, but not 1000 Delta
    sd_ratio = 4 * h * B * B / (a * n)
    check(sd_ratio > 1, "C: sd lower bound exceeds Delta")
    check(sd_ratio < 1000 ** 2, "C: sd lower bound does not reach 1000 Delta")
    check(Fraction(6) < sd_ratio < Fraction(7), "C: sd ratio ~ 2.5")
    # the diagonal perturbation is small: 3 h q < D_min = (19/20)^L
    check(3 * h * q < Fraction(19 ** L, 20 ** L), "C: hq/D_min < 1/3")
    # the read's own block-match probability is the union bound value
    check(a == 3 * (D1 + 1) * Fraction(19, 20) ** (L - D1), "C: a definition")


# ---------------------------------------------------------------------
# [D] exact-read counting
# ---------------------------------------------------------------------

def block_d():
    # kernel identity (19/20)^(L-d) (1/60)^d = (19/20)^L (1/57)^d
    for L in range(1, 30):
        for d in range(L + 1):
            lhs = Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d
            rhs = Fraction(19, 20) ** L * Fraction(1, 57) ** d
            check(lhs == rhs, f"D: kernel identity L={L} d={d}")

    # channel normalisation: for one source window the read law sums to 1
    alphabet = "ACGT"
    for L in (1, 2, 3):
        for w in ("A" * L, "ACG"[:L]):
            total = Fraction(0)
            for Y in map("".join, product(alphabet, repeat=L)):
                prob = Fraction(1)
                for p in range(L):
                    prob *= Fraction(19, 20) if Y[p] == w[p] else Fraction(1, 60)
                total += prob
            check(total == 1, f"D: channel normalisation L={L} w={w}")

    tau, D1, D3 = r2_constants(400)
    # (1/57)^tau < 2^-300
    check(57 ** int(tau) > 2 ** 300, "D: (1/57)^tau < 2^-300")
    # (1/57)^tau / a < 1, i.e. 57^tau 19^L > 20^L
    check(57 ** int(tau) * 19 ** 400 > 20 ** 400, "D: cross term below a")
    # Kguard(400) (1/57)^tau < 1 (the variance step needs 20 Kguard ...)
    Kguard = 400 * 2 ** ((400 + 24) // 25) + 400
    check(57 ** int(tau) > 20 * Kguard, "D: 20 Kguard times cross term below one")
    # sample ratio against the X5 lower bound at L=400, t=3,
    # Kguard = 26214800, c_B = 1/52500:  the rigorous constant is 2 and
    # the sufficient condition uses 144.
    L = 400
    t = 3
    Kguard = L * 2 ** ((L + 24) // 25) + L
    check(Kguard == 26214800, "D: Kguard(400)")
    check(2 * L * 52500 * 20 ** L > 2 ** 20 * t * Kguard * 19 ** L,
          "D: rigorous two-point sample ratio over X5 > 2^20")
    check(144 * L * 52500 * 20 ** L > 2 ** 20 * t * Kguard * 19 ** L,
          "D: sufficient 144 sample ratio over X5 > 2^20")
    check(36 * 8 == 288, "D: the eta=1/8 sufficient constant is 288")


# ---------------------------------------------------------------------
# [E] the bounded-support distance formula
# ---------------------------------------------------------------------

def distance_formula(Y, w, w0):
    d0 = hamming(Y, w0)
    dset = [Y[p] != w0[p] for p in range(len(Y))]
    E = [p for p in range(len(Y)) if w[p] != w0[p]]
    value = d0
    for p in E:
        value += -1 if dset[p] else 1
        if dset[p] and Y[p] != w[p]:
            value += 1
    return value


def block_e():
    for L, alphabet in ((6, "AC"), (4, "ACG")):
        words = list(map("".join, product(alphabet, repeat=L)))
        for w0 in words:
            for w in words:
                for Y in words:
                    check(distance_formula(Y, w, w0) == hamming(Y, w),
                          f"E: distance formula L={L} w0={w0} w={w} Y={Y}")
    # work inclusion at H = 6L+1 windows, L = 400, n = 1575000000 * 3 * L^3
    L = 400
    H = 6 * L + 1
    n = 1575000000 * 3 * L ** 3
    check(H * H * L + H ** 3 <= n * L, "E: work inclusion")
    # the R2_d2 inclusion needs c = 7, not c = 6
    check(6 * L + 1 > 6 * L, "E: c=6 does not cover 6L+1")
    check(6 * L + 1 <= 7 * L, "E: c=7 covers 6L+1")
    # the imported 6L+1 lemma is false at L = 2: all 16 words of length
    # two over a four-letter alphabet are pairwise within distance two
    words = list(map("".join, product("ACGT", repeat=2)))
    check(len(words) == 16, "E: 16 words at L=2")
    check(all(hamming(x, y) <= 2 for x in words for y in words),
          "E: L=2 words have diameter 2")
    check(16 > 6 * 2 + 1, "E: the 6L+1 lemma fails at L=2")
    # corrected count for L >= 3 (audit Sec. 5.3): a single 2-set gives
    # at most 16 words, a star at most 3L+1
    for L3 in range(3, 100):
        check(16 <= 6 * L3 + 1, f"E: single 2-set count L={L3}")
        check(3 * L3 + 1 <= 6 * L3 + 1, f"E: star count L={L3}")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    print(f"verify_506_r2_route2: {CHECKS} exact checks passed")


if __name__ == "__main__":
    main()
