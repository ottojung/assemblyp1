#!/usr/bin/env python3
"""Exact finite checks for r2-route2-506.md.

Standard library only.  Every decision is made with int or
fractions.Fraction; no floating point is used.  No randomness.

Blocks:
  [A] the overlapping-block defect, the one-mismatch counterexample, and
      (19/20)^(L-D1) < 2^(-L/20);
  [B] (19/20)^(L-tau) < 2^(-L/20);
  [C] the barrier arithmetic at L = 400 and the mass-ratio comparison;
  [D] the exact-read kernel, the cross-term bounds and the sample ratio;
  [E] the bounded-support distance formula against brute force and the
      work inclusion.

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
    h = 480
    B = h
    n = Fraction(30000 * h ** 4 * 3, L)
    ratio_sq = 4 * h * h * B * B / (a * a * n)
    check(ratio_sq > 1000 ** 2, "C: mass ratio > 1000^2")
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
    # Kguard(400) (1/57)^tau < 1
    Kguard = 400 * 2 ** ((400 + 24) // 25) + 400
    check(57 ** int(tau) > Kguard, "D: Kguard times cross term below one")
    # sample ratio against the X5 lower bound at L=400, t=3,
    # Kguard = 26214800, c_B = 1/52500:  ratio > 2^20
    L = 400
    t = 3
    Kguard = L * 2 ** ((L + 24) // 25) + L
    check(Kguard == 26214800, "D: Kguard(400)")
    check(144 * L * 52500 * 20 ** L > 2 ** 20 * t * Kguard * 19 ** L,
          "D: sample ratio over X5 > 2^20")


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


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    print(f"verify_506_r2_route2: {CHECKS} exact checks passed")


if __name__ == "__main__":
    main()
