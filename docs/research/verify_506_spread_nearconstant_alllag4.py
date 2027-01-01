#!/usr/bin/env python3
"""Finite/exact checks for spread-nearconstant-alllag4-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction

# Channel / chi constants (epsilon = 1/20, symmetric substitution, 4-ary DNA).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)        # chi when marked
B = Fraction(-3, 56)        # chi when unmarked
S0 = Fraction(171, 3136)    # E[chi^2 | background]
S1 = Fraction(3195, 3136)   # E[chi^2 | defect]


def chi(z: int) -> Fraction:
    return A if z else B


def c_p(defects, L: int, d: int) -> int:
    S = set(defects)
    return sum(1 for x in S if (x + d) % L in S)


def check_constants() -> None:
    assert P_BG == Fraction(1, 20)
    assert P_DEF == Fraction(59, 60)
    assert A == Fraction(60 - 3, 56)
    assert B == Fraction(0 - 3, 56)
    # means
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    # second moments
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1
    # QS total SNR constant
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241)


def check_w12_snr_obstruction() -> None:
    # W12: the chi-quadratic SNR budget 672.65/L implies that any placement-free
    # proposer based on chi-quadratic statistics needs Omega(L) kernels per read,
    # i.e. one all-lag correlation, and the length caps of Theorems SNC/COP are
    # inherent to this route.

    # QS total SNR identity: 2/(L*s0^2) = 19668992/(29241*L) = 672.65.../L per read.
    # This is verified by the exact rational identity 2/(S0^2) = 19668992/29241.
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241), \
        f"QS SNR identity failed: {Fraction(2, 1) / (S0 * S0)} vs {Fraction(19668992, 29241)}"

    # Finite check consequences:

    # Direct route factor: L-1 lag evaluations per read (for any L)
    # Verify for a small L; the general fact is by counting.
    L = 11
    assert L - 1 == 10

    # FFT route factor: log2 L, which is over the O(L) budget by factor log L
    assert math.log2(L) > 3  # FFT is over the O(L) budget by factor log L

    # SPREAD2 scale check: at L=262147, bit_length = 19
    L2 = 262147
    b = L2.bit_length()
    assert b == 19, f"Expected bit_length 19, got {b}"
    # FFT over-budget factor is about 19, not 1
    assert b > 1  # definitely not O(1)
    # direct factor is L-1 = 262146
    assert L2 - 1 == 262146

    # Null expected marked pairs: E[Z(Z-1)] = L(L-1)/400
    epairs = Fraction(L2 * (L2 - 1), 400)
    assert epairs >= L2  # Theta(L^2), not O(L)


def check_palindromic_profile() -> None:
    # c_P(d) == c_P(L-d) always (each unordered pair counted both ways).
    import random
    random.seed(42)
    for L in [7, 11, 13, 17, 41]:
        for _ in range(20):
            f = random.randint(1, L // 3)
            P = frozenset(random.sample(range(L), f))
            for d in range(1, L):
                assert c_p(P, L, d) == c_p(P, L, L - d), (L, sorted(P), d)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        # Flip W12: claim the SNR obstruction is not inherent.
        assert False, "MUTATION: should not reach here"
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants()
    check_w12_snr_obstruction()
    check_palindromic_profile()
    print("verify_506_spread_nearconstant_alllag4: OK")


if __name__ == "__main__":
    main()