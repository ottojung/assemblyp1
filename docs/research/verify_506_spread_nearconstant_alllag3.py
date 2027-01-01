#!/usr/bin/env python3
"""Finite/exact checks for spread-nearconstant-alllag3-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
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


def check_w7_two_defect_parity() -> None:
    # For P={0,d0}: c_P(d0)=1 iff 2*d0 not congruent 0 (mod L).
    # UD fails exactly on the half-turn d0=L/2 for even L.
    for L in range(4, 60):
        for d0 in range(1, L):
            P = {0, d0}
            cp = c_p(P, L, d0)
            expected = 1 if (2 * d0) % L != 0 else 2
            assert cp == expected, (L, d0, cp, expected)
            ud = (cp == 1)
            half = (L % 2 == 0 and d0 == L // 2)
            assert ud == (not half), (L, d0, ud, half)
    # concrete non-UD two-defect words at even L
    for L in [6, 8, 10, 12, 100, 262147 // 2 * 2]:
        d0 = L // 2
        P = {0, d0}
        assert c_p(P, L, d0) == 2
        assert not any(c_p(P, L, d) == 1 for d in range(1, L)), L
    # odd L: every two-defect set {0,d0} has UD (all 5 gap types at L=11)
    for L in [5, 7, 11, 13, 401]:
        for d0 in range(1, L):
            P = {0, d0}
            assert any(c_p(P, L, d) == 1 for d in range(1, L)), (L, d0)


def check_w8_single_defect_null() -> None:
    # f=0 (null) and f=1 (single defect): all c_P(d)=0 for d != 0.
    for L in [5, 7, 11, 13, 41]:
        for P in [set(), {0}, {L // 2}, {3 % L}]:
            assert all(c_p(P, L, d) == 0 for d in range(1, L)), (L, P)
    for L in range(2, 80):
        for x in range(L):
            P = {x}
            assert all(c_p(P, L, d) == 0 for d in range(1, L)), (L, x)
    # null and single-defect are profile-indistinguishable (all zeros)
    for L in [11, 401]:
        null_prof_nz = tuple(c_p(set(), L, d) for d in range(1, L))
        single_prof_nz = tuple(c_p({5}, L, d) for d in range(1, L))
        # On nonzero lags both are all zero: indistinguishable by pair counts.
        assert null_prof_nz == single_prof_nz == (0,) * (L - 1)


def check_w9_mirror_count() -> None:
    # Mirror is always homometric (profile-equal) but need not be a rotation.
    L = 11
    total = 0
    for f in [3, 4, 5]:
        cnt = 0
        for P in itertools.combinations(range(L), f):
            Ps = frozenset(P)
            M = frozenset((-x) % L for x in Ps)
            rots = {frozenset((x + t) % L for x in Ps) for t in range(L)}
            if M not in rots:
                cnt += 1
            # profile equality (homometry) always
            profP = tuple(c_p(Ps, L, d) for d in range(L))
            profM = tuple(c_p(M, L, d) for d in range(L))
            assert profP == profM, (P, profP, profM)
        total += cnt
    assert total == 682, total
    # L=7, f=3 -> 14 non-rotation mirror pairs
    cnt = 0
    for P in itertools.combinations(range(7), 3):
        Ps = frozenset(P)
        M = frozenset((-x) % 7 for x in Ps)
        rots = {frozenset((x + t) % 7 for x in Ps) for t in range(7)}
        if M not in rots:
            cnt += 1
    assert cnt == 14, cnt
    # Palindromic profile property: c_P(d)==c_P(L-d) for every set.
    for L in [7, 11, 13]:
        for _ in range(50):
            import random
            random.seed(L)
        for P in itertools.combinations(range(L), 3):
            Ps = frozenset(P)
            for d in range(1, L):
                assert c_p(Ps, L, d) == c_p(Ps, L, L - d), (L, P, d)


def check_w10_ud_failures() -> None:
    # Concrete aperiodic sets without UD.
    cases = [(6, {0, 1, 2, 3}), (11, set((x * x) % 11 for x in range(11)))]
    for L, P in cases:
        assert not any(c_p(P, L, d) == 1 for d in range(1, L)), (L, P)
    # half-turn two-defect non-UD at even L
    for L in [6, 8, 12, 100]:
        P = {0, L // 2}
        assert not any(c_p(P, L, d) == 1 for d in range(1, L)), L
    # at prime L=7, small f (2,3) all sets have UD
    for f in [2, 3]:
        for P in itertools.combinations(range(7), f):
            Ps = frozenset(P)
            assert any(c_p(Ps, 7, d) == 1 for d in range(1, 7)), (f, P)
    # L=11, f=5 has exactly 22 non-UD sets
    cnt = sum(
        1
        for P in itertools.combinations(range(11), 5)
        if not any(c_p(frozenset(P), 11, d) == 1 for d in range(1, 11))
    )
    assert cnt == 22, cnt
    # L=11, f=2,3,4 all have UD; the universal prime-L H_N claim is not proved here
    for f in [2, 3, 4]:
        for P in itertools.combinations(range(11), f):
            assert any(c_p(frozenset(P), 11, d) == 1 for d in range(1, 11)), (f, P)


def check_w11_fft_factor() -> None:
    # FFT over-budget factor at the SPREAD2 scale.
    L = 262147
    assert 2 ** 18 < L < 2 ** 19
    b = L.bit_length()
    assert b == 19
    # direct all-lag factor L-1
    assert L - 1 == 262146
    # log2 L is the FFT over-budget factor (not 1)
    assert math.log2(L) > 17
    # null variance scale: E[Z(Z-1)] = L(L-1)/400
    epairs = Fraction(L * (L - 1), 400)
    assert epairs == Fraction(L * L - L, 400)
    assert epairs >= L  # Theta(L^2)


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


def mutate() -> None:
    # Flip W7: claim half-turn two-defect set HAS a unique difference.
    L = 8
    P = {0, 4}
    assert any(c_p(P, L, d) == 1 for d in range(1, L))  # false


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants()
    check_w7_two_defect_parity()
    check_w8_single_defect_null()
    check_w9_mirror_count()
    check_w10_ud_failures()
    check_w11_fft_factor()
    check_palindromic_profile()
    print("verify_506_spread_nearconstant_alllag3: OK")


if __name__ == "__main__":
    main()
