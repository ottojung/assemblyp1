#!/usr/bin/env python3
"""Independent audit checks for spread-nearperiodic-mingap-obstruction-506.md.

Audit target: commit 3f7ac7730 in spread_nearperiodic_followup3_506.
Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure. --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
from fractions import Fraction

P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)


def channel_prob(zvec: list[int], defects: set[int]) -> Fraction:
    p = Fraction(1, 1)
    for j, z in enumerate(zvec):
        pz = P_DEF if j in defects else P_BG
        p *= pz if z else (1 - pz)
    return p


def all_binary(L: int):
    for bits in itertools.product([0, 1], repeat=L):
        yield list(bits)


def min_gap(zvec: list[int]) -> int:
    L = len(zvec)
    pos = [i for i, z in enumerate(zvec) if z]
    if len(pos) <= 1:
        return L
    gaps = [pos[i + 1] - pos[i] for i in range(len(pos) - 1)]
    gaps.append(L - pos[-1] + pos[0])
    return min(gaps)


def a1(zvec: list[int]) -> int:
    L = len(zvec)
    return sum(1 for j in range(L) if zvec[j] == 1 and zvec[(j + 1) % L] == 1)


def check_constants() -> None:
    assert P_BG == Fraction(3, 60)
    assert P_DEF == Fraction(1, 1) - Fraction(1, 60)
    assert P_DEF == Fraction(59, 60)
    # note states 14/75 shift
    diff = 4 * P_BG * (P_DEF - P_BG)
    assert diff == Fraction(14, 75)


def check_mingap_a1_equivalence() -> None:
    # For L>=2, Z<=1 => min_gap=L>=2 and A_1=0; for Z>=2, min_gap<=1 iff some adjacent pair exists.
    for L in [2, 3, 4, 5, 6, 7, 8]:
        for zvec in all_binary(L):
            mg = min_gap(zvec)
            adj = a1(zvec)
            assert (mg <= 1) == (adj >= 1), (L, zvec, mg, adj)
            if sum(zvec) <= 1:
                assert mg == L
    # L=1 edge case (outside note scope): convention gives min_gap=1 but A_1=0.
    assert min_gap([0]) == 1
    assert a1([0]) == 0


def check_noiseless_identity() -> None:
    for L in [5, 7, 11, 17, 31, 401]:
        for d0 in range(1, L):
            zvec = [0] * L
            zvec[0] = 1
            zvec[d0 % L] = 1
            assert min_gap(zvec) == min(d0, L - d0)


def check_a1_formula() -> None:
    # Null
    for L in [5, 7, 11, 17, 400, 4000]:
        assert L * P_BG * P_BG == Fraction(L, 400)
    # Non-adjacent two-defect
    for L in [5, 7, 11, 17, 31, 400, 401]:
        for d0 in range(2, L - 1):
            e = (L - 4) * P_BG * P_BG + 4 * P_BG * P_DEF
            assert e == Fraction(L, 400) + Fraction(14, 75)
            # direct adjacency counting
            defects = {0, d0}
            direct = Fraction(0, 1)
            for j in range(L):
                qj = P_DEF if j in defects else P_BG
                qj1 = P_DEF if ((j + 1) % L) in defects else P_BG
                direct += qj * qj1
            assert direct == e, (L, d0, direct, e)
    # Adjacent two-defect
    for L in [5, 7, 11, 17, 401]:
        for d0 in [1, L - 1]:
            defects = {0, d0}
            e = Fraction(0, 1)
            for j in range(L):
                qj = P_DEF if j in defects else P_BG
                qj1 = P_DEF if ((j + 1) % L) in defects else P_BG
                e += qj * qj1
            formula = (L - 3) * P_BG * P_BG + 2 * P_BG * P_DEF + P_DEF * P_DEF
            assert e == formula, (L, d0, e, formula)
            assert e == Fraction(L, 400) + P_DEF * P_DEF + 2 * P_BG * P_DEF - 3 * P_BG * P_BG


def check_exhaustive_expectations() -> None:
    for L in [5, 6, 7, 8, 9]:
        # null
        e_null = Fraction(0)
        for zvec in all_binary(L):
            e_null += channel_prob(zvec, set()) * a1(zvec)
        assert e_null == Fraction(L, 400), (L, e_null)
        for d0 in range(2, L - 1):
            e = Fraction(0)
            for zvec in all_binary(L):
                e += channel_prob(zvec, {0, d0}) * a1(zvec)
            assert e == Fraction(L, 400) + Fraction(14, 75), (L, d0, e)


def check_reported_L9_mingap_probabilities() -> None:
    # These exact numbers are stated in the note; pin them.
    L = 9
    cases = {
        None: Fraction(5446018289, 256000000000),  # null
        2: Fraction(113206779043, 768000000000),
        3: Fraction(47773510881, 256000000000),
        4: Fraction(425659633129, 2304000000000),
    }
    for d0, expected in cases.items():
        defects = set() if d0 is None else {0, d0}
        p = Fraction(0)
        for zvec in all_binary(L):
            if min_gap(zvec) <= 1:
                p += channel_prob(zvec, defects)
        assert p == expected, (d0, p, expected)
    # sanity: close to the floats in note
    assert abs(float(cases[None]) - 0.02127350894140625) < 1e-18
    assert abs(float(cases[2]) - 0.14740466021223958) < 1e-18
    assert abs(float(cases[3]) - 0.18661527687890625) < 1e-18
    assert abs(float(cases[4]) - 0.18474810465668404) < 1e-18


def check_noise_floor_scaling() -> None:
    assert Fraction(400, 400) == 1
    assert Fraction(4000, 400) == 10
    diff = 4 * P_BG * (P_DEF - P_BG)
    assert diff == Fraction(14, 75)
    # null floor dominates for stated large L
    assert Fraction(400, 400) > diff  # 1 > 0.1867
    assert Fraction(4000, 400) > 10 * diff


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()

    check_constants()
    check_mingap_a1_equivalence()
    check_noiseless_identity()
    check_a1_formula()
    check_exhaustive_expectations()
    check_reported_L9_mingap_probabilities()
    check_noise_floor_scaling()

    if args.mutate:
        # Flip the L=9 d0=3 pinned value.
        got = Fraction(47773510881, 256000000000)
        bad = got + Fraction(1, 256000000000)
        assert got == bad
        # real
        assert got != bad

    print("verify_506_spread_nearperiodic_mingap_obstruction_audit: OK")


if __name__ == "__main__":
    main()
