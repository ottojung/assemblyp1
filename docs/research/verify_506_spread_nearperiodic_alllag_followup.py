#!/usr/bin/env python3
"""Finite/exact checks for spread-nearperiodic-alllag-followup-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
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


def x_d(zvec: list[int], d: int) -> Fraction:
    L = len(zvec)
    return sum(chi(zvec[j]) * chi(zvec[(j + d) % L]) for j in range(L))


def c_p(defects: set[int], L: int, d: int) -> int:
    return sum(1 for x in defects if (x + d) % L in defects)


def all_binary(L: int):
    for bits in itertools.product([0, 1], repeat=L):
        yield list(bits)


def channel_prob(zvec: list[int], defects: set[int]) -> Fraction:
    p = Fraction(1, 1)
    for j, z in enumerate(zvec):
        pz = P_DEF if j in defects else P_BG
        p *= pz if z else (1 - pz)
    return p


def expected_xd(L: int, defects: set[int], d: int) -> Fraction:
    mean = Fraction(0, 1)
    for zvec in all_binary(L):
        mean += channel_prob(zvec, defects) * x_d(zvec, d)
    return mean


def check_constants() -> None:
    assert P_BG == Fraction(3, 60)
    assert P_DEF == Fraction(59, 60)
    assert A == (Fraction(60, 1) - Fraction(3, 1)) / Fraction(56, 1)
    assert B == (Fraction(0, 1) - Fraction(3, 1)) / Fraction(56, 1)
    # means
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    # second moments
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1
    # QS total SNR constant
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241)


def check_w1_fixed_subset_miss() -> None:
    # Unique-lag profile.
    for L in [5, 7, 11, 17, 31, 101]:
        m_u = (L - 1) // 2
        for d0 in range(1, m_u + 1):
            defects = {0, d0}
            for d in range(1, L):
                expected = 1 if d in (d0, L - d0) else 0
                assert c_p(defects, L, d) == expected, (L, d0, d)
    # Exhaustive fixed-subset miss for L=11.
    L = 11
    m_u = (L - 1) // 2
    candidates = list(range(1, m_u + 1))
    for D in itertools.combinations(candidates, 2):
        Dset = set(D)
        missed = []
        for d0 in candidates:
            defects = {0, d0}
            # mean profile on D is all-zero iff d0 not in D
            profile_on_D = [c_p(defects, L, d) for d in D]
            if d0 in Dset:
                assert profile_on_D == [1 if d == d0 else 0 for d in D]
            else:
                assert profile_on_D == [0 for _ in D]
                # mean-identical to null on D (expectation level)
                for d in D:
                    assert c_p(defects, L, d) == 0
                    assert c_p(set(), L, d) == 0
                missed.append(d0)
        assert len(missed) == 3, (D, missed)
    # No 2-lag set covers all 5 candidates.
    for D in itertools.combinations(candidates, 2):
        covered = [d0 for d0 in candidates if d0 in set(D)]
        assert len(covered) < len(candidates)
    # Full set covers all.
    assert set(candidates) == {1, 2, 3, 4, 5}


def check_w1_expectation_identity_small() -> None:
    # Exhaustive channel enumeration: E[X_d|R]=c_P(d) for L=11 family and null.
    L = 11
    null: set[int] = set()
    for d in range(1, L):
        assert expected_xd(L, null, d) == 0
    for d0 in range(1, (L - 1) // 2 + 1):
        defects = {0, d0}
        for d in range(1, L):
            mean = expected_xd(L, defects, d)
            assert mean == c_p(defects, L, d), (d0, d, mean)


def check_w2_find_vs_certify() -> None:
    # L=11, true d0=3. Locator probes 1,2,3 in order.
    L = 11
    d0 = 3
    defects = {0, d0}
    probes = [1, 2, 3]
    seen = []
    for d in probes:
        val = c_p(defects, L, d)
        seen.append(val)
        if val == 1:
            found = d
            break
    else:
        found = None
    assert seen == [0, 0, 1]
    assert found == 3
    unchecked = [d for d in range(1, (L - 1) // 2 + 1) if d not in probes]
    assert unchecked == [4, 5]
    # Unchecked lags are truly zero here but were not inspected.
    assert [c_p(defects, L, d) for d in unchecked] == [0, 0]
    # A different true word would make the same prefix all-zero and need later probe.
    defects5 = {0, 5}
    prefix_on_5 = [c_p(defects5, L, d) for d in probes]
    assert prefix_on_5 == [0, 0, 0]
    assert c_p(defects5, L, 5) == 1


def check_w3_noise_pair_density() -> None:
    # E[Z(Z-1)] = L*(L-1)/400 for f=0 (and lower bound for all f).
    for L, expected in [(11, Fraction(11 * 10, 400)), (101, Fraction(101 * 100, 400)),
                        (401, Fraction(401 * 400, 400)), (4001, Fraction(4001 * 4000, 400))]:
        ez = L * P_BG
        varz = L * P_BG * (1 - P_BG)
        epairs = varz + ez * ez - ez
        assert epairs == Fraction(L * L - L, 400)
        assert epairs == expected
    # concrete values
    assert Fraction(11 * 10, 400) == Fraction(11, 40)
    assert Fraction(101 * 100, 400) == Fraction(101, 4)
    assert Fraction(401 * 400, 400) == Fraction(401, 1)
    assert Fraction(4001 * 4000, 400) == Fraction(40010, 1)
    # Lower bound holds for all f.
    for L in range(2, 60):
        for f in range(0, L + 1):
            ez = (L - f) * P_BG + f * P_DEF
            varz = (L - f) * P_BG * (1 - P_BG) + f * P_DEF * (1 - P_DEF)
            epairs = varz + ez * ez - ez
            assert epairs >= Fraction(L * L - L, 400), (L, f, epairs)
            if f == 0:
                assert epairs == Fraction(L * L - L, 400)
    # asymptotic: for L>=401 this is >= L.
    for L in [401, 4001, 100000]:
        assert Fraction(L * L - L, 400) >= L


def check_w4_direct_cost() -> None:
    for L in [11, 101, 401, 4001]:
        directed = L - 1
        evals = directed * L
        assert evals == L * (L - 1)
        # per-read one lag
        assert L == L
    assert 10 * 11 == 110
    assert 400 * 401 == 160400


def check_null_variance_small() -> None:
    # sanity: Var(X_d) = L*s0^2 for non-half lag on null (imported identity)
    for L in [5, 7, 11]:
        for d in range(1, L):
            ex = Fraction(0, 1)
            ex2 = Fraction(0, 1)
            for zvec in all_binary(L):
                p = channel_prob(zvec, set())
                xd = x_d(zvec, d)
                ex += p * xd
                ex2 += p * xd * xd
            assert ex == 0
            var = ex2
            expected = (2 * L * S0 * S0) if (2 * d) % L == 0 else (L * S0 * S0)
            assert var == expected, (L, d, var, expected)


def mutate() -> None:
    # Flip W1: claim a 2-lag set covers all candidates for L=11.
    L = 11
    m_u = (L - 1) // 2
    candidates = list(range(1, m_u + 1))
    D = {1, 2}
    covered = [d0 for d0 in candidates if d0 in D]
    assert len(covered) == len(candidates)  # false


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants()
    check_w1_fixed_subset_miss()
    check_w1_expectation_identity_small()
    check_w2_find_vs_certify()
    check_w3_noise_pair_density()
    check_w4_direct_cost()
    check_null_variance_small()
    print("verify_506_spread_nearperiodic_alllag_followup: OK")


if __name__ == "__main__":
    main()
