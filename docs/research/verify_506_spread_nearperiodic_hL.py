#!/usr/bin/env python3
"""Finite/exact checks for spread-nearperiodic-hL-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
from fractions import Fraction
from math import ceil, log

# Channel / chi constants (epsilon = 1/20, symmetric substitution on DNA, |A|=4).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)        # chi when marked
B = Fraction(-3, 56)        # chi when unmarked
S0 = Fraction(171, 3136)    # E[chi^2 | bg]
S1 = Fraction(3195, 3136)   # E[chi^2 | def]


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
    assert A == (Fraction(60, 1) * Fraction(1, 1) - Fraction(3, 1)) / Fraction(56, 1)
    assert B == (Fraction(60, 1) * Fraction(0, 1) - Fraction(3, 1)) / Fraction(56, 1)
    # means
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    # second moments
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1


def check_unique_lag_profile() -> None:
    # Lemma C1: P={0,d0} gives c(d0)=c(-d0)=1 and others 0.
    for L in [5, 7, 11, 17, 31, 401]:
        assert L % 2 == 1
        for d0 in range(1, (L - 1) // 2 + 1):
            defects = {0, d0}
            for d in range(1, L):
                cp = c_p(defects, L, d)
                expected = 1 if d == d0 or d == L - d0 else 0
                assert cp == expected, (L, d0, d, cp, expected)
            # spread near-periodic regime f<=L/8 when L>=16
            if L >= 16:
                assert len(defects) <= L // 8


def check_fixed_lag_miss_family() -> None:
    # Corollary C2 (expectation level): fixed d misses d0!=d,-d.
    L = 11
    null: set[int] = set()
    for d0 in range(1, (L - 1) // 2 + 1):
        defects = {0, d0}
        for d in range(1, L):
            mean = expected_xd(L, defects, d)
            assert mean == c_p(defects, L, d)
            if d == d0 or d == L - d0:
                assert mean == 1
            else:
                assert mean == 0
                # same as null expectation for this lag (expectation level)
                null_mean = expected_xd(L, null, d)
                assert null_mean == 0
    # a second concrete case
    L = 7
    for d0 in range(1, (L - 1) // 2 + 1):
        defects = {0, d0}
        for d in range(1, L):
            assert expected_xd(L, defects, d) == c_p(defects, L, d)


def check_constant_certificate_sufficient_condition() -> None:
    # Corollary C3 (profile-level): if D contains true d0, T_D profile separates.
    L = 17
    candidates = list(range(1, (L - 1) // 2 + 1))  # 1..8
    # Known-candidate set D of constant size containing true d0.
    D = [2, 5, 7]
    d0 = 5
    defects = {0, d0}
    profile = {d: c_p(defects, L, d) for d in D}
    assert profile[d0] == 1
    assert all((profile[d] == 0) for d in D if d != d0)
    # Every other family member differs on D at d0 or at its own lag if present.
    for other in candidates:
        if other == d0:
            continue
        other_profile = {d: c_p({0, other}, L, d) for d in D}
        # either other's unique lag is in D and differs at that coord, or both
        # are zero at other's lag but differ at d0
        assert other_profile != profile
        assert profile[d0] == 1 and other_profile[d0] == 0
    # O(|D|L) cost model: one O(L) pass per lag.
    assert len(D) * L == 51  # explicit small arithmetic witness


def check_direct_route_obstruction_arithmetic() -> None:
    # Proposition 3 boundary arithmetic (same formula as correlation note).
    # For large L, fixed k is insufficient under direct per-lag evaluation.
    C = 15000
    u = 3
    k_fixed = 1
    for L in [401, 10**7 + 19]:
        m_u = (L - 1) // 2
        delta = 1 / 8
        T = 2 * log(m_u / delta)
        n_reads = C * L * (u + log(L))
        R_star = L * float(S0 * S0) * T
        k_needed = (m_u * R_star) / n_reads
        if L == 401:
            # small-L witness: obstruction not active (SNR easy), but all-lag
            # direct profile still costs m_u*L per read.
            assert 0 < k_needed < 0.01
        else:
            # asymptotic-scale witness: fixed k=1 is far below need
            assert k_needed > 1.8
            assert float(k_fixed) < k_needed
    # explicit L=401 two-defect profile cost
    L = 401
    m_u = (L - 1) // 2
    all_lag_cost = m_u * L
    one_lag_cost = L
    assert all_lag_cost == 200 * 401
    assert one_lag_cost == 401


def run_all(mutated: bool = False) -> None:
    check_constants()
    check_unique_lag_profile()
    check_fixed_lag_miss_family()
    check_constant_certificate_sufficient_condition()
    check_direct_route_obstruction_arithmetic()
    if mutated:
        # Flip the key boundary assertion: claim fixed k is enough at large L.
        L = 10**7 + 19
        m_u = (L - 1) // 2
        delta = 1 / 8
        T = 2 * log(m_u / delta)
        n_reads = 15000 * L * (3 + log(L))
        R_star = L * float(S0 * S0) * T
        k_needed = (m_u * R_star) / n_reads
        assert float(1) >= k_needed  # intentionally false


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        run_all(mutated=args.mutate)
    except Exception as e:
        print(f"verify_506_spread_nearperiodic_hL: FAIL: {e}")
        raise SystemExit(1)
    print("verify_506_spread_nearperiodic_hL: OK")


if __name__ == "__main__":
    main()
