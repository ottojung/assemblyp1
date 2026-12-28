#!/usr/bin/env python3
"""Finite/exact checks for spread-nearperiodic-correlation-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
from fractions import Fraction
from math import ceil, log

# Channel / chi constants (epsilon = 1/20, symmetric substitution).
# P(mark | background a) = 3/60 = 1/20.
# P(mark | defect b!=a)  = 59/60 (a->a is 1/60, so not-a is 59/60).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)        # chi value when marked
B = Fraction(-3, 56)        # chi value when unmarked
S0 = Fraction(171, 3136)    # E[chi^2] on background (null second moment)
S1 = Fraction(3195, 3136)   # E[chi^2] on a true defect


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


def check_unbiasedness() -> None:
    # Exact E[X_d | R] = c_P(d) by exhaustive channel enumeration.
    cases = [
        (5, {0, 2}),
        (6, {0, 1}),
        (7, {0, 3}),
        (8, {0, 2, 5}),
    ]
    for L, defects in cases:
        for d in range(1, L):
            mean = Fraction(0, 1)
            for zvec in all_binary(L):
                mean += channel_prob(zvec, defects) * x_d(zvec, d)
            assert mean == c_p(defects, L, d), (L, defects, d, mean)


def check_variance_formula() -> None:
    # SLV: on the null word, Var(X_d) = L*s0^2 for 2d != 0 mod L, else 2*L*s0^2.
    for L in [5, 6, 7, 8, 9, 11]:
        defects: set[int] = set()
        for d in range(1, L):
            ex = Fraction(0, 1)
            ex2 = Fraction(0, 1)
            for zvec in all_binary(L):
                p = channel_prob(zvec, defects)
                xd = x_d(zvec, d)
                ex += p * xd
                ex2 += p * xd * xd
            assert ex == 0, (L, d, ex)
            var = ex2 - ex * ex
            expected = (2 * L * S0 * S0) if (2 * d) % L == 0 else (L * S0 * S0)
            assert var == expected, (L, d, var, expected)


def check_noise_pair_density() -> None:
    # E[Z] = (L-f)*p_bg + f*p_def = L/20 + 14f/15.
    # E[Z(Z-1)] = Var(Z) + E[Z]^2 - E[Z], Var(Z)=(L-f)*p_bg*(1-p_bg)+f*p_def*(1-p_def).
    # Lower bound: >= L^2/400 - L/400 (equality at f=0).
    for L in range(2, 41):
        for f in range(0, L // 8 + 2):
            if f > L:
                continue
            ez = (L - f) * P_BG + f * P_DEF
            varz = (L - f) * P_BG * (1 - P_BG) + f * P_DEF * (1 - P_DEF)
            ez2m1 = varz + ez * ez - ez
            # exhaustive for small L
            if L <= 12:
                defects = set(range(f))
                ez_e = Fraction(0, 1)
                epairs_e = Fraction(0, 1)
                for zvec in all_binary(L):
                    p = channel_prob(zvec, defects)
                    Z = sum(zvec)
                    ez_e += p * Z
                    epairs_e += p * Z * (Z - 1)
                assert ez_e == ez, (L, f, ez_e, ez)
                assert epairs_e == ez2m1, (L, f, epairs_e, ez2m1)
            lower = Fraction(L * L, 400) - Fraction(L, 400)
            assert ez2m1 >= lower, (L, f, ez2m1, lower)
            if f == 0:
                assert ez2m1 == lower, (L, f, ez2m1, lower)


def check_coverage_obstruction() -> None:
    # Direct per-lag schedule: n <= C*L*(u+ln L) reads, k lag-evals/read.
    # Need r_d >= R_* = L*s0^2*T per lag, m_u lags => k >= m_u*R_* / n.
    # For fixed C,k this fails for large L (k_needed ~ (s0^2/C)*L).
    C = 15000
    u = 3
    k_fixed = 1
    for L in [401, 1009, 4099, 262147, 10**7 + 19]:
        m_u = (L - 1) // 2
        T = 2 * log(m_u)  # Gaussian-surrogate union threshold
        n = C * L * (u + log(L))
        R_star = L * S0 * S0 * T
        k_needed = (m_u * R_star) / n
        # algebraic identity: k_needed == m_u*s0^2*T/(C*(u+ln L))
        k_needed2 = (m_u * S0 * S0 * T) / (C * (u + log(L)))
        assert abs(float(k_needed - k_needed2)) < 1e-9
        # For large L this exceeds fixed k=1 (crossover ~ C/s0^2 ~ 5e6).
        if L >= 10**7:
            assert float(k_needed) > k_fixed, (L, k_needed)
        # Scales linearly: k_needed / L is near s0^2/C (within log-ratio factor).
        ratio = float(k_needed / L)
        assert 0.3 * float(S0 * S0 / C) < ratio < 2.0 * float(S0 * S0 / C)
    # Concrete crossover sanity: at C=15000, s0^2/C ~ 1/5.045e6.
    crossover = float(C / (S0 * S0))
    assert 5.0e6 < crossover < 5.1e6, crossover


def check_all_lag_work_formula() -> None:
    # Direct all-lag cost is O(L^2) per read; O(L)-per-read budget allows only
    # k=O(1) lags/read. Needed k scales as (s0^2/C)*L.
    C = 15000
    u = 3
    for L in [401, 4099, 262147, 10**7 + 19]:
        m_u = (L - 1) // 2
        T = 2 * log(m_u)
        n = C * L * (u + log(L))
        k_needed = m_u * L * S0 * S0 * T / n
        total_lag_evals = m_u * L * S0 * S0 * T
        # identity: n * k_needed == total_lag_evals
        assert abs(float(n * k_needed - total_lag_evals)) < 1e-3
        # total direct-all-lag work = n*L^2? no: direct all-lag is L^2 per read.
        # but statistically feasible total lag-evals are Theta(L^2 ln L).
        assert total_lag_evals > 0
        # k_needed linear in L
        assert float(k_needed) > float(S0 * S0 / C) * L * 0.5
    # fixed k=10 fails for very large L at C=15000
    L = 10**8 + 7
    m_u = (L - 1) // 2
    T = 2 * log(m_u)
    n = C * L * (u + log(L))
    k_needed = m_u * L * S0 * S0 * T / n
    assert float(k_needed) > 10


def check_concrete_counterexample() -> None:
    # Two-defect word: P={0,d0} has unique difference d0 but zero at other d!=d0,-d0.
    # Any single-lag statistic X_d1 with d1 not in {d0,-d0} has mean 0 (same as null)
    # and so cannot certify d0 regardless of number of reads.
    L = 11
    d0 = 3
    P = {0, d0}
    for d in range(1, L):
        val = c_p(P, L, d)
        if d in (d0, L - d0):
            assert val == 1
        else:
            assert val == 0
    # exact mean check for a wrong lag: E[X_1] = 0
    d1 = 1
    mean = Fraction(0, 1)
    for zvec in all_binary(L):
        mean += channel_prob(zvec, P) * x_d(zvec, d1)
    assert mean == 0
    # but E[X_d0] = 1
    mean0 = Fraction(0, 1)
    for zvec in all_binary(L):
        mean0 += channel_prob(zvec, P) * x_d(zvec, d0)
    assert mean0 == 1


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_unbiasedness()
    check_variance_formula()
    check_noise_pair_density()
    check_coverage_obstruction()
    check_all_lag_work_formula()
    check_concrete_counterexample()

    if args.mutate:
        # Flip the key obstruction scaling: claim k_needed does NOT grow linearly.
        C = 15000
        u = 3
        L = 10**7 + 19
        m_u = (L - 1) // 2
        T = 2 * log(m_u)
        n = C * L * (u + log(L))
        k_needed = m_u * L * S0 * S0 * T / n
        assert float(k_needed) < 1  # deliberately wrong for large L

    print("verify_506_spread_nearperiodic_correlation: OK")


if __name__ == "__main__":
    main()
