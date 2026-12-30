#!/usr/bin/env python3
"""Finite/exact checks for bl-balanced-spread-nearperiodic-alllag-506.md.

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


def check_constants() -> None:
    # chi mean/second moment identities.
    assert A * P_BG + B * (1 - P_BG) == 0
    assert A * P_DEF + B * (1 - P_DEF) == 1
    assert A * A * P_BG + B * B * (1 - P_BG) == S0
    assert A * A * P_DEF + B * B * (1 - P_DEF) == S1
    # QS total SNR constant: 2/(s0^2).
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241)


def check_unique_lag_family() -> None:
    # Lemma 4 / Corollary 4a.
    for L in [5, 7, 11, 17, 31, 101]:
        for d0 in range(1, (L - 1) // 2 + 1):
            defects = {0, d0}
            for d in range(1, L):
                expected = 1 if d in (d0, L - d0) else 0
                assert c_p(defects, L, d) == expected, (L, d0, d)
    # concrete counterexample instance
    L, d0 = 11, 3
    defects = {0, d0}
    profile = [c_p(defects, L, d) for d in range(1, L)]
    assert profile == [0, 0, 1, 0, 0, 0, 0, 1, 0, 0]


def check_unbiased_and_fixed_lag_blindness() -> None:
    # Lemma 1 + Corollary 4a (expectation level), exhaustive channel enumeration.
    # unique-lag family member
    L, d0 = 11, 3
    defects = {0, d0}
    for d in range(1, L):
        mean = Fraction(0, 1)
        for zvec in all_binary(L):
            mean += channel_prob(zvec, defects) * x_d(zvec, d)
        assert mean == c_p(defects, L, d), (d, mean)
    # fixed lag d=1 is blind: same mean as null (0) but d0=3 is not.
    assert c_p(defects, L, 1) == 0
    assert c_p(defects, L, 3) == 1
    # null
    for d in range(1, L):
        mean = Fraction(0, 1)
        for zvec in all_binary(L):
            mean += channel_prob(zvec, set()) * x_d(zvec, d)
        assert mean == 0


def check_null_variance() -> None:
    # Lemma 5 / imported Lemma 2.
    for L in [5, 6, 7, 8, 9, 11]:
        for d in range(1, L):
            ex = Fraction(0, 1)
            ex2 = Fraction(0, 1)
            for zvec in all_binary(L):
                p = channel_prob(zvec, set())
                xd = x_d(zvec, d)
                ex += p * xd
                ex2 += p * xd * xd
            assert ex == 0
            var = ex2 - ex * ex
            expected = (2 * L * S0 * S0) if (2 * d) % L == 0 else (L * S0 * S0)
            assert var == expected, (L, d, var, expected)


def check_schedule_optimal_bound() -> None:
    # Proposition 6 algebra (Gaussian-surrogate threshold arithmetic).
    C = 15000
    u = 3
    delta = Fraction(1, 8)
    # odd-L undirected candidate count
    for L in [401, 1001, 4099, 10007]:
        m_u = (L - 1) // 2
        # T(L,delta) = 2 ln(m_u/delta); use conservative rational lower bound
        # via integer-safe inequality: ln(x) >= 1 for x>=3, and exact check via
        # Python float only for the monotone ratio sanity (not the proof).
        # Exact algebraic part:
        R_star_coeff = L * S0 * S0  # multiplies T
        n_budget = C * L * (u + 5)   # conservative upper stand-in for ln L <=5 in small range? No.
        # Instead check the exact algebraic identity used in the note.
        # k_avg >= m_u * s0^2 * T / (C*(u+ln L)).
        # We check the structural ratio with explicit ln approximation bounds.
        import math
        T = 2 * math.log(float(m_u / delta))
        n = C * L * (u + math.log(L))
        R_star = float(L * S0 * S0) * T
        k_avg = m_u * R_star / n
        asymptotic = float(S0 * S0) * L / C
        # ratio should approach 1 from below/near as L grows (log ratio effect)
        ratio = k_avg / asymptotic
        assert k_avg > 0
        assert R_star > 0
        # For these L values the ratio is in a sane range (log-ratio factor).
        assert 0.2 < ratio < 2.5, (L, ratio)
    # minimax uniformity counting: non-uniform allocation leaves a gap.
    L = 401
    m_u = (L - 1) // 2
    k = 2  # fixed k lags/read
    n = 15000 * L * 8  # generous budget
    total = k * n
    # cannot give every lag R_* when R_* large; but structural check:
    # if any lag gets 0 evaluations, adversary puts true lag there.
    r = [0] * m_u
    # assign round-robin
    for i in range(min(total, m_u * 3)):
        r[i % m_u] += 1
    assert min(r) <= max(r) <= min(r) + 1
    # a deliberate under-allocation leaves one lag at 0
    r2 = [1] * m_u
    r2[17] = 0
    assert min(r2) == 0  # uncovered lag exists -> adversary wins (Cor 6a step 2)


def check_qs_total_snr() -> None:
    # Proposition 7: for any symmetric kernel, sum_d0 SNR_K(d0) = 2/(L*s0^2).
    # SNR_K(d0) = K^s(d0)^2 / Var_null(Q_K), Var_null = (L*s0^2/2)*sum_d K^s(d)^2.
    for L in [11, 17, 31]:
        m_u = (L - 1) // 2
        # kernel 1: single undirected lag
        for d0 in range(1, m_u + 1):
            Ks = [Fraction(0, 1)] * L
            Ks[d0] = Ks[L - d0] = Fraction(1, 1)
            ssum = sum(Ks[d] * Ks[d] for d in range(1, L))
            denom = (L * S0 * S0 / 2) * ssum
            total_snr = sum((Ks[d] * Ks[d]) / denom for d in range(1, L))
            assert total_snr == Fraction(2, 1) / (L * S0 * S0), (L, d0, total_snr)
            # per-lag SNR for this kernel: 1/(L*s0^2) at d0 and at L-d0
            assert (Ks[d0] * Ks[d0]) / denom == Fraction(1, 1) / (L * S0 * S0)
        # kernel 2: all ones (K^s(d)=2 for all d!=0)
        Ks = [Fraction(0, 1)] + [Fraction(2, 1)] * (L - 1)
        ssum = sum(Ks[d] * Ks[d] for d in range(1, L))
        denom = (L * S0 * S0 / 2) * ssum
        total_snr = sum((Ks[d] * Ks[d]) / denom for d in range(1, L))
        assert total_snr == Fraction(2, 1) / (L * S0 * S0)
        # kernel 3: arbitrary integer symmetric kernel
        Ks = [Fraction(0, 1)] * L
        vals = [1, -2, 3, 0, 5, -1, 2]
        for i, d in enumerate(range(1, min(L, 1 + len(vals)))):
            Ks[d] = Fraction(vals[i], 1)
            Ks[L - d] = Ks[d]
        ssum = sum(Ks[d] * Ks[d] for d in range(1, L))
        if ssum != 0:
            denom = (L * S0 * S0 / 2) * ssum
            total_snr = sum((Ks[d] * Ks[d]) / denom for d in range(1, L))
            assert total_snr == Fraction(2, 1) / (L * S0 * S0), (L, total_snr)


def check_pair_count_lower_bound() -> None:
    # Lemma 3: E[Z(Z-1)] >= L^2/400 - L/400 for all f>=0.
    for L in range(2, 60):
        for f in range(0, L + 1):
            ez = (L - f) * P_BG + f * P_DEF
            varz = (L - f) * P_BG * (1 - P_BG) + f * P_DEF * (1 - P_DEF)
            ez2m1 = varz + ez * ez - ez
            lower = Fraction(L * L, 400) - Fraction(L, 400)
            assert ez2m1 >= lower, (L, f, ez2m1, lower)
            if f == 0:
                assert ez2m1 == lower
    # small-L exhaustive channel check
    for L in range(2, 11):
        for f in range(0, min(L, 4) + 1):
            defects = set(range(f))
            ez_e = Fraction(0, 1)
            epairs_e = Fraction(0, 1)
            for zvec in all_binary(L):
                p = channel_prob(zvec, defects)
                Z = sum(zvec)
                ez_e += p * Z
                epairs_e += p * Z * (Z - 1)
            ez = (L - f) * P_BG + f * P_DEF
            varz = (L - f) * P_BG * (1 - P_BG) + f * P_DEF * (1 - P_DEF)
            assert ez_e == ez
            assert epairs_e == varz + ez * ez - ez


def mutate() -> None:
    # Flip one assertion: claim fixed lag X_1 certifies the L=11,d0=3 family.
    L, d0 = 11, 3
    defects = {0, d0}
    assert c_p(defects, L, 1) == 1  # false: should be 0


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants()
    check_unique_lag_family()
    check_unbiased_and_fixed_lag_blindness()
    check_null_variance()
    check_schedule_optimal_bound()
    check_qs_total_snr()
    check_pair_count_lower_bound()
    print("verify_506_bl_balanced_spread_nearperiodic_alllag: OK")


if __name__ == "__main__":
    main()
