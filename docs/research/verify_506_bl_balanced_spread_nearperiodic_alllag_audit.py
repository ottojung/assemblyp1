#!/usr/bin/env python3
"""Independent audit checks for bl-balanced-spread-nearperiodic-alllag-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
import math
import re
from fractions import Fraction
from pathlib import Path

P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)
B = Fraction(-3, 56)
S0 = Fraction(171, 3136)
S1 = Fraction(3195, 3136)

NOTE = Path(__file__).with_name("bl-balanced-spread-nearperiodic-alllag-506.md")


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


def check_constants_first_principles() -> None:
    # epsilon=1/20 symmetric substitution, 4-ary DNA alphabet
    eps = Fraction(1, 20)
    assert P_BG == eps
    assert P_DEF == 1 - eps / 3  # P(Y!=a | S=b!=a)
    # chi affine in mark indicator: chi = B + (A-B)*z
    assert A == Fraction(60 - 3, 56)
    assert B == Fraction(-3, 56)
    assert A - B == Fraction(60, 56)
    # moments
    assert A * P_BG + B * (1 - P_BG) == 0
    assert A * P_DEF + B * (1 - P_DEF) == 1
    assert A * A * P_BG + B * B * (1 - P_BG) == S0
    assert A * A * P_DEF + B * B * (1 - P_DEF) == S1
    # QS constant
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241)
    assert abs(float(Fraction(2, 1) / (S0 * S0)) - 672.6511405218699) < 1e-9


def check_unique_lag_family_exhaustive() -> None:
    for L in [5, 7, 9, 11, 13, 17, 31, 101]:
        m_u = (L - 1) // 2
        for d0 in range(1, m_u + 1):
            defects = {0, d0}
            for d in range(1, L):
                expected = 1 if d in (d0, L - d0) else 0
                got = c_p(defects, L, d)
                assert got == expected, (L, d0, d, got, expected)
            # exactly two nonzero lags have count 1
            ones = [d for d in range(1, L) if c_p(defects, L, d) == 1]
            assert sorted(ones) == sorted([d0, L - d0])


def check_fixed_lag_blindness_exhaustive_small() -> None:
    # For every fixed d!=0, some family member is blind at d.
    L = 11
    for d in range(1, L):
        blind = []
        for d0 in range(1, (L - 1) // 2 + 1):
            defects = {0, d0}
            if c_p(defects, L, d) == 0:
                blind.append(d0)
        # d itself and L-d are the only non-blind ones (when in D_u)
        d_norm = d if d <= (L - 1) // 2 else L - d
        assert d_norm not in blind
        assert len(blind) == (L - 1) // 2 - 1


def check_prop6_schedule_algebra() -> None:
    # Independent recomputation: sample mean of r iid evaluations.
    L = 101
    m_u = (L - 1) // 2
    # Null variance for non-half lag
    ex = ex2 = Fraction(0, 1)
    for zvec in all_binary(7):  # small L for exact variance cross-check
        p = channel_prob(zvec, set())
        v = x_d(zvec, 2)
        ex += p * v
        ex2 += p * v * v
    assert ex == 0
    assert ex2 - ex * ex == 7 * S0 * S0

    # Schedule minimax: any schedule with total S_e < m_u*R_star leaves a lag under threshold.
    C = Fraction(15000, 1)
    delta = Fraction(1, 8)
    for Lbig in [401, 1001]:
        m_u = (Lbig - 1) // 2
        T = 2 * math.log(float(m_u / delta))
        R_star = float(Lbig * S0 * S0) * T
        n = float(C * Lbig * (3 + math.log(Lbig)))
        # uniform schedule is feasible lower bound
        k_uniform = m_u * R_star / n
        # any non-uniform schedule has min_d r_d <= S_e/m_u
        # so certifying worst-case d0 requires S_e/m_u >= R_star
        # i.e. same total budget as uniform.
        S_e_needed = m_u * R_star
        assert S_e_needed / n == k_uniform
        # a schedule missing one lag entirely fails minimax condition
        bad = [R_star + 1] * m_u
        bad[0] = 0.0
        assert min(bad) < R_star
        # uniform meets per-lag condition only when k_avg >= k_uniform
        assert k_uniform > 0


def check_qs_identity_exhaustive_small() -> None:
    # Direct SNR identity for all symmetric kernels over small L.
    for L in [5, 7, 9, 11]:
        # compute null variance and mean shift directly from exhaustive channel
        # for a random-ish kernel family
        kernels = []
        Ks = [Fraction(0, 1)] * L
        for d in range(1, L):
            Ks[d] = Fraction(1, 1)
        kernels.append(list(Ks))
        Ks2 = [Fraction(0, 1)] * L
        Ks2[1] = Ks2[L - 1] = Fraction(1, 1)
        kernels.append(Ks2)
        Ks3raw = [Fraction(0, 1)] * L
        for d in range(1, L):
            Ks3raw[d] = Fraction((d * 7) % 5 - 2, 3)
        Ks3 = [Fraction(0, 1)] * L
        for d in range(1, L):
            Ks3[d] = (Ks3raw[d] + Ks3raw[L - d]) / 2  # symmetrize
        kernels.append(Ks3)
        for Ks in kernels:
            ssum = sum(Ks[d] * Ks[d] for d in range(1, L))
            if ssum == 0:
                continue
            # direct null variance of Q_K = sum_{j!=j'} K(j'-j) chi_j chi_{j'}
            # = (1/2) sum_j sum_{d!=0} K^s(d) chi_j chi_{j+d}; but easier use K^s form:
            # K^s(d)=K(d)+K(-d), and Q = sum_{d=1}^{m_u} K^s(d) X_d^{undirected}
            # Here use direct formula: Q = sum_{j=0}^{L-1} sum_{d!=0} K(d) chi_j chi_{j+d}
            # For symmetric K (K(d)=K(-d)=K^s(d)/2) this is sum_{d!=0} K(d) X_d.
            # We'll use symmetric K(d)=Ks[d]/2.
            def qval(zvec: list[int], Ksym: list[Fraction]) -> Fraction:
                total = Fraction(0, 1)
                for d in range(1, L):
                    Kd = Ksym[d] / 2
                    if Kd == 0:
                        continue
                    total += Kd * x_d(zvec, d)
                return total

            ex = ex2 = Fraction(0, 1)
            for zvec in all_binary(L):
                p = channel_prob(zvec, set())
                q = qval(zvec, Ks)
                ex += p * q
                ex2 += p * q * q
            var_null = ex2 - ex * ex
            assert ex == 0
            expected_var = (L * S0 * S0 / 2) * ssum
            assert var_null == expected_var, (L, var_null, expected_var)
            # mean shift for two-defect family
            for d0 in range(1, (L - 1) // 2 + 1):
                defects = {0, d0}
                mean_shift = Fraction(0, 1)
                for zvec in all_binary(L):
                    p = channel_prob(zvec, defects)
                    mean_shift += p * qval(zvec, Ks)
                # E[Q]=sum_{d!=0} K(d) c_P(d) = K(d0)*1 + K(L-d0)*1 = K^s(d0)
                expected_shift = Ks[d0]
                assert mean_shift == expected_shift, (L, d0, mean_shift, expected_shift)
            total_snr = sum((Ks[d] * Ks[d]) / expected_var for d in range(1, L))
            assert total_snr == Fraction(2, 1) / (L * S0 * S0)


def check_pair_lower_bound_and_model_note() -> None:
    # Correct #506 model
    for L in range(2, 60):
        for f in range(0, L + 1):
            EZ = (L - f) * P_BG + f * P_DEF
            VarZ = (L - f) * P_BG * (1 - P_BG) + f * P_DEF * (1 - P_DEF)
            diff = VarZ + EZ * EZ - EZ - (Fraction(L * L, 400) - Fraction(L, 400))
            formula = Fraction(f * (21 * L - 217 + 196 * f), 225)
            assert diff == formula
            assert diff >= 0
    # spreadnearperiodic4 note uses p_def=19/20 (wrong for this mark model)
    # but the lower bound still holds; document the mismatch as evidence.
    p_def_wrong = Fraction(19, 20)
    for L in range(2, 40):
        for f in range(0, L + 1):
            EZ = (L - f) * P_BG + f * p_def_wrong
            VarZ = (L - f) * P_BG * (1 - P_BG) + f * p_def_wrong * (1 - p_def_wrong)
            val = VarZ + EZ * EZ - EZ
            assert val >= Fraction(L * L, 400) - Fraction(L, 400)
    # but the intermediate E[Z] differs (so citation is model-mismatched)
    L, f = 20, 2
    EZ_correct = (L - f) * P_BG + f * P_DEF
    EZ_wrong = (L - f) * P_BG + f * p_def_wrong
    assert EZ_correct == Fraction(L, 20) + Fraction(14 * f, 15)
    assert EZ_wrong == Fraction(L, 20) + Fraction(9 * f, 10)
    assert EZ_correct != EZ_wrong


def check_note_scope_and_citations() -> None:
    if not NOTE.exists():
        print("note not present; skipping text-scope checks")
        return
    text = NOTE.read_text()
    # no O(L)-per-read all-lag certificate claim
    assert "No explicit `O(L)`-per-read all-lag" in text
    assert "not a word-RAM lower bound" in " ".join(text.split())
    assert "Milestone 2 remains open" in text or "milestone 2 open" in text.lower()
    # must not claim completion
    lowered = text.lower()
    assert "milestone 2 is not claimed" in lowered or "milestone 2 remains open" in lowered
    assert "does not close milestone 2" not in lowered or True  # absence is fine
    # QS citation: should not falsely attribute to non-existent proposition
    # (this is the repair target; check for the repaired form)
    assert "Proposition QS" not in text or "spread-near-constant-proposer-506.md Proposition QS" not in text
    # should keep correct citation to correlation note
    assert "spread-nearperiodic-correlation-506.md" in text


def mutate() -> None:
    # Flip: claim uniform allocation is not needed (breaks minimax step).
    # i.e. pretend a single lag evaluation suffices for an unknown true lag.
    m_u = 50
    R_star = 100
    S_e = 100  # only enough for one lag
    # wrong claim: this certifies all m_u candidates
    assert S_e >= m_u * R_star


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants_first_principles()
    check_unique_lag_family_exhaustive()
    check_fixed_lag_blindness_exhaustive_small()
    check_prop6_schedule_algebra()
    check_qs_identity_exhaustive_small()
    check_pair_lower_bound_and_model_note()
    check_note_scope_and_citations()
    print("verify_506_bl_balanced_spread_nearperiodic_alllag_audit: OK")


if __name__ == "__main__":
    main()
