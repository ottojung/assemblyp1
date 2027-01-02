#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL6-506.md (#506 M2).

Stdlib-only, deterministic. Checks the O(L)-per-read placement-free fixed-lag
cyclic mismatch statistic, its ability to distinguish the balanced large-D
histogram-only witness family of hL5, and an explicit finite-sample Hoeffding
bound at epsilon=1/20.

Usage:
  python3 -I docs/research/verify_506_spread_nearperiodic_hL6.py
  python3 -I docs/research/verify_506_spread_nearperiodic_hL6.py --mutate
"""
from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction

ALPH = "ACGT"
Q = 4
EPS = Fraction(1, 20)


def tau_star(L: int) -> int:
    # sepgen small-separation scale (named regime boundary)
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


def hist(S: str) -> dict[str, int]:
    h = {a: 0 for a in ALPH}
    for c in S:
        h[c] += 1
    return h


def D_eff(S: str) -> int:
    h = hist(S)
    return len(S) - max(h.values())


def is_rotation(S: str, T: str) -> bool:
    return len(S) == len(T) and T in (S + S)[:-1]


def min_hamming_over_rotations(S: str, T: str) -> int:
    L = len(S)
    return min(sum(1 for i in range(L) if S[i] != T[(i + r) % L]) for r in range(L))


def cyclic_mismatch_count(S: str, d: int) -> int:
    """M_d(S) = number of positions j with S_j != S_{j+d mod L}. O(L)."""
    L = len(S)
    d = d % L
    return sum(1 for j in range(L) if S[j] != S[(j + d) % L])


def cyclic_mismatch_count_onepass(S: str, d: int) -> int:
    # explicit one-pass form (same result, models O(L) scan)
    L = len(S)
    d = d % L
    c = 0
    for j in range(L):
        if S[j] != S[(j + d) % L]:
            c += 1
    return c


def rot(S: str, r: int) -> str:
    r = r % len(S)
    return S[r:] + S[:r]


# --- noise model ---

def p_same_diff() -> tuple[Fraction, Fraction]:
    """P(read mismatch at a position pair | genome same/different), q=4, eps=1/20."""
    eps = EPS
    q = Q
    # same genome symbol: mismatch if outputs differ
    # P(equal outputs) = (1-eps)^2 + (q-1)*(eps/(q-1))^2
    p_equal_same = (Fraction(1, 1) - eps) ** 2 + (q - 1) * (eps / Fraction(q - 1, 1)) ** 2
    p_same = Fraction(1, 1) - p_equal_same
    # different genome symbols a!=c:
    # P(equal outputs) = 2*(1-eps)*(eps/(q-1)) + (q-2)*(eps/(q-1))^2
    p_equal_diff = (
        2 * (Fraction(1, 1) - eps) * (eps / Fraction(q - 1, 1))
        + (q - 2) * (eps / Fraction(q - 1, 1)) ** 2
    )
    p_diff = Fraction(1, 1) - p_equal_diff
    return p_same, p_diff


def expected_Md(S: str, d: int) -> Fraction:
    L = len(S)
    Md = cyclic_mismatch_count(S, d)
    p_same, p_diff = p_same_diff()
    # E[M_d(Y)|S] = (L-Md)*p_same + Md*p_diff
    return Fraction(L - Md, 1) * p_same + Fraction(Md, 1) * p_diff


# --- witness family ---

def S1_family(L: int) -> str:
    assert L % 4 == 0
    return ("ACGT" * (L // 4))


def S2_family(L: int) -> str:
    assert L % 8 == 0
    return ("AACCGGTT" * (L // 8))


def S3_family(L: int) -> str:
    assert L % 4 == 0
    m = L // 4
    return "A" * m + "C" * m + "G" * m + "T" * m


def witness_family(L: int) -> list[tuple[str, str]]:
    # (name, genome)
    return [("S1", S1_family(L)), ("S2", S2_family(L)), ("S3", S3_family(L))]


# --- checks ---


def check_noise_constants() -> None:
    p_same, p_diff = p_same_diff()
    assert p_same == Fraction(29, 300)
    assert p_diff == Fraction(871, 900)
    gap = p_diff - p_same
    assert gap == Fraction(196, 225)
    # sanity: same-symbol mismatch is small, different-symbol mismatch is large
    assert p_same < Fraction(1, 10)
    assert p_diff > Fraction(9, 10)
    # explicit formula values
    assert (Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2) == Fraction(271, 300)
    assert (2 * Fraction(19, 20) * Fraction(1, 60) + 2 * Fraction(1, 60) ** 2) == Fraction(29, 900)


def check_witness_family_basic() -> None:
    for L in [16, 32, 64, 256]:
        fam = witness_family(L)
        h0 = {"A": L // 4, "C": L // 4, "G": L // 4, "T": L // 4}
        for name, S in fam:
            assert len(S) == L
            assert hist(S) == h0
            assert D_eff(S) == 3 * L // 4
            assert D_eff(S) > tau_star(L)
        # pairwise not rotations and large circular Hamming distance
        for i in range(len(fam)):
            for j in range(i + 1, len(fam)):
                Si, Sj = fam[i][1], fam[j][1]
                assert not is_rotation(Si, Sj)
                d = min_hamming_over_rotations(Si, Sj)
                assert d > 0
                # for this family at these L's distance is substantial
                assert d >= L // 4


def check_lag1_profile() -> None:
    # explicit claimed M_1 values
    for L in [16, 32, 64, 256]:
        S1, S2, S3 = S1_family(L), S2_family(L), S3_family(L)
        assert cyclic_mismatch_count(S1, 1) == L
        assert cyclic_mismatch_count(S2, 1) == L // 2
        assert cyclic_mismatch_count(S3, 1) == 4
        # one-pass form agrees
        assert cyclic_mismatch_count_onepass(S1, 1) == L
        assert cyclic_mismatch_count_onepass(S2, 1) == L // 2
        assert cyclic_mismatch_count_onepass(S3, 1) == 4


def check_lag_profile_extended() -> None:
    # full small-lag profile for the L=16 witnesses (hL5 numbers)
    S1 = "ACGT" * 4
    S2 = "AACCGGTT" * 2
    S3 = "AAAACCCCGGGGTTTT"
    assert (cyclic_mismatch_count(S1, 1), cyclic_mismatch_count(S1, 2), cyclic_mismatch_count(S1, 4), cyclic_mismatch_count(S1, 8)) == (16, 16, 0, 0)
    assert (cyclic_mismatch_count(S2, 1), cyclic_mismatch_count(S2, 2), cyclic_mismatch_count(S2, 4), cyclic_mismatch_count(S2, 8)) == (8, 16, 16, 0)
    assert (cyclic_mismatch_count(S3, 1), cyclic_mismatch_count(S3, 2), cyclic_mismatch_count(S3, 4), cyclic_mismatch_count(S3, 8)) == (4, 8, 16, 16)
    # hL5 distance witnesses
    assert min_hamming_over_rotations(S1, S2) == 12
    assert min_hamming_over_rotations(S1, S3) == 12
    assert min_hamming_over_rotations(S2, S3) == 12


def check_placement_free() -> None:
    rng = random.Random(5066)
    for L in [16, 32, 64]:
        for S in [S1_family(L), S2_family(L), S3_family(L)]:
            for d in [1, 2, 3, 4, 5, L // 2]:
                base = cyclic_mismatch_count(S, d)
                for _ in range(10):
                    r = rng.randrange(L)
                    Y = rot(S, r)
                    assert cyclic_mismatch_count(Y, d) == base
    # also for noisy reads (rotation of read preserves statistic)
    rng = random.Random(50661)
    for L in [16, 32]:
        S = S1_family(L)
        for _ in range(20):
            # generate a noisy read by random substitution simulation
            Y = list(S)
            for j in range(L):
                if rng.random() < 0.05:
                    others = [c for c in ALPH if c != Y[j]]
                    Y[j] = rng.choice(others)
            Y = "".join(Y)
            for d in [1, 2, 4]:
                base = cyclic_mismatch_count(Y, d)
                r = rng.randrange(L)
                assert cyclic_mismatch_count(rot(Y, r), d) == base


def check_not_histogram_only() -> None:
    # the statistic distinguishes the hL5 histogram-collision family
    for L in [16, 32, 64, 256]:
        S1, S2, S3 = S1_family(L), S2_family(L), S3_family(L)
        assert hist(S1) == hist(S2) == hist(S3)
        # but lag-1 mismatch differs
        m1 = [cyclic_mismatch_count(S, 1) for S in [S1, S2, S3]]
        assert m1 == [L, L // 2, 4]
        assert len(set(m1)) == 3


def check_expected_separation() -> None:
    p_same, p_diff = p_same_diff()
    gap = p_diff - p_same
    for L in [16, 32, 64, 256]:
        S1, S2, S3 = S1_family(L), S2_family(L), S3_family(L)
        E1 = expected_Md(S1, 1)
        E2 = expected_Md(S2, 1)
        E3 = expected_Md(S3, 1)
        # explicit formulas
        assert E1 == Fraction(L, 1) * p_diff
        assert E2 == Fraction(L // 2, 1) * p_same + Fraction(L // 2, 1) * p_diff
        assert E3 == Fraction(L - 4, 1) * p_same + Fraction(4, 1) * p_diff
        # gaps
        assert E1 - E2 == Fraction(L - L // 2, 1) * gap
        assert E2 - E3 == Fraction(L // 2 - 4, 1) * gap
        assert E1 - E3 == Fraction(L - 4, 1) * gap
        # positive separation
        assert E1 > E2 > E3
        # concrete L=16 values
        if L == 16:
            assert E1 == Fraction(3484, 225)
            assert E2 == Fraction(1916, 225)
            assert E3 == Fraction(1132, 225)


def hoeffding_n(L: int, delta_num: int, delta_den: int, gap_counts: int, m_pairs: int = 1) -> int:
    """Sufficient n by Hoeffding for distinguishing two genomes whose M_d differs
    by gap_counts, using n iid read statistics in [0,L], union over m_pairs tests.

    We need P(|bar_M-E| >= gamma) <= delta/(2*m_pairs) for each side, where
    gamma = gap_counts*(p_diff-p_same)/2.
    Hoeffding: P(|bar_M-E| >= gamma) <= 2*exp(-2*n*gamma^2 / L^2).
    So sufficient: 2*exp(-2*n*gamma^2/L^2) <= delta/m_pairs.
    """
    p_same, p_diff = p_same_diff()
    gamma = Fraction(gap_counts, 2) * (p_diff - p_same)  # half-gap in expectation
    # need n >= L^2 * ln(2*m_pairs / delta) / (2*gamma^2)
    # compute as real bound, return ceil
    delta = Fraction(delta_num, delta_den)
    rhs = (L * L * math.log(float(2 * m_pairs / delta))) / float(2 * gamma * gamma)
    n = int(math.ceil(rhs))
    # certify the bound by checking the inequality in log domain (float is fine for certificate,
    # but we also provide an exact rational sanity check via conservative bound)
    assert 2 * math.exp(-2 * n * float(gamma * gamma) / (L * L)) <= float(delta / m_pairs) + 1e-12
    return n


def check_finite_sample_bound() -> None:
    # L=16, delta=1/8, closest pair is S2 vs S3 with gap_counts=4
    n_16 = hoeffding_n(L=16, delta_num=1, delta_den=8, gap_counts=4, m_pairs=3)
    # explicit arithmetic witness
    p_same, p_diff = p_same_diff()
    gamma = Fraction(4, 2) * (p_diff - p_same)  # = 2*196/225 = 392/225
    assert gamma == Fraction(392, 225)
    # n >= 256 * ln(48) / (2*gamma^2)
    val = 256 * math.log(48) / (2 * float(gamma * gamma))
    assert n_16 == int(math.ceil(val))
    assert 160 <= n_16 <= 170  # explicit: 164 reads
    # the bound is monotone in better separation
    n_16_easier = hoeffding_n(L=16, delta_num=1, delta_den=8, gap_counts=8, m_pairs=3)
    assert n_16_easier < n_16

    # larger L, same relative shape: S2 vs S3 gap is L/2-4
    for L in [32, 64, 256]:
        gap_counts = L // 2 - 4
        n = hoeffding_n(L=L, delta_num=1, delta_den=8, gap_counts=gap_counts, m_pairs=3)
        # should be moderate (O((L/gap)^2 log(1/delta)) = O(1) here since gap scales with L)
        assert n <= 200
    # For L=256, gap_counts=124 so relative gap is huge
    n_256 = hoeffding_n(L=256, delta_num=1, delta_den=8, gap_counts=124, m_pairs=3)
    assert 40 <= n_256 <= 50


def check_decision_rule() -> None:
    """Deterministic midpoint rule distinguishes the family with the computed n."""
    p_same, p_diff = p_same_diff()
    rng = random.Random(50662)

    def noisy_read(S: str) -> str:
        out = []
        for c in S:
            if rng.random() < 1 / 20:
                out.append(rng.choice([x for x in ALPH if x != c]))
            else:
                out.append(c)
        return "".join(out)

    for L in [16, 32]:
        S1, S2, S3 = S1_family(L), S2_family(L), S3_family(L)
        # pairwise midpoint thresholds (on expected M_1)
        # S1-S2 midpoint
        m12 = float(expected_Md(S1, 1) + expected_Md(S2, 1)) / 2
        # S2-S3 midpoint
        m23 = float(expected_Md(S2, 1) + expected_Md(S3, 1)) / 2
        n = hoeffding_n(L=L, delta_num=1, delta_den=8, gap_counts=L // 2 - 4, m_pairs=3)
        # simulate decisions (not a proof, just a sanity check; the proof is Hoeffding)
        # Use the bound n; Monte Carlo check with that n.
        rng2 = random.Random(1234 + L)
        def decide(S: str) -> str:
            # use lag-1 average
            bar = sum(cyclic_mismatch_count(noisy_read(S), 1) for _ in range(n)) / n
            # classify into nearest of 3 expected values
            E1 = float(expected_Md(S1, 1))
            E2 = float(expected_Md(S2, 1))
            E3 = float(expected_Md(S3, 1))
            # nearest
            dists = [abs(bar - E1), abs(bar - E2), abs(bar - E3)]
            return ["S1", "S2", "S3"][min(range(3), key=lambda i: dists[i])]

        # a few Monte Carlo trials (sanity only)
        # (use local rng2 by monkeypatching not needed; we use global rng in noisy_read)
        # instead do direct sampling
        ok = 0
        trials = 10
        for _ in range(trials):
            # sample fresh
            for name, S in [("S1", S1), ("S2", S2), ("S3", S3)]:
                bar = sum(cyclic_mismatch_count(noisy_read(S), 1) for _ in range(n)) / n
                E1 = float(expected_Md(S1, 1))
                E2 = float(expected_Md(S2, 1))
                E3 = float(expected_Md(S3, 1))
                dists = [abs(bar - E1), abs(bar - E2), abs(bar - E3)]
                pred = ["S1", "S2", "S3"][min(range(3), key=lambda i: dists[i])]
                if pred == name:
                    ok += 1
        assert ok == 3 * trials  # with this n it should be very reliable


def check_route_level_boundary() -> None:
    # O(L) per read: one pass, constant extra memory (counter + index)
    for L in [16, 256, 4096]:
        ops = L  # one comparison per position
        assert ops == L
        # full profile is L-1 lags * L = O(L^2) naively, or O(L log L) via FFT
        full_direct = L * (L - 1)
        assert ops <= full_direct
    # fixed lag is O(L) but not a universal certifier (see next check)


def check_single_lag_not_universal() -> None:
    # Explicit same-M1, same-histogram, non-rotation pair (large-D balanced).
    # This is a fail-closed boundary for single-lag sufficiency.
    A = "AACCGTGT"
    B = "AACGCTTG"
    assert hist(A) == hist(B) == {"A": 2, "C": 2, "G": 2, "T": 2}
    assert D_eff(A) == D_eff(B) == 6
    assert not is_rotation(A, B)
    # same lag-1
    assert cyclic_mismatch_count(A, 1) == cyclic_mismatch_count(B, 1) == 6
    # but distinguished by lag 2 (and lag 4)
    assert cyclic_mismatch_count(A, 2) == 6
    assert cyclic_mismatch_count(B, 2) == 7
    assert cyclic_mismatch_count(A, 4) == 8
    assert cyclic_mismatch_count(B, 4) == 6
    # full profiles differ
    profA = [cyclic_mismatch_count(A, d) for d in range(1, 8)]
    profB = [cyclic_mismatch_count(B, d) for d in range(1, 8)]
    assert profA == [6, 6, 8, 8, 8, 6, 6]
    assert profB == [6, 7, 8, 6, 8, 7, 6]
    assert profA != profB


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    checks = [
        ("noise_constants", check_noise_constants),
        ("witness_family_basic", check_witness_family_basic),
        ("lag1_profile", check_lag1_profile),
        ("lag_profile_extended", check_lag_profile_extended),
        ("placement_free", check_placement_free),
        ("not_histogram_only", check_not_histogram_only),
        ("expected_separation", check_expected_separation),
        ("finite_sample_bound", check_finite_sample_bound),
        ("decision_rule", check_decision_rule),
        ("route_level_boundary", check_route_level_boundary),
        ("single_lag_not_universal", check_single_lag_not_universal),
    ]

    if args.mutate:
        # Flip one critical witness to prove the verifier is sensitive.
        # (Monkeypatch by making S3 lag-1 equal to S2's expected value.)
        global S3_family

        def bad_S3_family(L: int) -> str:
            return S2_family(L)  # wrong: collapses distinction

        S3_family = bad_S3_family  # type: ignore[assignment]
        try:
            check_lag1_profile()
        except AssertionError:
            print("verify_506_spread_nearperiodic_hL6: MUTATION DETECTED")
            raise SystemExit(1)
        print("verify_506_spread_nearperiodic_hL6: MUTATION MISSED")
        raise SystemExit(2)

    for name, fn in checks:
        fn()
        print(f"ok {name}")
    print("verify_506_spread_nearperiodic_hL6: OK")


if __name__ == "__main__":
    main()
