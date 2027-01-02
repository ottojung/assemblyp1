#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL39-506.md (packet #506 M2, exact eps=1/20).

Checks the explicit same-read conditional-bias lemma and the certified p=2
alignment subclass in the h=L near-periodic regime.

Stdlib only.  Uses exact integer/Fraction arithmetic where stated; float is
used only for the displayed exponential/Hoeffding bounds.
"""
from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction


# --- channel / chi constants (M2, epsilon=1/20, q=4) ---
Q = 4
EPS = Fraction(1, 20)
P_CORRECT = Fraction(19, 20)          # 1 - eps
P_WRONG = Fraction(1, 60)             # eps/(q-1)
# inverse-channel / chi range (hL8/hL27 convention)
CHI_MATCH = Fraction(-3, 56)           # when Y_j == a
CHI_MISMATCH = Fraction(57, 56)        # when Y_j != a
CHI_RANGE = CHI_MISMATCH - CHI_MATCH   # 60/56 = 15/14


def hoeffding_upper_tail_leq(prob: float, n: int, threshold: int) -> float:
    """Hoeffding upper bound for P(Bin(n,prob) <= threshold)."""
    mean = n * prob
    if threshold >= mean:
        return 1.0
    return math.exp(-2.0 * (mean - threshold) ** 2 / n)


def hoeffding_lower_tail_leq_diff(mean_diff: float, n: int, width: float = 2.0) -> float:
    """Hoeffding bound for P(sum Z_r <= 0) when E[sum Z_r]=mean_diff>0 and
    each Z_r lies in an interval of width `width` (default [-1,1], width 2)."""
    if mean_diff <= 0:
        return 1.0
    return math.exp(-2.0 * (mean_diff) ** 2 / (n * width * width))


def binom_pmf(n: int, k: int, p: Fraction) -> Fraction:
    if k < 0 or k > n:
        return Fraction(0, 1)
    return math.comb(n, k) * (p ** k) * ((1 - p) ** (n - k))


def binom_cdf_leq(n: int, k: int, p: Fraction) -> Fraction:
    # exact rational tail sum (small n only)
    return sum((binom_pmf(n, i, p) for i in range(0, min(k, n) + 1)), Fraction(0, 1))


def check_chi_range() -> None:
    # chi_j = sum_{b != a} M(b, Y_j) takes two values
    assert CHI_MATCH == Fraction(60 * 0 - 3, 56)
    assert CHI_MISMATCH == Fraction(60 * 1 - 3, 56)
    assert CHI_RANGE == Fraction(15, 14)
    # per-position range
    assert CHI_MISMATCH - CHI_MATCH == Fraction(60, 56)


def conditional_bias_bound(xmin: Fraction, xmax: Fraction, p_bad: Fraction) -> Fraction:
    """Generic bound: |E[X|A]-E[X]| <= (xmax-xmin)*P(A^c)/P(A), valid when P(A)>0."""
    p_good = 1 - p_bad
    if p_good <= 0:
        return xmax - xmin
    return (xmax - xmin) * p_bad / p_good


def check_conditional_bias_identity() -> None:
    # Algebraic identity check on rational examples.
    # Model: X takes values in {0,1}, event A has known probabilities.
    # E[X]=p, E[X|A]=q, E[X|A^c]=r, P(A)=a.
    rng = random.Random(20270102)
    for _ in range(2000):
        a = Fraction(rng.randint(1, 999), 1000)  # P(A)
        p_good = a
        p_bad = 1 - a
        # choose conditional means in [0,1]
        q = Fraction(rng.randint(0, 1000), 1000)
        r = Fraction(rng.randint(0, 1000), 1000)
        p = q * p_good + r * p_bad
        # identity
        lhs = abs(q - p)
        rhs = abs(q - r) * p_bad
        assert lhs == rhs
        # generic range bound (range 1)
        assert lhs <= 1 * p_bad / p_good
    # edge: exact small numbers
    p_bad = Fraction(1, 100000000)
    bound = conditional_bias_bound(CHI_MATCH, CHI_MISMATCH, p_bad)
    assert bound == CHI_RANGE * p_bad / (1 - p_bad)
    assert bound < Fraction(1, 1000000)


def check_p2_true_phase_bound() -> None:
    # p=2, V=AC, m>=80, t_j <= m/8. True-phase residue majority.
    for m in (80, 81, 100, 200, 1000):
        t_max = m // 8
        for t_j in (0, 1, t_max):
            # X = Bin(m-t_j, 19/20) + Bin(t_j, 1/60)
            mean = (m - t_j) * float(P_CORRECT) + t_j * float(P_WRONG)
            threshold = m / 2
            assert mean > threshold
            hoeff = hoeffding_upper_tail_leq(float(P_CORRECT) * (m - t_j) / (m - t_j) + 0.0 - 0.0, m - t_j, threshold - t_j * float(P_WRONG))
            # direct Hoeffding on X as sum of m independent Bernoullis in {0,1}
            # P(X <= m/2) <= exp(-2*(mean-m/2)^2/m)
            direct = math.exp(-2.0 * (mean - threshold) ** 2 / m)
            # conservative sufficient formula from note: mean-m/2 >= m/3 for t_j<=m/8
            assert mean - threshold >= m / 3 - 1e-12
            sufficient = math.exp(-2.0 * (m / 3.0) ** 2 / m)  # exp(-2m/9)
            assert direct <= sufficient + 1e-15
            # exact small m via rational sum when feasible
            if m <= 100:
                # exact: convolve two binomials by enumeration over t_j defect outcomes
                # P(X <= m/2) = sum_s P(B_good=s) * P(B_bad <= m/2 - s)
                exact = Fraction(0, 1)
                for s in range(0, m - t_j + 1):
                    pg = binom_pmf(m - t_j, s, P_CORRECT)
                    # need s + b_bad <= m/2
                    k_bad = math.floor(threshold - s)
                    if k_bad >= t_j:
                        exact += pg
                    elif k_bad >= 0:
                        exact += pg * binom_cdf_leq(t_j, k_bad, P_WRONG)
                assert float(exact) <= direct + 1e-12
                # the sufficient bound is above exact
                assert float(exact) <= sufficient + 1e-12


def check_p2_wrong_phase_crossover_bound() -> None:
    # Wrong phase: mostly-V1 residue class majority becomes V0.
    for m in (80, 81, 100, 200, 1000):
        t_max = m // 8
        for t_j in (0, 1, t_max):
            # E[X_{V1}-X_{V0}] = (m-2*t_j)*(14/15)
            mean_diff = (m - 2 * t_j) * float(Fraction(14, 15))
            assert mean_diff >= 7 * m / 10 - 1e-12
            bound = hoeffding_lower_tail_leq_diff(mean_diff, m, width=2.0)
            sufficient = math.exp(-(7 * m / 10.0) ** 2 / (2.0 * m))  # exp(-49m/200)
            assert bound <= sufficient + 1e-15
            # also compare to the looser formula in text
            assert abs(sufficient - math.exp(-49.0 * m / 200.0)) < 1e-15


def check_p2_misalignment_and_bias() -> None:
    # Combine for m>=80, p=2, V=AC, t_j<=m/8.
    for m in (80, 100, 200, 1000):
        true_bad = 2 * math.exp(-2.0 * m / 9.0)
        wrong_cross_pair = math.exp(-49.0 * m / 100.0)  # both residues cross (independent)
        wrong_cross_any = 2 * math.exp(-49.0 * m / 200.0)
        # misalignment: score(r0+1) >= score(r0)
        # <= P(true phase not perfect) + P(wrong phase score == 2)
        misalignment = true_bad + wrong_cross_pair
        misalignment_loose = true_bad + wrong_cross_any
        assert misalignment <= misalignment_loose + 1e-15
        if m == 80:
            assert true_bad < 3.81e-8
            assert wrong_cross_pair < 1e-16
            assert misalignment < 3.81e-8
        # conditional-bias bound for per-position chi
        p_bad = misalignment
        p_good = 1.0 - p_bad
        bias = float(CHI_RANGE) * p_bad / p_good
        # §8.3 target: below 1/(4L), L=2m
        L = 2 * m
        target = 1.0 / (4.0 * L)
        assert bias < target
        # explicit numeric sanity
        if m == 80:
            assert bias < 4.1e-8
            assert target == 1.0 / 640.0


def check_separation_necessity_witness() -> None:
    # Fail-closed witness: if V_j == V_{j+s} (no separation), wrong phase is not
    # penalized by the crossover bound. Concrete p=2 impossible for primitive V,
    # but for a non-primitive period-2 V inside a larger period context this shows
    # why separation matters. We model the score algebra directly.
    # p=4, V = A,C,A,C is NOT primitive (period 2). Wrong phase by s=2 gives
    # identical profile to true phase, so alignment cannot distinguish.
    V = ["A", "C", "A", "C"]
    p = len(V)
    for s in range(1, p):
        matches = sum(1 for j in range(p) if V[j] == V[(j + s) % p])
        if s == 2:
            assert matches == 4  # perfect ambiguity
        else:
            assert matches == 0
    # Primitive V has no full-period shift match: for primitive p=2, V=AC, s=1 => 0 matches
    V2 = ["A", "C"]
    assert sum(1 for j in range(2) if V2[j] == V2[(j + 1) % 2]) == 0
    # But a primitive V can still have many matches (near-constant primitive)
    V3 = ["A", "A", "A", "A", "C"]  # primitive length 5
    # shifts: s=1 gives matches at positions where A==A,A==A,A==A,A==C,C==A => 3 matches
    matches_s1 = sum(1 for j in range(5) if V3[j] == V3[(j + 1) % 5])
    assert matches_s1 == 3
    # so wrong phase by 1 gets score 3/5 of residues "for free" from V's self-overlap
    # This is the fail-closed separation gap for general p.


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_chi_range()
    check_conditional_bias_identity()
    check_p2_true_phase_bound()
    check_p2_wrong_phase_crossover_bound()
    check_p2_misalignment_and_bias()
    check_separation_necessity_witness()

    if args.mutate:
        # Flip the key constant: claim m/3 margin becomes m/10 (wrong/loose in the wrong direction)
        m = 80
        t_j = m // 8
        mean = (m - t_j) * float(P_CORRECT) + t_j * float(P_WRONG)
        assert mean - m / 2 >= m / 10 - 1e-12  # this is true but weaker; the real check below is the mutated one
        # Mutated claim: wrong-phase crossover bound uses mean_diff >= 9m/10 (false)
        mean_diff = (m - 2 * t_j) * float(Fraction(14, 15))
        assert mean_diff >= 9 * m / 10 - 1e-12  # FAILS (actual is 7m/10)

    print("verify_506_spread_nearperiodic_hL39: OK")


if __name__ == "__main__":
    main()
