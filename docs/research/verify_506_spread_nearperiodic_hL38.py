#!/usr/bin/env python3
"""Verify hL38 (spread near-periodic h=L, p|L alignment boundary) for #506 M2.

Stdlib only. Deterministic.
"""
from __future__ import annotations

import argparse
import math
from math import comb


def binom_tail_leq(n: int, p: float, k: int) -> float:
    # P(Bin(n,p) <= k)
    return sum(comb(n, j) * (p ** j) * ((1 - p) ** (n - j)) for j in range(0, k + 1))


def hoeffding_lower_tail(n: int, p: float, k: int) -> float:
    # P(X <= k) where X~Bin(n,p), mu=n*p > k
    mu = n * p
    if k >= mu:
        return 1.0
    return math.exp(-2 * (mu - k) * (mu - k) / n)


def residue_majority_stats(m: int, defect_count: int = 0) -> dict:
    """Background residue: m positions, defect_count are true non-V_j, rest true V_j.
    Conservative: only non-defect positions can be observed as V_j with prob 0.95;
    defect positions are counted as not-V_j.
    """
    n_good = m - defect_count
    # exact: X = number of good positions observed as V_j
    p_good = 0.95
    threshold = m // 2
    exact_bad = binom_tail_leq(n_good, p_good, threshold)
    hoeff = hoeffding_lower_tail(n_good, p_good, threshold)
    # for m==2,defect 0 also compute detailed outcome probabilities
    out = {
        "m": m,
        "defects": defect_count,
        "n_good": n_good,
        "threshold": threshold,
        "exact_bad": exact_bad,
        "hoeffding_bad": hoeff,
    }
    if m == 2 and defect_count == 0:
        # exact rational-like by hand
        out["p_both_correct"] = 0.95 * 0.95
        out["p_one_each"] = 2 * 0.95 * 0.05
        out["p_both_wrong"] = 0.05 * 0.05
        out["p_clean_correct"] = 0.95 * 0.95
        out["p_not_clean"] = 1 - 0.95 * 0.95
    return out


def is_primitive_word(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def rotate_right(s: str, r: int) -> str:
    r %= len(s)
    return s[-r:] + s[:-r] if r else s


def hamming(a: str, b: str) -> int:
    assert len(a) == len(b)
    return sum(x != y for x, y in zip(a, b))


def min_rotation_distance(s: str) -> int:
    n = len(s)
    return min(hamming(s, rotate_right(s, r)) for r in range(1, n))


def make_witness_F2(L: int) -> tuple[str, str, int]:
    assert L % 2 == 0 and L >= 4
    p = L // 2
    V = "A" * (p - 1) + "C"
    Vprime = "C" + "A" * (p - 2) + "C"  # differs at index 0
    S = V + Vprime
    assert len(S) == L
    return V, S, p


def check_A(mutated: bool = False) -> None:
    # m=2, no defects
    s2 = residue_majority_stats(2, 0)
    assert abs(s2["p_clean_correct"] - 0.9025) < 1e-15
    assert abs(s2["p_not_clean"] - 0.0975) < 1e-15
    assert abs(s2["p_one_each"] - 0.095) < 1e-15
    assert abs(s2["p_both_wrong"] - 0.0025) < 1e-15
    # exact bad for m=2 means <=1 good out of 2
    assert abs(s2["exact_bad"] - 0.0975) < 1e-12

    # larger m
    s8 = residue_majority_stats(8, 1)
    assert s8["exact_bad"] < 3.76e-3
    assert s8["hoeffding_bad"] < 0.135
    s40 = residue_majority_stats(40, 5)
    assert s40["exact_bad"] < 3.81e-11
    assert s40["hoeffding_bad"] < 4.40e-5
    s80 = residue_majority_stats(80, 10)
    target_exact = 7.11e-21
    target_hoeff = 1.94e-9
    if mutated:
        target_exact = 1e-30  # impossible, forces failure
    assert s80["exact_bad"] < target_exact
    assert s80["hoeffding_bad"] < target_hoeff

    # monotone sanity
    assert residue_majority_stats(16, 2)["exact_bad"] < s8["exact_bad"]
    assert residue_majority_stats(160, 20)["exact_bad"] < s80["exact_bad"]
    print("A ok")


def check_B(mutated: bool = False) -> None:
    # Corollary B union bound
    s80 = residue_majority_stats(80, 10)
    # m=80, p<=L/80, take L <= 2^20 for a concrete bound, also symbolic
    L = 10**6
    p = L // 80
    union = p * s80["exact_bad"]
    limit = 2 ** (-10)  # absurdly loose; real is ~1e-16
    if mutated:
        limit = 0.0
    assert union < 1e-15
    assert union < limit
    # also the stated symbolic bound L * 8.881185e-23 for L<=2^60 is conservative relative to exact m=80 tail
    assert s80["exact_bad"] < 8.881185e-23 * 100  # per residue
    print("B ok")


def check_C(mutated: bool = False) -> None:
    # concrete witness instances
    for L in [400, 402, 404, 408, 410, 500, 512]:
        V, S, p = make_witness_F2(L)
        assert len(S) == L
        assert len(V) == p
        assert L // p == 2
        # one defect relative to V^{2}
        t = hamming(S, V + V)
        assert t == 1
        # D(S, rot_p S) = 2
        d = hamming(S, rotate_right(S, p))
        assert d == 2
        # near-periodic
        assert min_rotation_distance(S) <= 2
        # primitive
        assert is_primitive_word(S)
        # all-residues-clean probability for m=2
        p_clean = 0.9025 ** p
        # should be tiny for these L
        if L == 400:
            assert p_clean < 1.23e-9
        if mutated and L == 400:
            assert p_clean > 0.1
    # exponential decay
    p400 = 0.9025 ** 200
    p200 = 0.9025 ** 100
    assert p400 < p200 < 0.36
    assert p400 < 1.23e-9
    # boundary for small L
    assert 0.9025 ** 10 < 0.36
    print("C ok")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    check_A(args.mutate)
    check_B(args.mutate)
    check_C(args.mutate)
    print("OK: hL38 spread-nearperiodic checks passed")


if __name__ == "__main__":
    main()
