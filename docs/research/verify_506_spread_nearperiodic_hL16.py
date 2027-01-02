#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL16-506.

Class extension of hL12/hL13 to the full L=8 balanced-primitive all-lag
pair-collision class (6 pairs, hL11 Prop 5), at epsilon=1/20 (M2 scope).

For every pair this checks:
- preconditions (primitive, balanced (2,2,2,2), non-rotation, all-lag
  cross-symbol pair-count matrix collision);
- full noisy read-law separation over all 4^8 reads (exact integer W counts):
  diff/same counts, max absolute numerator difference, maximizer y0==S1;
- explicit separation constants: P(S1|S1)=P(S2|S2), P(S2|S1)=P(S1|S2),
  gamma = E[g|S1] = -E[g|S2] with g=[Y==S1]-[Y==S2];
- exhaustive 4^8 mean cross-check of E[g|S] for every pair;
- Hoeffding certificate for known-candidate rule (G_n>0 => S1):
  n >= 2*ln(1/delta)/gamma^2, ln(8)<=52/25 => n_min == 606 for delta<=1/8.

Stdlib only; python3 -I; exact Fraction/integer arithmetic.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction
from itertools import product

L = 8
Q = 4
ALPH = "ACGT"
EPS = Fraction(1, 20)
ALPHA = Fraction(19, 20)
BETA = Fraction(1, 60)
DEN = L * (60 ** L)  # 8*60^8

# The 6 all-lag balanced-primitive collision pairs (hL11 Prop 5).
PAIRS = [
    ("ACAGTCTG", "ACTGTCAG"),
    ("ACATGCGT", "ACGTGCAT"),
    ("ACGCATGT", "ACGTATGC"),
    ("ACTCAGTG", "ACTGAGTC"),
    ("AGATCGCT", "AGCTCGAT"),
    ("AGCGATCT", "AGCTATCG"),
]

EXPECTED_P_S1_S1 = Fraction(13928645959313, 167961600000000)
EXPECTED_P_S2_S1 = Fraction(8575431313, 167961600000000)
EXPECTED_GAMMA = Fraction(108750551, 1312200000)
EXPECTED_DIFF = 32080
EXPECTED_SAME = 33456
EXPECTED_MAXDIFF = 111360564224000
EXPECTED_N_MIN = 606
# rational Hoeffding sufficient bound for delta<=1/8: 2*(52/25)/gamma^2
HOEFF_BOUND = Fraction(104, 25) / (EXPECTED_GAMMA * EXPECTED_GAMMA)


def is_primitive(s: str) -> bool:
    n = len(s)
    return not any(s == s[d:] + s[:d] for d in range(1, n) if n % d == 0)


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and any(a[i:] + a[:i] == b for i in range(len(a)))


def hist(s: str):
    return tuple(s.count(c) for c in ALPH)


def pair_matrix(S: str, d: int):
    mat = [[0] * Q for _ in range(Q)]
    idx = {c: i for i, c in enumerate(ALPH)}
    for k in range(L):
        mat[idx[S[k % L]]][idx[S[(k + d) % L]]] += 1
    return mat


def all_lag_collide(S1: str, S2: str) -> bool:
    return all(pair_matrix(S1, d) == pair_matrix(S2, d) for d in range(1, L))


def W(S: str, y: str) -> int:
    total = 0
    for r in range(L):
        m = sum(1 for j in range(L) if y[j] == S[(r + j) % L])
        total += 57 ** m
    return total


def check_preconditions():
    assert len(PAIRS) == 6
    seen = set()
    for S1, S2 in PAIRS:
        assert len(S1) == L and len(S2) == L
        assert set(S1) <= set(ALPH) and set(S2) <= set(ALPH)
        assert is_primitive(S1)
        assert is_primitive(S2)
        assert not is_rotation(S1, S2)
        assert hist(S1) == (2, 2, 2, 2)
        assert hist(S2) == (2, 2, 2, 2)
        assert all_lag_collide(S1, S2)
        key = tuple(sorted((S1, S2)))
        assert key not in seen
        seen.add(key)
    # hL11 class size for balanced primitive all-lag collision representatives
    # is 6; we check this fixed list exhaustively below by property, not by a
    # fresh census here (the census is hL11's job).


def full_law_stats(S1: str, S2: str):
    diff = 0
    same = 0
    maxdiff = 0
    maxy = None
    # also accumulate means for g=[Y==S1]-[Y==S2]
    sum_g_w1 = 0  # sum g(y)*W_{S1}(y)
    sum_g_w2 = 0
    for yt in product(ALPH, repeat=L):
        y = "".join(yt)
        w1 = W(S1, y)
        w2 = W(S2, y)
        if w1 != w2:
            diff += 1
            d = abs(w1 - w2)
            if d > maxdiff:
                maxdiff = d
                maxy = y
        else:
            same += 1
        g = (1 if y == S1 else 0) - (1 if y == S2 else 0)
        if g:
            sum_g_w1 += g * w1
            sum_g_w2 += g * w2
    return diff, same, maxdiff, maxy, Fraction(sum_g_w1, DEN), Fraction(sum_g_w2, DEN)


def check_pair(S1: str, S2: str):
    diff, same, maxdiff, maxy, eg1, eg2 = full_law_stats(S1, S2)
    assert diff == EXPECTED_DIFF
    assert same == EXPECTED_SAME
    assert diff + same == Q ** L
    assert maxdiff == EXPECTED_MAXDIFF
    # S1 is the explicit maximizer (the exact-match read).
    assert abs(W(S1, S1) - W(S2, S1)) == EXPECTED_MAXDIFF
    assert maxy == S1

    p_S1_S1 = Fraction(W(S1, S1), DEN)
    p_S1_S2 = Fraction(W(S1, S2), DEN)
    p_S2_S1 = Fraction(W(S2, S1), DEN)
    p_S2_S2 = Fraction(W(S2, S2), DEN)

    assert p_S1_S1 == EXPECTED_P_S1_S1
    assert p_S2_S2 == EXPECTED_P_S1_S1
    assert p_S1_S2 == EXPECTED_P_S2_S1
    assert p_S2_S1 == EXPECTED_P_S2_S1

    gamma = p_S1_S1 - p_S1_S2
    gamma2 = p_S2_S1 - p_S2_S2
    assert gamma == EXPECTED_GAMMA
    assert gamma2 == -EXPECTED_GAMMA

    # Exhaustive mean cross-check.
    assert eg1 == gamma
    assert eg2 == -gamma

    # Hoeffding certificate constants.
    assert HOEFF_BOUND == Fraction(550998028800000000, 909744795600277)
    n_min = (HOEFF_BOUND.numerator + HOEFF_BOUND.denominator - 1) // HOEFF_BOUND.denominator
    assert n_min == EXPECTED_N_MIN
    assert Fraction(n_min, 1) >= HOEFF_BOUND
    assert Fraction(n_min - 1, 1) < HOEFF_BOUND
    hoeff = math.exp(-n_min * float(EXPECTED_GAMMA) ** 2 / 2)
    assert hoeff < Fraction(1, 8)
    assert hoeff < 0.124786
    return {
        "pair": (S1, S2),
        "diff": diff,
        "same": same,
        "maxdiff": maxdiff,
        "gamma": gamma,
        "n_min": n_min,
        "hoeff": hoeff,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_preconditions()
    results = []
    for S1, S2 in PAIRS:
        results.append(check_pair(S1, S2))

    # Cross-pair uniformity: all constants identical.
    for r in results:
        assert r["diff"] == EXPECTED_DIFF
        assert r["same"] == EXPECTED_SAME
        assert r["maxdiff"] == EXPECTED_MAXDIFF
        assert r["gamma"] == EXPECTED_GAMMA
        assert r["n_min"] == EXPECTED_N_MIN

    if args.mutate:
        # Flip one critical assertion.
        assert results[0]["gamma"] != EXPECTED_GAMMA

    print("verify_506_spread_nearperiodic_hL16: OK")
    print(f"  pairs={len(results)} L={L} eps={EPS}")
    print(f"  diff={EXPECTED_DIFF} same={EXPECTED_SAME} maxdiff={EXPECTED_MAXDIFF}")
    print(f"  gamma={EXPECTED_GAMMA} (~{float(EXPECTED_GAMMA):.12f})")
    print(f"  Hoeffding n_min(delta<=1/8)={EXPECTED_N_MIN}")


if __name__ == "__main__":
    main()
