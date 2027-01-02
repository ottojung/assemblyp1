#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL18-506.

Blind (candidate-identity-free) read-mode selector for the L=8 balanced-
primitive all-lag collision class.  Extends hL17 by removing candidate
identity: the estimator receives only the read stream (and observes read
length L=8 from the reads), not the 12-candidate list.

Checks:
- preconditions (6 pairs, primitive, balanced, non-rotation, all-lag
  collision) as in hL11/hL16;
- for every source S in the 12-class, exact global mode of P_S over all
  Sigma^8 is exactly the 8 rotation strings of S (exhaustive 4^8);
- global non-rotation gap is the same constant for all 12 sources and is
  strictly smaller than the within-class pair-mate gap gamma from hL17
  (so the pair-mate is not the global hardest non-rotation competitor);
- count of hardest non-rotation competitors is 32 per source;
- blind rotation-mode selector Hoeffding-union certificate:
  M = 4^L - L non-rotation competitors, gamma_global, n_min for delta<=1/8.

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
DEN = L * (60 ** L)  # 8*60^8

PAIRS = [
    ("ACAGTCTG", "ACTGTCAG"),
    ("ACATGCGT", "ACGTGCAT"),
    ("ACGCATGT", "ACGTATGC"),
    ("ACTCAGTG", "ACTGAGTC"),
    ("AGATCGCT", "AGCTCGAT"),
    ("AGCGATCT", "AGCTATCG"),
]
CANDS = [s for pair in PAIRS for s in pair]
NAMES = []
for i, (a, b) in enumerate(PAIRS, 1):
    NAMES.extend([f"P{i}a", f"P{i}b"])

EXPECTED_SELF_W = 111429167674504
EXPECTED_SELF = Fraction(13928645959313, 167961600000000)  # hL16/hL17
EXPECTED_PAIR_GAMMA = Fraction(108750551, 1312200000)  # hL16/hL17, within C
EXPECTED_GLOBAL_GAMMA = Fraction(2280701423, 27993600000)
EXPECTED_GLOBAL_BEST_W = 1955499370504
EXPECTED_HARD_NONROT_COUNT = 32
DELTA = Fraction(1, 8)
M_NONROT = 4 ** L - L  # 65528
# rational bound: ln(524224) < 1317/100 since exp(13.17) > 524224
LN_M_OVER_DELTA_UPPER = Fraction(1317, 100)
EXPECTED_N_MIN = 3969


def is_primitive(s: str) -> bool:
    n = len(s)
    return not any(s == s[d:] + s[:d] for d in range(1, n) if n % d == 0)


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and any(a[i:] + a[:i] == b for i in range(len(a)))


def rot(s: str, k: int) -> str:
    return s[k:] + s[:k]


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
    assert len(CANDS) == 12
    assert len(set(CANDS)) == 12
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


def check_global_mode():
    all_y = ["".join(p) for p in product(ALPH, repeat=L)]
    assert len(all_y) == 4 ** L
    worst_gap = None
    for idx, S in enumerate(CANDS):
        wS = W(S, S)
        assert wS == EXPECTED_SELF_W
        assert Fraction(wS, DEN) == EXPECTED_SELF
        rots = {rot(S, k) for k in range(L)}
        assert len(rots) == L  # primitive
        # rotations tie exactly
        for r in rots:
            assert W(S, r) == wS
        # exhaustive non-rotation scan
        best_nonrot = -1
        count_best = 0
        best_y = None
        for y in all_y:
            if y in rots:
                continue
            w = W(S, y)
            if w > best_nonrot:
                best_nonrot = w
                count_best = 1
                best_y = y
            elif w == best_nonrot:
                count_best += 1
        assert best_nonrot == EXPECTED_GLOBAL_BEST_W
        assert count_best == EXPECTED_HARD_NONROT_COUNT
        gap = Fraction(wS - best_nonrot, DEN)
        assert gap == EXPECTED_GLOBAL_GAMMA
        assert gap > 0
        # pair-mate is easier than global hardest non-rotation
        mate = CANDS[idx ^ 1]
        gap_mate = Fraction(wS - W(S, mate), DEN)
        assert gap_mate == EXPECTED_PAIR_GAMMA
        assert gap < gap_mate
        # hardest non-rotation is not in C
        assert best_y not in CANDS
        if worst_gap is None or gap < worst_gap:
            worst_gap = gap
    assert worst_gap == EXPECTED_GLOBAL_GAMMA
    return worst_gap


def check_certificate():
    M = M_NONROT
    delta = DELTA
    assert M == 4 ** L - L
    # ln(M/delta) < 1317/100
    val = Fraction(M, 1) / delta
    assert val == Fraction(4 ** L - L, 1) / DELTA
    assert math.exp(float(LN_M_OVER_DELTA_UPPER)) > float(val)
    rhs = Fraction(2, 1) * LN_M_OVER_DELTA_UPPER / (EXPECTED_GLOBAL_GAMMA * EXPECTED_GLOBAL_GAMMA)
    n_min = (rhs.numerator + rhs.denominator - 1) // rhs.denominator
    assert n_min == EXPECTED_N_MIN
    assert Fraction(n_min, 1) >= rhs
    assert Fraction(n_min - 1, 1) < rhs
    hoeff = M * math.exp(-n_min * float(EXPECTED_GLOBAL_GAMMA) ** 2 / 2)
    assert hoeff < float(delta)
    assert hoeff < 0.1247
    hoeff_prev = M * math.exp(-(n_min - 1) * float(EXPECTED_GLOBAL_GAMMA) ** 2 / 2)
    assert hoeff_prev > 0.1247  # sanity: boundary
    return n_min, hoeff, rhs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_preconditions()
    worst_gap = check_global_mode()
    n_min, hoeff, rhs = check_certificate()

    if args.mutate:
        # Flip one critical assertion.
        assert worst_gap != EXPECTED_GLOBAL_GAMMA

    print("verify_506_spread_nearperiodic_hL18: OK")
    print(f"  candidates={len(CANDS)} pairs={len(PAIRS)} L={L} eps={EPS}")
    print(f"  self={EXPECTED_SELF} (W={EXPECTED_SELF_W})")
    print(f"  global_nonrot_gamma={EXPECTED_GLOBAL_GAMMA} (~{float(EXPECTED_GLOBAL_GAMMA):.12f})")
    print(f"  pair_mate_gamma(hL17)={EXPECTED_PAIR_GAMMA} (~{float(EXPECTED_PAIR_GAMMA):.12f})")
    print(f"  hardest_nonrot_count_per_source={EXPECTED_HARD_NONROT_COUNT}")
    print(f"  M_nonrot={M_NONROT}  union Hoeffding n_min(delta<=1/8)={n_min}")
    print(f"  union bound at n_min={hoeff:.12f}")


if __name__ == "__main__":
    main()
