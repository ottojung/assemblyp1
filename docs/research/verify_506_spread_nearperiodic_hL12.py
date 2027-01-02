#!/usr/bin/env python3
"""Verify spread-nearperiodic-hL12-506 (M2, h=L, epsilon=1/20).

Claim: the hL11 all-lag cross-symbol pair-count mean-matrix collision pair
S1=ACAGTCTG, S2=ACTGTCAG (L=8, balanced D_eff=6, primitive, non-rotation)
does NOT have identical full noisy read laws at epsilon=1/20. A full-string
(higher-order, non-pair) observation separates them, with explicit constants.

Read model (M2, h=L): one read is Y_j = S_{R+j}, R uniform on Z_L, iid
symmetric substitution with epsilon=1/20. So
  P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j}),
  f_x(a)=19/20 if x==a else 1/60.
Exact integer representation: P_S(y) = W_S(y) / (L * 60^L),
W_S(y)=sum_r 57^{m(r,y)}, m(r,y)=#{j : y_j == S_{r+j}}.

Stdlib only; python3 -I.  --mutate flips one key assertion and exits 1.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import random
import sys

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}
Q = 4
EPS = Fraction(1, 20)
L = 8
S1 = "ACAGTCTG"
S2 = "ACTGTCAG"


def rot_idx(s: str, r: int) -> list[int]:
    t = s[r:] + s[:r]
    return [IDX[c] for c in t]


def is_primitive(s: str) -> bool:
    n = len(s)
    return not any(n % p == 0 and s[:p] * (n // p) == s for p in range(1, n))


def rotations(s: str) -> set[str]:
    return {s[r:] + s[:r] for r in range(len(s))}


def histogram(s: str) -> tuple[int, ...]:
    return tuple(s.count(c) for c in ALPH)


def pair_matrix(s: str, d: int) -> list[list[int]]:
    n = len(s)
    m = [[0] * Q for _ in range(Q)]
    for j in range(n):
        a = IDX[s[j]]
        b = IDX[s[(j + d) % n]]
        m[a][b] += 1
    return m


def all_lag_pair_matrices_equal(s1: str, s2: str) -> bool:
    n = len(s1)
    return all(pair_matrix(s1, d) == pair_matrix(s2, d) for d in range(1, n))


# --- exact read-law weights ---

POW57 = [57 ** m for m in range(L + 1)]
R1 = [rot_idx(S1, r) for r in range(L)]
R2 = [rot_idx(S2, r) for r in range(L)]
DENOM = L * (60 ** L)  # common denominator for P_S(y)


def weight(S_rots: list[list[int]], y: tuple[int, ...]) -> int:
    total = 0
    for Sr in S_rots:
        m = ((y[0] == Sr[0]) + (y[1] == Sr[1]) + (y[2] == Sr[2]) + (y[3] == Sr[3])
             + (y[4] == Sr[4]) + (y[5] == Sr[5]) + (y[6] == Sr[6]) + (y[7] == Sr[7]))
        total += POW57[m]
    return total


def compute_diff_stats() -> dict:
    count_diff = 0
    max_diff = 0
    max_y = None
    tv_num = 0
    w1_at = None
    w2_at = None
    # also record a specific witness y0 = S1
    y0 = tuple(IDX[c] for c in S1)
    w1_y0 = None
    w2_y0 = None
    for y in product(range(Q), repeat=L):
        a = weight(R1, y)
        b = weight(R2, y)
        if y == y0:
            w1_y0, w2_y0 = a, b
        if a != b:
            count_diff += 1
            d = abs(a - b)
            if d > max_diff:
                max_diff = d
                max_y = y
                w1_at, w2_at = a, b
        tv_num += abs(a - b)
    return {
        "count_diff": count_diff,
        "max_diff": max_diff,
        "max_y": max_y,
        "w1_at_max": w1_at,
        "w2_at_max": w2_at,
        "tv_num": tv_num,
        "y0": y0,
        "w1_y0": w1_y0,
        "w2_y0": w2_y0,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    # --- witness identity / hL11 properties ---
    assert S1 == "ACAGTCTG"
    assert S2 == "ACTGTCAG"
    assert len(S1) == L == 8
    assert histogram(S1) == (2, 2, 2, 2)
    assert histogram(S2) == (2, 2, 2, 2)
    assert is_primitive(S1)
    assert is_primitive(S2)
    assert S2 not in rotations(S1)
    assert all_lag_pair_matrices_equal(S1, S2), "hL11 precondition: all-lag pair matrices must collide"

    # channel sanity
    for a in ALPH:
        s = sum(Fraction(19, 20) if x == a else Fraction(1, 60) for x in ALPH)
        assert s == 1

    stats = compute_diff_stats()

    # explicit witness y0 = S1 itself
    y0 = stats["y0"]
    assert y0 == tuple(IDX[c] for c in "ACAGTCTG")
    w1_y0, w2_y0 = stats["w1_y0"], stats["w2_y0"]
    assert w1_y0 == 111429167674504
    assert w2_y0 == 68603450504
    diff_y0 = w1_y0 - w2_y0
    assert diff_y0 == 111360564224000

    # full law differs
    assert stats["count_diff"] == 32080
    assert stats["max_diff"] == 111360564224000
    assert stats["max_y"] == y0  # max difference at y0=S1
    assert stats["w1_at_max"] == w1_y0
    assert stats["w2_at_max"] == w2_y0

    # exact probabilities
    p1_y0 = Fraction(w1_y0, DENOM)
    p2_y0 = Fraction(w2_y0, DENOM)
    sep = p1_y0 - p2_y0
    assert sep == Fraction(108750551, 1312200000)
    assert p1_y0 == Fraction(13928645959313, 167961600000000)
    assert p2_y0 == Fraction(8575431313, 167961600000000)
    assert sep > 0

    # total variation distance (exact)
    tv = Fraction(stats["tv_num"], 2 * DENOM)
    assert tv == Fraction(19033258993, 20503125000)
    # sanity float
    tvf = float(tv)
    assert 0.928 < tvf < 0.929

    # the separating statistic is a full-string indicator (higher-order than pair counts)
    # T(y) = [y == y0] has E[T|S1]-E[T|S2] = P_{S1}(y0)-P_{S2}(y0) = sep > 0.
    # This is not representable as a lag-d pair-count matrix statistic.
    assert sep != 0

    if args.mutate:
        # flip the key boundary: claim laws are identical
        assert stats["count_diff"] == 0

    print("hL12 witness pair: S1={}, S2={}, L={}, eps=1/20".format(S1, S2, L))
    print("hL11 precondition: all-lag pair-count matrices collide = {}".format(
        all_lag_pair_matrices_equal(S1, S2)))
    print("full read law differs: count_diff={} / {} (of 4^L)".format(stats["count_diff"], 4 ** L))
    print("max-diff witness y0 = {} (=S1)".format("".join(ALPH[i] for i in y0)))
    print("W1(y0)={}, W2(y0)={}, diff={}".format(w1_y0, w2_y0, diff_y0))
    print("P_S1(y0) = {}".format(p1_y0))
    print("P_S2(y0) = {}".format(p2_y0))
    print("separation P_S1(y0)-P_S2(y0) = {} (~{:.12f})".format(sep, float(sep)))
    print("TV(P_S1,P_S2) = {} (~{:.12f})".format(tv, tvf))
    print("conclusion: all-lag pair-matrix collision DOES NOT imply identical full noisy read law;")
    print("  full-string indicator T(y)=[y==y0] separates (higher-order, non-pair).")
    print("verify_506_spread_nearperiodic_hL12: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
