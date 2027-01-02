#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL17-506.

Known-class (12-candidate union) extension of hL16: relaxes known-pair to
"true source in the 12-string L=8 balanced-primitive all-lag collision class"
with candidate identities known but pair identity unknown.  M2 scope only.

Checks:
- preconditions (6 pairs, primitive, balanced, non-rotation, all-lag
  collision) as in hL11/hL16;
- exact 12x12 probability matrix P_S(c)=W_S(c)/(L*60^L) by direct formula;
- self probabilities all equal to hL16 constant;
- matrix symmetric; off-diagonal values are exactly 4 rationals and the
  pair-mate is the unique maximizer (smallest gap = gamma);
- for every source, min competitor gap is gamma = 108750551/1312200000
  (attained at the pair mate, and only there among the 4 values? actually
  pair-mate gives gamma; others give larger gaps);
- known-class union Hoeffding certificate: for n >= 2*ln(11/delta)/gamma^2,
  11*exp(-n*gamma^2/2) <= delta; rational bound ln(88) < 112/25 gives
  n_min = 1305 for delta <= 1/8.

Stdlib only; python3 -I; exact Fraction/integer arithmetic.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction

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

EXPECTED_SELF = Fraction(13928645959313, 167961600000000)
EXPECTED_PAIR_OFFDIAG = Fraction(8575431313, 167961600000000)
EXPECTED_GAMMA = Fraction(108750551, 1312200000)
EXPECTED_OFFDIAGS = {
    Fraction(8575431313, 167961600000000),
    Fraction(5278001, 167961600000000),
    Fraction(88103, 11197440000000),
    Fraction(48329, 167961600000000),
}
DELTA = Fraction(1, 8)
# rational bound: ln(88) < 112/25 since exp(4.48) > 88
LN_88_UPPER = Fraction(112, 25)
EXPECTED_N_MIN = 1305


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


def compute_matrix():
    return [[Fraction(W(S, c), DEN) for c in CANDS] for S in CANDS]


def check_matrix(mat):
    # self values
    for i in range(12):
        assert mat[i][i] == EXPECTED_SELF
    # symmetry
    for i in range(12):
        for j in range(12):
            assert mat[i][j] == mat[j][i]
    # off-diagonal value set
    off = {mat[i][j] for i in range(12) for j in range(12) if i != j}
    assert off == EXPECTED_OFFDIAGS
    # pair-mate is the max offdiag (hardest competitor)
    max_off = max(off)
    assert max_off == EXPECTED_PAIR_OFFDIAG
    for k in range(6):
        i, j = 2 * k, 2 * k + 1
        assert mat[i][j] == EXPECTED_PAIR_OFFDIAG
        assert mat[j][i] == EXPECTED_PAIR_OFFDIAG
        # within-pair gap
        assert mat[i][i] - mat[i][j] == EXPECTED_GAMMA
        assert mat[j][j] - mat[j][i] == EXPECTED_GAMMA
    # min gap per source is gamma, attained at pair mate
    for i in range(12):
        gaps = [(j, mat[i][i] - mat[i][j]) for j in range(12) if j != i]
        min_gap = min(g for _, g in gaps)
        assert min_gap == EXPECTED_GAMMA
        minimizers = [j for j, g in gaps if g == min_gap]
        # pair mate is always a minimizer
        mate = i ^ 1  # 0<->1,2<->3,...
        assert mate in minimizers
        # in this class the pair mate is the unique hardest competitor
        assert minimizers == [mate]


def check_certificate():
    # ln(88) < 112/25
    assert math.exp(float(LN_88_UPPER)) > 88
    rhs = Fraction(2, 1) * LN_88_UPPER / (EXPECTED_GAMMA * EXPECTED_GAMMA)
    n_min = (rhs.numerator + rhs.denominator - 1) // rhs.denominator
    assert n_min == EXPECTED_N_MIN
    assert Fraction(n_min, 1) >= rhs
    assert Fraction(n_min - 1, 1) < rhs
    # actual Hoeffding-union bound at n_min
    hoeff = 11 * math.exp(-n_min * float(EXPECTED_GAMMA) ** 2 / 2)
    assert hoeff < float(DELTA)
    assert hoeff < 0.12446
    # n_min-1 fails the rational sufficient condition (and is just above by actual)
    hoeff_prev = 11 * math.exp(-(n_min - 1) * float(EXPECTED_GAMMA) ** 2 / 2)
    assert hoeff_prev > 0.12488  # sanity: near boundary
    return n_min, hoeff, rhs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_preconditions()
    mat = compute_matrix()
    check_matrix(mat)
    n_min, hoeff, rhs = check_certificate()

    if args.mutate:
        # Flip one critical assertion.
        assert mat[0][1] != EXPECTED_PAIR_OFFDIAG

    print("verify_506_spread_nearperiodic_hL17: OK")
    print(f"  candidates={len(CANDS)} pairs={len(PAIRS)} L={L} eps={EPS}")
    print(f"  self={EXPECTED_SELF}")
    print(f"  offdiag_values={len(EXPECTED_OFFDIAGS)} max_offdiag(pair-mate)={EXPECTED_PAIR_OFFDIAG}")
    print(f"  gamma={EXPECTED_GAMMA} (~{float(EXPECTED_GAMMA):.12f})")
    print(f"  union Hoeffding n_min(delta<=1/8, 11 competitors)={n_min}")
    print(f"  union bound at n_min={hoeff:.12f}")


if __name__ == "__main__":
    main()
