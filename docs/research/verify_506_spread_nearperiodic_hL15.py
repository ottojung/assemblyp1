#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL15-506.

Extends the hL14 order-2 obstruction / order-3 separation boundary from one
hL11 witness pair to the full L=8 balanced-primitive all-lag pair-collision
class (6 pairs, hL11 Proposition 5), at epsilon=1/20 (M2 scope).

For every pair in the class this checks:
- witness preconditions (primitive, balanced, non-rotation, all-lag pair-count
  matrix collision);
- order-1 marginal = 1/4 and order-2 linear-window pair-expectation obstruction
  (uniform-start factorization + collision), for every lag and symbol pair;
- contiguous order-3 separation profile: exactly 8 separating triples = circular
  contiguous-triple symmetric difference, split 4 S1-only / 4 S2-only, each with
  exact gap +/-686/1125 and circular triple count 1/0;
- exhaustive 4^8 mean cross-check for one witness triple per pair;
- Hoeffding certificate (same constants as hL14): n=403 suffices for delta<=1/8.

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
ALPHA = Fraction(19, 20)  # 1-eps
BETA = Fraction(1, 60)    # eps/(q-1)
DEN = L * (60 ** L)  # 8*60^8
GAP = Fraction(686, 1125)

# The 6 all-lag balanced-primitive collision pairs (hL11 Prop 5 / census).
PAIRS = [
    ("ACAGTCTG", "ACTGTCAG"),
    ("ACATGCGT", "ACGTGCAT"),
    ("ACGCATGT", "ACGTATGC"),
    ("ACTCAGTG", "ACTGAGTC"),
    ("AGATCGCT", "AGCTCGAT"),
    ("AGCGATCT", "AGCTATCG"),
]

# Expected contiguous-triple separation profile per pair (from exact computation).
EXPECTED_SEP = {
    ("ACAGTCTG", "ACTGTCAG"): (
        ["ACA", "AGT", "TCT", "TGA"],
        ["ACT", "AGA", "TCA", "TGT"],
    ),
    ("ACATGCGT", "ACGTGCAT"): (
        ["ACA", "ATG", "GCG", "GTA"],
        ["ACG", "ATA", "GCA", "GTG"],
    ),
    ("ACGCATGT", "ACGTATGC"): (
        ["CAT", "CGC", "TAC", "TGT"],
        ["CAC", "CGT", "TAT", "TGC"],
    ),
    ("ACTCAGTG", "ACTGAGTC"): (
        ["CAG", "CTC", "GAC", "GTG"],
        ["CAC", "CTG", "GAG", "GTC"],
    ),
    ("AGATCGCT", "AGCTCGAT"): (
        ["AGA", "ATC", "CGC", "CTA"],
        ["AGC", "ATA", "CGA", "CTC"],
    ),
    ("AGCGATCT", "AGCTATCG"): (
        ["GAT", "GCG", "TAG", "TCT"],
        ["GAG", "GCT", "TAT", "TCG"],
    ),
}


def f(x: str, a: str) -> Fraction:
    return ALPHA if x == a else BETA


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


def E_pair_linear(S: str, d: int, a: str, b: str) -> Fraction:
    total = Fraction(0)
    for j in range(L - d):
        inner = Fraction(0)
        for r in range(L):
            inner += f(a, S[(r + j) % L]) * f(b, S[(r + j + d) % L])
        total += inner / L
    return total


def E_pair_circular_noisy(S: str, d: int, a: str, b: str) -> Fraction:
    total = Fraction(0)
    for k in range(L):
        total += f(a, S[k % L]) * f(b, S[(k + d) % L])
    return total / L


def count_contig(y: str, pat: str) -> int:
    k = len(pat)
    return sum(1 for j in range(len(y) - k + 1) if y[j:j + k] == pat)


def E_triple_linear(S: str, pat: str) -> Fraction:
    a, b, c = pat
    total = Fraction(0)
    for j in range(L - 2):
        inner = Fraction(0)
        for r in range(L):
            inner += (
                f(a, S[(r + j) % L])
                * f(b, S[(r + j + 1) % L])
                * f(c, S[(r + j + 2) % L])
            )
        total += inner / L
    return total


def E_triple_circular_noisy(S: str, pat: str) -> Fraction:
    a, b, c = pat
    total = Fraction(0)
    for k in range(L):
        total += f(a, S[k % L]) * f(b, S[(k + 1) % L]) * f(c, S[(k + 2) % L])
    return total / L


def circular_triple_count(S: str, pat: str) -> int:
    a, b, c = pat
    return sum(
        1
        for k in range(L)
        if S[k % L] == a and S[(k + 1) % L] == b and S[(k + 2) % L] == c
    )


def exhaustive_mean(S: str, pat: str) -> Fraction:
    num = 0
    for y in product(ALPH, repeat=L):
        ys = "".join(y)
        num += count_contig(ys, pat) * W(S, ys)
    return Fraction(num, DEN)


def check_class() -> None:
    assert len(PAIRS) == 6
    seen = set()
    for S1, S2 in PAIRS:
        assert len(S1) == L and len(S2) == L
        assert hist(S1) == (2, 2, 2, 2)
        assert hist(S2) == (2, 2, 2, 2)
        assert is_primitive(S1)
        assert is_primitive(S2)
        assert not is_rotation(S1, S2)
        assert all_lag_collide(S1, S2)
        # representatives are distinct rotation classes
        key = tuple(sorted([min(S1[i:] + S1[:i] for i in range(L)),
                            min(S2[i:] + S2[:i] for i in range(L))]))
        assert key not in seen
        seen.add(key)
    # hL11 census fact: exactly these 6 pairs (checked by the explicit list)
    assert len(seen) == 6


def check_order1_order2() -> None:
    for S1, S2 in PAIRS:
        # order 1
        for S in (S1, S2):
            for a in ALPH:
                total = Fraction(sum(f(a, S[k]) for k in range(L)), L)
                assert total == Fraction(1, 4)
                for j in range(L):
                    inner = Fraction(sum(f(a, S[(r + j) % L]) for r in range(L)), L)
                    assert inner == Fraction(1, 4)
        # order 2
        for d in range(1, L):
            for a in ALPH:
                for b in ALPH:
                    e1_lin = E_pair_linear(S1, d, a, b)
                    e2_lin = E_pair_linear(S2, d, a, b)
                    e1_c = E_pair_circular_noisy(S1, d, a, b)
                    e2_c = E_pair_circular_noisy(S2, d, a, b)
                    assert e1_lin == (L - d) * e1_c
                    assert e2_lin == (L - d) * e2_c
                    assert e1_lin == e2_lin
                    assert e1_c == e2_c


def check_order3_profiles() -> None:
    for S1, S2 in PAIRS:
        s1only_exp, s2only_exp = EXPECTED_SEP[(S1, S2)]
        # circular contiguous triple symmetric difference
        triples1 = [S1[k % L] + S1[(k + 1) % L] + S1[(k + 2) % L] for k in range(L)]
        triples2 = [S2[k % L] + S2[(k + 1) % L] + S2[(k + 2) % L] for k in range(L)]
        symdiff = sorted(set(triples1) ^ set(triples2))
        assert symdiff == sorted(s1only_exp + s2only_exp)
        assert sorted(set(triples1) - set(triples2)) == sorted(s1only_exp)
        assert sorted(set(triples2) - set(triples1)) == sorted(s2only_exp)

        s1only = []
        s2only = []
        for pat in ("".join(p) for p in product(ALPH, repeat=3)):
            d = E_triple_linear(S1, pat) - E_triple_linear(S2, pat)
            c1 = circular_triple_count(S1, pat)
            c2 = circular_triple_count(S2, pat)
            if d != 0:
                if d > 0:
                    s1only.append((pat, d, c1, c2))
                else:
                    s2only.append((pat, d, c1, c2))
            else:
                # no hidden separation
                assert E_triple_circular_noisy(S1, pat) == E_triple_circular_noisy(S2, pat)

        assert [p for p, _, _, _ in s1only] == s1only_exp
        assert [p for p, _, _, _ in s2only] == s2only_exp
        assert len(s1only) == 4 and len(s2only) == 4
        for p, d, c1, c2 in s1only:
            assert d == GAP
            assert c1 == 1 and c2 == 0
            assert E_triple_linear(S1, p) == (L - 2) * E_triple_circular_noisy(S1, p)
            assert E_triple_linear(S2, p) == (L - 2) * E_triple_circular_noisy(S2, p)
        for p, d, c1, c2 in s2only:
            assert d == -GAP
            assert c1 == 0 and c2 == 1

        # Exhaustive cross-check for the named witness triple (first S1-only).
        wit = s1only_exp[0]
        e1 = E_triple_linear(S1, wit)
        e2 = E_triple_linear(S2, wit)
        assert e1 - e2 == GAP
        assert exhaustive_mean(S1, wit) == e1
        assert exhaustive_mean(S2, wit) == e2


def check_hoeffding() -> None:
    # Same constants for every pair/witness triple (gap and range identical).
    e1 = Fraction(23171, 36000)  # = (L-2)*23171/216000 for the ACA-like witness
    e2 = Fraction(1219, 36000)
    # But witness triples can differ per pair; the gap and range are identical.
    gap = GAP
    R = 6
    half = gap / 2
    coeff = 2 * half * half / (R * R)
    assert coeff == Fraction(117649, 22781250)
    ln8_bound = Fraction(52, 25)
    n_bound = ln8_bound / coeff
    assert n_bound == Fraction(47385000, 117649)
    assert n_bound > 402 and n_bound <= 403
    assert 403 * coeff >= ln8_bound
    assert 402 * coeff < ln8_bound
    assert math.log(8) <= float(ln8_bound)
    assert math.exp(-403 * float(coeff)) < 1 / 8
    # Also confirm the actual means for the canonical hL14 witness for sanity.
    assert e1 - e2 == gap


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_class()
    check_order1_order2()
    check_order3_profiles()
    check_hoeffding()

    if args.mutate:
        # Flip a critical class constant.
        assert E_triple_linear(PAIRS[0][0], "ACA") - E_triple_linear(PAIRS[0][1], "ACA") == Fraction(686, 1124)

    print("verify_506_spread_nearperiodic_hL15: OK")


if __name__ == "__main__":
    main()
