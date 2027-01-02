#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL14-506.

Checks the order-2 linear-window pair-expectation obstruction and the explicit
blind contiguous-order-3 (ACA-count) separator with Hoeffding certificate for
the hL11/hL12 witness pair, at epsilon=1/20, L=8 (M2 scope).

Stdlib only; python3 -I; exact Fraction/integer arithmetic. The exhaustive
mean cross-check enumerates all 4^8 read strings.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product

L = 8
Q = 4
ALPH = "ACGT"
EPS = Fraction(1, 20)
ALPHA = Fraction(19, 20)  # 1-eps
BETA = Fraction(1, 60)    # eps/(q-1)
S1 = "ACAGTCTG"
S2 = "ACTGTCAG"
DEN = L * (60 ** L)  # 8*60^8


def f(x: str, a: str) -> Fraction:
    return ALPHA if x == a else BETA


def is_primitive(s: str) -> bool:
    n = len(s)
    return not any(s == s[d:] + s[:d] for d in range(1, n) if n % d == 0)


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and any(a[i:] + a[:i] == b for i in range(len(a)))


def hist(s: str):
    return tuple(s.count(c) for c in ALPH)


def W(S: str, y: str) -> int:
    total = 0
    for r in range(L):
        m = sum(1 for j in range(L) if y[j] == S[(r + j) % L])
        total += 57 ** m
    return total


def circular_pair_matrix(S: str, d: int):
    # M_{a,b} = sum_{k=0}^{L-1} [S_k==a and S_{k+d}==b]
    mat = [[0] * Q for _ in range(Q)]
    idx = {c: i for i, c in enumerate(ALPH)}
    for k in range(L):
        a = S[k % L]
        b = S[(k + d) % L]
        mat[idx[a]][idx[b]] += 1
    return mat


def E_pair_linear(S: str, d: int, a: str, b: str) -> Fraction:
    # sum_{j=0}^{L-1-d} (1/L) sum_{r=0}^{L-1} f_a(S_{r+j})*f_b(S_{r+j+d})
    total = Fraction(0)
    for j in range(L - d):
        inner = Fraction(0)
        for r in range(L):
            inner += f(a, S[(r + j) % L]) * f(b, S[(r + j + d) % L])
        total += inner / L
    return total


def E_pair_circular_noisy(S: str, d: int, a: str, b: str) -> Fraction:
    # (1/L) * sum_{k=0}^{L-1} f_a(S_k)*f_b(S_{k+d})
    total = Fraction(0)
    for k in range(L):
        total += f(a, S[k % L]) * f(b, S[(k + d) % L])
    return total / L


def count_contig(y: str, pat: str) -> int:
    k = len(pat)
    return sum(1 for j in range(len(y) - k + 1) if y[j:j + k] == pat)


def E_triple_linear(S: str, pat: str) -> Fraction:
    # sum_{j=0}^{L-3} (1/L) sum_r f_a(S_{r+j})*f_b(S_{r+j+1})*f_c(S_{r+j+2})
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


def check_preconditions() -> None:
    assert len(S1) == L and len(S2) == L
    assert hist(S1) == (2, 2, 2, 2)
    assert hist(S2) == (2, 2, 2, 2)
    assert is_primitive(S1)
    assert is_primitive(S2)
    assert not is_rotation(S1, S2)
    # hL11: all-lag pair-count mean matrices collide
    for d in range(1, L):
        assert circular_pair_matrix(S1, d) == circular_pair_matrix(S2, d)
    # hL12 separation witness (sanity)
    y0 = S1
    assert W(S1, y0) - W(S2, y0) == 111360564224000


def check_order1_marginal() -> None:
    # E[1{Y_j == a}] = (1/L) sum_k f_a(S_k) = 1/4 for balanced S.
    for S in (S1, S2):
        for a in ALPH:
            total = Fraction(0)
            for k in range(L):
                total += f(a, S[k])
            assert total / L == Fraction(1, 4)
            # also per-position average over r is the same
            for j in range(L):
                inner = Fraction(sum(f(a, S[(r + j) % L]) for r in range(L)), L)
                assert inner == Fraction(1, 4)


def check_order2_obstruction() -> None:
    # Uniform-start factorization and collision for every lag and symbol pair.
    for d in range(1, L):
        for a in ALPH:
            for b in ALPH:
                e1_lin = E_pair_linear(S1, d, a, b)
                e2_lin = E_pair_linear(S2, d, a, b)
                e1_c = E_pair_circular_noisy(S1, d, a, b)
                e2_c = E_pair_circular_noisy(S2, d, a, b)
                # factorization: linear window = (L-d) * circular noisy expectation
                assert e1_lin == (L - d) * e1_c
                assert e2_lin == (L - d) * e2_c
                # collision (hL11 consequence)
                assert e1_lin == e2_lin
                assert e1_c == e2_c


def check_order3_separator() -> None:
    # Exactly the 8 symmetric-diff contiguous triples separate.
    c1 = {S1[k:] + S1[:k] for k in range(L)}  # not needed
    triples1 = [S1[k % L] + S1[(k + 1) % L] + S1[(k + 2) % L] for k in range(L)]
    triples2 = [S2[k % L] + S2[(k + 1) % L] + S2[(k + 2) % L] for k in range(L)]
    symdiff = sorted(set(triples1) ^ set(triples2))
    assert symdiff == ["ACA", "ACT", "AGA", "AGT", "TCA", "TCT", "TGA", "TGT"]

    diffs = []
    for pat in ("".join(p) for p in product(ALPH, repeat=3)):
        d = E_triple_linear(S1, pat) - E_triple_linear(S2, pat)
        if d != 0:
            diffs.append(pat)
    assert sorted(diffs) == symdiff

    # Explicit constants for ACA.
    pat = "ACA"
    assert circular_triple_count(S1, pat) == 1
    assert circular_triple_count(S2, pat) == 0
    e1c = E_triple_circular_noisy(S1, pat)
    e2c = E_triple_circular_noisy(S2, pat)
    assert e1c == Fraction(23171, 216000)
    assert e2c == Fraction(1219, 216000)
    e1 = E_triple_linear(S1, pat)
    e2 = E_triple_linear(S2, pat)
    assert e1 == (L - 2) * e1c
    assert e2 == (L - 2) * e2c
    assert e1 == Fraction(23171, 36000)
    assert e2 == Fraction(1219, 36000)
    gap = e1 - e2
    assert gap == Fraction(686, 1125)

    # The symmetric-diff structure: S1-only give +gap, S2-only give -gap.
    s1_only = sorted(set(triples1) - set(triples2))
    s2_only = sorted(set(triples2) - set(triples1))
    assert s1_only == ["ACA", "AGT", "TCT", "TGA"]
    assert s2_only == ["ACT", "AGA", "TCA", "TGT"]
    for p in s1_only:
        assert E_triple_linear(S1, p) - E_triple_linear(S2, p) == gap
        assert circular_triple_count(S1, p) == 1
        assert circular_triple_count(S2, p) == 0
    for p in s2_only:
        assert E_triple_linear(S1, p) - E_triple_linear(S2, p) == -gap
        assert circular_triple_count(S1, p) == 0
        assert circular_triple_count(S2, p) == 1

    # Exhaustive cross-check (independent of the factorization formula).
    assert exhaustive_mean(S1, "ACA") == e1
    assert exhaustive_mean(S2, "ACA") == e2


def check_hoeffding_certificate() -> None:
    e1 = Fraction(23171, 36000)
    e2 = Fraction(1219, 36000)
    gap = e1 - e2
    half = gap / 2
    R = 6  # T(Y) in {0,...,L-2} = {0,...,6}
    # Hoeffding one-sided: P(G_n - E[G_n] <= -half) <= exp(-2*n*half^2/R^2)
    coeff = 2 * half * half / (R * R)
    assert coeff == Fraction(117649, 22781250)
    # delta <= 1/8, ln(8) <= 52/25
    ln8_bound = Fraction(52, 25)
    # n >= ln(8)/coeff => 403 suffices
    n_bound = ln8_bound / coeff
    assert n_bound == Fraction(47385000, 117649)
    assert n_bound > 402
    assert n_bound <= 403
    n = 403
    assert n * coeff >= ln8_bound
    assert 402 * coeff < ln8_bound
    # numeric sanity (not the proof)
    import math

    assert math.log(8) <= float(ln8_bound)
    assert math.exp(-n * float(coeff)) < 1 / 8
    assert math.exp(-n * float(coeff)) <= 0.12478


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_preconditions()
    check_order1_marginal()
    check_order2_obstruction()
    check_order3_separator()
    check_hoeffding_certificate()

    if args.mutate:
        # Flip the critical separation constant.
        assert E_triple_linear(S1, "ACA") - E_triple_linear(S2, "ACA") == Fraction(
            686, 1124
        )

    print("verify_506_spread_nearperiodic_hL14: OK")


if __name__ == "__main__":
    main()
