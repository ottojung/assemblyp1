#!/usr/bin/env python3
"""Verifier for bl-neartwin-g01-extreme-twoblock-cert-506.md (#506 M2, epsilon=1/20).

Checks the extreme-block two-block (EBTB) drift specialization, its upper
bound, and the B^4 drift-certificate boundary on explicit named instances.
Stdlib only.

Usage:
  python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py
  python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py --mutate
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd
import random

EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3  # 14/15
C = 3 * 10**14
Q_B = Fraction(21_000_000, 1)  # 2.1e7
Q_LC = Fraction(42, 100000) * C  # 4.2e-4 * C = 1.26e11

MUTATE = False


def drift_two_block(L: int, p: int, q: int) -> Fraction:
    """Exact Drift_{A^p C^q}(L), p,q>=L>=1, h=p+q."""
    h = p + q
    if MUTATE:
        return Fraction(2 * L * p * q, h * h)  # wrong: missing correction
    return Fraction(2 * L * p * q, h * h) - Fraction(2 * (L * L - 1), 3 * h)


def window_nA_counts(L: int, p: int, q: int):
    h = p + q
    word = ["A"] * p + ["C"] * q
    return [sum(1 for i in range(L) if word[(s + i) % h] == "A") for s in range(h)]


def drift_direct(L: int, p: int, q: int) -> Fraction:
    h = p + q
    counts = window_nA_counts(L, p, q)
    mean = Fraction(sum(counts), h)
    var = Fraction(sum((c - mean) * (c - mean) for c in counts), h)
    return Fraction(2, L) * var


def check_constants():
    assert EPS == Fraction(1, 20)
    assert LAMBDA == Fraction(14, 15)
    assert C == 300000000000000
    assert Q_B == 21 * 10**6
    assert Q_LC == 126000000000


def check_formula_small():
    rng = random.Random(5061229)
    cases = [(1, 2, 2), (2, 2, 3), (3, 4, 3), (3, 5, 4), (4, 6, 5), (5, 7, 6), (1, 1, 3)]
    for L, p, q in cases:
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)
        counts = sorted(window_nA_counts(L, p, q))
        expected = [0] * (q - L + 1) + [r for r in range(1, L) for _ in (0, 1)] + [L] * (p - L + 1)
        assert counts == sorted(expected)
    for _ in range(200):
        L = rng.randint(1, 12)
        p = rng.randint(L, L + 15)
        q = rng.randint(L, L + 15)
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)


def check_ebtb_specialization():
    # EBTB: min(p,q)=L. Specialization and bounds.
    rng = random.Random(5061231)
    for L in range(1, 40):
        # min over fixed h at extreme
        for h in range(2 * L, 2 * L + 60):
            d_ext = drift_two_block(L, L, h - L)
            d_ext_formula = Fraction(2 * L * L * (h - L), h * h) - Fraction(2 * (L * L - 1), 3 * h)
            assert d_ext == d_ext_formula
            # extreme is <= balanced for same h
            for p in range(L, h - L + 1):
                q = h - p
                d = drift_two_block(L, p, q)
                assert d >= d_ext - Fraction(0, 1)  # min at p=L
                assert d <= Fraction(L, 2)
        # global upper bound over h>=2L for extreme: <= L/2 (equality only L==1,h==2)
        for h in range(2 * L, 2 * L + 200):
            d_ext = drift_two_block(L, L, h - L)
            assert d_ext >= 0
            assert d_ext <= Fraction(L, 2)
    # max over h for fixed L is near 3L
    for L in [2, 5, 10, 30, 60]:
        best_h = max(range(2 * L, 400 * L), key=lambda h: drift_two_block(L, L, h - L))
        assert abs(best_h - 3 * L) <= 2
        # and the max is about 2L/9
        best = drift_two_block(L, L, best_h)
        assert best < Fraction(L, 2)
        assert best > Fraction(L, 6)


def check_b4_certificate():
    # B^4 drift certificate for an EBTB pair:
    # 1 + Dmax <= Q_B * B^4 / lcm(h,h')^2.
    def cert_holds(L, h, hp, B):
        assert gcd(h, hp) == 1
        assert h != hp
        dS = drift_two_block(L, L, h - L)
        dg = drift_two_block(L, L, hp - L)
        Dmax = max(dS, dg)
        return Fraction(1, 1) + Dmax <= Q_B * Fraction(B**4, (h * hp) ** 2), Dmax

    # Concrete certified EBTB witness (explicit).
    ok, Dmax = cert_holds(100, 201, 202, 202)
    assert ok
    assert Dmax < Fraction(100, 2)

    # Another: L=3, h=6,h'=7,B=7
    ok2, Dmax2 = cert_holds(3, 6, 7, 7)
    assert ok2
    assert Dmax2 == Fraction(104, 147)

    # Same shape, large L: not certified when B is tight (threshold ~Q_B vs drift ~L/6)
    ok3, Dmax3 = cert_holds(10**9, 2 * 10**9 + 1, 2 * 10**9 + 3, 2 * 10**9 + 3)
    assert not ok3
    assert Dmax3 > Fraction(10**9, 7)

    # But becomes certified if B is very large relative to lcm (certificate is conditional)
    ok4, _ = cert_holds(10**9, 2 * 10**9 + 1, 2 * 10**9 + 3, 10**15)
    assert ok4

    # Non-EBTB (balanced-window) obstruction witness from drift note (consistency)
    L = 10**9
    B = 2**20000
    p = B // 2
    q = B // 2 - 1
    p2 = B // 2 - 1
    q2 = B // 2 - 2
    h = p + q
    hp = p2 + q2
    assert gcd(h, hp) == 1
    Dmax = max(drift_two_block(L, p, q), drift_two_block(L, p2, q2))
    threshold = Q_B * Fraction(B**4, (h * hp) ** 2)
    assert Dmax > Fraction(L, 2) - 1
    assert threshold < Q_B * Fraction(1001, 1000)
    assert Fraction(1, 1) + Dmax > threshold


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    global MUTATE
    if args.mutate:
        MUTATE = True
        try:
            check_formula_small()
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("MUTATION FAIL: mutated formula was not detected")
        raise SystemExit(1)

    check_constants()
    check_formula_small()
    check_ebtb_specialization()
    check_b4_certificate()
    print("OK")


if __name__ == "__main__":
    main()
