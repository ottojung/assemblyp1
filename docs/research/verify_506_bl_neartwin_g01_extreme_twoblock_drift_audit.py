#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-g01-extreme-twoblock-cert-506.md.

Audits commit 7ac8fb691 (EBTB g0=1,k=1 drift-certificate boundary note).
Stdlib only.

Usage:
  python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift_audit.py
  python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift_audit.py --mutate
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd
import random

EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3
C = 3 * 10**14
Q_B = Fraction(21_000_000, 1)
Q_LC = Fraction(42, 100000) * C

MUTATE = False


def drift_two_block(L: int, p: int, q: int) -> Fraction:
    h = p + q
    if MUTATE:
        # wrong mutation: drops the (L^2-1)/(3h) correction
        return Fraction(2 * L * p * q, h * h)
    return Fraction(2 * L * p * q, h * h) - Fraction(2 * (L * L - 1), 3 * h)


def window_counts(L: int, p: int, q: int):
    h = p + q
    word = ["A"] * p + ["C"] * q
    return [sum(1 for i in range(L) if word[(s + i) % h] == "A") for s in range(h)]


def drift_direct(L: int, p: int, q: int) -> Fraction:
    h = p + q
    counts = window_counts(L, p, q)
    mean = Fraction(sum(counts), h)
    var = Fraction(sum((c - mean) * (c - mean) for c in counts), h)
    return Fraction(2, L) * var


def check_constants():
    assert EPS == Fraction(1, 20)
    assert LAMBDA == Fraction(14, 15)
    assert C == 300000000000000
    assert Q_B == 21 * 10**6
    assert Q_LC == 126000000000


def check_formula_and_specialization():
    rng = random.Random(20261231)
    # direct enumeration agreement
    for L, p, q in [(1, 1, 1), (1, 2, 2), (2, 2, 3), (3, 4, 3), (5, 7, 6), (4, 9, 5)]:
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)
    for _ in range(120):
        L = rng.randint(1, 10)
        p = rng.randint(L, L + 12)
        q = rng.randint(L, L + 12)
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)

    # EBTB specialization identity
    for L in range(1, 25):
        for h in range(2 * L, 2 * L + 40):
            ext = drift_two_block(L, L, h - L)
            formula = Fraction(2 * L * L * (h - L), h * h) - Fraction(2 * (L * L - 1), 3 * h)
            assert ext == formula
            # block swap same
            assert drift_two_block(L, h - L, L) == ext


def check_bounds():
    rng = random.Random(50677)
    for L in range(1, 30):
        # extreme is minimizer over fixed h among p>=L
        for h in range(2 * L, 2 * L + 40):
            d_ext = drift_two_block(L, L, h - L)
            for p in range(L, h - L + 1):
                q = h - p
                d = drift_two_block(L, p, q)
                assert d >= d_ext
                assert d <= Fraction(L, 2)
            # nonnegative and <=L/2 for extreme
            assert d_ext >= 0
            assert d_ext <= Fraction(L, 2)
    # max near 3L
    for L in [2, 5, 10, 30, 60]:
        vals = [(h, drift_two_block(L, L, h - L)) for h in range(2 * L, 200 * L)]
        best_h, best_v = max(vals, key=lambda x: x[1])
        assert abs(best_h - 3 * L) <= 2
        assert best_v > Fraction(L, 6)
        assert best_v < Fraction(L, 2)
        # asymptotic ~2L/9 (loose)
        assert best_v > Fraction(2 * L, 10)
        assert best_v < Fraction(3 * L, 10)
    # decreases to 0 as h -> infinity (large h)
    for L in [2, 10, 50]:
        d_large = drift_two_block(L, L, 10**6 - L)
        assert d_large < Fraction(1, 100)  # O(L^2/h)


def check_witnesses_and_certificate():
    def cert(L, h, hp, B):
        assert gcd(h, hp) == 1 and h != hp
        dS = drift_two_block(L, L, h - L)
        dg = drift_two_block(L, L, hp - L)
        Dmax = max(dS, dg)
        threshold = Q_B * Fraction(B**4, (h * hp) ** 2)
        return Dmax, threshold, Fraction(1, 1) + Dmax <= threshold

    # certified small witness L=3,h=6,h'=7,B=7
    Dmax, thr, ok = cert(3, 6, 7, 7)
    assert Dmax == Fraction(104, 147)
    assert ok

    # certified explicit witness L=100,h=201,h'=202,B=202
    Dmax, thr, ok = cert(100, 201, 202, 202)
    assert ok
    assert Dmax < Fraction(100, 2)
    # also it's the small-drift side
    assert Dmax < 30  # much less than L/2=50

    # large-L tight-B non-certified witness
    L = 10**9
    Dmax, thr, ok = cert(L, 2 * L + 1, 2 * L + 3, 2 * L + 3)
    assert not ok
    assert Dmax > Fraction(L, 7)
    # NOTE: note text states "< Q_B/10" for threshold, but actual threshold is ~Q_B.
    # The defensible claim is "certificate fails by a large factor".
    assert thr > Q_B * Fraction(99, 100)
    assert thr < Q_B * Fraction(101, 100)
    assert Fraction(1, 1) + Dmax > 5 * thr  # large-factor failure is true

    # large-B certified variant
    Dmax2, thr2, ok2 = cert(L, 2 * L + 1, 2 * L + 3, 10**15)
    assert ok2
    assert thr2 > 10**20

    # balanced-window obstruction consistency (imported contrast)
    B = 2**20000
    Lb = 10**9
    p = B // 2
    q = B // 2 - 1
    p2 = B // 2 - 1
    q2 = B // 2 - 2
    h = p + q
    hp = p2 + q2
    assert gcd(h, hp) == 1
    DmaxB = max(drift_two_block(Lb, p, q), drift_two_block(Lb, p2, q2))
    thresholdB = Q_B * Fraction(B**4, (h * hp) ** 2)
    assert DmaxB > Fraction(Lb, 2) - 1
    assert thresholdB < Q_B * Fraction(1001, 1000)
    assert Fraction(1, 1) + DmaxB > thresholdB


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    global MUTATE
    if args.mutate:
        MUTATE = True
        try:
            check_formula_and_specialization()
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("MUTATION FAIL: mutated formula was not detected")
        raise SystemExit(1)

    check_constants()
    check_formula_and_specialization()
    check_bounds()
    check_witnesses_and_certificate()
    print("OK")


if __name__ == "__main__":
    main()
