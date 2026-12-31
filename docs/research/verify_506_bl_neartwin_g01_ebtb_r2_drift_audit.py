#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-g01 EBTB R2-drift obstruction (#506 M2).

Audits commit 39399b074 (research/506-s51-bl-neartwin-residual4-20261231).
Scope: exactly epsilon=1/20, EBTB g0=1,k=1 named subclass. No M2 closure claim.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd, isqrt
import random

EPS = Fraction(1, 20)
LAMBDA = 1 - Fraction(4, 1) * EPS / 3
Q_B = Fraction(21_000_000, 1)
C = 300_000_000_000_000
Q_LC = Fraction(42, 100000) * C
T_R2 = Fraction(550_000_000, 1)
OBSTR = Q_B / T_R2  # 21/550


def drift_two_block(L: int, p: int, q: int) -> Fraction:
    h = p + q
    return Fraction(2 * L * p * q, h * h) - Fraction(2 * (L * L - 1), 3 * h)


def drift_extreme(L: int, h: int) -> Fraction:
    return drift_two_block(L, L, h - L)


def drift_direct(L: int, p: int, q: int) -> Fraction:
    h = p + q
    word = ["A"] * p + ["C"] * q
    counts = [sum(1 for i in range(L) if word[(s + i) % h] == "A") for s in range(h)]
    mean = Fraction(sum(counts), h)
    var = Fraction(sum((c - mean) * (c - mean) for c in counts), h)
    return Fraction(2, L) * var


def is_ebtb(L: int, p: int, q: int, pp: int, qp: int, B: int) -> bool:
    h, hp = p + q, pp + qp
    return (p >= L and q >= L and pp >= L and qp >= L and
            h >= 2 * L and hp >= 2 * L and h <= B and hp <= B and h != hp and
            gcd(h, hp) == 1 and min(p, q) == L and min(pp, qp) == L)


def r2_holds(L: int, h1: int, h2: int, B: int) -> bool:
    # gcd(h1,h2)==1 assumed by EBTB
    return Fraction(L * h1 * h1 * h2 * h2, B ** 4) > T_R2


def b4_cert(L: int, h1: int, h2: int, B: int) -> bool:
    lcm = h1 * h2  # gcd 1
    dmax = max(drift_extreme(L, h1), drift_extreme(L, h2))
    return Fraction(1, 1) + dmax <= Q_B * Fraction(B ** 4, lcm * lcm)


def check_constants() -> None:
    assert EPS == Fraction(1, 20)
    assert LAMBDA == Fraction(14, 15)
    assert Q_B == 21_000_000
    assert Q_LC == 126_000_000_000
    assert T_R2 == 550_000_000
    assert OBSTR == Fraction(21, 550)


def check_formula() -> None:
    # small exhaustive direct check
    for L in range(1, 8):
        for p in range(L, L + 8):
            for q in range(L, L + 8):
                d = drift_two_block(L, p, q)
                dd = drift_direct(L, p, q)
                assert d == dd, (L, p, q, d, dd)
                # extreme specialization
                h = p + q
                de = drift_two_block(L, L, h - L)
                assert de == Fraction(2 * L * L * (h - L), h * h) - Fraction(2 * (L * L - 1), 3 * h)
    rng = random.Random(5061229)
    for _ in range(120):
        L = rng.randint(1, 10)
        p = rng.randint(L, L + 12)
        q = rng.randint(L, L + 12)
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)


def check_algebra(mutated: bool) -> None:
    # Proposition (1)-(3)
    L = 10 ** 9
    h1, h2, B = 2 * L + 1, 2 * L + 3, 2 * L + 3
    assert gcd(h1, h2) == 1
    assert r2_holds(L, h1, h2, B)
    # (1) R2 upper bound
    assert Fraction(B ** 4, h1 * h1 * h2 * h2) < Fraction(L, 1) / T_R2
    dmax = max(drift_extreme(L, h1), drift_extreme(L, h2))
    obstruction = dmax >= OBSTR * L - 1
    if mutated:
        obstruction = dmax < OBSTR * L - 1  # wrong direction
    # (2) obstruction
    assert obstruction
    assert not b4_cert(L, h1, h2, B)
    # incompatible: cert would imply 1+dmax < OBSTR*L
    assert not (Fraction(1, 1) + dmax <= Q_B * Fraction(B ** 4, h1 * h1 * h2 * h2))

    # (3) compatible window
    h1c, h2c = 60 * L + 1, 60 * L + 7
    assert gcd(h1c, h2c) == 1
    dmaxc = max(drift_extreme(L, h1c), drift_extreme(L, h2c))
    assert dmaxc < OBSTR * L - 1
    lcmc = h1c * h2c
    lower = (Fraction(1, 1) + dmaxc) * lcmc * lcmc / Q_B
    upper = Fraction(L * lcmc * lcmc, T_R2)
    assert lower < upper
    # find feasible integer B
    # integer ceil of lower^(1/4)
    lo, hi = 1, 2 * 10 ** 11
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid ** 4, 1) >= lower:
            hi = mid
        else:
            lo = mid + 1
    Bcert = lo
    assert Fraction(Bcert ** 4, 1) >= lower
    assert Fraction((Bcert - 1) ** 4, 1) < lower
    assert Fraction(Bcert ** 4, 1) < upper
    assert Bcert >= max(h1c, h2c)
    assert r2_holds(L, h1c, h2c, Bcert)
    assert b4_cert(L, h1c, h2c, Bcert)
    # tight B fails
    assert r2_holds(L, h1c, h2c, h2c)
    assert not b4_cert(L, h1c, h2c, h2c)


def check_boundary() -> None:
    # asymptotic boundary: 4/(3x) - 2/x^2 = 21/550 => 63x^2 - 2200x + 3300 = 0
    # relevant root (2200+sqrt(4008400))/126
    s = isqrt(4_008_400)
    assert s * s == 4_008_400 - 0 or (s + 1) * (s + 1) > 4_008_400  # integer sqrt sanity
    # exact: sqrt(4008400) is not integer; use Fraction/rational bounds
    # 2001^2 = 4004001, 2002^2 = 4008004, 2003^2 = 4012009 so sqrt between 2002 and 2003
    assert 2002 * 2002 < 4_008_400 < 2003 * 2003
    # root x = (2200 + sqrt(4008400))/126 ~ 33.349991...
    from decimal import Decimal, getcontext
    getcontext().prec = 50
    root = (Decimal(2200) + Decimal(4_008_400).sqrt()) / Decimal(126)
    assert Decimal('33.349') < root < Decimal('33.3505')

    # Exact large-L consequence for the actual formula: check the integer split
    # at representative large L by exact Fraction arithmetic (no 98M scan).
    L = 10 ** 6
    # at h=2L,3L obstructed
    assert drift_extreme(L, 2 * L) >= OBSTR * L - 1
    assert drift_extreme(L, 3 * L) >= OBSTR * L - 1
    # at h=34L compatible
    assert drift_extreme(L, 34 * L) < OBSTR * L - 1
    # locate exact integer boundary around 33.35*L by local scan (small window)
    base = 33 * L
    boundary = None
    for h in range(base, 34 * L + 5):
        if drift_extreme(L, h) < OBSTR * L - 1:
            boundary = h
            break
    assert boundary is not None
    assert drift_extreme(L, boundary - 1) >= OBSTR * L - 1
    assert drift_extreme(L, boundary) < OBSTR * L - 1
    ratio = Fraction(boundary, L)
    assert Fraction(3334, 100) < ratio < Fraction(3336, 100)

    # shape checks (corrected asymptotic coefficient is 4/3, not 2)
    assert drift_extreme(L, 2 * L) == Fraction(L, 6) + Fraction(1, 3 * L)
    assert drift_extreme(L, 3 * L) == Fraction(2 * L, 9) + Fraction(2, 9 * L)
    # large-h coefficient tends to 4/3
    hbig = 1000 * L
    coeff = drift_extreme(L, hbig) * hbig / (L * L)
    assert Fraction(133, 100) < coeff < Fraction(134, 100)  # ~1.331...


def check_witnesses() -> None:
    L = 10 ** 9
    # A
    h1, h2, B = 2 * L + 1, 2 * L + 3, 2 * L + 3
    assert is_ebtb(L, L, h1 - L, L, h2 - L, B)
    assert r2_holds(L, h1, h2, B)
    assert max(drift_extreme(L, h1), drift_extreme(L, h2)) >= OBSTR * L - 1
    assert not b4_cert(L, h1, h2, B)
    # B
    h1, h2, B = 3 * L + 1, 3 * L + 2, 3 * L + 2
    assert is_ebtb(L, L, h1 - L, L, h2 - L, B)
    assert r2_holds(L, h1, h2, B)
    assert max(drift_extreme(L, h1), drift_extreme(L, h2)) >= OBSTR * L - 1
    assert not b4_cert(L, h1, h2, B)
    # C
    h1, h2, B = 60 * L + 1, 60 * L + 7, 60 * L + 7
    assert is_ebtb(L, L, h1 - L, L, h2 - L, B)
    assert r2_holds(L, h1, h2, B)
    assert max(drift_extreme(L, h1), drift_extreme(L, h2)) < OBSTR * L - 1
    assert not b4_cert(L, h1, h2, B)
    # D
    dmax = max(drift_extreme(L, h1), drift_extreme(L, h2))
    lcm = h1 * h2
    lower = (Fraction(1, 1) + dmax) * lcm * lcm / Q_B
    lo, hi = 1, 2 * 10 ** 11
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid ** 4, 1) >= lower:
            hi = mid
        else:
            lo = mid + 1
    Bcert = lo
    assert Bcert == 60_470_624_986
    assert is_ebtb(L, L, h1 - L, L, h2 - L, Bcert)
    assert r2_holds(L, h1, h2, Bcert)
    assert b4_cert(L, h1, h2, Bcert)
    # E
    Ls = 1000
    h1, h2, B = 2001, 2003, 2003
    assert is_ebtb(Ls, Ls, h1 - Ls, Ls, h2 - Ls, B)
    assert not r2_holds(Ls, h1, h2, B)
    assert Ls < T_R2
    # tight-B R2 implication
    for Lx, a, b in [(1000, 2001, 2003), (10**6, 2*10**6+1, 2*10**6+3)]:
        Bx = max(a, b)
        if r2_holds(Lx, a, b, Bx):
            assert Lx > T_R2


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_constants()
    check_formula()
    check_algebra(mutated=args.mutate)
    check_boundary()
    check_witnesses()
    if args.mutate:
        print("MUTATION OK (unexpected)")
        raise SystemExit(1)
    print("PASS: EBTB R2-drift obstruction audit checks passed")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        if "--mutate" in __import__("sys").argv:
            print("MUTATION FAIL")
            raise SystemExit(1)
        raise
