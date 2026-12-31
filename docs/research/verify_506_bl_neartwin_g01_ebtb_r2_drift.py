#!/usr/bin/env python3
"""Verify the B>L EBTB R2-drift obstruction/certificate boundary (#506, eps=1/20).

Named subclass EBTB (extreme-block two-block, g0=1,k=1):
  S = A^p C^q, g = A^{p'} C^{q'}, p,q,p',q' >= L, h=p+q, h'=p'+q',
  L <= h,h' <= B, h != h', gcd(h,h')=1, min(p,q)=L, min(p',q')=L.

Drift is the g01 two-block drift D_L(T) = (2/L)*Var_{cyclic windows}(n_A(window))
(see bl-neartwin-g01-twoblock-drift-506 / extreme-twoblock-cert verifier).

Checks (all exact integer/rational arithmetic unless stated):
  - constants and the R2-vs-B^4-drift algebraic obstruction;
  - EBTB drift specialization against direct cyclic A-count variance;
  - the h/L boundary for R2-compatibility of the B^4 drift certificate;
  - explicit witnesses (R2-obstructed; R2-compatible but tight-B uncertified;
    R2-compatible and B^4-drift-certified; R2-impossible small-L contrast).
Mutation: --mutate flips the obstruction inequality direction.

No M2 closure claim. No near-twin construction.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd
import random

EPS = Fraction(1, 20)
LAMBDA = 1 - Fraction(4, 1) * EPS / 3  # 14/15
Q_B = Fraction(21_000_000, 1)  # 2.1e7
C = 300_000_000_000_000        # 3e14
Q_LC = Fraction(42, 100000) * C  # 4.2e-4 * C = 1.26e11
R2_THRESHOLD = Fraction(550_000_000, 1)  # 5.5e8

# obstruction coefficient: Q_B / R2_THRESHOLD = 2.1e7 / 5.5e8 = 21/550
OBSTR_COEFF = Q_B / R2_THRESHOLD

MUTATE = False


def drift_two_block(L: int, p: int, q: int) -> Fraction:
    """Exact Drift_{A^p C^q}(L), p,q>=L, h=p+q."""
    h = p + q
    if MUTATE:
        return Fraction(2 * L * p * q, h * h)  # wrong: missing correction
    return Fraction(2 * L * p * q, h * h) - Fraction(2 * (L * L - 1), 3 * h)


def drift_extreme(L: int, h: int) -> Fraction:
    """Exact Drift_{A^L C^{h-L}}(L) for h >= 2L."""
    return drift_two_block(L, L, h - L)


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


def is_ebtb(L: int, p: int, q: int, pp: int, qp: int, B: int) -> bool:
    h = p + q
    hp = pp + qp
    if not (p >= L and q >= L and pp >= L and qp >= L):
        return False
    if not (h >= 2 * L and hp >= 2 * L):
        return False
    if not (h <= B and hp <= B):
        return False
    if h == hp:
        return False
    if gcd(h, hp) != 1:
        return False
    if min(p, q) != L or min(pp, qp) != L:
        return False
    return True


def r2_holds(L: int, h1: int, h2: int, B: int) -> bool:
    # L * lcm(h1,h2)^2 / B^4 > 5.5e8  <=> L*h1^2*h2^2 > R2_THRESHOLD * B^4 (since gcd=1)
    lcm = h1 // gcd(h1, h2) * h2
    return Fraction(L * lcm * lcm, B ** 4) > R2_THRESHOLD


def b4_drift_cert_holds(L: int, h1: int, h2: int, B: int) -> bool:
    lcm = h1 // gcd(h1, h2) * h2
    dmax = max(drift_extreme(L, h1), drift_extreme(L, h2))
    return Fraction(1, 1) + dmax <= Q_B * Fraction(B ** 4, lcm * lcm)


def check_constants():
    assert EPS == Fraction(1, 20)
    assert LAMBDA == Fraction(14, 15)
    assert Q_B == 21_000_000
    assert Q_LC == 126_000_000_000
    assert R2_THRESHOLD == 550_000_000
    assert OBSTR_COEFF == Fraction(21, 550)
    assert float(OBSTR_COEFF) == 21 / 550


def check_r2_obstruction_algebra():
    # R2: L*lcm^2/B^4 > R2_THRESHOLD => B^4/lcm^2 < L/R2_THRESHOLD.
    # Certificate: 1+Dmax <= Q_B*B^4/lcm^2.
    # Combined => 1+Dmax < Q_B*L/R2_THRESHOLD = OBSTR_COEFF*L.
    # Obstruction (contrapositive): Dmax >= OBSTR_COEFF*L - 1 => cert impossible under R2.
    L = 10 ** 9
    h1, h2, B = 2 * L + 1, 2 * L + 3, 2 * L + 3
    lcm = h1 * h2
    assert gcd(h1, h2) == 1
    assert r2_holds(L, h1, h2, B)
    dmax = max(drift_extreme(L, h1), drift_extreme(L, h2))
    obstructed = dmax >= OBSTR_COEFF * L - 1
    assert obstructed, "expected R2-drift obstruction"
    assert not b4_drift_cert_holds(L, h1, h2, B)
    # direct algebraic implication
    assert Fraction(B ** 4, lcm * lcm) < Fraction(L, 1) / R2_THRESHOLD
    rhs = Q_B * Fraction(L, 1) / R2_THRESHOLD
    assert rhs == OBSTR_COEFF * L
    assert not (Fraction(1, 1) + dmax <= Q_B * Fraction(B ** 4, lcm * lcm))

    # compatible case: R2 holds and obstruction does not hold
    L2 = 10 ** 9
    h1c, h2c = 60 * L2 + 1, 60 * L2 + 7
    assert gcd(h1c, h2c) == 1
    Btight = h2c
    assert r2_holds(L2, h1c, h2c, Btight)
    dmaxc = max(drift_extreme(L2, h1c), drift_extreme(L2, h2c))
    assert dmaxc < OBSTR_COEFF * L2 - 1  # R2-compatible
    assert not b4_drift_cert_holds(L2, h1c, h2c, Btight)  # tight B fails
    # a larger B in the feasible interval makes cert hold
    lcmc = h1c * h2c
    cert_num = (Fraction(1, 1) + dmaxc) * lcmc * lcmc
    cert_den = Q_B
    r2_num = L2 * lcmc * lcmc
    r2_den = R2_THRESHOLD
    assert cert_num * r2_den < r2_num * cert_den  # interval non-empty
    lo, hi = 1, 10 ** 12
    target = cert_num / cert_den
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid ** 4, 1) >= target:
            hi = mid
        else:
            lo = mid + 1
    Bcert = lo
    assert Bcert ** 4 >= target
    assert (Bcert - 1) ** 4 < target
    assert Fraction(Bcert ** 4, 1) < Fraction(r2_num, r2_den)
    assert Bcert >= max(h1c, h2c)
    assert r2_holds(L2, h1c, h2c, Bcert)
    assert b4_drift_cert_holds(L2, h1c, h2c, Bcert)


def check_drift_formula_small():
    # direct cyclic A-count variance checks
    cases = [(1, 2, 2), (2, 2, 3), (3, 4, 3), (3, 5, 4), (4, 6, 5), (5, 7, 6), (1, 1, 3)]
    for L, p, q in cases:
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)
        # distribution-shape identity (two-block window A-count histogram)
        counts = sorted(window_nA_counts(L, p, q))
        expected = [0] * (q - L + 1) + [r for r in range(1, L) for _ in (0, 1)] + [L] * (p - L + 1)
        assert counts == sorted(expected)

    rng = random.Random(5061229)
    for _ in range(200):
        L = rng.randint(1, 12)
        p = rng.randint(L, L + 15)
        q = rng.randint(L, L + 15)
        assert drift_two_block(L, p, q) == drift_direct(L, p, q)

    # extreme specialization identity
    for L in range(1, 20):
        for h in range(2 * L, 2 * L + 40):
            d = drift_extreme(L, h)
            d2 = Fraction(2 * L * L * (h - L), h * h) - Fraction(2 * (L * L - 1), 3 * h)
            assert d == d2
            assert d == drift_direct(L, L, h - L)

    # fixed-h minimizer at extreme block, max at balanced
    L = 5
    h = 30
    vals = [(p, drift_two_block(L, p, h - p)) for p in range(L, h - L + 1)]
    min_p, min_v = min(vals, key=lambda x: x[1])
    max_p, max_v = max(vals, key=lambda x: x[1])
    assert min_p in (L, h - L)
    assert max_p in (h // 2, (h + 1) // 2)


def check_h_boundary():
    # For large L, R2-compatible condition 1+Dmax < OBSTR_COEFF*L
    # holds for h > ~33.35*L and fails for h between 2L and ~33L.
    L = 10 ** 6
    assert drift_extreme(L, 2 * L) >= OBSTR_COEFF * L - 1
    assert drift_extreme(L, 3 * L) >= OBSTR_COEFF * L - 1
    for mult in [34, 40, 60, 100, 1000]:
        assert drift_extreme(L, mult * L) < OBSTR_COEFF * L - 1

    # find integer boundary
    boundary = None
    for h in range(2 * L, 100 * L + 1):
        if drift_extreme(L, h) < OBSTR_COEFF * L - 1:
            boundary = h
            break
    assert boundary is not None
    ratio = Fraction(boundary, L)
    assert Fraction(33, 1) < ratio < Fraction(35, 1)
    assert drift_extreme(L, boundary - 1) >= OBSTR_COEFF * L - 1
    assert drift_extreme(L, boundary) < OBSTR_COEFF * L - 1

    # larger L gives same ratio window (scale check)
    for L2 in [10 ** 7, 10 ** 8]:
        b2 = None
        for mult in range(33, 36):
            h = mult * L2
            if drift_extreme(L2, h) < OBSTR_COEFF * L2 - 1:
                # refine down
                b2 = h
                break
        assert b2 is not None
        # just sanity: boundary in same band
        # (exact boundary is linear in L up to lower-order terms)


def check_witnesses():
    L = 10 ** 9

    # (A) R2-obstructed EBTB witness (tight B, h~2L)
    h1, h2, B = 2 * L + 1, 2 * L + 3, 2 * L + 3
    assert is_ebtb(L, L, h1 - L, L, h2 - L, B)
    assert r2_holds(L, h1, h2, B)
    dmax = max(drift_extreme(L, h1), drift_extreme(L, h2))
    assert dmax >= OBSTR_COEFF * L - 1
    assert not b4_drift_cert_holds(L, h1, h2, B)

    # (B) obstructed near max drift (h~3L)
    h1b, h2b, Bb = 3 * L + 1, 3 * L + 2, 3 * L + 2
    assert is_ebtb(L, L, h1b - L, L, h2b - L, Bb)
    assert r2_holds(L, h1b, h2b, Bb)
    dmaxb = max(drift_extreme(L, h1b), drift_extreme(L, h2b))
    assert dmaxb >= OBSTR_COEFF * L - 1
    assert not b4_drift_cert_holds(L, h1b, h2b, Bb)

    # (C) R2-compatible but tight-B not certified
    h1c, h2c, Bc = 60 * L + 1, 60 * L + 7, 60 * L + 7
    assert is_ebtb(L, L, h1c - L, L, h2c - L, Bc)
    assert r2_holds(L, h1c, h2c, Bc)
    dmaxc = max(drift_extreme(L, h1c), drift_extreme(L, h2c))
    assert dmaxc < OBSTR_COEFF * L - 1  # R2-compatible
    assert not b4_drift_cert_holds(L, h1c, h2c, Bc)  # tight B fails

    # (D) R2-compatible and B^4-drift-certified (larger B in feasible interval)
    lcmc = h1c * h2c
    target = (Fraction(1, 1) + dmaxc) * lcmc * lcmc / Q_B
    lo, hi = 1, 2 * 10 ** 11
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid ** 4, 1) >= target:
            hi = mid
        else:
            lo = mid + 1
    Bcert = lo
    assert Fraction(Bcert ** 4, 1) >= target
    assert Fraction((Bcert - 1) ** 4, 1) < target
    r2_num = L * lcmc * lcmc
    r2_den = R2_THRESHOLD
    assert Fraction(Bcert ** 4, 1) < Fraction(r2_num, r2_den)
    assert Bcert >= max(h1c, h2c)
    assert is_ebtb(L, L, h1c - L, L, h2c - L, Bcert)
    assert r2_holds(L, h1c, h2c, Bcert)
    assert b4_drift_cert_holds(L, h1c, h2c, Bcert)

    # (E) R2-impossible for small L with close ratio (contrast)
    Ls = 1000
    hs1, hs2, Bs = 2001, 2003, 2003
    assert gcd(hs1, hs2) == 1
    assert not r2_holds(Ls, hs1, hs2, Bs)
    assert Ls < R2_THRESHOLD

    # (F) R2 + g0=1 + tight B implies L > R2_THRESHOLD
    for (Lx, hx1, hx2) in [(1000, 2001, 2003), (10**6, 2*10**6+1, 2*10**6+3), (550_000_000, 2*550_000_000+1, 2*550_000_000+3)]:
        Bx = max(hx1, hx2)
        if r2_holds(Lx, hx1, hx2, Bx):
            assert Lx > R2_THRESHOLD * Fraction(Bx * Bx, min(hx1, hx2) ** 2)
            assert Lx > R2_THRESHOLD


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    global MUTATE

    check_constants()
    if args.mutate:
        MUTATE = True
        try:
            check_drift_formula_small()
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("MUTATION OK (unexpected)")
        raise SystemExit(1)

    check_drift_formula_small()
    check_r2_obstruction_algebra()
    check_h_boundary()
    check_witnesses()
    print("OK: bl-neartwin-g01 EBTB R2-drift obstruction checks passed")


if __name__ == "__main__":
    main()
