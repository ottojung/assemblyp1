#!/usr/bin/env python3
"""Verifier for bl-neartwin-g01-twoblock-drift-506.md (#506 M2, epsilon=1/20).

Checks the exact two-block window-composition drift formula for the named
g0=1,k=1 two-block subclass, the drift-certificate boundary, and the
spreadnext-style high-drift obstruction witness. Stdlib only, deterministic.

Usage:
  python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py
  python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py --mutate
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import random
import sys

# Fixed constants (scope lock)
EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3  # 14/15
C = 3 * 10**14
V5 = Fraction(45472, 855)
C_B = Fraction(1, 1)  # placeholder, computed below
# c_B = ln2/(684*v5) is irrational; use exact rational bounds only where needed.
# For the drift certificate we use Q_B, Q_LC, kappa as in prior notes.
Q_B = Fraction(21_000_000, 1)  # 2.1e7
Q_LC = Fraction(42, 10000) * C  # 4.2e-4 * C = 1.26e11
KAPPA_NUM = Fraction(1808, 100)  # 18.08
# kappa = 18.08/(C*c_B); c_B = ln2/(684*v5). Use the decimal-consistent rational
# approximation only through the imported identities checked below.
LN2 = None  # not needed exactly

# Use exact rational kappa bound consistent with prior notes:
# c_B = ln2/(684*v5) > 1.9e-5, kappa = 18.08/(C*c_B) < 3.171e-9
# But better to use the exact symbolic form via Fractions where possible.
# For the concrete witness we need numeric comparison; use Decimal-like Fraction.

V5_VAL = V5
C_B_RAT = None  # irrational; handle via bounds


def c_b_bounds():
    # ln2 bounds
    ln2_lo = Fraction(6931471805599453, 10**16)
    ln2_hi = Fraction(6931471805599454, 10**16)
    den = 684 * V5_VAL
    return ln2_lo / den, ln2_hi / den


def kappa_bounds():
    c_lo, c_hi = c_b_bounds()
    # kappa = 18.08/(C*c_B)
    k_lo = KAPPA_NUM / (C * c_hi)
    k_hi = KAPPA_NUM / (C * c_lo)
    return k_lo, k_hi


MUTATE = False

def drift_two_block(L: int, p: int, q: int) -> Fraction:
    """Exact Drift_T(L) for T=A^p C^q, h=p+q, p>=L, q>=L."""
    h = p + q
    # Drift_T(L) = 2*L*p*q/h^2 - 2*(L^2-1)/(3*h)
    if MUTATE:
        # wrong: drop the second term
        return Fraction(2 * L * p * q, h * h)
    return Fraction(2 * L * p * q, h * h) - Fraction(2 * (L * L - 1), 3 * h)


def var_nA_two_block(L: int, p: int, q: int) -> Fraction:
    h = p + q
    return Fraction(L * L * p * q, h * h) - Fraction(L * (L * L - 1), 3 * h)


def window_nA_counts(L: int, p: int, q: int):
    """Return list of n_A over all cyclic windows (length h)."""
    h = p + q
    word = ['A'] * p + ['C'] * q
    out = []
    for s in range(h):
        out.append(sum(1 for i in range(L) if word[(s + i) % h] == 'A'))
    return out


def drift_direct_from_windows(L: int, p: int, q: int) -> Fraction:
    h = p + q
    counts = window_nA_counts(L, p, q)
    mean = Fraction(sum(counts), h)
    # Drift_T = (1/L)(Var(n_A) + Var(n_C)) = (2/L)Var(n_A)
    var = Fraction(sum((c - mean) * (c - mean) for c in counts), h)
    return Fraction(2, L) * var


def check_constants():
    assert EPS == Fraction(1, 20)
    assert LAMBDA == Fraction(14, 15)
    assert C == 300000000000000
    assert Q_B == Fraction(21, 1) * 10**6
    assert Q_LC == Fraction(42, 10000) * C
    c_lo, c_hi = c_b_bounds()
    # c_B around 1.9035e-5
    assert c_lo > Fraction(19, 10**6)
    assert c_hi < Fraction(191, 10**7)
    k_lo, k_hi = kappa_bounds()
    assert k_lo > Fraction(316, 10**11)
    assert k_hi < Fraction(317, 10**11)
    # G0
    G0 = Fraction(111, 10000) * C
    assert G0 == 3330000000000
    return G0


def check_drift_formula():
    # Exact formula matches direct window computation for small cases.
    rng = random.Random(5061229)
    cases = [
        (3, 4, 3),
        (3, 5, 4),
        (4, 6, 5),
        (5, 7, 6),
        (2, 3, 3),
        (1, 2, 2),
    ]
    for L, p, q in cases:
        assert p >= L and q >= L
        d_formula = drift_two_block(L, p, q)
        d_direct = drift_direct_from_windows(L, p, q)
        assert d_formula == d_direct, (L, p, q, d_formula, d_direct)
        # also var identity
        counts = window_nA_counts(L, p, q)
        h = p + q
        mean = Fraction(sum(counts), h)
        var_direct = Fraction(sum((c - mean) * (c - mean) for c in counts), h)
        var_formula = var_nA_two_block(L, p, q)
        assert var_direct == var_formula
        assert d_formula == Fraction(2, L) * var_formula
    # random small cases
    for _ in range(200):
        L = rng.randint(1, 12)
        p = rng.randint(L, L + 15)
        q = rng.randint(L, L + 15)
        d_formula = drift_two_block(L, p, q)
        d_direct = drift_direct_from_windows(L, p, q)
        assert d_formula == d_direct, (L, p, q, d_formula, d_direct)
    # distribution shape check: values 0,1..L-1,L with multiplicities q-L+1,2,...,2,p-L+1
    for L, p, q in [(3, 4, 3), (5, 9, 7), (4, 10, 10)]:
        counts = sorted(window_nA_counts(L, p, q))
        expected = [0] * (q - L + 1) + [r for r in range(1, L) for _ in (0, 1)] + [L] * (p - L + 1)
        assert counts == sorted(expected)


def check_drift_bounds():
    # For p,q>=L, Drift_S(L) is between 2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h) (extreme, p=L or q=L)
    # and L/2 - 2*(L^2-1)/(3*h) (balanced, p*q=h^2/4).
    rng = random.Random(5061230)
    for _ in range(300):
        L = rng.randint(1, 50)
        p = rng.randint(L, L + 200)
        q = rng.randint(L, L + 200)
        h = p + q
        d = drift_two_block(L, p, q)
        # upper: <= L/2 since p*q/h^2 <= 1/4 and the subtracted term is nonnegative for L>=1
        assert d <= Fraction(L, 2)
        # lower bound: p*q >= L*(h-L)
        lower = Fraction(2 * L * L * (h - L), h * h) - Fraction(2 * (L * L - 1), 3 * h)
        assert d >= lower
        # also nonnegative
        assert d >= 0
    # balanced asymptotic sanity
    L = 10**6
    B = 10**12
    p = B // 2
    q = B // 2 - 1
    d = drift_two_block(L, p, q)
    assert d > Fraction(L, 2) - Fraction(1, 1)  # very close to L/2
    assert d < Fraction(L, 2)


def check_spreadnext_obstruction():
    # Spreadnext candidate parameters
    L = 10**9
    Bpow = 20000
    # B = 2^20000 (too big as int in some contexts but Python handles big ints)
    B = 2**Bpow
    p = B // 2
    q = B // 2 - 1
    h = B - 1
    p2 = B // 2 - 1
    q2 = B // 2 - 2
    h2 = B - 3
    lcm = h * h2  # gcd(h,h')=2? wait, need to be careful.

    # Check gcd(h,h') for the actual candidate
    # h=B-1 (odd since B is power of two), h'=B-3. difference 2. Both odd => gcd 1.
    from math import gcd
    assert gcd(h, h2) == 1
    assert lcm == h * h2

    dS = drift_two_block(L, p, q)
    dg = drift_two_block(L, p2, q2)
    Dmax = max(dS, dg)

    # Both drifts are ~L/2
    assert dS > Fraction(L, 2) - Fraction(1, 10**100)
    assert dS < Fraction(L, 2)
    assert dg > Fraction(L, 2) - Fraction(1, 10**100)
    assert dg < Fraction(L, 2)

    # B^4 certificate threshold: Q_B * B^4 / lcm^2 - 1
    threshold_b4 = Q_B * Fraction(B**4, lcm * lcm) - 1
    # B^4/lcm^2 is very close to 1
    ratio = Fraction(B**4, lcm * lcm)
    assert ratio > Fraction(1, 1)
    assert ratio < Fraction(1001, 1000)  # 1+small
    assert threshold_b4 < Q_B * Fraction(1001, 1000)
    assert threshold_b4 > Q_B - 1

    # Obstruction: Dmax is way above threshold
    assert Dmax > threshold_b4
    assert Dmax > 20 * threshold_b4  # factor > 20 (actually ~23.8)

    # Near-twin two-point sufficient condition (c): 1+Dmax <= Q_LC*B^3/(kappa*lcm^2)
    # Use kappa upper bound to get an upper bound on the RHS.
    k_lo, k_hi = kappa_bounds()
    rhs_c_upper = Q_LC * Fraction(B**3, 1) / (k_lo * Fraction(lcm * lcm, 1))
    rhs_c_lower = Q_LC * Fraction(B**3, 1) / (k_hi * Fraction(lcm * lcm, 1))
    # RHS is ~ Q_LC*B / kappa ~ 1.26e11 * 2^20000 / 3.16e-9, which is astronomically large?
    # Wait - wait let us compute this carefully.
    # Q_LC*B^3/(kappa*lcm^2) ~ Q_LC*B^3/(kappa*B^4) = Q_LC/(kappa*B).
    # kappa ~ 3.16e-9, B=2^20000 is astronomically larger than 3.984e19.
    # So Q_LC/(kappa*B) is astronomically SMALL (much less than 1).
    # That means condition (c) is impossible for this candidate. Good obstruction.
    assert rhs_c_upper < Fraction(1, 10**1000)  # astronomically small
    assert 1 + Dmax > rhs_c_upper

    # Also check the actual two-point target against known bounds from spreadnext:
    # (1+beta)*Gamma >= (1+Dmax? no, beta could be smaller than Dmax)
    # but we know beta > 2.1e7 and Gamma >= 1.5488e18. The target is violated.
    # The drift bound gives beta <= Dmax ~ 5e8, which is compatible with beta>2.1e7.
    # So drift bound does NOT certify and does NOT refute; it's just insufficient here.
    # The obstruction is: drift certificate fails (Dmax too large for condition a/c).
    assert Dmax <= Fraction(L, 1)  # drift bound is <= L

    return {
        'L': L,
        'Bpow': Bpow,
        'Dmax': Dmax,
        'threshold_b4': threshold_b4,
    }


def check_small_certificate_cases():
    # Show the certificate can actually hold on small balanced two-block cases
    # (not residual-regime cases, just formula sanity).
    # Need 1 + Dmax <= Q_B * B^4/lcm^2.
    # Take small L, large B relative to L so that drift is small (extreme blocks)
    # and B^4/lcm^2 is ~1.
    L = 10
    B = 10**6
    # extreme two-block: p=L, q=h-L
    h = B - 1
    p = L
    q = h - L
    dS = drift_two_block(L, p, q)
    # dS should be ~ 2L^2/h (extreme lower-bound regime), which is tiny here
    assert dS < Fraction(1, 1000)
    h2 = B - 3
    p2 = L
    q2 = h2 - L
    dg = drift_two_block(L, p2, q2)
    Dmax = max(dS, dg)
    lcm = h * h2
    threshold_b4 = Q_B * Fraction(B**4, lcm * lcm) - 1
    assert 1 + Dmax <= threshold_b4  # certificate holds


def check_mutation():
    # Mutated: use wrong drift formula (missing the -2(L^2-1)/(3h) term)
    L, p, q = 10, 15, 12
    correct = drift_two_block(L, p, q)
    wrong = Fraction(2 * L * p * q, (p + q) ** 2)
    if correct == wrong:
        return False
    # Mutated threshold: use Q_B/10
    B = 2**20000
    Lc = 10**9
    p = B // 2
    q = B // 2 - 1
    h = B - 1
    h2 = B - 3
    lcm = h * h2
    Dmax = drift_two_block(Lc, p, q)
    bad_threshold = (Q_B / 10) * Fraction(B**4, lcm * lcm) - 1
    # the real threshold still fails, bad threshold also fails (even smaller)
    real_threshold = Q_B * Fraction(B**4, lcm * lcm) - 1
    if not (Dmax > real_threshold and Dmax > bad_threshold):
        return False
    # but a mutated "pass" claim would be wrong
    # Mutated: claim Dmax <= threshold_b4
    if Dmax <= real_threshold:
        return False
    return True


def run():
    G0 = check_constants()
    check_drift_formula()
    check_drift_bounds()
    info = check_spreadnext_obstruction()
    check_small_certificate_cases()
    return G0, info


def main():
    global MUTATE
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()

    if args.mutate:
        MUTATE = True
        try:
            run()
        except AssertionError:
            print('MUTATION FAIL')
            raise SystemExit(1)
        print('ERROR: mutation did not fail')
        raise SystemExit(2)

    G0, info = run()
    Dmax = info['Dmax']
    thr = info['threshold_b4']
    print('OK')
    print(f"  G0={G0}")
    print(f"  spreadnext candidate: L={info['L']} B=2^{info['Bpow']}")
    print(f"  Dmax ~ L/2 = {float(info['L'])/2}")
    print(f"  Dmax > L/2 - 1 = {Dmax > Fraction(info['L'],2) - 1}")
    print(f"  Dmax < L/2 = {Dmax < Fraction(info['L'],2)}")
    print(f"  B4_threshold > Q_B-1 = {thr > Q_B - 1}")
    print(f"  B4_threshold < 1.001*Q_B = {thr < Q_B * Fraction(1001,1000)}")
    print(f"  obstruction: Dmax > B4_threshold = {Dmax > thr}")


if __name__ == '__main__':
    main()
