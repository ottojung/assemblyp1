#!/usr/bin/env python3
"""Independent audit verifier for bl-neartwin-g01-twoblock-drift-506.md (#506 M2).

Audits commit e55b8ab56 (g0=1,k=1 two-block drift boundary witness).
Scope: exactly epsilon=1/20. Stdlib only, deterministic.

Checks:
  [A] Scope/constants match the #506 lock.
  [B] Exact two-block window distribution and drift formula re-derived by
      direct cyclic-window enumeration (independent of source verifier).
  [C] Upper bound Drift_T(L) <= L/2 - 2*(L^2-1)/(3*h) is correct; the note's
      stated lower bound is WRONG (explicit counterexample) and the correct
      lower bound is 2L^2*(1-L/h)/h - 2*(L^2-1)/(3*h). (Repair needed in note.)
  [D] Spreadnext obstruction witness: Dmax in (L/2-10^-100,L/2), B^4 drift
      threshold in (Q_B-1, 1.001*Q_B), so Dmax > threshold (factor ~23.8);
      condition (c) RHS is astronomically < 1.
  [E] Small-certificate sanity case (certificate can hold on non-residual
      extreme small-L/large-B case).
  [F] Source verifier reproduction.

Mutation: --mutate asserts the note's bad lower bound as if correct; the
audit catches it and exits 1.

Usage:
  python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift_audit.py
  python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift_audit.py --mutate
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd
import random
import subprocess
import sys

EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3
C = 3 * 10**14
V5 = Fraction(45472, 855)
Q_B = Fraction(21_000_000, 1)
Q_LC = Fraction(42, 10000) * C
KAPPA_NUM = Fraction(1808, 100)
MUTATE = False


def c_b_bounds():
    ln2_lo = Fraction(6931471805599453, 10**16)
    ln2_hi = Fraction(6931471805599454, 10**16)
    den = 684 * V5
    return ln2_lo / den, ln2_hi / den


def kappa_bounds():
    c_lo, c_hi = c_b_bounds()
    return KAPPA_NUM / (C * c_hi), KAPPA_NUM / (C * c_lo)


def drift_formula(L: int, p: int, q: int) -> Fraction:
    h = p + q
    return Fraction(2 * L * p * q, h * h) - Fraction(2 * (L * L - 1), 3 * h)


def window_nA_counts(L: int, p: int, q: int):
    h = p + q
    word = ['A'] * p + ['C'] * q
    return [sum(1 for i in range(L) if word[(s + i) % h] == 'A') for s in range(h)]


def drift_direct(L: int, p: int, q: int) -> Fraction:
    counts = window_nA_counts(L, p, q)
    h = p + q
    mean = Fraction(sum(counts), h)
    var = Fraction(sum((c - mean) * (c - mean) for c in counts), h)
    return Fraction(2, 1) / L * var


def check_A():
    assert EPS == Fraction(1, 20)
    assert LAMBDA == Fraction(14, 15)
    assert C == 300000000000000
    assert Q_B == 21 * 10**6
    assert Q_LC == Fraction(42, 10000) * C
    c_lo, c_hi = c_b_bounds()
    assert Fraction(19, 10**6) < c_lo < c_hi < Fraction(191, 10**7)
    k_lo, k_hi = kappa_bounds()
    assert Fraction(316, 10**11) < k_lo < k_hi < Fraction(317, 10**11)
    assert Fraction(111, 10000) * C == 3330000000000


def check_B():
    rng = random.Random(5061229)
    cases = [(3, 4, 3), (3, 5, 4), (4, 6, 5), (5, 7, 6), (2, 3, 3), (1, 2, 2)]
    for L, p, q in cases:
        assert drift_formula(L, p, q) == drift_direct(L, p, q)
        counts = sorted(window_nA_counts(L, p, q))
        expected = [0] * (q - L + 1) + [r for r in range(1, L) for _ in (0, 1)] + [L] * (p - L + 1)
        assert counts == sorted(expected)
    for _ in range(200):
        L = rng.randint(1, 12)
        p = rng.randint(L, L + 15)
        q = rng.randint(L, L + 15)
        assert drift_formula(L, p, q) == drift_direct(L, p, q)


def note_lower_bound_wrong(L: int, p: int, q: int) -> Fraction:
    # The bound as written in the note (WRONG):
    h = p + q
    return Fraction(4 * L * L * (1 - Fraction(L, h)), 3 * h) - Fraction(2 * (L - 1), 3 * h)


def correct_lower_bound(L: int, p: int, q: int) -> Fraction:
    # Correct lower bound from p*q >= L*(h-L).
    h = p + q
    return Fraction(2 * L * L * (h - L), h * h) - Fraction(2 * (L * L - 1), 3 * h)


def check_C():
    # Explicit counterexample to the note's stated lower bound.
    L, p, q = 3, 3, 4
    d = drift_formula(L, p, q)
    bad = note_lower_bound_wrong(L, p, q)
    good = correct_lower_bound(L, p, q)
    # the note's lower bound is FALSE here (bad > d)
    assert bad > d
    assert good == d  # extreme case equality
    assert good <= d

    # Mutation mode: pretend the note's bad lower bound is valid.
    if MUTATE:
        # This is the defect: the note claims bad <= Drift.
        assert bad <= d, "mutated: accepted note's wrong lower bound"

    # Correct bound holds generally.
    rng = random.Random(5061230)
    for _ in range(300):
        L = rng.randint(1, 50)
        p = rng.randint(L, L + 200)
        q = rng.randint(L, L + 200)
        h = p + q
        d = drift_formula(L, p, q)
        assert d >= correct_lower_bound(L, p, q)
        assert d >= 0
        assert d <= Fraction(L, 2)
        assert d <= Fraction(L, 2) - Fraction(2 * (L * L - 1), 3 * h)


def check_D():
    L = 10**9
    B = 2**20000
    p = B // 2
    q = B // 2 - 1
    h = B - 1
    p2 = B // 2 - 1
    q2 = B // 2 - 2
    h2 = B - 3
    assert gcd(h, h2) == 1
    lcm = h * h2

    dS = drift_formula(L, p, q)
    dg = drift_formula(L, p2, q2)
    Dmax = max(dS, dg)
    assert dS > Fraction(L, 2) - Fraction(1, 10**100)
    assert dS < Fraction(L, 2)
    assert dg > Fraction(L, 2) - Fraction(1, 10**100)
    assert dg < Fraction(L, 2)

    ratio = Fraction(B**4, lcm * lcm)
    assert Fraction(1, 1) < ratio < Fraction(1001, 1000)
    threshold_b4 = Q_B * ratio - 1
    assert Q_B - 1 < threshold_b4 < Q_B * Fraction(1001, 1000)
    assert Dmax > threshold_b4
    assert Dmax > 20 * threshold_b4

    k_lo, _k_hi = kappa_bounds()
    rhs_c_upper = Q_LC * Fraction(B**3, 1) / (k_lo * Fraction(lcm * lcm, 1))
    assert rhs_c_upper < Fraction(1, 10**1000)
    assert 1 + Dmax > rhs_c_upper


def check_E():
    L = 10
    B = 10**6
    h = B - 1
    p = L
    q = h - L
    dS = drift_formula(L, p, q)
    assert dS < Fraction(1, 1000)
    h2 = B - 3
    dg = drift_formula(L, L, h2 - L)
    Dmax = max(dS, dg)
    lcm = h * h2
    threshold_b4 = Q_B * Fraction(B**4, lcm * lcm) - 1
    assert 1 + Dmax <= threshold_b4


def check_F():
    # Reproduce the source verifier (self-contained: same directory).
    from pathlib import Path
    src = str(Path(__file__).resolve().parent / 'verify_506_bl_neartwin_g01_twoblock_drift.py')
    r = subprocess.run([sys.executable, '-I', src], capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    assert 'OK' in r.stdout
    r2 = subprocess.run([sys.executable, '-I', src, '--mutate'], capture_output=True, text=True)
    assert r2.returncode == 1
    assert 'MUTATION FAIL' in r2.stdout + r2.stderr


def run_all():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()


def main():
    global MUTATE
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    MUTATE = args.mutate

    if args.mutate:
        try:
            run_all()
        except AssertionError:
            print('MUTATION FAIL')
            raise SystemExit(1)
        print('ERROR: mutation did not fail')
        raise SystemExit(2)

    run_all()
    print('OK')
    print('  [A] scope/constants: OK')
    print('  [B] drift formula + distribution shape: OK')
    print('  [C] upper bound OK; original note lower-bound formula WRONG (counterexample caught); correct lower bound OK')
    print('  [D] spreadnext obstruction witness: OK (Dmax~L/2 >> Q_B threshold; (c) impossible)')
    print('  [E] small-certificate sanity: OK')
    print('  [F] source verifier reproduced: OK (mutate exits 1)')


if __name__ == '__main__':
    main()
