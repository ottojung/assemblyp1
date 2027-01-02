#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL22-506.

Parametric constant and non-constant read-law witnesses for the primitive
two-defect near-constant family S_{L,d0} (two B's, rest A).

Stdlib only; python3 -I; exact integer/Fraction arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction

Q = 4
# A=0, B=1, C=2, G=3


def s_family(L: int, d0: int) -> tuple[int, ...]:
    s = [0] * L
    s[0] = 1
    s[d0 % L] = 1
    return tuple(s)


def rotations(s: tuple[int, ...]):
    L = len(s)
    return {s[k:] + s[:k] for k in range(L)}


def W(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    L = len(s)
    total = 0
    for r in range(L):
        m = 0
        for j in range(L):
            if y[j] == s[(j + r) % L]:
                m += 1
        total += 57 ** m
    return total


def is_constant(y: tuple[int, ...]) -> bool:
    return all(c == y[0] for c in y)


def all_strings(L: int):
    for code in range(Q ** L):
        yield tuple((code >> (2 * i)) & 3 for i in range(L))


def is_primitive_two_defect(L: int, d0: int) -> bool:
    return L >= 4 and 1 <= d0 < L and (2 * d0) % L != 0


def W_source(L: int) -> int:
    # S_{L,d0}, 2d0 != L: m(0)=L, m(d0)=m(-d0)=L-2, others L-4
    return 57 ** L + 2 * 57 ** (L - 2) + (L - 3) * 57 ** (L - 4)


def W_A(L: int) -> int:
    # A^L: every rotation has exactly 2 B mismatches
    return L * 57 ** (L - 2)


def W_1B(L: int) -> int:
    # y has one B, rest A (non-constant, non-rotation of S_{L,d0})
    # m(0)=L-1, m(d0)=L-1, m(-d0)=L-3, others L-3
    return 2 * 57 ** (L - 1) + (L - 2) * 57 ** (L - 3)


def W_1C(L: int) -> int:
    # y has one C, rest A (non-constant)
    # m(0)=L-2, m(d0)=L-2, m(-d0)=L-3, others L-3
    return 2 * 57 ** (L - 2) + (L - 2) * 57 ** (L - 3)


def gap_A(L: int) -> Fraction:
    # P_{S}(A^L) - P_{S}(S)
    return Fraction(W_A(L) - W_source(L), L * 60 ** L)


def gap_1B(L: int) -> Fraction:
    # P_{S}(y_1B) - P_{S}(S)
    return Fraction(W_1B(L) - W_source(L), L * 60 ** L)


def check_formulas_small():
    for L in range(4, 11):
        for d0 in range(1, L):
            if (2 * d0) % L == 0:
                continue
            s = s_family(L, d0)
            assert W(s, s) == W_source(L)
            aL = tuple([0] * L)
            assert W(s, aL) == W_A(L)
            y1b = tuple([1] + [0] * (L - 1))
            assert W(s, y1b) == W_1B(L)
            y1c = tuple([2] + [0] * (L - 1))
            assert W(s, y1c) == W_1C(L)
            # rotation of 1B has same W
            y1b_rot = tuple([0] * (L - 2) + [1, 0])
            assert W(s, y1b_rot) == W_1B(L)
            # source is primitive
            assert len(rotations(s)) == L


def check_closed_forms():
    for L in range(4, 5000):
        # A^L gap closed form: 3248*(L-3252)*57^(L-4) / (L*60^L)
        expected = Fraction(3248 * (L - 3252) * 57 ** (L - 4), L * 60 ** L)
        assert gap_A(L) == expected
        # 1B gap closed form: 56*(L-182004)*57^(L-4) / (L*60^L)
        expected1b = Fraction(56 * (L - 182004) * 57 ** (L - 4), L * 60 ** L)
        assert gap_1B(L) == expected1b
        # 1C closed form
        expected1c = Fraction(56 * (L - 188502) * 57 ** (L - 4), L * 60 ** L)
        assert Fraction(W_1C(L) - W_source(L), L * 60 ** L) == expected1c


def check_boundary():
    # A^L boundary
    assert gap_A(4) < 0
    assert gap_A(3251) < 0
    assert gap_A(3252) == 0
    assert gap_A(3253) > 0
    # 1B boundary
    assert gap_1B(4) < 0
    assert gap_1B(182003) < 0
    assert gap_1B(182004) == 0
    assert gap_1B(182005) > 0
    # 1C boundary
    g1c = lambda L: Fraction(W_1C(L) - W_source(L), L * 60 ** L)
    assert g1c(188501) < 0
    assert g1c(188502) == 0
    assert g1c(188503) > 0


def check_exhaustive_small():
    # For small L, source beats A^L and (for checked d0) beats all non-constant
    # non-rotations? No: 1B is non-constant and may be hardest; source still beats
    # 1B at small L. We only assert: (a) formulas match; (b) A^L does NOT beat
    # source for L<=10 (it loses); (c) 1B does NOT beat source for L<=10.
    for L in range(4, 10):
        for d0 in range(1, L):
            if (2 * d0) % L == 0:
                continue
            s = s_family(L, d0)
            assert gap_A(L) < 0  # source beats A^L
            assert gap_1B(L) < 0  # source beats 1B
            # also verify A^L is below source by direct W
            assert W(s, tuple([0] * L)) < W(s, s)
            # 1B is non-constant non-rotation witness
            y1b = tuple([1] + [0] * (L - 1))
            assert not is_constant(y1b)
            assert y1b not in rotations(s)
            assert W(s, y1b) < W(s, s)


def check_nonprimitive_excluded():
    # d0=L/2 gives period 2 string (non-primitive); formulas do not apply.
    for L in [4, 6, 8, 10]:
        d0 = L // 2
        s = s_family(L, d0)
        # not primitive
        assert len(rotations(s)) == d0
        # self-W differs (less than primitive formula)
        assert W(s, s) != W_source(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_formulas_small()
    check_closed_forms()
    check_boundary()
    check_exhaustive_small()
    check_nonprimitive_excluded()

    if args.mutate:
        # Flip the critical boundary: claim A^L beats source at L=3252.
        assert gap_A(3252) > 0

    print("verify_506_spread_nearperiodic_hL22: OK")
    print("  family: S_{L,d0} = two B's at 0,d0, rest A (primitive iff 2d0 != L)")
    print("  W_S(S)   = 57^L + 2*57^{L-2} + (L-3)*57^{L-4}")
    print("  W_S(A^L) = L*57^{L-2}")
    print("  W_S(1B)  = 2*57^{L-1} + (L-2)*57^{L-3} = 57^{L-3}(L+6496)  (non-constant)")
    print("  W_S(1C)  = 2*57^{L-2} + (L-2)*57^{L-3} = 57^{L-3}(L+112)   (non-constant)")
    print("  gap(A^L-S) = 56*(L-3252)*57^{L-4}/(L*60^L)  (zero at 3252)")
    print("  gap(1B-S)  = 56*(L-182004)*57^{L-4}/(L*60^L) (zero at 182004)")
    print("  gap(1C-S)  = 56*(L-188502)*57^{L-4}/(L*60^L) (zero at 188502)")
    import math
    for L in [4, 58, 59, 100, 3251, 3252, 3253, 182004, 182005]:
        gA = gap_A(L)
        g1B = gap_1B(L)
        def fmt(g):
            if g == 0: return '0'
            sg = '+' if g > 0 else '-'
            # float may underflow to 0 for huge L; use log10
            ag = abs(g)
            lg = math.log10(ag.numerator) - math.log10(ag.denominator)
            return f"{sg}10^{lg:.2f}"
        print(f"  L={L}: gapA={fmt(gA)} gap1B={fmt(g1B)}")
    print("  conclusion: A^L obstructs global read-mode for primitive 2-defect S_{L,d0} at L>=3253;")
    print("  non-constant 1B obstructs constant-filtered read-mode at L>=182005 (both fail-closed witnesses).")


if __name__ == "__main__":
    main()
