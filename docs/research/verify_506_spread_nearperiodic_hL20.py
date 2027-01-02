#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL20-506.

Parametric near-constant obstruction to the global read-mode selector.

For the primitive source S_{L,*} = A^{L-1}B (h=L), the constant string
A^L is a non-rotation competitor with exact gap
  P_{S_*}(A^L) - P_{S_*}(S_*) = 56*(L-58)*57^{L-2} / (L*60^L).
Hence the global read-mode/rotation-class property fails for this source at
L>=59 (strict) and is tied at L=58.

Checks:
- algebraic formula derivation steps (exact integer identities);
- direct W computation matches the formula for sampled L;
- exhaustive global scan over Sigma^L confirms A^L is the unique hardest
  non-rotation competitor for S_{L,*} for L=2..10 (so the formula is the
  actual source gap there);
- boundary signs: L<=57 positive, L==58 zero, L>=59 negative;
- L=8 value matches hL19 whole-domain worst-case gap.

Stdlib only; python3 -I; exact integer/Fraction arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction

Q = 4
ALPH = "ACGT"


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


def gap_formula(L: int) -> Fraction:
    # P_{S_*}(A^L) - P_{S_*}(S_*)  (positive means constant beats source)
    return Fraction(56 * (L - 58) * (57 ** (L - 2)), L * (60 ** L))


def source_gap_formula(L: int) -> Fraction:
    # P_{S_*}(S_*) - P_{S_*}(A^L)  (positive means source beats constant)
    return -gap_formula(L)


def s_star(L: int) -> tuple[int, ...]:
    return tuple([0] * (L - 1) + [1])  # A^{L-1}B


def a_const(L: int) -> tuple[int, ...]:
    return tuple([0] * L)  # A^L


def all_strings(L: int):
    for code in range(Q ** L):
        yield tuple((code >> (2 * i)) & 3 for i in range(L))


def rotations(s: tuple[int, ...]):
    L = len(s)
    return {s[k:] + s[:k] for k in range(L)}


def check_formula_algebra():
    # For S_* = A^{L-1}B (B at index L-1), y_* = A^L:
    # m(r,S_*) = L if r==0 else L-2.
    # m(r,y_*) = L-1 for all r.
    for L in [2, 3, 4, 5, 8, 17, 58, 59, 100]:
        s = s_star(L)
        y = a_const(L)
        # direct m-profile
        for r in range(L):
            m_s = sum(1 for j in range(L) if s[j] == s[(j + r) % L])
            m_y = sum(1 for j in range(L) if y[j] == s[(j + r) % L])
            if r == 0:
                assert m_s == L
            else:
                assert m_s == L - 2
            assert m_y == L - 1
        ws = W(s, s)
        wy = W(s, y)
        assert ws == 57 ** L + (L - 1) * 57 ** (L - 2)
        assert wy == L * 57 ** (L - 1)
        # algebraic simplification identity
        diff = 57 ** L + (L - 1) * 57 ** (L - 2) - L * 57 ** (L - 1)
        assert diff == 57 ** (L - 2) * (57 * 57 + (L - 1) - L * 57)
        assert diff == 57 ** (L - 2) * (3249 + L - 1 - 57 * L)
        assert diff == 57 ** (L - 2) * (3248 - 56 * L)
        assert diff == 57 ** (L - 2) * 56 * (58 - L)
        gap = Fraction(wy - ws, L * (60 ** L))
        assert gap == gap_formula(L)


def check_formula_direct_sample():
    for L in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 31, 57, 58, 59, 60, 100]:
        s = s_star(L)
        y = a_const(L)
        gap = Fraction(W(s, y) - W(s, s), L * (60 ** L))
        assert gap == gap_formula(L)


def check_boundary_signs():
    for L in range(2, 58):
        assert gap_formula(L) < 0  # source beats constant
        assert source_gap_formula(L) > 0
    assert gap_formula(58) == 0
    for L in range(59, 120):
        assert gap_formula(L) > 0  # constant beats source
        assert source_gap_formula(L) < 0


def check_hL19_match():
    # hL19 whole-domain worst-case gap at L=8 is P(S*|S*)-P(A^8|S*) for S*=A^7B
    hL19_gap = Fraction(329321167, 4608000000)
    assert source_gap_formula(8) == hL19_gap


def check_exhaustive_small_L():
    # For L=2, the constant A^2 is tied as hardest non-rotation competitor with B^2.
    # For L=3..10, A^L is the unique hardest non-rotation competitor for A^{L-1}B.
    for L in range(2, 11):
        s = s_star(L)
        yconst = a_const(L)
        rots = rotations(s)
        assert len(rots) == L  # primitive
        self_w = W(s, s)
        best_w = -1
        best = []
        for y in all_strings(L):
            if y in rots:
                assert W(s, y) == self_w
                continue
            wy = W(s, y)
            if wy > best_w:
                best_w = wy
                best = [y]
            elif wy == best_w:
                best.append(y)
        assert yconst in best
        assert best_w == W(s, yconst)
        if L == 2:
            # tie: A^2 and B^2
            assert set(best) == {tuple([0, 0]), tuple([1, 1])}
        else:
            assert best == [yconst]
        # actual non-rotation gap equals formula (A^L is a hardest competitor)
        actual_gap = Fraction(self_w - best_w, L * (60 ** L))
        assert actual_gap == source_gap_formula(L)
        assert actual_gap > 0


def check_primitivity():
    for L in [2, 3, 4, 5, 8, 58, 59, 100]:
        s = s_star(L)
        # primitive: only one B
        assert s.count(1) == 1
        assert s.count(0) == L - 1
        # no nontrivial period
        primitive = True
        for d in range(1, L):
            if L % d == 0 and all(s[i] == s[(i + d) % L] for i in range(L)):
                primitive = False
        assert primitive
        # constant string is non-primitive for L>1
        y = a_const(L)
        assert all(y[i] == y[(i + 1) % L] for i in range(L))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_primitivity()
    check_formula_algebra()
    check_formula_direct_sample()
    check_boundary_signs()
    check_hL19_match()
    check_exhaustive_small_L()

    if args.mutate:
        # Flip the critical boundary.
        assert gap_formula(59) < 0

    print("verify_506_spread_nearperiodic_hL20: OK")
    print("  parametric family: S_{L,*}=A^{L-1}B, competitor A^L")
    print("  gap P(A^L|S_*)-P(S_*|S_*) = 56*(L-58)*57^(L-2) / (L*60^L)")
    for L in [2, 8, 57, 58, 59, 60]:
        g = gap_formula(L)
        print(f"  L={L}: gap={g} ({float(g):.6g})")
    print("  exhaustive hardest-competitor check: L=2 tie {A^2,B^2}; L=3..10 unique A^L")
    print("  obstruction: global read-mode rotation-class property fails for S_{L,*} at L>=59 (tie at 58)")


if __name__ == "__main__":
    main()
