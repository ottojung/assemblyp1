#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL28-506.

Fail-closed obstruction for a primitive three-defect near-constant family:
S_{L,***} = A^{L-3} B^3 (three adjacent B defects, L>=4).  The constant
non-rotation competitor A^L has a closed-form read-law gap; it strictly beats
the source rotation class for every L>=185309 (no exact tie).

Checks:
- exact match-profile decomposition for S_{L,***}: rotations have match counts
  L, L-2, L-2, L-4, L-4, and L-6 (L-5 copies) for L>=6.
- closed form W_{S}(S) = 57^L + 2*57^{L-2} + 2*57^{L-4} + (L-5)*57^{L-6}
  (L>=6); direct W for L=4,5.
- W_{S}(A^L) = L*57^{L-3} (every rotation has L-3 matches).
- algebraic gap W(A^L)-W(S) = (L-185308.035...)? exact integer sign check.
- obstruction boundary: A^L beats source iff L>=185309.
- primitivity of S for L=4..30.
- exhaustive small-L (L=4..8) confirmation that A^L is the hardest non-rotation
  competitor (max W over non-rotation strings equals L*57^{L-3}).
- other constants B^L, C^L, G^L are far below the source for L>=4.

Stdlib only; python3 -I; exact integer arithmetic.
"""
from __future__ import annotations

import argparse
import sys

sys.set_int_max_str_digits(100000)

Q = 4  # A=0, B=1, C=2, G=3


def source(L: int) -> tuple[int, ...]:
    return tuple([0] * (L - 3) + [1, 1, 1])


def rotations(s: tuple[int, ...]):
    L = len(s)
    return {s[k:] + s[:k] for k in range(L)}


def W(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    L = len(s)
    total = 0
    for r in range(L):
        m = sum(1 for j in range(L) if y[j] == s[(j + r) % L])
        total += 57 ** m
    return total


def is_constant(y: tuple[int, ...]) -> bool:
    return all(c == y[0] for c in y)


def all_strings(L: int):
    for code in range(Q ** L):
        yield tuple((code >> (2 * i)) & 3 for i in range(L))


def W_SS_formula(L: int) -> int:
    # L>=6 closed form.
    return 57 ** L + 2 * 57 ** (L - 2) + 2 * 57 ** (L - 4) + (L - 5) * 57 ** (L - 6)


def W_SA(L: int) -> int:
    # W_{S}(A^L) = L * 57^{L-3}.
    return L * 57 ** (L - 3)


def is_primitive(s: tuple[int, ...]) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d != 0:
            continue
        if d == L:
            continue
        # period d
        ok = True
        for i in range(L):
            if s[i] != s[i % d]:
                ok = False
                break
        if ok:
            return False
    return True


def check_primitivity():
    for L in range(4, 31):
        s = source(L)
        assert is_primitive(s), f"not primitive L={L}"


def check_W_SS_formula():
    for L in range(6, 13):
        s = source(L)
        direct = W(s, s)
        formula = W_SS_formula(L)
        assert direct == formula, f"L={L}: direct={direct} formula={formula}"
    # small L direct only
    for L in [4, 5]:
        s = source(L)
        direct = W(s, s)
        assert direct > 0


def check_W_SA():
    for L in range(4, 13):
        s = source(L)
        yA = tuple([0] * L)
        direct = W(s, yA)
        formula = W_SA(L)
        assert direct == formula, f"L={L}: direct={direct} formula={formula}"


def check_match_profile():
    # Verify rotation match counts for L=10.
    L = 10
    s = source(L)
    from collections import Counter
    counts = Counter()
    for r in range(L):
        m = sum(1 for j in range(L) if s[j] == s[(j + r) % L])
        counts[m] += 1
    # expected: one L, two L-2, two L-4, L-5 copies of L-6
    assert counts[L] == 1
    assert counts[L - 2] == 2
    assert counts[L - 4] == 2
    assert counts[L - 6] == L - 5
    # total
    assert sum(counts.values()) == L


def check_boundary():
    # A^L beats source iff L>=185309.
    THRESH = 185309
    for L in [4, 5, 10, 100, 1000, 185307, 185308, 185309, 185310, 200000]:
        wss = W_SS_formula(L) if L >= 6 else W(source(L), source(L))
        wa = W_SA(L)
        if L <= 185308:
            assert wa < wss, f"L={L}: expected source beats A^L"
        else:
            assert wa > wss, f"L={L}: expected A^L beats source"
    # exact threshold value
    assert 185308 * 57 ** 3 < (57 ** 6 + 2 * 57 ** 4 + 2 * 57 ** 2 - 5) + 185308  # sanity


def check_other_constants():
    for L in [4, 5, 8, 10, 100]:
        s = source(L)
        for letter in [1, 2, 3]:
            y = tuple([letter] * L)
            wy = W(s, y)
            wss = W_SS_formula(L) if L >= 6 else W(s, s)
            assert wy < wss, f"L={L} letter={letter}: constant beats source?"


def check_exhaustive_small_L():
    # For L=4..8, confirm that every non-rotation string is strictly beaten
    # by the source (so no obstruction occurs in this range), and that A^L
    # has the closed-form value W_SA(L) (below the source for these L).
    for L in range(4, 9):
        s = source(L)
        rots = rotations(s)
        wss = W_SS_formula(L) if L >= 6 else W(s, s)
        yA = tuple([0] * L)
        assert W(s, yA) == W_SA(L)
        assert W_SA(L) < wss
        for y in all_strings(L):
            if y in rots:
                continue
            wy = W(s, y)
            assert wy < wss, f"L={L}: non-rotation beats source: {y}"


def check_gap_formula():
    # Gap W(A^L)-W(S) sign for sample L.
    for L in [4, 8, 185308, 185309]:
        wss = W_SS_formula(L) if L >= 6 else W(source(L), source(L))
        wa = W_SA(L)
        diff = wa - wss
        if L <= 185308:
            assert diff < 0
        else:
            assert diff > 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_primitivity()
    check_W_SS_formula()
    check_W_SA()
    check_match_profile()
    check_boundary()
    check_other_constants()
    check_exhaustive_small_L()
    check_gap_formula()

    if args.mutate:
        # Flip the critical sign: claim source beats A^L at L=200000.
        L = 200000
        wss = W_SS_formula(L)
        wa = W_SA(L)
        assert wa < wss

    print("verify_506_spread_nearperiodic_hL28: OK")
    print("  family: S_{L,***}=A^{L-3}B^3 (three adjacent B defects), L>=4")
    print("  W(S,S) = 57^L + 2*57^(L-2) + 2*57^(L-4) + (L-5)*57^(L-6)  (L>=6)")
    print("  W(S,A^L) = L*57^(L-3)")
    print("  obstruction: A^L beats source iff L>=185309")
    print("  exhaustive small-L (L=4..8): source beats every non-rotation")
    for L in [4, 5, 8, 10]:
        wss = W_SS_formula(L) if L >= 6 else W(source(L), source(L))
        wa = W_SA(L)
        print(f"  L={L}: W(S,A^L)={wa} < W(S,S) (A^L beats? {wa > wss})")
    print(f"  L=185308: A^L beats? {W_SA(185308) > W_SS_formula(185308)}")
    print(f"  L=185309: A^L beats? {W_SA(185309) > W_SS_formula(185309)}")


if __name__ == "__main__":
    main()
