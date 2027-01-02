#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL32-506.

Fail-closed obstruction for the near-constant-filtered read mode on the
primitive three-defect family S_{L,***}=A^{L-3}B^3 (h=L, epsilon=1/20).

hL28 showed that the constant A^L beats the source for L>=185309 and left
open whether constant filtering or near-constant filtering rescues the
family.  This verifier certifies a non-constant, near-constant-filter-kept
witness y_L=A^{L-2}B^2 (two adjacent B's, rest A) which strictly beats the
source for every L>=591318063.

Checks (stdlib only; python3 -I; exact integer arithmetic):
- S_{L,***} primitive and has L distinct rotations for L=4..30.
- witness has 2 B's (not a rotation of the 3-B source).
- near-constant filter keeps the witness for every L>=4 (all constant
  distances >= 2); source rotations are kept for L>=5 (and discarded at L=4).
- exact match profiles and closed-form W values for L>=6:
    W_S(S)   = 57^L + 2*57^(L-2) + 2*57^(L-4) + (L-5)*57^(L-6)
    W_S(y_L) = 2*57^(L-1) + 2*57^(L-3) + (L-4)*57^(L-5)
- exact difference identity
    W_S(y_L)-W_S(S) = 57^(L-6) * (56*L - 33113811472)
  for L>=6; exact tie at L=591318062 and strict positivity from
  L=591318063 onward.
- finite sanity exhaustive scan for L=4..6 (no kept non-rotation beats the
  source there; evidence only, not used for the parametric threshold).
- --mutate flips the threshold sign assertion and exits non-zero.
"""

from __future__ import annotations

import argparse
import sys

sys.set_int_max_str_digits(200000)

Q = 4  # A=0, B=1, C=2, G=3
GAP_CONST = -33113811472
GAP_SLOPE = 56
TIE_L = 591318062
THRESHOLD_L = 591318063


def source(L: int) -> tuple[int, ...]:
    return tuple([0] * (L - 3) + [1, 1, 1])


def witness(L: int) -> tuple[int, ...]:
    # Two adjacent B's at the end, rest A.
    return tuple([0] * (L - 2) + [1, 1])


def rotations(s: tuple[int, ...]) -> set[tuple[int, ...]]:
    L = len(s)
    return {s[k:] + s[:k] for k in range(L)}


def W(s: tuple[int, ...], y: tuple[int, ...]) -> int:
    L = len(s)
    total = 0
    for r in range(L):
        m = sum(1 for j in range(L) if y[j] == s[(j + r) % L])
        total += 57 ** m
    return total


def is_near_constant(y: tuple[int, ...]) -> bool:
    L = len(y)
    for x in range(Q):
        if sum(1 for c in y if c != x) <= 1:
            return True
    return False


def W_SS_formula(L: int) -> int:
    assert L >= 6
    return (
        57 ** L
        + 2 * 57 ** (L - 2)
        + 2 * 57 ** (L - 4)
        + (L - 5) * 57 ** (L - 6)
    )


def W_Sy_formula(L: int) -> int:
    assert L >= 5
    return (
        2 * 57 ** (L - 1)
        + 2 * 57 ** (L - 3)
        + (L - 4) * 57 ** (L - 5)
    )


def all_strings(L: int):
    for code in range(Q ** L):
        yield tuple((code >> (2 * i)) & 3 for i in range(L))


def check_primitive_and_witness():
    for L in range(4, 31):
        s = source(L)
        rots = rotations(s)
        assert len(rots) == L, f"source not primitive (rotations) L={L}"
        # Also check no proper divisor period.
        for d in range(1, L):
            if L % d == 0 and all(s[i] == s[i % d] for i in range(L)):
                raise AssertionError(f"source has period {d} L={L}")
        y = witness(L)
        assert y not in rots, f"witness is a source rotation L={L}"
        assert y.count(1) == 2 and s.count(1) == 3
        # Near-constant filter keeps the witness: distances to constants.
        assert sum(c != 0 for c in y) == 2
        assert sum(c != 1 for c in y) == L - 2 >= 2
        assert sum(c != 2 for c in y) == L >= 2
        assert sum(c != 3 for c in y) == L >= 2
        assert not is_near_constant(y), f"witness discarded by filter L={L}"
        # Source filter status: kept for L>=5, discarded at L=4.
        assert not is_near_constant(s) if L >= 5 else is_near_constant(s)


def check_match_profiles():
    L = 10
    s = source(L)
    y = witness(L)
    # Source self-rotation profile.
    src_counts = {}
    for r in range(L):
        m = sum(1 for j in range(L) if s[(j + r) % L] == s[j])
        src_counts[m] = src_counts.get(m, 0) + 1
    assert src_counts == {L: 1, L - 2: 2, L - 4: 2, L - 6: L - 5}, src_counts
    # Source vs witness rotation profile.
    wit_counts = {}
    for r in range(L):
        m = sum(1 for j in range(L) if y[j] == s[(j + r) % L])
        wit_counts[m] = wit_counts.get(m, 0) + 1
    assert wit_counts == {L - 1: 2, L - 3: 2, L - 5: L - 4}, wit_counts


def check_formulas():
    for L in range(6, 15):
        s = source(L)
        assert W(s, s) == W_SS_formula(L), f"W_SS mismatch L={L}"
    for L in range(5, 15):
        s = source(L)
        y = witness(L)
        assert W(s, y) == W_Sy_formula(L), f"W_Sy mismatch L={L}"
    # Direct positive values at L=4 too (formula not used there).
    for L in (4, 5):
        s = source(L)
        assert W(s, s) > 0
    assert W(source(4), witness(4)) > 0


def check_gap_and_threshold():
    assert GAP_SLOPE == 57 - 1
    derived_const = (2 * 57 ** 5 + 2 * 57 ** 3 - 4 * 57) - (
        57 ** 6 + 2 * 57 ** 4 + 2 * 57 ** 2 - 5
    )
    assert derived_const == GAP_CONST, derived_const
    assert 56 * TIE_L + GAP_CONST == 0
    assert 56 * THRESHOLD_L + GAP_CONST == 56 > 0
    for L in range(6, 20):
        diff = W_Sy_formula(L) - W_SS_formula(L)
        assert diff == 57 ** (L - 6) * (56 * L + GAP_CONST), L
    # Sign pattern near the exact crossing without constructing huge strings.
    assert 56 * (TIE_L - 1) + GAP_CONST < 0
    assert 56 * TIE_L + GAP_CONST == 0
    assert 56 * THRESHOLD_L + GAP_CONST > 0
    for L in (THRESHOLD_L, 10 ** 9, 10 ** 12):
        assert 56 * L + GAP_CONST > 0
    for L in (6, 100, 185308, 185309, TIE_L - 1):
        assert 56 * L + GAP_CONST < 0
    # Also check the hL28 A^L obstruction threshold is far below ours.
    assert THRESHOLD_L > 185309 > 4


def check_small_exhaustive():
    # Finite sanity only: L=4..6 kept non-rotations are all below source.
    # At L=4 no source rotation is kept (distance 1 from B^4).
    for L in range(4, 7):
        s = source(L)
        rots = rotations(s)
        ws = W(s, s) if L < 6 else W_SS_formula(L)
        for y in all_strings(L):
            if y in rots or is_near_constant(y):
                continue
            assert W(s, y) < ws, (L, y, W(s, y), ws)
    # Witness values at L=5,6 are below source (formula).
    for L in (5, 6):
        s = source(L)
        y = witness(L)
        ws = W(s, s)
        if L >= 6:
            assert ws == W_SS_formula(L)
        assert W(s, y) < ws


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_primitive_and_witness()
    check_match_profiles()
    check_formulas()
    check_gap_and_threshold()
    check_small_exhaustive()

    if args.mutate:
        # Flip the critical sign: claim witness does not beat source at the
        # threshold L=591318063.
        assert GAP_SLOPE * THRESHOLD_L + GAP_CONST < 0

    print("verify_506_spread_nearperiodic_hL32: OK")
    print("  family: S_{L,***}=A^{L-3}B^3 (three adjacent B defects), L>=4")
    print("  witness: y_L=A^{L-2}B^2 (two adjacent B's), kept by near-constant filter")
    print("  W_S(S)   = 57^L + 2*57^(L-2) + 2*57^(L-4) + (L-5)*57^(L-6)  (L>=6)")
    print("  W_S(y_L) = 2*57^(L-1) + 2*57^(L-3) + (L-4)*57^(L-5)  (L>=5)")
    print("  difference = 57^(L-6) * (56*L - 33113811472)")
    print(f"  exact tie at L={TIE_L}; witness beats source for L>={THRESHOLD_L}")
    print("  near-constant filter keeps witness for all L>=4; source rotations")
    print("  are kept for L>=5 (at L=4 source is near-constant).")


if __name__ == "__main__":
    main()
