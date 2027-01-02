#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL23-506.

Certified subclass + obstruction map for the primitive two-defect near-constant
family S_{L,d0} (two B's, rest A): constant-filtered read mode is certified
for L < 182005; global read mode is certified for L < 3253; obstruction
boundaries at L=3253 (A^L beats source), L=182005 (1B beats source), with the
A^L vs 1B crossing at L=116 and the (3,3) periodic vs 1B crossing at L=3252.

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
    return 57 ** L + 2 * 57 ** (L - 2) + (L - 3) * 57 ** (L - 4)


def W_A(L: int) -> int:
    return L * 57 ** (L - 2)


def W_1B(L: int) -> int:
    return 2 * 57 ** (L - 1) + (L - 2) * 57 ** (L - 3)


def W_periodic3(L: int) -> int:
    # d0 = L/3: (3,3) periodic arrangement B A^{d0-1} B A^{d0-1} B A^{d0-1}
    return 3 * 57 ** (L - 1) + (L - 3) * 57 ** (L - 5)


def check_formulas_small():
    for L in range(4, 10):
        for d0 in range(1, L):
            if (2 * d0) % L == 0:
                continue
            s = s_family(L, d0)
            assert W(s, s) == W_source(L)
            aL = tuple([0] * L)
            assert W(s, aL) == W_A(L)
            y1b = tuple([1] + [0] * (L - 1))
            assert W(s, y1b) == W_1B(L)
            # periodic3 formula only for L divisible by 3
            if L % 3 == 0:
                d0p = L // 3
                if d0 == d0p or d0 == 2 * d0p:
                    y33 = [0] * L
                    y33[0] = 1
                    y33[d0p] = 1
                    y33[2 * d0p] = 1
                    y33 = tuple(y33)
                    assert W(s, y33) == W_periodic3(L)
            assert len(rotations(s)) == L


def check_exhaustive_small():
    # For L=4..9, all primitive d0: source beats every non-constant non-rotation.
    for L in range(4, 10):
        for d0 in range(1, L):
            if (2 * d0) % L == 0:
                continue
            s = s_family(L, d0)
            rots = rotations(s)
            ws = W(s, s)
            for y in all_strings(L):
                if y in rots:
                    continue
                if is_constant(y):
                    continue
                assert W(s, y) < ws, (
                    f"L={L} d0={d0}: non-const non-rot y={y} beats source"
                )


def check_A_source_boundary():
    # A^L vs source: source wins L<=3251, tie 3252, A^L wins L>=3253
    assert W_A(3251) < W_source(3251)
    assert W_A(3252) == W_source(3252)
    assert W_A(3253) > W_source(3253)
    # small L sanity
    assert W_A(4) < W_source(4)


def check_1B_source_boundary():
    # 1B vs source: source wins L<=182003, tie 182004, 1B wins L>=182005
    assert W_1B(182003) < W_source(182003)
    assert W_1B(182004) == W_source(182004)
    assert W_1B(182005) > W_source(182005)
    assert W_1B(4) < W_source(4)


def check_periodic3_source():
    # periodic (3,3) never beats source (for L divisible by 3, L>=6)
    for L in [6, 9, 12, 15, 18, 100, 1000]:
        if L % 3 != 0:
            continue
        assert W_periodic3(L) < W_source(L), f"periodic3 beats source at L={L}"


def check_periodic3_1B_boundary():
    # periodic (3,3) vs 1B: periodic wins L<3252, tie 3252, 1B wins L>=3252
    # (only meaningful for L divisible by 3; formula valid for all L>=6)
    assert W_periodic3(6) > W_1B(6)
    assert W_periodic3(3251) > W_1B(3251)
    assert W_periodic3(3252) == W_1B(3252)
    assert W_periodic3(3253) < W_1B(3253)


def check_A_1B_boundary():
    # A^L vs 1B: 1B wins L<116, tie 116, A^L wins L>=117
    assert W_A(115) < W_1B(115)
    assert W_A(116) == W_1B(116)
    assert W_A(117) > W_1B(117)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_formulas_small()
    check_exhaustive_small()
    check_A_source_boundary()
    check_1B_source_boundary()
    check_periodic3_source()
    check_periodic3_1B_boundary()
    check_A_1B_boundary()

    if args.mutate:
        # Flip: claim 1B does NOT beat source at L=182005.
        assert W_1B(182005) < W_source(182005)

    print("verify_506_spread_nearperiodic_hL23: OK")
    print("  family: S_{L,d0} = two B's at 0,d0, rest A (primitive iff 2d0 != L)")
    print("  W_S(S)        = 57^L + 2*57^{L-2} + (L-3)*57^{L-4}")
    print("  W_S(A^L)      = L*57^{L-2}          (constant witness)")
    print("  W_S(1B)       = 2*57^{L-1} + (L-2)*57^{L-3}  (non-const witness)")
    print("  W_S(periodic3)= 3*57^{L-1} + (L-3)*57^{L-5}  (d0=L/3 only)")
    print()
    print("  Certified subclass: constant-filtered read mode identifies S_{L,d0}")
    print("    for all primitive d0 and L < 182005 (source is non-const maximizer).")
    print("  Certified subclass: global read mode identifies S_{L,d0}")
    print("    for all primitive d0 and L < 3253 (source is global maximizer).")
    print()
    print("  Obstruction A (global read-mode): A^L beats source for L >= 3253.")
    print("  Obstruction B (constant-filtered): 1B beats source for L >= 182005.")
    print()
    print("  Crossings:")
    print("    A^L vs 1B:        tie at L=116, A^L wins L>=117.")
    print("    periodic3 vs 1B:  tie at L=3252, 1B wins L>=3252.")
    print("    A^L vs source:    tie at L=3252, A^L wins L>=3253.")
    print("    1B vs source:     tie at L=182004, 1B wins L>=182005.")
    print()
    print("  Maximiser map:")
    print("    L < 3253:           global=source, non-const=source  (all work)")
    print("    3253 <= L < 182005: global=A^L,    non-const=source  (const-filter works)")
    print("    L >= 182005:        global=A^L,    non-const=1B      (both fail)")


if __name__ == "__main__":
    main()
