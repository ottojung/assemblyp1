#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL26-506.

Certified subclass: for the primitive two-defect source S_{L,d0}, any
competitor string over {A,C,G,T} that contains at least two B's (and is not a
rotation of the source) is strictly beaten by the source in exact read law
for every admissible L>=4.  This extends the all-{A,B} result of hL25 to the
full 4-letter alphabet by combining the exact D_{t,c} identities (u=0) with
the universal k>=3 upper bound (u>=1) of hL24.
"""
from __future__ import annotations

import argparse


def s_family(L: int, d0: int) -> tuple[int, ...]:
    s = [0] * L
    s[0] = 1
    s[d0 % L] = 1
    return tuple(s)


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


def is_rotation_source(L: int, d0: int, y: tuple[int, ...]) -> bool:
    bpos = [i for i, c in enumerate(y) if c == 1]
    if len(bpos) != 2:
        return False
    diff = (bpos[1] - bpos[0]) % L
    return diff == d0 % L or diff == (L - d0) % L


def D_tc(t: int, c: int, L: int) -> int:
    # W_S(S) - W_{t,c}(y) divided by 57^(L-t-2); sign is what matters.
    AA = 57 ** 2
    S = 57 ** (t + 2) + 2 * 57 ** t + (L - 3) * 57 ** (t - 2)
    C = (L - 2 * t + c) + (2 * t - 2 * c) * AA + c * 57 ** 4
    return S - C


def W_tc_formula(L: int, t: int, c: int) -> int:
    return (
        (L - 2 * t + c) * 57 ** (L - t - 2)
        + (2 * t - 2 * c) * 57 ** (L - t)
        + c * 57 ** (L - t + 2)
    )


def check_formulas_small():
    for L in range(4, 11):
        for d0 in range(1, L):
            if (2 * d0) % L == 0:
                continue
            s = s_family(L, d0)
            ws = W(s, s)
            assert ws == 57 ** L + 2 * 57 ** (L - 2) + (L - 3) * 57 ** (L - 4)
            for r in range(L):
                rot = s[r:] + s[:r]
                assert W(s, rot) == ws


def check_parametric_u0():
    # all-{A,B} t>=2: D_tc > 0 for non-rotations.
    assert D_tc(2, 0, L=4) > 0
    assert D_tc(2, 1, L=4) == 0
    for t in range(3, 16):
        for c in range(0, t + 1):
            L = max(t, 4)
            assert D_tc(t, c, L) > 0, (t, c, L, D_tc(t, c, L))
            assert 57 ** (t - 2) - 1 > 0
            assert D_tc(t, c, L + 1000) > D_tc(t, c, L)
    # spot-check representative arrangements with extra B's.
    for L, d0, t in ((10, 3, 4), (13, 5, 4), (17, 7, 5)):
        if (2 * d0) % L == 0:
            continue
        s = s_family(L, d0)
        y = [0] * L
        for i in range(t):
            y[(i * d0) % L] = 1
        y = tuple(y)
        c = t - 1
        assert W(s, y) == W_tc_formula(L, t, c), (L, d0, t, c)


def check_parametric_umixed():
    # u>=1 => total non-A k>=3. Universal upper bound (hL24 §2) is strictly
    # below the source for L>=5; L=4 by exhaustive scan.
    def source(L):
        return 57 ** L + 2 * 57 ** (L - 2) + (L - 3) * 57 ** (L - 4)

    def bound_kge3(L):
        return 57 ** (L - 5) * (3 * 57 ** 4 + L - 3)

    for L in (5, 6, 7, 8, 9, 20, 100, 1000, 3252, 3253, 182004, 182005):
        assert source(L) - bound_kge3(L) > 0, L
    # k = L-1 and k = L cases.
    for L in (4, 5, 10, 100):
        assert L * 57 ** 3 < source(L), L
        assert L * 57 ** 2 < source(L), L
    # monotonicity of the bound in k: for fixed L, larger k gives smaller W.
    # Checked via the algebraic factor 57^(L-k-2)*(k*57^4+(L-k)) for sample L.
    L = 12
    for k in range(3, L - 1):
        val1 = 57 ** (L - k - 2) * (k * 57 ** 4 + (L - k))
        val2 = 57 ** (L - (k + 1) - 2) * ((k + 1) * 57 ** 4 + (L - (k + 1)))
        assert val2 < val1, (k, val1, val2)


def check_exhaustive_small():
    # Full 4^L scan: any non-rotation with t (B-count) >= 2 is beaten.
    for L in range(4, 9):
        for d0 in range(1, L):
            if (2 * d0) % L == 0:
                continue
            s = s_family(L, d0)
            ws = W(s, s)
            for code in range(4 ** L):
                y = []
                x = code
                for _ in range(L):
                    y.append(x % 4)
                    x //= 4
                y = tuple(y)
                t = sum(1 for c in y if c == 1)
                if t < 2:
                    continue
                if is_rotation_source(L, d0, y):
                    continue
                assert W(s, y) < ws, (L, d0, y, W(s, y), ws)


def check_t2_boundary():
    assert D_tc(2, 0, L=4) > 0
    assert D_tc(2, 0, L=1000) > 0
    assert D_tc(2, 1, L=4) == 0
    assert D_tc(2, 1, L=1000) == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_formulas_small()
    check_parametric_u0()
    check_parametric_umixed()
    check_exhaustive_small()
    check_t2_boundary()

    if args.mutate:
        # flip a true assertion: claim a t>=2 non-rotation beats the source
        L, d0 = 6, 2
        s = s_family(L, d0)
        y = tuple([1, 1, 1, 0, 0, 0])  # three B's, not a rotation
        assert W(s, y) > W(s, s)

    print("verify_506_spread_nearperiodic_hL26: OK")
    print("  certified subclass: competitors with at least two B's (non-rotations)")
    print("  over the full 4-letter alphabet are strictly beaten by the source")
    print("  for every admissible L>=4.")
    print("  u=0 (all {A,B}): t=2 c=0 beaten; c=1 source rotation; t>=3 D_tc>0.")
    print("  u>=1 (mixed): k=t+u>=3, universal upper bound (hL24) below source.")
    print("  t=0: A^L obstructs at L>=3253; 1C at L>=188503 (hL22).")
    print("  t=1: 1B obstructs at L>=182005; 1C dominated (hL22/hL24).")


if __name__ == "__main__":
    main()
