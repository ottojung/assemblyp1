#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL21-506.

Constant-filtered read-mode rescue for the hL20 near-constant family.

For S_{L,*}=A^{L-1}B (h=L, primitive), hL20 shows the constant A^L beats
S_{L,*} in exact read law for L>=59.  This verifier certifies that among
NON-CONSTANT strings y, the rotation class of S_{L,*} is the unique global
maximizer of P_{S_{L,*}}(y) for every L>=2, with an explicit parametric gap.

Checks:
- (k,b) closed form W_{S_{L,*}}(y) = 57^{L-k-1}*(L + 56*k + 3192*b)
  where k = number of non-A symbols and b = number of B symbols in y.
- parametric max over non-constant non-rotation y: hardest competitor is
  k=2,b=2 (two B's) for 3<=L<=58, tie with k=1,b=0 at L==59, and k=1,b=0
  (one C/G, rest A) for L>=60; for L==2 the hardest non-constant is k=1,b=0.
- source beats every non-constant non-rotation competitor for all L>=2.
- exhaustive small-L confirmation (L=2..10) that the formula gives the
  actual hardest non-constant non-rotation competitor.
- constant-filtered Hoeffding-union certificate numbers.

Stdlib only; python3 -I; exact integer/Fraction arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction

Q = 4
# encoding: A=0, B=1, C=2, G=3  (source uses B as the defect symbol)


def s_star(L: int) -> tuple[int, ...]:
    return tuple([0] * (L - 1) + [1])  # A^{L-1}B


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


def W_formula(L: int, k: int, b: int) -> Fraction:
    # W_{S_{L,*}}(y) for y with k non-A symbols, b of which are B.
    # = (L-k)*57^{L-k-1} + b*57^{L-k+1} + (k-b)*57^{L-k}
    # = 57^{L-k-1} * (L + 56*k + 3192*b)
    exp = L - k - 1
    if exp >= 0:
        return Fraction(57 ** exp * (L + 56 * k + 3192 * b), 1)
    # k == L, exp == -1
    return Fraction(L + 56 * k + 3192 * b, 57)


def gap_source_minus(L: int, k: int, b: int) -> Fraction:
    # P_{S_*}(S_*) - P_{S_*}(y) for such y.
    Wsrc = Fraction(57 ** (L - 2) * (L + 3248), 1)
    Wy = W_formula(L, k, b)
    return (Wsrc - Wy) / (L * 60 ** L)


def check_W_formula():
    # Direct enumeration check for small L against the (k,b) formula.
    for L in range(2, 9):
        s = s_star(L)
        for y in all_strings(L):
            k = sum(1 for c in y if c != 0)
            b = sum(1 for c in y if c == 1)
            direct = W(s, y)
            formula = W_formula(L, k, b)
            assert formula == direct
            # also check the factored identity
            assert (L - k) * 57 ** (L - k - 1) + b * 57 ** (L - k + 1) + (k - b) * 57 ** (L - k) == direct
            assert 57 ** (L - k - 1) * (L + 56 * k + 3192 * b) == direct


def check_source_profile():
    for L in [2, 3, 4, 5, 8, 58, 59, 60, 100]:
        s = s_star(L)
        assert W(s, s) == 57 ** L + (L - 1) * 57 ** (L - 2)
        assert W(s, s) == 57 ** (L - 2) * (L + 3248)


def check_parametric_nonconstant_max():
    # For every L>=2, max_{non-constant non-rotation y} W(y) is
    # W(k=2,b=2) when 3<=L<=58, tie W(k=2,b=2)==W(k=1,b=0) when L==59,
    # W(k=1,b=0) when L>=60, and W(k=1,b=0) when L==2.
    for L in range(2, 200):
        s = s_star(L)
        # candidate values
        W_1_0 = Fraction(57 ** (L - 2) * (L + 56), 1)          # one C/G, rest A (non-constant)
        W_2_2 = Fraction(57 ** (L - 3) * (L + 6496), 1) if L >= 3 else Fraction(L + 6496, 57)
        W_src = Fraction(57 ** (L - 2) * (L + 3248), 1)
        # source beats both
        assert W_src > W_1_0
        if L > 2:
            assert W_src > W_2_2
        else:
            # L==2: k=2,b=2 is constant B^2, excluded
            W_BB = Fraction(L + 6496, 57)  # = 114
            assert W_BB < W_src
        # compare the two
        if L == 2:
            # k=2,b=2 is constant; k=2,b=1 is non-constant
            W_2_1 = Fraction(L + 56 * 2 + 3192 * 1, 57)
            assert W_2_1 == Fraction(3306, 57)
            assert W_1_0 == Fraction(57 ** 0 * (2 + 56), 1)
            # 3306/57 = 58
            assert W_2_1 == W_1_0
        elif L <= 58:
            assert W_2_2 > W_1_0
        elif L == 59:
            assert W_2_2 == W_1_0
        else:
            assert W_1_0 > W_2_2

        # Now prove no other non-constant non-rotation (k,b) beats the chosen max.
        if L == 2:
            best_nc = W_1_0
        elif L <= 58:
            best_nc = W_2_2
        elif L == 59:
            best_nc = W_1_0  # tie
        else:
            best_nc = W_1_0

        for k in range(0, L + 1):
            for b in range(0, k + 1):
                # classify constant strings
                is_const = False
                if k == 0:
                    is_const = True  # A^L
                if k == L and b == L:
                    is_const = True  # B^L
                if k == L and b == 0:
                    # all non-A and none B: all C/G. Constant only if all same.
                    # But (k,b) doesn't distinguish C vs G; a constant C^L or G^L has (L,0).
                    # A non-constant all-C/G string also has (L,0). We must treat (L,0) as
                    # possibly constant; but its W is small anyway.
                    pass
                # Skip actual constant A^L and B^L; treat C^L/G^L via W upper bound.
                if k == 0 or (k == L and b == L):
                    continue
                # (k,b) == (1,1) is a source rotation
                if k == 1 and b == 1:
                    continue
                Wy = W_formula(L, k, b)
                # For k==L,b==0, possible constant strings C^L/G^L exist but non-constant
                # mixes also exist. We must not claim C^L is non-constant; but we can
                # bound them all: W <= 57^{-1}*(L + 56*L) = L.
                if k == L and b == 0:
                    assert Wy == Fraction(L + 56 * L, 57)
                    assert Wy == L
                    assert Wy < best_nc
                    continue
                # For b==k==L already excluded. For other (L,b) with 0<b<L, non-constant.
                if Wy > best_nc:
                    # Should not happen.
                    raise AssertionError(f"counterexample L={L} k={k} b={b} Wy={Wy} best={best_nc}")
        # Also explicitly ensure best_nc < W_src
        assert best_nc < W_src


def check_exhaustive_small_L():
    # Confirm formula-predicted hardest non-constant non-rotation matches
    # exhaustive scan for L=2..10.
    for L in range(2, 11):
        s = s_star(L)
        rots = rotations(s)
        self_w = W(s, s)
        best_w = -1
        best = []
        for y in all_strings(L):
            if y in rots:
                continue
            if is_constant(y):
                continue
            wy = W(s, y)
            if wy > best_w:
                best_w = wy
                best = [y]
        if L == 2:
            expected_w = 57 ** (L - 2) * (L + 56)  # 58, tie with k=2,b=1
            assert best_w == expected_w
            # includes one-C/one-G and also BC/CB forms? check
            assert best_w == 58
        elif L <= 58:
            expected_w = 57 ** (L - 3) * (L + 6496)
            assert best_w == expected_w
        elif L == 59:
            expected_w = 57 ** (L - 2) * (L + 56)
            assert best_w == expected_w
        else:
            expected_w = 57 ** (L - 2) * (L + 56)
            assert best_w == expected_w
        gap = Fraction(self_w - best_w, L * 60 ** L)
        assert gap > 0
        # also confirm all best are non-constant
        for y in best:
            assert not is_constant(y)
            assert y not in rots


def check_gap_formulas():
    # Explicit gap formulas.
    for L in [2, 3, 4, 5, 8, 10, 57, 58, 59, 60, 100]:
        g1 = gap_source_minus(L, 1, 0)
        assert g1 == Fraction(3192 * 57 ** (L - 2), L * 60 ** L)
        g2 = gap_source_minus(L, 2, 2)
        if L >= 3:
            assert g2 == Fraction(57 ** (L - 3) * (56 * L + 178640), L * 60 ** L)
        else:
            assert g2 == (Fraction(57 ** 0 * (L + 3248), 1) - Fraction(L + 6496, 57)) / (L * 60 ** L)
        # cross-check with direct W
        s = s_star(L)
        # one C, rest A
        y1 = tuple([2] + [0] * (L - 1))
        assert Fraction(W(s, s) - W(s, y1), L * 60 ** L) == g1
        # two B's at 0,1, rest A
        y2 = tuple([1, 1] + [0] * (L - 2))
        assert Fraction(W(s, s) - W(s, y2), L * 60 ** L) == g2


def check_hoeffding_certificate():
    # For a fixed primitive S_{L,*}, constant-filtered read mode:
    # let d(y,Y) = [Y==S] - [Y==y] on reads Y (both S,y non-constant non-rotation).
    # E[d] = P(S)-P(y) >= gamma_nc(L). Hoeffding: P(H_n(y)>=H_n(S)) <= exp(-n*gamma_nc(L)^2/2).
    # Union over at most M_nc <= 4^L - L - 4 non-constant non-rotation strings.
    # (We may discard constants from the count but the bound uses total n; constant reads
    # contribute 0 to d so Hoeffding applies directly.)
    for L in [8, 9, 10]:
        if L == 2:
            gamma = gap_source_minus(L, 1, 0)
        elif L <= 58:
            gamma = min(gap_source_minus(L, 1, 0), gap_source_minus(L, 2, 2))
        else:
            gamma = gap_source_minus(L, 1, 0)
        # just confirm gamma is positive and rational
        assert gamma > 0
        M = 4 ** L - L - 4  # remove L rotations and 4 constant strings (upper bound domain)
        assert M > 0
        # show a sufficient n exists (not tight) for delta=1/8
        # n >= 2*ln(M*8)/gamma^2
        # use a rational-safe ln upper bound? easier compute via Python floats for display only.
        import math
        n_suff = math.ceil(2 * math.log(M * 8) / float(gamma * gamma))
        assert n_suff > 0
        # sanity: larger L needs larger n (exponentially larger here because gamma decays)
        if L == 8:
            assert n_suff < 10**7  # loose sanity


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_W_formula()
    check_source_profile()
    check_parametric_nonconstant_max()
    check_exhaustive_small_L()
    check_gap_formulas()
    check_hoeffding_certificate()

    if args.mutate:
        # Flip the critical sign: claim constant A^L is beaten? No, flip the
        # non-constant rescue: claim 2B beats source at L=60.
        L = 60
        W_src = 57 ** (L - 2) * (L + 3248)
        W_2_2 = 57 ** (L - 3) * (L + 6496)
        assert W_2_2 > W_src

    print("verify_506_spread_nearperiodic_hL21: OK")
    print("  family: S_{L,*}=A^{L-1}B")
    print("  formula: W_{S_*}(y)=57^{L-k-1}*(L+56*k+3192*b), k=non-A count, b=B count")
    print("  source W = 57^{L-2}*(L+3248); A^L obstruction gap = 56*(L-58)*57^{L-2}/(L*60^L)")
    print("  non-constant hardest: k=2,b=2 for L<=58; tie at L==59; k=1,b=0 for L>=60 (L==2: k=1,b=0)")
    for L in [2, 3, 8, 58, 59, 60, 100]:
        g1 = gap_source_minus(L, 1, 0)
        g2 = gap_source_minus(L, 2, 2)
        gnc = min(g1, g2) if L >= 3 else g1
        print(f"  L={L}: gap_1C={g1} ({float(g1):.6g}) gap_2B={g2} ({float(g2):.6g}) gamma_nc={gnc} ({float(gnc):.6g})")
    print("  conclusion: constant-filtered read mode separates S_{L,*} from all non-constant non-rotations for all L>=2")


if __name__ == "__main__":
    main()
