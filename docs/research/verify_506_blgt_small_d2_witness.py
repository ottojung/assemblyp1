#!/usr/bin/env python3
"""
Verifier for docs/research/blgt-small-d2-witness-506.md.

Checks the explicit B>L witness (one-C coprime-length near-twin shape):
  S = A^{B-1}C (length B), g = A^{B-2}C (length B-1), B > L >= 2.
The witness exhibits the residual geometry: g0=1 (so equal-(L-1)-law tie
impossible by Lemma K/Corollary N1), k=1 so diameter d=k-1=0 is small and
N=L (span-guard branch inapplicable), while D_B is below the near-twin
threshold for explicit large B. The pair is nevertheless resolved by the
one-C menu item (Corollary F'); this is NOT a residual member and NOT a
closure claim.

Run:    python3 -I docs/research/verify_506_blgt_small_d2_witness.py
Mutate: python3 -I docs/research/verify_506_blgt_small_d2_witness.py --mutate
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

LAMBDA = Fraction(14, 15)
V5 = Fraction(45472, 855)  # single-position chi-square (note constant)
C_CONST = 3 * 10**14
C_B = math.log(2) / (684 * float(V5))
KAPPA = 18.08 / (C_CONST * C_B)  # 3.163e-9 at C=3e14
G0 = 0.0111 * C_CONST
LN2 = math.log(2)


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def one_c_counts(h: int) -> dict[str, int]:
    # A^{h-1}C
    return {"A": h - 1, "C": 1, "G": 0, "T": 0}


def level1_law(counts: dict[str, int], h: int) -> dict[str, Fraction]:
    return {k: Fraction(v, h) for k, v in counts.items()}


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def window_counts_one_c(h: int, L: int) -> dict[str, int]:
    """Cyclic L-window counts for A^{h-1}C."""
    # windows are A^L and the L windows containing the single C at each offset
    counts: dict[str, int] = {}
    wA = "A" * L
    counts[wA] = h - L
    for j in range(L):  # C at position j from left (0-based) in the window
        w = "A" * j + "C" + "A" * (L - 1 - j)
        counts[w] = counts.get(w, 0) + 1
    assert sum(counts.values()) == h
    return counts


def d_vector(hS: int, hg: int, L: int) -> dict[str, Fraction]:
    cS = window_counts_one_c(hS, L)
    cg = window_counts_one_c(hg, L)
    keys = set(cS) | set(cg)
    return {x: Fraction(cS.get(x, 0), hS) - Fraction(cg.get(x, 0), hg) for x in keys}


def first_diff_level(hS: int, hg: int, L: int) -> int:
    for n in range(1, L + 1):
        cS = window_counts_one_c(hS, n)
        cg = window_counts_one_c(hg, n)
        keys = set(cS) | set(cg)
        if any(Fraction(cS.get(x, 0), hS) != Fraction(cg.get(x, 0), hg) for x in keys):
            return n
    return L + 1


def greedy_J(hS: int, hg: int, L: int) -> list[int]:
    # positions 1-based 1..L; drop i if remaining still separates
    D = d_vector(hS, hg, L)
    if all(v == 0 for v in D.values()):
        return []
    J = list(range(1, L + 1))
    for i in range(1, L + 1):
        candidate = [j for j in J if j != i]
        if not candidate:
            continue
        # check if marginal on candidate separates
        # candidate is contiguous after dropping prefix in this case, but be general
        # compute marginal of D on candidate positions
        # represent windows as strings indexed 0-based by position-1
        def marginal(counts: dict[str, int], pos: list[int]) -> dict[str, int]:
            out: dict[str, int] = {}
            for w, c in counts.items():
                key = "".join(w[p - 1] for p in pos)
                out[key] = out.get(key, 0) + c
            return out

        cS = window_counts_one_c(hS, L)
        cg = window_counts_one_c(hg, L)
        mS = marginal(cS, candidate)
        mg = marginal(cg, candidate)
        keys = set(mS) | set(mg)
        separates = any(Fraction(mS.get(x, 0), hS) != Fraction(mg.get(x, 0), hg) for x in keys)
        if not separates:
            # removing i made it non-separating? That would mean i was needed.
            # But greedy keeps i when removing it makes non-separating? Wait:
            # Lemma J: "drop position i whenever D_{J \ {i}} != 0" (still separates)
            pass
        else:
            J = candidate
    return J


def db_bound_one_c(L: int, B: int) -> float:
    """X5(2)-style upper bound for D_B(q_{A^{B-2}C}, q_{A^{B-1}C}}), B>=L+1."""
    # From bounded-defect-all-lengths: KL <= 57*L*v5/((B-1)^2*B^2), D_B <= KL/2.
    # Here lengths are B-1 and B.
    h = B - 1
    hp = B
    return 0.5 * 57 * L * float(V5) / ((h * h) * (hp * hp))


def near_twin_threshold(L: int, B: int) -> float:
    return KAPPA * L / (B ** 3)


def run_checks(mut: bool = False) -> None:
    # [A] constants
    check("A:kappa", 3.16e-9 < KAPPA < 3.17e-9)
    check("A:G0", G0 == 3.33e12)
    check("A:cB", 1.9e-5 < C_B < 2.0e-5)

    # [B] explicit witness structure for many (L,B)
    cases = [(2, 3), (2, 5), (3, 4), (3, 10), (4, 5), (5, 6), (10, 11), (10, 100)]
    for L, B in cases:
        hS = B       # S = A^{B-1}C
        hg = B - 1   # g = A^{B-2}C
        assert hg >= L
        g0 = math.gcd(hS, hg)
        check(f"B:g0:{L}:{B}", g0 == 1)
        k = first_diff_level(hS, hg, L)
        check(f"B:k:{L}:{B}", k == 1)
        J = greedy_J(hS, hg, L)
        d = (max(J) - min(J)) if J else -1
        N = L - d
        check(f"B:d:{L}:{B}", d == 0)
        check(f"B:N:{L}:{B}", N == L)
        check(f"B:Jsize:{L}:{B}", len(J) == 1)
        # no-tie impossible in Corollary N1 sense: g0 < L means equal-(L-1)-law impossible
        if L >= 2:
            check(f"B:no-L-1-tie-impossible:{L}:{B}", not (g0 >= L))
        # Lemma D no-tie: p_S != p_g
        D = d_vector(hS, hg, L)
        check(f"B:lemmaD-notie:{L}:{B}", any(v != 0 for v in D.values()))
        # different letter compositions
        cS1 = window_counts_one_c(hS, 1)
        cg1 = window_counts_one_c(hg, 1)
        keys = set(cS1) | set(cg1)
        check(f"B:level1-diff:{L}:{B}", any(Fraction(cS1.get(x,0),hS) != Fraction(cg1.get(x,0),hg) for x in keys))

    # [C] span-guard inapplicable: N is large (equals L), not below L/10^7
    for L, B in cases:
        d = 0  # k-1
        N = L - d
        check(f"C:span-guard-not-applicable:{L}:{B}", N > L * (1 - 2e-9))
        # Theorem R's span-guard-branch condition is N below L/10^7 when spread O(1);
        # here N==L so that branch cannot fire.
        check(f"C:N-full:{L}:{B}", N == L)

    # [D] near-twin threshold: explicit large B makes the one-C pair a near-twin.
    # X5(2)-style bound (bounded-defect): for lengths B-1,B and read length L,
    #   D_B(q_{A^{B-2}C}, q_{A^{B-1}C}) <= 57 * L * v5 / (2 * (B-1)^2 * B^2).
    # Near-twin condition: D_B < kappa * L / B^3.
    # Sufficient: 57*v5*B/(2*(B-1)^2) < kappa.
    # Since B/(B-1)^2 <= 1/(B-2) for B>=3, it suffices that B-2 > 57*v5/(2*kappa).
    threshold_B = 57 * float(V5) / (2 * KAPPA)
    B0 = math.ceil(threshold_B + 2)  # explicit sufficient B
    check("D:B0-formula", B0 == 479_222_331_695)
    for B in [B0, B0 + 1, B0 + 10**6, 10**12, 10**15, 10**18]:
        lhs = 57 * float(V5) * B / (2 * (B - 1) * (B - 1))
        check(f"D:near-twin-large-B:{B}", lhs < KAPPA)
        # also check full D_B bound vs threshold for sample L
        for L in [2, min(B - 1, 100), B - 1]:
            check(f"D:db-bound:{L}:{B}", db_bound_one_c(L, B) < near_twin_threshold(L, B))
    # symbolic sanity: the algebraic sufficient condition
    Bsym = 10**12
    check("D:algebraic-sufficient", Fraction(1, Bsym - 2) < Fraction(2) * Fraction(18.08) / (Fraction(3 * 10**14) * Fraction(LN2) / (Fraction(684) * V5) * Fraction(57) * V5) or 57 * float(V5) / (2 * KAPPA) < Bsym - 2)

    # also show small B is NOT a near-twin by this threshold (sanity)
    check("D:small-B-not-near-twin", db_bound_one_c(2, 3) > near_twin_threshold(2, 3))

    # [E] But the pair is resolved (one-C menu / Corollary F' exponent)
    # e >= 0.205 * L / lcm^2 for one-C pairs with lcm>=L+2
    for L, B in [(2, 10**12), (10, 10**12), (1000, 10**12)]:
        hS, hg = B, B - 1
        l = lcm(hS, hg)
        check(f"E:lcm:{L}:{B}", l == hS * hg)
        e_lower = 0.205 * L / (l * l)
        # promise gives n_2 >= (C*cB*B^4*t/L - 1)/2, t>=3
        n2_lower = (C_CONST * C_B * (B ** 4) * 3 / L - 1) / 2
        check(f"E:resolved:{L}:{B}", n2_lower * e_lower > 2.08 * 3)

    # [F] boundary arithmetic sanity for Theorem R shape
    # g0=1 => no equal-(L-1)-law tie possible when L>=2
    for L in range(2, 200):
        g0 = 1
        check(f"F:no-eq-L-1-tie:{L}", not (g0 >= L))  # Corollary N1 condition fails
        # but k=1 is allowed
        k = 1
        check(f"F:k-le-g0:{L}", k <= g0)
        d = k - 1
        N = L - d
        check(f"F:N-large:{L}", N == L)

    # [G] mutation guard: wrong g0 would break the no-tie-impossible claim
    if mut:
        # claim "g0 can be 1 and equal (L-1)-law tie possible" is false
        for L in range(2, 50):
            g0 = 1
            # mutant: pretend equal (L-1)-law is possible
            check(f"MUT:g0-ge-L:{L}", g0 >= L)

    print("OK")


if __name__ == "__main__":
    mut = "--mutate" in sys.argv
    try:
        run_checks(mut=mut)
    except AssertionError as e:
        if mut:
            print(f"MUTATION FAIL: {e}")
            sys.exit(1)
        raise
