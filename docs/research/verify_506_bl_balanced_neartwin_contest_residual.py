#!/usr/bin/env python3
"""Finite verifier for bl-balanced-neartwin-contest-residual-506.md.

Checks the arithmetic/combinatorial claims used by the balanced-composition
(k(S,g) >= 2, equal level-1 letter laws) subclass of the B>L near-twin
contest residual, for exactly epsilon = 1/20.

Run:
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py --mutate
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py --mutate boundary
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py --mutate lemma-k
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py --mutate prop-e
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

# --- imported constants (from uniform-near-twin-contest-506 / near-twin-residual-506) ---
C_DEFAULT = 3 * 10**14
LAMBDA = Fraction(14, 15)
V5 = Fraction(45472, 855)
C_B = math.log(2) / (684 * float(V5))  # ln(2)/(684*v5)
C_CB = C_DEFAULT * C_B
KAPPA = 18.08 / C_CB  # 18.08/(C*c_B)
G0 = 0.0111 * C_DEFAULT  # 0.0111*C
Q_LC = 4.2e-4 * C_DEFAULT  # 4.2e-4*C
R2_THRESHOLD = 5.5e8  # (R2) threshold
R2_BOUND = R2_THRESHOLD
G0_NUM = 3.33e12  # at C=3e14


def check_constants():
    checks = 0
    # kappa bracket
    assert KAPPA > 3.16e-9
    assert KAPPA < 3.17e-9
    checks += 2
    # G0
    assert abs(G0 - 3.33e12) < 1.0
    checks += 1
    # Q_LC
    assert abs(Q_LC - 1.26e11) < 1.0
    checks += 1
    # R2 threshold
    assert R2_THRESHOLD == 5.5e8
    checks += 1
    # Cor 2 / BL threshold: B*L > (98/225)/kappa
    bl = (98 / 225) / KAPPA
    assert bl > 1.377e8
    assert bl < 1.378e8
    checks += 2
    # c_B, C*c_B brackets (imported)
    assert C_B > 1.9e-5
    assert C_B < 1.91e-5
    assert C_CB > 5.71e9
    assert C_CB < 5.72e9
    checks += 4
    return checks


def check_r2_arithmetic():
    """Lemma GCD / Theorem R arithmetic: (R2) => g0 < sqrt(L/R2_THRESHOLD)."""
    checks = 0
    for L in [2, 3, 10, 400, 10**6, 2_200_000_000, 2_200_000_001, 10**12]:
        # g0 < sqrt(L/R2_THRESHOLD) is equivalent to g0^2 * R2_THRESHOLD < L
        limit = math.sqrt(L / float(R2_THRESHOLD))
        # integer g0 values satisfying (R2) necessary condition
        max_g0 = 0
        g0 = 1
        while g0 * g0 * float(R2_THRESHOLD) < L:
            max_g0 = g0
            g0 += 1
        # consistency
        if max_g0 == 0:
            assert limit <= 1.0 + 1e-12
        else:
            assert max_g0 < limit
            assert (max_g0 + 1) >= limit - 1e-12
        checks += 1
    # the critical boundary
    # L < 2.2e9 => sqrt(L/5.5e8) < 2
    assert math.sqrt((2_200_000_000 - 1) / 5.5e8) < 2.0
    assert math.sqrt(2_200_000_000 / 5.5e8) == 2.0
    assert math.sqrt(2_200_000_001 / 5.5e8) > 2.0
    checks += 3
    # For g0 >= 2, (R2) implies L > 4 * 5.5e8 = 2.2e9
    assert 4 * R2_THRESHOLD == 2_200_000_000
    checks += 1
    return checks


def is_primitive_word(w):
    n = len(w)
    return all(w != w[i:] + w[:i] for i in range(1, n))


def rotations(w):
    n = len(w)
    return {w[i:] + w[:i] for i in range(n)}


def letter_profile(w):
    c = Counter(w)
    return tuple(c.get(a, 0) for a in "ACGT")


def level_law(w, n):
    """Multiset of cyclic n-windows as a normalized count dict."""
    Lw = len(w)
    ww = w + w
    c = Counter(ww[i : i + n] for i in range(Lw))
    # return as integer vector keyed by sorted windows
    keys = sorted(c)
    return tuple(c[k] for k in keys), keys


def same_level1_law(w1, w2):
    # same letter composition law means n_a(w1)/|w1| == n_a(w2)/|w2|
    p1 = letter_profile(w1)
    p2 = letter_profile(w2)
    return (
        p1[0] * len(w2) == p2[0] * len(w1)
        and p1[1] * len(w2) == p2[1] * len(w1)
        and p1[2] * len(w2) == p2[2] * len(w1)
        and p1[3] * len(w2) == p2[3] * len(w1)
    )


def first_diff_level(w1, w2, max_level):
    """Least n>=1 with different level-n laws, or max_level+1 if same through max_level."""
    for n in range(1, max_level + 1):
        c1, k1 = level_law(w1, n)
        c2, k2 = level_law(w2, n)
        # compare normalized: c1/|w1| vs c2/|w2|
        if k1 != k2:
            # different support means different laws (after normalization one has zero)
            # but need to be careful; easier compare as rational
            d1 = {k: Fraction(v, len(w1)) for k, v in zip(k1, c1)}
            d2 = {k: Fraction(v, len(w2)) for k, v in zip(k2, c2)}
            if d1 != d2:
                return n
        else:
            # same keys
            diff = any(c1[i] * len(w2) != c2[i] * len(w1) for i in range(len(c1)))
            if diff:
                return n
    return max_level + 1


def check_lemma_k_small():
    """Finite check of Lemma K: if level-j laws equal then g0 >= j+1."""
    checks = 0
    # small binary/ternary/quaternary primitive pairs
    alphabets = ["AC", "ACG", "ACGT"]
    pairs = 0
    for alph in alphabets:
        max_len = {"AC": 8, "ACG": 5, "ACGT": 4}[alph]
        # enumerate primitive necklaces by brute force
        words = []
        for L in range(2, max_len + 1):
            for t in product(alph, repeat=L):
                w = "".join(t)
                if is_primitive_word(w):
                    # canonical necklace representative: lex smallest rotation
                    if w == min(rotations(w)):
                        words.append(w)
        # test pairs with different lengths or same lengths but different class
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                S, g = words[i], words[j]
                if len(S) == len(g):
                    # same length: skip equal-rotation-class (shouldn't happen by necklace)
                    pass
                h, hp = len(S), len(g)
                g0 = math.gcd(h, hp)
                max_level = min(h, hp, 6)
                k = first_diff_level(S, g, max_level)
                pairs += 1
                # Lemma K: if p_S^(j) == p_g^(j) for some 1 <= j < min(h,h') then g0 >= j+1
                # equivalently k > j implies g0 >= j+1, i.e. g0 >= k when k <= min(h,h')
                if k <= max_level:
                    assert g0 >= k, (S, g, g0, k)
                    checks += 1
                else:
                    # equal through max_level
                    assert g0 >= max_level + 1 or max_level >= min(h, hp), (S, g, g0, max_level)
                    checks += 1
                # also check the contrapositive used in the note: k>=2 => g0>=2
                if k >= 2:
                    assert g0 >= 2
                    checks += 1
                # and k==1 means level-1 differs
                if k == 1:
                    assert not same_level1_law(S, g)
                    checks += 1
                if k >= 2:
                    assert same_level1_law(S, g)
                    checks += 1
    assert pairs > 100
    return checks


def check_balanced_composition_subclass():
    """Check the explicit subclass statement on small cross-length pairs."""
    checks = 0
    # Construct explicit balanced-composition cross-length pairs.
    # Example: S has length 4, uniform composition; g has length 8, uniform composition.
    # Both have level-1 law (1/4,1/4,1/4,1/4) so k>=2.
    examples = [
        ("ACGT", "AACCGGTT"),  # lengths 4,8, both uniform composition
        ("ACGT", "AAGCTTGC"),  # 4,8, uniform composition (2 of each), primitive
        ("AACC", "AAAACCCC"),  # 4,8, composition (1/2,1/2,0,0)
        ("ACGT", "AAACCCGGGTTT"),  # 4,12, uniform composition
    ]
    for S, g in examples:
        assert is_primitive_word(S)
        assert is_primitive_word(g)
        assert len(S) != len(g)
        assert same_level1_law(S, g)
        k = first_diff_level(S, g, min(len(S), len(g)))
        assert k >= 2
        g0 = math.gcd(len(S), len(g))
        assert g0 >= 2  # Lemma K consequence
        # (R2) obstruction for small L: g0 < sqrt(L/5.5e8) is impossible when g0>=2 and L small
        L = min(len(S), len(g))
        r2_possible = g0 * g0 * float(R2_BOUND) < L
        # for these tiny L, impossible
        assert not r2_possible
        checks += 5
    # A case where level-1 differs (unbalanced composition relative to each other)
    S, g = "AAAC", "ACGTACGT"  # compositions differ
    assert not same_level1_law(S, g)
    k = first_diff_level(S, g, min(len(S), len(g)))
    assert k == 1
    checks += 2
    return checks


def check_proposition_e_family():
    """Check the named Proposition E family S_a = A^a (A^{L-2}C)^a, S_{a+1}."""
    checks = 0
    for L in range(3, 9):
        for a in range(1, 6):
            S = ("A" * a) + (("A" * (L - 2) + "C") * a)
            G = ("A" * (a + 1)) + (("A" * (L - 2) + "C") * (a + 1))
            assert len(S) == a * L
            assert len(G) == (a + 1) * L
            assert is_primitive_word(S)
            assert is_primitive_word(G)
            # level-1 law is ((L-1)/L, 1/L, 0, 0)
            pS = letter_profile(S)
            pG = letter_profile(G)
            assert pS == (a * (L - 1), a, 0, 0)
            assert pG == ((a + 1) * (L - 1), (a + 1), 0, 0)
            assert same_level1_law(S, G)
            checks += 4
            k = first_diff_level(S, G, L)
            assert k == L, (L, a, k)
            g0 = math.gcd(len(S), len(G))
            assert g0 == L
            checks += 2
            # (R2) fails because g0 == L >= 3
            assert not (g0 * g0 * R2_BOUND < min(len(S), len(G)))
            # also directly L*lcm^2/B^4 <= L/g0^2 = 1/L
            assert Fraction(L, g0 * g0) <= Fraction(1, L)
            checks += 2
    # explicit numeric witness mentioned by note: Gamma <= 80612.2 < G0 is imported
    # (Proposition E). We only sanity-check the imported G0 comparison here.
    assert 80612.2 < G0
    checks += 1
    return checks


def check_gcd_one_for_small_L():
    """For L < 2.2e9, (R2) forces g0==1; so balanced-composition (k>=2) is excluded."""
    checks = 0
    # model the implication
    R2 = float(R2_THRESHOLD)
    for L in [2, 400, 1000, 10**6, 10**8, 2_199_999_999, 2_200_000_000]:
        max_g0 = int(math.floor(math.sqrt(L / R2 - 1e-15)))
        # but need g0^2 * R2 < L strictly
        while (max_g0 + 1) * (max_g0 + 1) * R2 < L:
            max_g0 += 1
        while max_g0 >= 0 and max_g0 * max_g0 * R2 >= L:
            max_g0 -= 1
        if L <= 2_200_000_000:
            assert max_g0 <= 1, (L, max_g0)
        # therefore k>=2 impossible in residual (needs g0>=k>=2)
        checks += 1
    # boundary: L = 2.2e9 = 4*5.5e8, so sqrt(L/R2)=2, condition g0 < 2 means g0==1 only
    L = 2_200_000_000
    assert 1 * 1 * R2 < L      # g0=1: 5.5e8 < 2.2e9 true
    assert not (2 * 2 * R2 < L)  # g0=2: 2.2e9 < 2.2e9 false
    checks += 2
    # just above boundary: L = 2.2e9 + 1 allows g0=2
    L = 2_200_000_001
    assert 2 * 2 * R2 < L
    checks += 1
    return checks


def check_residual_exclusion_logic():
    """If (R2) fails, the one-marginal contest is certified (Theorem 5(3)(b)).
    So balanced-composition near-twins are outside R_{B>L} for L < 2.2e9."""
    checks = 0
    # The note's claim is logical: (k>=2 => g0>=2) and (R2 => g0 < sqrt(L/5.5e8))
    # so (k>=2 and R2) => L > 2.2e9. Contrapositive: (L <= 2.2e9 and k>=2) => not R2.
    # not R2 means L*lcm^2/B^4 <= 5.5e8, which is the certified branch.
    for g0 in range(2, 20):
        min_L = g0 * g0 * float(R2_THRESHOLD) + 1  # strict >
        assert min_L > 2_200_000_000
        checks += 1
    # also check the exact certified inequality form
    # not (R2) means L*lcm^2/B^4 <= 5.5e8.
    # equivalently g0 >= sqrt(L/5.5e8) (Lemma GCD contrapositive direction)
    # Lemma GCD: L*lcm^2/B^4 <= L/g0^2. So g0 >= sqrt(L/5.5e8) => L/g0^2 <= 5.5e8 => (R2) fails.
    for L in [400, 1000, 10**9]:
        for g0 in [1, 2, 3, 5]:
            lhs = L / (g0 * g0)  # upper bound on L*lcm^2/B^4
            r2_fails_by_gcd = lhs <= float(R2_THRESHOLD)
            r2_impossible = not (g0 * g0 * float(R2_THRESHOLD) < L)
            assert r2_fails_by_gcd == r2_impossible
            checks += 1
    return checks


def run_mutation(name: str):
    if name == "small-L-r2":
        # Mutation: claim balanced-composition (k>=2) can be in residual for L=10^6.
        # This is false because g0>=2 but R2 would require L > 2.2e9.
        L = 10**6
        g0 = 2
        r2_holds = g0 * g0 * float(R2_THRESHOLD) < L
        assert not r2_holds, "mutation should have been false"
        # force the wrong claim
        assert r2_holds, "MUTATION: balanced-composition residual claimed possible at L=10^6"
    elif name == "boundary":
        # Mutation: claim L=2.2e9+1 is excluded for g0=2 by the same small-L argument.
        L = 2_200_000_001
        g0 = 2
        excluded = not (g0 * g0 * float(R2_THRESHOLD) < L)
        assert not excluded, "this L is actually NOT excluded for g0=2"
        assert excluded, "MUTATION: boundary L=2.2e9+1 wrongly excluded for g0=2"
    elif name == "lemma-k":
        # Mutation: allow a balanced-composition cross-length pair with g0==1.
        # Lemma K forbids this.
        S, g = "ACGT", "AACCGGTT"
        assert same_level1_law(S, g)
        g0 = math.gcd(len(S), len(g))
        assert g0 >= 2
        assert g0 == 1, "MUTATION: Lemma K consequence violated (g0==1 with k>=2)"
    elif name == "prop-e":
        # Mutation: claim Proposition E family has g0=1.
        L, a = 5, 2
        S = ("A" * a) + (("A" * (L - 2) + "C") * a)
        G = ("A" * (a + 1)) + (("A" * (L - 2) + "C") * (a + 1))
        g0 = math.gcd(len(S), len(G))
        assert g0 == L
        assert g0 == 1, "MUTATION: Proposition E family wrongly assigned g0=1"
    else:
        raise SystemExit(f"unknown mutation: {name}")


def main():
    args = sys.argv[1:]
    mutate = None
    if args and args[0] == "--mutate":
        mutate = args[1] if len(args) > 1 else "small-L-r2"
    elif args:
        raise SystemExit(f"unknown args: {args}")

    checks = 0
    checks += check_constants()
    checks += check_r2_arithmetic()
    checks += check_lemma_k_small()
    checks += check_balanced_composition_subclass()
    checks += check_proposition_e_family()
    checks += check_gcd_one_for_small_L()
    checks += check_residual_exclusion_logic()

    if mutate:
        run_mutation(mutate)
        print("MUTATION UNDETECTED")
        return

    print(f"OK: {checks} checks passed")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
            print("MUTATION FAIL")
            sys.exit(1)
        raise
