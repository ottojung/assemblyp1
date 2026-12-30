#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-neartwin-contest-residual-506.md.

Focus: the logical implications claimed in the note (not a copy of the source
verifier's structure). Stdlib only, deterministic.

Run:
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual_audit.py
  python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual_audit.py --mutate
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

R2 = Fraction(11, 2) * 10**8  # 5.5e8 exact
C_DEFAULT = 3 * 10**14
V5 = Fraction(45472, 855)
C_B = math.log(2) / (684 * float(V5))
KAPPA = 18.08 / (C_DEFAULT * C_B)
G0 = Fraction(111, 10000) * C_DEFAULT  # 0.0111*C
Q_LC = Fraction(42, 100000) * C_DEFAULT  # 4.2e-4*C


def is_primitive(w: str) -> bool:
    n = len(w)
    return all(w != w[i:] + w[:i] for i in range(1, n))


def min_rotation(w: str) -> str:
    n = len(w)
    return min(w[i:] + w[:i] for i in range(n))


def level_profile(w: str, j: int):
    ww = w + w
    c = Counter(ww[i : i + j] for i in range(len(w)))
    keys = sorted(c)
    return tuple(c[k] for k in keys), keys


def same_level(w1: str, w2: str, j: int) -> bool:
    c1, k1 = level_profile(w1, j)
    c2, k2 = level_profile(w2, j)
    if k1 != k2:
        d1 = {k: Fraction(v, len(w1)) for k, v in zip(k1, c1)}
        d2 = {k: Fraction(v, len(w2)) for k, v in zip(k2, c2)}
        return d1 == d2
    return all(c1[i] * len(w2) == c2[i] * len(w1) for i in range(len(c1)))


def first_diff(w1: str, w2: str, limit: int) -> int:
    for j in range(1, limit + 1):
        if not same_level(w1, w2, j):
            return j
    return limit + 1


def check_imported_constants():
    checks = 0
    assert 3.16e-9 < KAPPA < 3.17e-9
    assert G0 == 3_330_000_000_000
    assert Q_LC == 126_000_000_000
    assert float(R2) == 5.5e8
    assert (98 / 225) / KAPPA > 1.377e8
    assert (98 / 225) / KAPPA < 1.378e8
    checks += 6
    return checks


def check_r2_exclusion_logic():
    checks = 0
    # R2: L*lcm^2/B^4 > R2. Lemma GCD gives L*lcm^2/B^4 <= L/g0^2.
    # Therefore R2 implies L/g0^2 > R2 implies g0^2 < L/R2.
    for L in [2, 100, 10**6, 2_200_000_000, 2_200_000_001, 10**12]:
        Lf = Fraction(L, 1)
        for g0 in [1, 2, 3, 5, 10]:
            r2_compatible = g0 * g0 * R2 < Lf  # necessary condition via Lemma GCD upper bound
            direct = Lf / (g0 * g0) > R2
            assert r2_compatible == direct
            checks += 1
    # boundary
    assert not (2 * 2 * R2 < 2_200_000_000)  # equality => not R2-compatible
    assert 2 * 2 * R2 < 2_200_000_001
    assert 1 * 1 * R2 < 2_200_000_000
    checks += 3
    # proposition 2 consequence: L <= 2.2e9 and g0>=2 => R2 fails by direct bound
    for L in [2, 3, 10, 10**6, 2_199_999_999, 2_200_000_000]:
        for g0 in [2, 3, 4]:
            # direct: L*lcm^2/B^4 <= L/g0^2 <= L/4 <= 5.5e8
            assert Fraction(L, g0 * g0) <= Fraction(L, 4) <= R2
            checks += 1
    return checks


def check_lemma_k_exhaustive_small():
    checks = 0
    # exhaustive primitive-pair check on small alphabets
    for alph, max_len in [("AC", 7), ("ACG", 5), ("ACGT", 4)]:
        words = []
        for L in range(2, max_len + 1):
            for t in product(alph, repeat=L):
                w = "".join(t)
                if is_primitive(w) and w == min_rotation(w):
                    words.append(w)
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                S, G = words[i], words[j]
                h, hp = len(S), len(G)
                g0 = math.gcd(h, hp)
                limit = min(h, hp) - 1  # Lemma K requires j < min(h,h')
                k = first_diff(S, G, limit)
                if k <= limit:
                    # Lemma K: equal up to k-1 means g0 >= k
                    assert g0 >= k, (S, G, g0, k)
                    # contrapositive used by note: k>=2 => level 1 equal => g0>=2
                    if k >= 2:
                        assert same_level(S, G, 1)
                        assert g0 >= 2
                else:
                    # equal through limit; Lemma K gives g0 >= limit+1
                    assert g0 >= limit + 1
                checks += 1
    assert checks > 1000
    return checks


def check_proposition_e_family():
    checks = 0
    for L in range(3, 10):
        for a in range(1, 6):
            S = ("A" * a) + (("A" * (L - 2) + "C") * a)
            G = ("A" * (a + 1)) + (("A" * (L - 2) + "C") * (a + 1))
            h, hp = len(S), len(G)
            assert h == a * L and hp == (a + 1) * L
            assert is_primitive(S) and is_primitive(G)
            # balanced composition (level 1)
            for x, expected_S, expected_G in [("A", a * (L - 1), (a + 1) * (L - 1)), ("C", a, a + 1), ("G", 0, 0), ("T", 0, 0)]:
                assert S.count(x) == expected_S
                assert G.count(x) == expected_G
                assert Fraction(S.count(x), h) == Fraction(G.count(x), hp)
            # first difference at L
            for j in range(1, L):
                assert same_level(S, G, j), (L, a, j)
            assert not same_level(S, G, L)
            g0 = math.gcd(h, hp)
            assert g0 == L
            # certified by R2 failure
            assert Fraction(min(h, hp), g0 * g0) <= R2
            checks += 10
    # Gamma bound is imported (Proposition E) but compare to G0
    assert Fraction(806122, 10) < G0  # 80612.2
    checks += 1
    return checks


def run_mutation(name: str):
    if name == "small-L-r2":
        # wrong claim: g0=2 is compatible with R2 at L=10^6
        assert not (2 * 2 * R2 < 10**6)
        assert 2 * 2 * R2 < 10**6, "MUTATION: small-L exclusion broken"
    elif name == "boundary":
        # wrong claim: boundary L=2.2e9+1 is excluded for g0=2
        L = 2_200_000_001
        assert 2 * 2 * R2 < L
        assert not (2 * 2 * R2 < L), "MUTATION: boundary wrongly excluded"
    elif name == "lemma-k":
        # wrong claim: a balanced pair can have g0=1
        S, G = "ACGT", "AACCGGTT"
        assert same_level(S, G, 1)
        assert math.gcd(len(S), len(G)) == 1, "MUTATION: g0==1 despite balanced composition"
    elif name == "prop-e":
        S = "AA" + ("AAA" + "C") * 2
        G = "AAA" + ("AAA" + "C") * 3
        assert math.gcd(len(S), len(G)) == 5
        assert math.gcd(len(S), len(G)) == 1, "MUTATION: Proposition E g0 wrong"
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
    checks += check_imported_constants()
    checks += check_r2_exclusion_logic()
    checks += check_lemma_k_exhaustive_small()
    checks += check_proposition_e_family()

    if mutate:
        run_mutation(mutate)
        print("MUTATION UNDETECTED")
        return

    print(f"OK: {checks} checks passed")


if __name__ == "__main__":
    try:
        main()
    except AssertionError:
        if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
            print("MUTATION FAIL")
            sys.exit(1)
        raise
