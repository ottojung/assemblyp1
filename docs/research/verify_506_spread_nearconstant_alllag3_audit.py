#!/usr/bin/env python3
"""Independent audit checks for spread-nearconstant-alllag3-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
import math
from fractions import Fraction

# Channel constants (epsilon = 1/20 symmetric substitution, 4-ary DNA).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)   # chi on a marked position
B = Fraction(-3, 56)   # chi on an unmarked position
S0 = Fraction(171, 3136)
S1 = Fraction(3195, 3136)


def chi(z: int) -> Fraction:
    return A if z else B


def c_p(defects, L: int, d: int) -> int:
    S = set(defects)
    return sum(1 for x in S if (x + d) % L in S)


def check_constants() -> None:
    assert P_BG == Fraction(1, 20)
    assert P_DEF == Fraction(59, 60)
    assert A == Fraction(60, 56) - Fraction(3, 56)
    assert B == Fraction(-3, 56)
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1
    assert Fraction(2, 1) / (S0 * S0) == Fraction(19668992, 29241)


def check_w7() -> None:
    for L in range(4, 60):
        for d0 in range(1, L):
            P = {0, d0}
            cp = c_p(P, L, d0)
            expected = 1 if (2 * d0) % L != 0 else 2
            assert cp == expected, (L, d0, cp, expected)
            ud = cp == 1
            half = (L % 2 == 0 and d0 == L // 2)
            assert ud == (not half), (L, d0, ud, half)
    for L in [6, 8, 10, 12, 100, 262146]:
        d0 = L // 2
        P = {0, d0}
        assert c_p(P, L, d0) == 2
        assert not any(c_p(P, L, d) == 1 for d in range(1, L)), L
    for L in [5, 7, 11, 13, 401]:
        for d0 in range(1, L):
            P = {0, d0}
            assert any(c_p(P, L, d) == 1 for d in range(1, L)), (L, d0)


def check_w8() -> None:
    for L in [5, 7, 11, 13, 41]:
        for P in [set(), {0}, {L // 2}, {3 % L}]:
            assert all(c_p(P, L, d) == 0 for d in range(1, L)), (L, P)
    for L in range(2, 80):
        for x in range(L):
            assert all(c_p({x}, L, d) == 0 for d in range(1, L)), (L, x)
    for L in [11, 401]:
        null_prof = tuple(c_p(set(), L, d) for d in range(1, L))
        single_prof = tuple(c_p({5 % L}, L, d) for d in range(1, L))
        assert null_prof == single_prof == (0,) * (L - 1)


def check_w9() -> None:
    L = 11
    total = 0
    for f in [3, 4, 5]:
        cnt = 0
        for P in itertools.combinations(range(L), f):
            Ps = frozenset(P)
            M = frozenset((-x) % L for x in Ps)
            rots = {frozenset((x + t) % L for x in Ps) for t in range(L)}
            if M not in rots:
                cnt += 1
            profP = tuple(c_p(Ps, L, d) for d in range(L))
            profM = tuple(c_p(M, L, d) for d in range(L))
            assert profP == profM, (P, profP, profM)
        total += cnt
    assert total == 682, total

    cnt = 0
    for P in itertools.combinations(range(7), 3):
        Ps = frozenset(P)
        M = frozenset((-x) % 7 for x in Ps)
        rots = {frozenset((x + t) % 7 for x in Ps) for t in range(7)}
        if M not in rots:
            cnt += 1
    assert cnt == 14, cnt

    for L in [7, 11, 13]:
        for P in itertools.combinations(range(L), 3):
            Ps = frozenset(P)
            for d in range(1, L):
                assert c_p(Ps, L, d) == c_p(Ps, L, L - d), (L, P, d)


def check_w10() -> None:
    cases = [(6, {0, 1, 2, 3}), (11, set((x * x) % 11 for x in range(11)))]
    for L, P in cases:
        assert not any(c_p(P, L, d) == 1 for d in range(1, L)), (L, P)
    for L in [6, 8, 12, 100]:
        P = {0, L // 2}
        assert not any(c_p(P, L, d) == 1 for d in range(1, L)), L
    for f in [2, 3]:
        for P in itertools.combinations(range(7), f):
            assert any(c_p(frozenset(P), 7, d) == 1 for d in range(1, 7)), (f, P)
    cnt = sum(
        1
        for P in itertools.combinations(range(11), 5)
        if not any(c_p(frozenset(P), 11, d) == 1 for d in range(1, 11))
    )
    assert cnt == 22, cnt
    for f in [2, 3, 4]:
        for P in itertools.combinations(range(11), f):
            assert any(c_p(frozenset(P), 11, d) == 1 for d in range(1, 11)), (f, P)


def check_w11() -> None:
    L = 262147
    assert 2 ** 18 < L < 2 ** 19
    assert L.bit_length() == 19
    assert L - 1 == 262146
    assert math.log2(L) > 17
    epairs = Fraction(L * (L - 1), 400)
    assert epairs == Fraction(L * L - L, 400)
    assert epairs >= L


def check_palindromic() -> None:
    import random
    random.seed(42)
    for L in [7, 11, 13, 17, 41]:
        for _ in range(20):
            f = random.randint(1, L // 3)
            P = frozenset(random.sample(range(L), f))
            for d in range(1, L):
                assert c_p(P, L, d) == c_p(P, L, L - d), (L, sorted(P), d)


def mutate() -> None:
    L = 8
    P = {0, 4}
    assert any(c_p(P, L, d) == 1 for d in range(1, L))  # false


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    check_constants()
    check_w7()
    check_w8()
    check_w9()
    check_w10()
    check_w11()
    check_palindromic()
    print("verify_506_spread_nearconstant_alllag3_audit: OK")


if __name__ == "__main__":
    main()
