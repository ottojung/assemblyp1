#!/usr/bin/env python3
"""Independent audit verifier for docs/research/periodicrunh-506.md.

Checks finite/arithmetic claims used in the audit review:
- ALV-exact grouped variance formula for small cases.
- The note's "Precisely" lower bound L^2*s0^2/q is not generally valid.
- UD does not imply only d0,-d0 have c_P(d)=1 (mean-structure caveat).
- CRT/threshold arithmetic sanity (same numbers as target note, independently).

Prints OK on success. With --mutate flips one checked claim and exits nonzero.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction

S0 = Fraction(171, 3136)
S0SQ = S0 * S0


def Dset(L: int, q: int, a: int) -> list[int]:
    return [d for d in range(1, L) if d % q == a]


def grouped_var_stats(L: int, q: int, a: int):
    D = Dset(L, q, a)
    M = len(D)
    delta = 1 if (L % 2 == 0 and (L // 2) in D) else 0
    S = set(D)
    pairs = set()
    for d in D:
        m = (-d) % L
        if m in S and m != d:
            pairs.add((min(d, m), max(d, m)))
    p = len(pairs)
    # ALV: Var(sum_{d in D} X_d) = L*s0^2*(M + delta + 2*p)
    var = L * S0SQ * (M + delta + 2 * p)
    return D, M, delta, p, var


def c_P(P: set[int], d: int, L: int) -> int:
    return sum(1 for x in P if ((x + d) % L) in P)


def check_alv_formula(mutated: bool) -> None:
    # Exact ALV formula cases (small, hand-checkable)
    cases = [
        # L,q,a, expected (M,delta,p)
        (10, 3, 0, (3, 0, 0)),  # D={3,6,9}, no opposites inside
        (10, 2, 0, (4, 0, 2)),  # D={2,4,6,8}, pairs {2,8},{4,6}
        (10, 4, 0, (2, 0, 0)),  # D={4,8} no pair (8 is -2 mod10, not in D)
        (6, 2, 0, (2, 0, 1)),   # D={2,4}, pair {2,4} and 3? L=6 even: L/2=3 not in D; pair 2<->4
        (4, 2, 0, (1, 1, 0)),   # D={2}, self-paired
        (9, 3, 0, (2, 0, 1)),   # D={3,6}, pair {3,6}
        (11, 2, 1, (5, 0, 0)),  # odd L, odd class {1,3,5,7,9}
    ]
    for L, q, a, expected in cases:
        D, M, delta, p, var = grouped_var_stats(L, q, a)
        got = (M, delta, p)
        if mutated and (L, q, a) == (10, 3, 0):
            got = (M, delta, 1)  # wrong
        assert got == expected, (L, q, a, got, expected)
        # also check M is floor/ceil of (L-1)/q-ish count
        assert M == len(D)
        # var bounds M*L*s0^2 <= var <= 2*M*L*s0^2
        assert M * L * S0SQ <= var <= 2 * M * L * S0SQ
    print("OK: ALV grouped-variance formula exact on small cases")


def check_note_precise_lower_bound_is_wrong(mutated: bool) -> None:
    # The note states: Precisely, L^2 s0^2 / q <= Var_null(G_{q,a}) <= 2 L^2 s0^2 / q.
    # Counterexample (lower): L=10,q=3,a=0 => D={3,6,9}, M=3, p=0, Var=30*s0^2
    # but old lower bound is 100/3*s0^2.
    L, q, a = 10, 3, 0
    D, M, delta, p, var = grouped_var_stats(L, q, a)
    note_lower = Fraction(L * L, q) * S0SQ
    note_upper = Fraction(2 * L * L, q) * S0SQ
    assert M == 3 and delta == 0 and p == 0
    assert var == Fraction(30, 1) * S0SQ
    assert note_lower == Fraction(100, 3) * S0SQ
    violated = var < note_lower
    if mutated:
        violated = not violated
    assert violated, (var, note_lower)

    # Counterexample (upper): L=5,q=3,a=1 => D={1,4}, M=2, p=1, Var=20*s0^2
    # but old upper bound is 50/3*s0^2.
    L2, q2, a2 = 5, 3, 1
    D2, M2, delta2, p2, var2 = grouped_var_stats(L2, q2, a2)
    old_upper2 = Fraction(2 * L2 * L2, q2) * S0SQ
    assert (M2, delta2, p2) == (2, 0, 1)
    assert var2 == Fraction(20, 1) * S0SQ
    assert old_upper2 == Fraction(50, 3) * S0SQ
    assert var2 > old_upper2

    # Correct ALV bounds hold in both cases.
    assert M * L * S0SQ <= var <= 2 * M * L * S0SQ
    assert M2 * L2 * S0SQ <= var2 <= 2 * M2 * L2 * S0SQ
    print("OK: old L^2*s0^2/q bounds violated (lower 10,3,0; upper 5,3,1)")


def check_ud_mean_structure(mutated: bool) -> None:
    # P={0,1,3}, L=11 is a UD set (c_P(1)=1) but also c_P(2)=1,c_P(3)=1 etc.
    L = 11
    P = {0, 1, 3}
    vals = {d: c_P(P, d, L) for d in range(1, L)}
    # unique difference exists
    assert vals[1] == 1
    # but others also equal 1
    ones = [d for d, v in vals.items() if v == 1]
    if mutated:
        ones = [1]
    assert set(ones) == {1, 2, 3, 8, 9, 10}, ones
    # therefore grouped mean is not "1 only in class of d0, 0 elsewhere"
    q = 3
    class_means = {}
    for a in range(q):
        D = Dset(L, q, a)
        class_means[a] = sum(vals.get(d, 0) for d in D)
    # all classes get mean 2 here
    assert class_means == {0: 2, 1: 2, 2: 2}, class_means
    print("OK: UD does not imply only d0/-d0 have c_P(d)=1; grouped means can collide")


def check_crt_arithmetic(mutated: bool) -> None:
    # smallest-prime product reaching L
    def primes_until_product(Lv):
        out = []
        prod = 1
        x = 2
        while prod < Lv:
            is_p = all(x % p != 0 for p in out)
            if is_p:
                out.append(x)
                prod *= x
            x += 1
        return out, prod

    for L in (400, 401, 262147):
        ps, prod = primes_until_product(L)
        assert prod >= L
        if mutated and L == 400:
            assert sum(ps) >= L
        else:
            assert sum(ps) < L
    print("OK: CRT prime-product arithmetic")


def check_snr_arithmetic(mutated: bool) -> None:
    u = 3
    for L in (400, 401, 262147):
        lnL = math.log(L)
        rhs = 2 * float(S0SQ) * L / (u + lnL)
        q = 2
        while q / math.log(q) < rhs:
            q += 1
        assert q > 1
        if L >= 100000:
            n_reads = L * (u + lnL)
            for q_small in (2, 3, 5):
                snr = n_reads * q_small / (L * L * float(S0SQ))
                threshold = 2 * math.log(q_small)
                ok = snr < threshold
                if mutated and L == 262147 and q_small == 2:
                    ok = not ok
                assert ok, (L, q_small, snr, threshold)
    print("OK: VAR SNR arithmetic")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    m = args.mutate
    try:
        check_alv_formula(m)
        check_note_precise_lower_bound_is_wrong(m)
        check_ud_mean_structure(m)
        check_crt_arithmetic(m)
        check_snr_arithmetic(m)
    except AssertionError as e:
        print("FAIL:", e)
        return 1
    print("OK: all periodicrunh audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
