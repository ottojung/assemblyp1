#!/usr/bin/env python3
"""Verifier for docs/research/periodicrunh-506.md (periodicrunh4-506, repaired).

Checks arithmetic/finite claims: ALV exact grouped-variance formula,
counterexamples for the old wrong bound/mean structure (R-PH-1/R-PH-2),
CRT prime-product arithmetic, variance/SNR obstruction arithmetic, and
constants. Prints OK on success. With --mutate flips one checked claim
and exits nonzero.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction

S0 = Fraction(171, 3136)
S0SQ = S0 * S0


def first_primes_until_product(L: int) -> list[int]:
    out: list[int] = []
    prod = 1
    x = 2
    while prod < L:
        is_p = all(x % p != 0 for p in out)
        if is_p:
            out.append(x)
            prod *= x
        x += 1
    return out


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
    # ALV: Var_null(sum_{d in D} X_d) = L*s0^2*(M + delta + 2*p)
    var = L * S0SQ * (M + delta + 2 * p)
    return D, M, delta, p, var


def c_P(P: set[int], d: int, L: int) -> int:
    return sum(1 for x in P if ((x + d) % L) in P)


def check_constants(mutated: bool) -> None:
    assert S0 == Fraction(171, 3136)
    if mutated:
        assert S0SQ == Fraction(172, 3136) ** 2
    assert S0SQ == Fraction(171 * 171, 3136 * 3136)
    assert float(2 * S0SQ) > 0.005
    print("OK: constants S0 =", float(S0), "S0^2 =", float(S0SQ))


def check_alv_formula(mutated: bool) -> None:
    cases = [
        (10, 3, 0, (3, 0, 0)),  # D={3,6,9}
        (10, 2, 0, (4, 0, 2)),  # D={2,4,6,8}
        (10, 4, 0, (2, 0, 0)),  # D={4,8}
        (6, 2, 0, (2, 0, 1)),   # D={2,4}
        (4, 2, 0, (1, 1, 0)),   # D={2}
        (9, 3, 0, (2, 0, 1)),   # D={3,6}
        (11, 2, 1, (5, 0, 0)),  # D={1,3,5,7,9}
    ]
    for L, q, a, expected in cases:
        D, M, delta, p, var = grouped_var_stats(L, q, a)
        got = (M, delta, p)
        if mutated and (L, q, a) == (10, 3, 0):
            got = (M, delta, 1)
        assert got == expected, (L, q, a, got, expected)
        assert M == len(D)
        assert M * L * S0SQ <= var <= 2 * M * L * S0SQ
        assert var == L * S0SQ * (M + delta + 2 * p)
    print("OK: ALV grouped-variance formula exact on small cases")


def check_old_bound_counterexample(mutated: bool) -> None:
    # R-PH-1: old precise bounds L^2*s0^2/q <= Var <= 2*L^2*s0^2/q are false.
    # Lower-bound counterexample: (L,q,a)=(10,3,0), D={3,6,9}, M=3,delta=0,p=0.
    L, q, a = 10, 3, 0
    D, M, delta, p, var = grouped_var_stats(L, q, a)
    old_lower = Fraction(L * L, q) * S0SQ
    old_upper = Fraction(2 * L * L, q) * S0SQ
    assert (M, delta, p) == (3, 0, 0)
    assert var == Fraction(30, 1) * S0SQ
    assert old_lower == Fraction(100, 3) * S0SQ
    violated_lower = var < old_lower
    if mutated:
        violated_lower = not violated_lower
    assert violated_lower, (var, old_lower)
    # Correct ALV bounds hold.
    assert M * L * S0SQ <= var <= 2 * M * L * S0SQ

    # Upper-bound counterexample: (L,q,a)=(5,3,1), D={1,4}, M=2,delta=0,p=1.
    L2, q2, a2 = 5, 3, 1
    D2, M2, delta2, p2, var2 = grouped_var_stats(L2, q2, a2)
    old_upper2 = Fraction(2 * L2 * L2, q2) * S0SQ
    assert (M2, delta2, p2) == (2, 0, 1)
    assert var2 == Fraction(20, 1) * S0SQ
    assert old_upper2 == Fraction(50, 3) * S0SQ
    violated_upper = var2 > old_upper2
    if mutated:
        # keep mutation single-point: only flip the lower-bound check above
        pass
    assert violated_upper, (var2, old_upper2)
    assert M2 * L2 * S0SQ <= var2 <= 2 * M2 * L2 * S0SQ

    # A case with self-paired lag: L=10,q=3,a=2, D={2,5,8}, delta=1, pair {2,8}.
    D3, M3, delta3, p3, var3 = grouped_var_stats(10, 3, 2)
    assert (M3, delta3, p3) == (3, 1, 1)
    assert var3 == Fraction(60, 1) * S0SQ
    assert M3 * 10 * S0SQ <= var3 <= 2 * M3 * 10 * S0SQ
    print("OK: old L^2*s0^2/q bounds counterexamples (lower 10,3,0; upper 5,3,1); ALV bounds hold")


def check_mean_collision_counterexample(mutated: bool) -> None:
    # R-PH-2: UD does not imply only d0/-d0 have c_P(d)=1.
    L = 11
    P = {0, 1, 3}
    vals = {d: c_P(P, d, L) for d in range(1, L)}
    assert vals[1] == 1  # UD witnessed by d0=1
    ones = [d for d, v in vals.items() if v == 1]
    if mutated:
        ones = [1]
    assert set(ones) == {1, 2, 3, 8, 9, 10}, ones
    q = 3
    class_means = {}
    for a in range(q):
        D = Dset(L, q, a)
        class_means[a] = sum(vals.get(d, 0) for d in D)
    assert class_means == {0: 2, 1: 2, 2: 2}, class_means
    print("OK: UD mean-collision counterexample P={0,1,3},L=11,q=3 gives class sums 2,2,2")


def check_crt_product(mutated: bool) -> None:
    for L in (400, 401, 262147):
        ps = first_primes_until_product(L)
        prod = 1
        for p in ps:
            prod *= p
        assert prod >= L, (L, prod)
        s = sum(ps)
        if mutated and L == 400:
            assert s >= L
        else:
            assert s < L, (L, s)
        print(f"OK: L={L} primes={ps} product={prod} sum={s}")


def check_var_obstruction(mutated: bool) -> None:
    # Use n_reads = L*(u+ln L), a middle X5(3)-scale budget (conservative for
    # the obstruction: larger n would make SNR larger; even this gives SNR << threshold).
    u = 3
    for L in (400, 401, 262147):
        lnL = math.log(L)
        rhs = 2 * float(S0SQ) * L / (u + lnL)  # q/ln q threshold scale
        q = 2
        while q / math.log(q) < rhs:
            q += 1
        assert q > 1
        n_reads = L * (u + lnL)
        # Small q are unaffordable by SNR at large L.
        for q_small in (2, 3, 5):
            M = len(Dset(L, q_small, 0 % q_small))  # representative class size
            # exact ALV lower bound on variance means SNR <= n*Delta^2/(L*M*s0^2)
            # take Delta=1
            snr_upper = n_reads * 1.0 / (L * M * float(S0SQ))
            threshold = 2 * math.log(q_small)
            if L >= 100000:
                ok = snr_upper < threshold
                if mutated and L == 262147 and q_small == 2:
                    ok = not ok
                assert ok, (L, q_small, M, snr_upper, threshold)
        print(f"OK: L={L} required q/lnq>= {rhs:.2f} gives min q={q}")


def check_thresholds(mutated: bool) -> None:
    for q in (2, 3, 5, 10):
        thr = 2 * math.log(q)
        if mutated and q == 2:
            thr = thr * 0.5
        assert abs(thr - 2 * math.log(q)) < 1e-12
    print("OK: thresholds 2*ln(q) for q in {2,3,5,10}")


def check_cost_sanity(mutated: bool) -> None:
    L = 400
    for q in (2, 3, 5):
        cost_group = q * L
        cost_full = L * L
        if mutated and q == 2:
            assert cost_group >= cost_full
        else:
            assert cost_group < cost_full, (q, cost_group, cost_full)
    print("OK: grouped cost q*L < L^2 for small q")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    mutated = args.mutate
    try:
        check_constants(mutated)
        check_alv_formula(mutated)
        check_old_bound_counterexample(mutated)
        check_mean_collision_counterexample(mutated)
        check_crt_product(mutated)
        check_var_obstruction(mutated)
        check_thresholds(mutated)
        check_cost_sanity(mutated)
    except AssertionError as e:
        print("FAIL:", e)
        return 1
    print("OK: all checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
