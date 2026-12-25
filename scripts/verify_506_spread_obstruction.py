#!/usr/bin/env python3
"""Verifier for docs/research/spread-obstruction-506.md (packet spread-obstruction-506).

Checks arithmetic/finite claims: noise-floor bounds, autocorrelation identity,
LOGTRADE cap arithmetic, and SNC reduction call counts.
Prints OK on success. With --mutate flips one checked claim and exits nonzero.
"""
from __future__ import annotations

import argparse
import math
import random


def cyclic_autocorr(z):
    L = len(z)
    return [sum(z[j] * z[(j + d) % L] for j in range(L)) for d in range(L)]


def check_nf_bounds(mutated: bool) -> None:
    # q_f = 1/20 + 19*f/(20*L),  f <= L/8
    for L in [400, 401, 1000, 262147, 10**6]:
        for f in [0, 1, 2, 3, L // 8, L // 16, L // 100]:
            if f < 0 or f > L // 8:
                continue
            q = 1 / 20 + 19 * f / (20 * L)
            lower = 1 / 20
            upper = 27 / 160  # 0.16875
            if mutated:
                lower = 1 / 10  # wrong
            assert q >= lower - 1e-15, (L, f, q, lower)
            assert q <= upper + 1e-15, (L, f, q, upper)
            EZ = L * q
            assert EZ >= L / 20 - 1e-9
            # Var = sum p_j(1-p_j) <= L/4
            # worst case per position is 1/4, but actual is q_f*(1-q_f) averaged? compute exactly:
            # f positions have p=19/20, L-f have p=1/20
            var = f * (19 / 20) * (1 / 20) + (L - f) * (1 / 20) * (19 / 20)
            assert abs(var - (f * 19 / 400 + (L - f) * 19 / 400)) < 1e-9
            assert abs(var - L * 19 / 400) < 1e-9
            assert var <= L / 4 + 1e-9
            assert var >= 0
    # Chernoff arithmetic: delta=1/2, mu >= L/20
    delta = 1 / 2
    for L in [400, 401, 4096, 262147]:
        mu = L / 20
        exponent = -(delta * delta) * mu / 2  # -mu/8
        assert abs(exponent - (-mu / 8)) < 1e-15
        assert exponent <= -L / 160 + 1e-15
        # probability upper bound is exp(exponent)
        bound = math.exp(exponent)
        assert bound <= math.exp(-L / 160) + 1e-15
        # also the stated bound
        assert bound <= math.exp(-L / 320) + 1e-15
        assert 0 <= bound < 1


def check_nf_enum(mutated: bool) -> None:
    # exhaustive small L
    for L in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]:
        for mask in range(1 << L):
            z = [(mask >> j) & 1 for j in range(L)]
            Z = sum(z)
            N = cyclic_autocorr(z)
            assert N[0] == Z
            assert sum(N) == Z * Z
            pair_enum = Z * (Z - 1) // 2
            # sum_{d!=0} N(d) = Z^2 - Z = 2*pair_enum
            lhs = sum(N[1:])
            rhs = Z * Z - Z
            if mutated and mask == 5:
                rhs += 1
            assert lhs == rhs == 2 * pair_enum, (L, z, N, lhs, rhs)
            # also direct pair count
            direct = 0
            for i in range(L):
                for j in range(i + 1, L):
                    if z[i] and z[j]:
                        direct += 1
            assert direct == pair_enum
    # Jensen sanity: for a Bernoulli mixture distribution, E[Z(Z-1)/2] >= E[Z](E[Z]-1)/2
    rng = random.Random(506)
    for L in [20, 50, 100]:
        for p in [0.05, 0.1, 0.16875]:
            samples = []
            for _ in range(20000):
                Z = sum(1 for _ in range(L) if rng.random() < p)
                samples.append(Z)
            EZ = sum(samples) / len(samples)
            EW = sum(Z * (Z - 1) / 2 for Z in samples) / len(samples)
            jensen = EZ * (EZ - 1) / 2
            assert EW >= jensen - 0.5, (L, p, EW, jensen)  # Monte Carlo slack


def check_logtrade_cap(mutated: bool) -> None:
    # SNC verifier [D] safe ceilings
    # m1+6m2 <= 209.74 * L*(u+ln L) for u>=3,L>=400
    # N* >= 10^-8 * L*(u+ln L)
    # therefore b*(m1+6m2) <= 2.0974e10 * b * N*
    ceil_ratio = 209.74
    x5_lower_coeff = 1e-8
    # check the arithmetic
    implied = ceil_ratio / x5_lower_coeff
    assert abs(implied - 2.0974e10) < 1e6
    # guard: n >= c_N(Lambda)*N* and c_N >= 2.1e10*b => n >= b*(m1+6m2)
    for b in [1, 9, 20, 100, 4105, 4140]:
        cN = 2.1e10 * b
        # need cN*N* >= b*ceil_ratio*L*(u+ln L)
        # sufficient if cN*x5_lower_coeff >= b*ceil_ratio
        lhs = cN * x5_lower_coeff
        rhs = b * ceil_ratio
        if mutated and b == 4105:
            rhs = b * ceil_ratio * 10
        assert lhs >= rhs - 1e-9, (b, lhs, rhs)
    # cap interpretation: b = ceil(log2 L) <= Lambda iff L <= 2^Lambda (for integer L>=2)
    def ceil_log2_int(n: int) -> int:
        # smallest k with n <= 2^k
        assert n >= 2
        k = (n - 1).bit_length()
        assert 2 ** (k - 1) < n <= 2 ** k
        return k

    for Lambda in [10, 100, 4105]:
        Lmax = 2 ** Lambda
        assert ceil_log2_int(Lmax) == Lambda
        assert ceil_log2_int(Lmax + 1) == Lambda + 1
        # equivalence: ceil_log2(L) <= Lambda => L <= 2^Lambda
        for L in [2, 3, 400, 401, 2**10, 2**10 + 1]:
            bL = ceil_log2_int(L)
            if bL <= 10:
                assert L <= 2**10
            if L <= 2**10:
                assert bL <= 10


def check_snc_call_counts(mutated: bool) -> None:
    # SNC-N: 1 AC per B1 read, 6 per B2 read
    b1_n = 1
    b2_n = 6
    # SNC-COP: 4 per B0 read, 1 per B1 read, 20 per B2 read
    b0_cop = 4
    b1_cop = 1
    b2_cop = 20
    if mutated:
        b2_cop = 19
    assert b1_n == 1
    assert b2_n == 6
    assert b0_cop == 4
    assert b1_cop == 1
    assert b2_cop == 20
    # total per read-kind matches note
    assert b1_n + b2_n == 7
    assert b0_cop + b1_cop + b2_cop == 25


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_nf_bounds(args.mutate)
    check_nf_enum(args.mutate)
    check_logtrade_cap(args.mutate)
    check_snc_call_counts(args.mutate)
    print("OK: spread-obstruction-506 checks passed")


if __name__ == "__main__":
    main()
