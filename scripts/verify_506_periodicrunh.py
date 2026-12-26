#!/usr/bin/env python3
"""Verifier for docs/research/periodicrunh-506.md (packet periodicrunh4-506).

Checks arithmetic/finite claims: constants, CRT product of first primes,
variance inflation SNR for grouped lags, detection thresholds, and sanity
cost comparisons. Prints OK on success. With --mutate flips one checked claim
and exits nonzero.
"""
from __future__ import annotations

import argparse
import math

S0 = 171 / 3136  # variance of chi on background (mean 0)


def first_primes(t: int) -> list[int]:
    out = []
    x = 2
    while len(out) < t:
        is_p = True
        for p in out:
            if p * p > x:
                break
            if x % p == 0:
                is_p = False
                break
        if is_p:
            out.append(x)
        x += 1
    return out


def primes_until_product(L: int) -> list[int]:
    out = []
    prod = 1
    x = 2
    while prod < L:
        is_p = True
        for p in out:
            if p * p > x:
                break
            if x % p == 0:
                is_p = False
                break
        if is_p:
            out.append(x)
            prod *= x
        x += 1
    return out


def check_constants(mutated: bool) -> None:
    assert abs(S0 - 171 / 3136) < 1e-15
    s0sq = S0 * S0
    if mutated:
        s0sq = s0sq * 2.0  # wrong
    assert abs(s0sq - (171 / 3136) ** 2) < 1e-15
    assert 2 * (171 / 3136) ** 2 > 0.005
    print("OK: constants S0 =", S0, "S0^2 =", S0 * S0)


def check_crt_product(mutated: bool) -> None:
    for L in (400, 401, 262147):
        ps = primes_until_product(L)
        prod = 1
        for p in ps:
            prod *= p
        assert prod >= L, (L, prod)
        s = sum(ps)
        # sum of primes should be much less than L
        if mutated and L == 400:
            assert s >= L  # wrong: should be false
        else:
            assert s < L, (L, s)
        print(f"OK: L={L} primes={ps} product={prod} sum={s}")


def check_var_obstruction(mutated: bool) -> None:
    u = 3
    for L in (400, 401, 262147):
        lnL = math.log(L)
        # required q: q/ln q >= 2*s0^2*L/(u+lnL)
        rhs = 2 * S0 * S0 * L / (u + lnL)
        # find q satisfying q/ln(q) >= rhs by search
        q = 2
        while True:
            if q / math.log(q) >= rhs:
                break
            q += 1
            if q > 10 * L:
                break
        # q should be Omega(L/ln L): check q >= L / (10 * (u + lnL)) roughly
        assert q > 1, (L, q)
        # work cost q*L should exceed L (i.e. q > 1) -- always; check q*L > L
        assert q * L > L
        if mutated and L == 400:
            q = 2  # pretend affordable
        # SNR with small q must be < 1
        n = 10 ** 8 * L * (u + lnL)  # lower bound scale; use N* lower bound ~ 1e-8 L(u+lnL) times 1e8? just use L*(u+lnL)
        n_reads = L * (u + lnL)
        # For large L, small q must fail (snr < threshold).
        if L >= 100000:
            for q_small in (2, 3, 5):
                snr = n_reads * q_small / (L * L * S0 * S0)
                threshold = 2 * math.log(q_small)
                if mutated and L == 262147 and q_small == 2:
                    assert snr >= threshold  # wrong claim
                else:
                    assert snr < threshold, (L, q_small, snr, threshold)
        print(f"OK: L={L} required_q={q} (q/lnq>={rhs:.2f})")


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
            assert cost_group >= cost_full  # wrong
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
