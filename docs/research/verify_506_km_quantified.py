#!/usr/bin/env python3
"""Finite/asymptotic arithmetic verifier for km-quantified-506.md (K_M bound).

Checks (stdlib only, deterministic, no closure claim):
- need(h) formula
- X(h): smallest prime threshold with sum_{p<=X} floor(log2 p) >= need(h)
- X(h) <= 8*(h*log2(h) + 2*h) + 64 for h <= 20000
- P(h)=pi(X(h)) <= 3*h + 20 for h <= 20000
- explicit total bound K_M^{res}(h) <= 20*h^4 for h <= 20000
- asymptotic arithmetic implication for h >= 20000 (imported RS bounds):
  under X(h) <= h*(8*log2(h)+17) and RS (3.6)/(3.15),
  P(h)/h <= 15 and total <= 16*h^4 < 20*h^4

Usage:
  python3 -I docs/research/verify_506_km_quantified.py
  python3 -I docs/research/verify_506_km_quantified.py --mutate
"""
from __future__ import annotations

import argparse
import math
import sys


def sieve(limit: int) -> list[int]:
    s = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        s[0:2] = bytearray(b"\x00\x00")
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            start = i * i
            step = i
            s[start::step] = bytearray(b"\x00") * (((limit - start) // step) + 1)
    return [i for i in range(2, limit + 1) if s[i]]


def bitlen(n: int) -> int:
    return n.bit_length()


def run(*, mutate_finite: bool = False, mutate_asymptotic: bool = False) -> None:
    hmax = 20000
    xmax = int(8 * (hmax * math.log2(hmax) + 2 * hmax) + 64) + 1000
    primes = sieve(xmax)

    prefix = [0]
    for p in primes:
        prefix.append(prefix[-1] + (bitlen(p) - 1))

    k_m_factor = 5 if mutate_finite else 20

    max_t_ratio = 0.0
    worst = None
    max_p_over_h = 0.0
    max_x_over = 0.0

    for h in range(2, hmax + 1):
        need = 2 * h + h * max(1, bitlen(h - 1)) + 1
        lo, hi, ans = 0, len(primes) - 1, len(primes) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if prefix[mid + 1] >= need:
                ans = mid
                hi = mid - 1
            else:
                lo = mid + 1
        X = primes[ans]
        P = ans + 1
        s = prefix[ans + 1]
        assert s >= need, (h, s, need)
        if ans > 0:
            assert prefix[ans] < need, (h, ans, prefix[ans], need)

        x_bound = 8 * (h * math.log2(h) + 2 * h) + 64
        assert X <= x_bound, (h, X, x_bound)
        assert P <= 3 * h + 20, (h, P)
        max_p_over_h = max(max_p_over_h, P / h)
        max_x_over = max(max_x_over, X / (h * math.log2(h) + 2 * h))

        t_sieve = X * max(1, bitlen(X))
        t_per_prime = h * h * h + 3 * h * h + 4 * h
        t_total = t_sieve + P * t_per_prime + h * h + h
        ratio = t_total / (h ** 4)
        if ratio > max_t_ratio:
            max_t_ratio = ratio
            worst = (h, X, P, t_total)
        assert t_total <= k_m_factor * (h ** 4), (h, t_total, k_m_factor * h ** 4)

    # Asymptotic arithmetic implication (imported RS bounds, see note).
    h0 = hmax
    need0 = 2 * h0 + h0 * max(1, bitlen(h0 - 1)) + 1
    lo, hi, ans = 0, len(primes) - 1, len(primes) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if prefix[mid + 1] >= need0:
            ans = mid
            hi = mid - 1
        else:
            lo = mid + 1
    x20000 = primes[ans]

    asym_p_limit = 13.0 if mutate_asymptotic else 15.0
    max_asym_p_ratio = 0.0
    h = h0
    while h <= 10**9:
        l2 = math.log2(h)
        x_upper = h * (8 * l2 + 17)
        x_lower = max(x20000, 0.682 * h * (l2 + 2))
        p_upper = 1.25506 * x_upper / math.log(x_lower)
        ratio = p_upper / h
        if ratio > max_asym_p_ratio:
            max_asym_p_ratio = ratio
        assert ratio <= asym_p_limit, (h, ratio, x_upper, x_lower)
        h = h + max(1, h // 10)

    limit_ratio = 1.25506 * 8 / math.log(2)
    assert limit_ratio < 14.49
    assert limit_ratio < asym_p_limit, limit_ratio
    for exp in [12, 30, 100, 1000]:
        l2 = exp * math.log2(10)
        x_upper_coeff = 8 * l2 + 17
        ln_x_lower = math.log(0.682) + exp * math.log(10) + math.log(l2 + 2)
        ratio = 1.25506 * x_upper_coeff / ln_x_lower
        assert ratio < asym_p_limit, (exp, ratio)

    for hv in [20000, 10**5, 10**6, 10**9]:
        l2 = math.log2(hv)
        x_upper = hv * (8 * l2 + 17)
        x_lower = max(x20000, 0.682 * hv * (l2 + 2))
        bl = int(math.floor(math.log2(x_upper))) + 1
        t_sieve = x_upper * bl
        p_upper = 1.25506 * x_upper / math.log(x_lower)
        t_per_prime = hv * hv * hv + 3 * hv * hv + 4 * hv
        t_total = t_sieve + p_upper * t_per_prime + hv * hv + hv
        ratio = t_total / (hv ** 4)
        assert ratio <= 20, (hv, ratio)
        assert ratio <= 16.0, (hv, ratio)

    print(
        "OK: K_M quantified "
        f"(h<=20000 finite: max T/h^4={max_t_ratio:.6f} at h={worst[0]}, X={worst[1]}, P={worst[2]}; "
        f"max P/h={max_p_over_h:.6f}; max asymptotic P/h grid={max_asym_p_ratio:.6f}; "
        f"K_M_res factor 20)"
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        try:
            run(mutate_finite=True, mutate_asymptotic=False)
        except AssertionError as e:
            print(f"MUTATION FAIL finite (expected): {e}")
        else:
            print("ERROR: finite mutation was not caught")
            sys.exit(1)
        try:
            run(mutate_finite=False, mutate_asymptotic=True)
        except AssertionError as e:
            print(f"MUTATION FAIL asymptotic (expected): {e}")
            sys.exit(1)
        print("ERROR: asymptotic mutation was not caught")
        sys.exit(1)

    try:
        run(mutate_finite=False, mutate_asymptotic=False)
    except AssertionError as e:
        print(f"FAIL: {e}")
        sys.exit(1)


if __name__ == "__main__":
    main()
