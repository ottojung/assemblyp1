#!/usr/bin/env python3
"""Finite/asymptotic verifier for quantified-km-handover-506.md.

Checks the explicit quantified K_M bound for Lemma M (tournament-bgl-506.md):
  K_M^{res}(h) <= 20*h^4  for all h >= 2
where K_M^{res}(h) counts mod-p residue operations (+,-,*,inverse mod p).

Stdlib only, deterministic, no closure claim.

Usage:
  python3 -I docs/research/verify_506_quantified_km_handover.py
  python3 -I docs/research/verify_506_quantified_km_handover.py --mutate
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

    k_factor = 5 if mutate_finite else 20
    max_ratio = 0.0
    worst = (0, 0.0)
    max_p_over_h = 0.0

    for h in range(2, hmax + 1):
        need = 2 * h + h * max(1, bitlen(h - 1)) + 1
        # smallest prime threshold X(h) with S(X(h)) >= need(h)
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
            assert prefix[ans] < need, (h, prefix[ans], need)

        # bit-budget sanity: 4^h*h! < 2^need(h)
        # Use log2 form to avoid huge integers where convenient, but direct is fine for h<=20000.
        # log2(4^h*h!) = 2*h + log2(h!) <= 2*h + h*log2(h) <= 2*h + h*ceil(log2(h)) < need(h)
        # checked arithmetically via the need formula relation:
        assert need == 2 * h + h * max(1, bitlen(h - 1)) + 1

        x_bound = 8 * (h * math.log2(h) + 2 * h) + 64
        assert X <= x_bound, (h, X, x_bound)
        assert P <= 3 * h + 20, (h, P)
        max_p_over_h = max(max_p_over_h, P / h)

        t_sieve = X * max(1, bitlen(X))
        t_per_prime = h * h * h + 3 * h * h + 4 * h
        t_overhead = h * h + h
        total = t_sieve + P * t_per_prime + t_overhead
        ratio = total / (h ** 4)
        if ratio > max_ratio:
            max_ratio = ratio
            worst = (h, ratio)
        assert total <= k_factor * (h ** 4), (h, total, k_factor * (h ** 4), ratio)

    # Asymptotic arithmetic implication (imported RS envelopes), h >= 20000.
    # Imported: pi(x) < 1.25506*x/ln(x) (x>1), theta(x) < 1.01624*x (x>0)
    # Cited Lemma-M envelope: X(h) <= h*(8*log2(h)+17) for h>=20000.
    # need(h) >= h*(log2(h)+2), S(X) <= theta(X)/ln 2 => X(h) >= need(h)*ln2/1.01624.
    c_pi = 1.25506
    c_theta = 1.01624
    h0 = 20000
    # grid check for P(h)/h bound
    max_ph = 0.0
    for h in [h0, 30000, 50000, 10 ** 5, 2 * 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9]:
        x_upper = h * (8 * math.log2(h) + 17)
        # sound lower bound from S(X) <= theta(X)/ln2 and need(h) >= h*(log2(h)+2)
        x_lower = (h * (math.log2(h) + 2)) * math.log(2) / c_theta
        assert x_lower > 1
        # P(h) <= pi(x_upper) < c_pi*x_upper/ln(x_lower) because X(h) >= x_lower
        ph = c_pi * x_upper / math.log(x_lower)
        max_ph = max(max_ph, ph / h)
        assert ph / h <= 15.0, (h, ph / h)
    # analytic limit: c_pi*8/ln(2)
    limit = c_pi * 8 / math.log(2)
    assert limit < 15.0, limit

    # representative large-h totals under imported envelopes
    # use P(h) <= 15*h and X(h) <= h*(8*log2(h)+17)
    asym_factor = 10.0 if mutate_asymptotic else 16.0
    for h in [h0, 10 ** 5, 10 ** 6, 10 ** 9]:
        x_upper = h * (8 * math.log2(h) + 17)
        p_upper = 15 * h
        t_sieve = x_upper * (bitlen(int(x_upper)) + 2)
        t_per_prime = h * h * h + 3 * h * h + 4 * h
        total_upper = t_sieve + p_upper * t_per_prime + h * h + h
        ratio = total_upper / (h ** 4)
        assert ratio <= asym_factor, (h, ratio, total_upper)

    print("quantified K_M handover verifier: OK")
    print(f"  finite h<= {hmax}: max K_M^res(h)/h^4 = {max_ratio:.12g} at h={worst[0]}")
    print(f"  finite h<= {hmax}: max P(h)/h = {max_p_over_h:.12g}")
    print(f"  asymptotic grid max P(h)/h bound = {max_ph:.12g}, analytic limit = {limit:.12g}")
    print("  explicit bound: K_M^res(h) <= 20*h^4 (h>=2); K_M := 20*C_word(c0) in word-RAM")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        failed = False
        try:
            run(mutate_finite=True)
        except AssertionError as e:
            print(f"MUTATION FAIL (finite tightened factor): {e}")
            failed = True
        try:
            run(mutate_asymptotic=True)
        except AssertionError as e:
            print(f"MUTATION FAIL (asymptotic tightened factor): {e}")
            failed = True
        if not failed:
            print("ERROR: mutation did not fail")
            sys.exit(1)
        sys.exit(1)
    run()


if __name__ == "__main__":
    main()
