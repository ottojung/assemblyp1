#!/usr/bin/env python3
"""Finite verifier for 506-proof-hygiene-km-lemma-m-506.md (Lemma M K_M bound).

Checks (no probabilistic simulation, no closure claim):
- need(h) formula
- X(h): smallest prime threshold with sum_{p<=X} floor(log2 p) >= need(h)
- X(h) <= 8*(h*log2(h) + 2*h) + 64 for h <= 20000
- P(h)=pi(X(h)) <= 3*h + 20 for h <= 20000
- explicit total bound K_M^{res}(h) <= 20*h^4 for h <= 20000
- asymptotic arithmetic implication for h >= 20000 (imported RS bounds):
  under X(h) <= h*(8*log2(h)+17) and RS (3.6)/(3.15),
  P(h)/h <= 15 and total <= 16*h^4 < 20*h^4

Usage:
  python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py
  python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py --mutate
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
    # for n >= 1, bitlen(n) = floor(log2(n)) + 1
    return n.bit_length()


def run(*, mutate_finite: bool = False, mutate_asymptotic: bool = False) -> None:
    hmax = 20000
    # Prime bound sufficient for the finite check h <= hmax.
    xmax = int(8 * (hmax * math.log2(hmax) + 2 * hmax) + 64) + 1000
    primes = sieve(xmax)

    # prefix sums of floor(log2 p) = bitlen(p)-1
    prefix = [0]
    for p in primes:
        prefix.append(prefix[-1] + (bitlen(p) - 1))

    # Mutation: weaken the finite explicit constant so the total bound fails.
    k_m_factor = 5 if mutate_finite else 20

    max_t_ratio = 0.0
    worst = None
    max_p_over_h = 0.0
    max_x_over = 0.0

    for h in range(2, hmax + 1):
        need = 2 * h + h * max(1, bitlen(h - 1)) + 1
        # smallest prime threshold X with sum_{p<=X} floor(log2 p) >= need(h)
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
        # minimality among primes (either first prime or previous insufficient)
        if ans > 0:
            assert prefix[ans] < need, (h, ans, prefix[ans], need)

        x_bound = 8 * (h * math.log2(h) + 2 * h) + 64
        assert X <= x_bound, (h, X, x_bound)
        assert P <= 3 * h + 20, (h, P)
        max_p_over_h = max(max_p_over_h, P / h)
        max_x_over = max(max_x_over, X / (h * math.log2(h) + 2 * h))

        # conservative residue-op count
        t_sieve = X * max(1, bitlen(X))  # conservative
        t_per_prime = h * h * h + 3 * h * h + 4 * h
        t_total = t_sieve + P * t_per_prime + h * h + h
        ratio = t_total / (h ** 4)
        if ratio > max_t_ratio:
            max_t_ratio = ratio
            worst = (h, X, P, t_total)
        assert t_total <= k_m_factor * (h ** 4), (h, t_total, k_m_factor * h ** 4)

    # Asymptotic arithmetic implication (no RS re-proof; uses cited RS bounds).
    # Imported RS (3.6): pi(x) < 1.25506*x/ln(x) for x > 1.
    # Imported RS (3.15): theta(x) < 1.01624*x for x > 0.
    # For h >= hmax = 20000:
    #   need(h) >= h*(log2(h) + 2).
    #   sum_{p<=X} floor(log2 p) <= theta(X)/ln(2) < 1.01624*X/ln(2),
    #   hence X(h) > need(h)*ln(2)/1.01624 >= 0.682*h*(log2(h)+2).
    # Also X(h) >= X(20000) (monotone in h since need(h) is increasing).
    # Imported/cited asymptotic envelope (as in Lemma M): X(h) <= 8*(h*log2(h)+2*h)+64.
    # Since 64 <= h for h>=20000, this gives X(h) <= h*(8*log2(h)+17).
    # Therefore
    #   P(h)/h < 1.25506*X(h)/(h*ln(X(h)))
    #          <= 1.25506*(8*log2(h)+17) / ln(max(X(20000), 0.682*h*(log2(h)+2))).
    # We check this envelope on a grid to 10^9 and by the analytic limit
    # 1.25506*8/ln(2) ~ 14.485 < 15.
    x20000 = worst[1] if worst and worst[0] == 20000 else None
    # recover X(20000) deterministically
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
        # sound lower bound on X(h) (imported RS theta bound, see comment above)
        x_lower = max(x20000, 0.682 * h * (l2 + 2))
        p_upper = 1.25506 * x_upper / math.log(x_lower)
        ratio = p_upper / h
        if ratio > max_asym_p_ratio:
            max_asym_p_ratio = ratio
        assert ratio <= asym_p_limit, (h, ratio, x_upper, x_lower)
        h = h + max(1, h // 10)

    # Analytic limit: 1.25506*(8*log2(h)+17)/ln(0.682*h*(log2(h)+2)) -> 1.25506*8/ln(2).
    limit_ratio = 1.25506 * 8 / math.log(2)
    assert limit_ratio < 14.49
    assert limit_ratio < asym_p_limit, limit_ratio
    # Large-h formula spot-checks (log-domain arithmetic to avoid overflow).
    for exp in [12, 30, 100, 1000]:
        l2 = exp * math.log2(10)
        x_upper_coeff = 8 * l2 + 17
        ln_x_lower = math.log(0.682) + exp * math.log(10) + math.log(l2 + 2)
        ratio = 1.25506 * x_upper_coeff / ln_x_lower
        assert ratio < asym_p_limit, (exp, ratio)

    # Therefore P(h) <= 15*h for all h>=20000 (grid-checked up to 10^9 with a
    # sound X lower bound, and limit 1.25506*8/ln(2) ~ 14.485 < 15).
    # Total for h>=20000:
    #   X(h) <= h*(8*log2(h)+17) (imported/cited envelope) and
    #   bitlen(X(h)) <= floor(log2(X(h))) + 1.
    # For the representative large-h checks below we compute these directly;
    # asymptotically the main term is P(h)*h^3 <= 15*h^4 and lower-order terms
    # give total <= 16*h^4 < 20*h^4.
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
        "OK: K_M Lemma M hygiene verified "
        f"(h<=20000 finite: max T/h^4={max_t_ratio:.6f} at h={worst[0]}, X={worst[1]}, P={worst[2]}; "
        f"max P/h={max_p_over_h:.6f}; max asymptotic P/h grid={max_asym_p_ratio:.6f}; "
        f"K_M_res factor 20)"
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        # Mutation 1: break finite total bound (must fail in finite loop).
        try:
            run(mutate_finite=True, mutate_asymptotic=False)
        except AssertionError as e:
            print(f"MUTATION FAIL finite (expected): {e}")
        else:
            print("ERROR: finite mutation was not caught")
            sys.exit(1)
        # Mutation 2: break asymptotic P/h envelope (must fail in asymptotic path).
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
