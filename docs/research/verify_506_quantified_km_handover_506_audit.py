#!/usr/bin/env python3
"""Independent audit verifier for quantified-km-handover-506.md (commit 567c5a46d).

Scope: #506 M2 proof-hygiene audit only. No closure claim.

Checks:
  - source-location strings exist in tournament-bgl-506.md (when available)
  - finite exact prime-sum bound for h<=20000: X/P/total <= 20*h^4
  - algebraic asymptotic envelope for all h>=20000 (not just a grid):
      P(h)/h < 14.486 < 15 and total/h^4 < 16 < 20 under imported RS envelopes
  - graph-building overhead caveat does not break bound (adds +h^3)

Usage:
  python3 -I docs/research/verify_506_quantified_km_handover_506_audit.py
  python3 -I docs/research/verify_506_quantified_km_handover_506_audit.py --mutate
"""
from __future__ import annotations

import argparse
import math
import sys
from pathlib import Path


DEFAULT_SOURCE = Path(__file__).resolve().parent / "tournament-bgl-506.md"


def sieve(limit: int) -> list[int]:
    s = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        s[0:2] = bytearray(b"\x00\x00")
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(b"\x00") * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if s[i]]


def check_source(source: Path) -> None:
    text = source.read_text()
    required = [
        "There is an absolute `K_M` such that, for a circular word `g` of length",
        "K_M` is not quantified here (repair R-BG-4, R-BG-5)",
        "at `K_M = 10^9`",
        "C >= 16 K_M/(3 c_B)",
    ]
    for needle in required:
        assert needle in text, f"missing source string: {needle!r}"


def check_finite(*, k_factor: int = 20, add_graph_h3: bool = False) -> dict[str, float]:
    hmax = 20000
    xmax = int(8 * (hmax * math.log2(hmax) + 2 * hmax) + 64) + 1000
    primes = sieve(xmax)
    prefix = [0]
    for p in primes:
        prefix.append(prefix[-1] + (p.bit_length() - 1))

    max_ratio = 0.0
    worst_h = 2
    max_p_over_h = 0.0
    for h in range(2, hmax + 1):
        need = 2 * h + h * max(1, (h - 1).bit_length()) + 1
        # exact stopping rule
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
        S = prefix[ans + 1]
        assert S >= need
        if ans > 0:
            assert prefix[ans] < need
        # source-stated envelopes
        assert X <= 8 * (h * math.log2(h) + 2 * h) + 64
        assert P <= 3 * h + 20
        max_p_over_h = max(max_p_over_h, P / h)

        # safe operation-count envelope (defensible upper bound)
        t_sieve = X * max(1, X.bit_length())
        t_per_prime = h ** 3 + 3 * h ** 2 + 4 * h  # Gaussian elim + products (generous)
        t_overhead = h * h + h  # primitivity/minor bookkeeping (generous small terms)
        t_graph = h ** 3 if add_graph_h3 else 0  # explicit graph-building caveat term
        total = t_sieve + P * t_per_prime + t_overhead + t_graph
        ratio = total / (h ** 4)
        if ratio > max_ratio:
            max_ratio = ratio
            worst_h = h
        assert total <= k_factor * (h ** 4), (h, total, k_factor * h ** 4, ratio)

    return {"max_ratio": max_ratio, "worst_h": worst_h, "max_p_over_h": max_p_over_h}


def check_asymptotic(*, p_over_h_bound: float = 15.0, total_factor: float = 16.0) -> None:
    # Imported Rosser-Schoenfeld envelopes (as cited by note/source):
    #   pi(x) < c_pi * x / ln(x), x>1; theta(x) < c_theta * x, x>0.
    c_pi = 1.25506
    c_theta = 1.01624
    h0 = 20000
    L0 = math.log(h0)

    # Algebraic P(h)/h envelope for all h>=h0.
    # X(h) <= x_upper = h*(8*log2(h)+17)  (Lemma M / cited envelope).
    # need(h) >= h*(log2(h)+2), S(X) <= theta(X)/ln2 <= c_theta*X/ln2
    # => X(h) >= x_lower = h*(log2(h)+2)*ln2/c_theta.
    # Therefore P(h) <= pi(X(h)) < c_pi*x_upper/ln(x_lower).
    # With L=ln(h):
    # P(h)/h < c_pi*(8/ln2*L + 17) / (L + ln((L+2ln2)/c_theta)).
    # Denominator >= L + ln((L0+2ln2)/c_theta) for L>=L0.
    denom_const = math.log((L0 + 2 * math.log(2)) / c_theta)
    assert denom_const > 2.407 and denom_const < 2.409, denom_const
    # g(L) = (8/ln2*L + 17)/(L + denom_const) is increasing to 8/ln2.
    # So c_pi*g(L) < c_pi*8/ln2.
    limit = c_pi * 8 / math.log(2)
    assert limit < 14.486, limit
    # Explicit finite upper bound at/after L0 via monotone formula:
    # (A*L+17)/(L+D) = A - (A*D-17)/(L+D) <= A for A*D>17.
    A = 8 / math.log(2)
    D = denom_const
    assert A * D > 17
    upper = c_pi * A  # strict asymptotic upper bound for all L>=L0
    assert upper < p_over_h_bound, (upper, p_over_h_bound)

    # Concrete sanity points (including h0, where note's grid gave 13.507...)
    for h in [h0, 30000, 10 ** 5, 10 ** 6, 10 ** 9]:
        L = math.log(h)
        x_upper = h * (8 * (L / math.log(2)) + 17)
        x_lower = h * (L / math.log(2) + 2) * math.log(2) / c_theta
        ph = c_pi * x_upper / math.log(x_lower)
        assert ph / h < p_over_h_bound, (h, ph / h)

    # Total bound for all h>=h0 using P(h) <= p_over_h_bound*h and X envelope.
    # total <= X*bitlen(X) + P*(h^3+3h^2+4h) + h^2+h
    # <= p_over_h_bound*h^4 + 3*p_over_h_bound*h^3 + 4*p_over_h_bound*h^2 + h^2+h + sieve
    # sieve/X <= bitlen(X) <= log2(X)+1 is tiny relative to h^3 for h>=h0.
    for h in [h0, 10 ** 5, 10 ** 6, 10 ** 9]:
        L = math.log(h)
        x_upper = h * (8 * (L / math.log(2)) + 17)
        p_upper = p_over_h_bound * h
        sieve = x_upper * (int(x_upper).bit_length() + 2)
        per_prime = h ** 3 + 3 * h ** 2 + 4 * h
        total = sieve + p_upper * per_prime + h * h + h
        ratio = total / (h ** 4)
        assert ratio < total_factor, (h, ratio)

    # Symbolic-style arithmetic: for h>=h0, h^3 >= h0*h^2 so
    # 3*p_over_h_bound*h^3 + ... + sieve <= h^4 because p_over_h_bound<=15 and h>=20000.
    # Check the coefficient inequality directly.
    h = h0
    L = math.log(h)
    x_upper = h * (8 * (L / math.log(2)) + 17)
    p_upper = p_over_h_bound * h
    sieve = x_upper * (int(x_upper).bit_length() + 2)
    slack = (total_factor - p_over_h_bound) * h ** 4 - (3 * p_over_h_bound * h ** 3 + 4 * p_over_h_bound * h ** 2 + h * h + h + sieve)
    assert slack > 0, slack


def run(*, source: Path, mutate_source: bool = False, mutate_finite: bool = False,
        mutate_asymptotic: bool = False, mutate_graph: bool = False) -> None:
    if source.exists():
        if mutate_source:
            text = source.read_text()
            assert "THIS STRING DOES NOT EXIST" in text
        else:
            check_source(source)
    else:
        # Source path unavailable: still run mathematical checks.
        assert not mutate_source, "source missing"

    # Always include the +h^3 graph-building caveat term (source says O(h^3)).
    finite = check_finite(
        k_factor=5 if mutate_finite else 20,
        add_graph_h3=True,
    )
    if mutate_graph:
        # If someone claimed a much tighter factor with graph term included,
        # the finite check must reject it.
        check_finite(k_factor=11, add_graph_h3=True)

    check_asymptotic(
        p_over_h_bound=14.0 if mutate_asymptotic else 15.0,
        total_factor=15.0 if mutate_asymptotic else 16.0,
    )

    print("quantified K_M handover audit: PASS")
    print(f"  finite max K_M^res(h)/h^4 = {finite['max_ratio']:.12g} at h={int(finite['worst_h'])}")
    print(f"  finite max P(h)/h = {finite['max_p_over_h']:.12g}")
    print("  asymptotic algebraic envelope: P(h)/h < 14.486 and total/h^4 < 16 for h>=20000")
    print("  caveat: per-prime coefficient is a safe envelope; sieve/graph units mixed in wording")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    args = ap.parse_args()
    if args.mutate:
        failures = 0
        for kwargs in [
            dict(mutate_source=True),
            dict(mutate_finite=True),
            dict(mutate_asymptotic=True),
            dict(mutate_graph=True),
        ]:
            try:
                run(source=args.source, **kwargs)
            except AssertionError as e:
                failures += 1
                label = next(k for k, v in kwargs.items() if v)
                print(f"MUTATION FAIL ({label}): {e}")
        if failures < 4:
            print(f"ERROR: only {failures}/4 mutations failed")
            sys.exit(1)
        print("quantified K_M handover audit: --mutate OK (all mutations failed)")
        sys.exit(1)
    run(source=args.source)


if __name__ == "__main__":
    main()
