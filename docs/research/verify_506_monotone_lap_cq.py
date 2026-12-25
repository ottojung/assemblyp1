#!/usr/bin/env python3
"""Verifier for the explicit C_Q bound in monotone-lap-cq-506.md.

Checks the inequalities used to make C_Q explicit in
monotone-lap-certificate-506.md (row 29 / R-V2-5).  Prints OK on success.
--mutate breaks the claimed constant and must fail.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import ceil, gcd, lcm

V = Fraction(3307, 3136)


def K_Q(Q: int) -> int:
    return 8 * Q * Q * (16 ** Q) + 2


def C_Q(Q: int) -> int:
    # Explicit sufficient integer constant.
    return 160000 * K_Q(Q)


def C_Q_mutated(Q: int) -> int:
    # Broken: misses the K_Q factor.
    return 160000


def check_bernstein_guard(CQ: int) -> None:
    # Need: n1 >= 16384 * U^2 * V^L * a, where a=t+2L+8.
    # Using n1>=n/3, n >= CQ*U^4*t/L, V^L <= U^2/L^2 (from (D) and U>=h),
    # a/t <= (2L+11)/3 <= 5L/2/L = 5/2.
    # Sufficient: CQ >= 49152 * (2L+11)/(3L).  Max over L>=2 is at L=2: 5/2.
    # So CQ >= 122880 is sufficient; we require the stronger 147456-friendly bound.
    for L in range(2, 500):
        for t in [3, 4, 5, 10, 100]:
            a = t + 2 * L + 8
            # exact symbolic upper bound factor
            # need CQ >= 49152 * L * V^L * a / (U^2 * t) for admissible U>=L with V^L<=U^2/L^2
            bound = Fraction(49152 * L, 1) * Fraction(1, L) * Fraction(a, t)
            # = 49152 * a/t
            # but also use V^L <= U^2/L^2 => factor 1/L; done above
            # tighter: 49152 * (2L+11)/(3L)
            bound2 = Fraction(49152 * (2 * L + 11), 3 * L)
            assert bound2 <= Fraction(122880, 1)
            assert CQ >= bound2
    # The note's looser named chain gives CQ/9 >= 16384 i.e. CQ >= 147456.
    assert CQ >= 147456


def check_chebyshev_guard(CQ: int, Q: int) -> None:
    K = K_Q(Q)
    # Need m >= 2^14 * K * U^4 / L.
    # m >= n/(4g), g=t+4 <= 7t/3, n >= CQ*U^4*t/L.
    # So m >= 3*CQ*U^4/(28L).  Need 3*CQ/28 >= 16384*K.
    needed = Fraction(16384 * 28 * K, 3)
    assert CQ >= needed
    # Also check the Sec 6 weaker condition: m >= 1024*U^4/L.
    assert CQ >= Fraction(1024 * 28, 3)


def check_small_guards(CQ: int) -> None:
    # D <= n/4: n >= CQ*h^4*t/L >= CQ*L^3*t >= 3*CQ*8 = 24*CQ >= 24.
    assert CQ >= 2
    # n2>=2g: n >= CQ*L^3*t >= 24*CQ; need n>=4(t+4). Worst case ratio 4(t+4)/(L^3*t)
    # <= 4/8 + 16/(24)=0.5+0.666... but better use CQ*L^3 >= 4+16/t.
    for L in range(2, 200):
        for t in range(3, 200):
            n_min = CQ * (L ** 3) * t
            g = t + 4
            assert n_min >= 4 * g
            # n>=3 and n>=4 for n1>=n/3 and n<4 guard
            assert n_min >= 4
            # t<=n
            assert t <= n_min


def check_u_bound() -> None:
    # a <= 3*L*t for L>=2,t>=3
    for L in range(2, 500):
        for t in range(3, 500):
            a = t + 2 * L + 8
            assert a <= 3 * L * t


def check_v_density() -> None:
    # (D): V^L <= h^2/L^2 is a hypothesis; here just sanity for V.
    assert V == Fraction(3307, 3136)
    assert V > 1
    # V^L grows exponentially but (D) controls it by h^2/L^2.
    for L in range(2, 60):
        val = V ** L
        assert val > 1


def check_event_count_bound() -> None:
    # sum_w round(U*z_w) <= 2U + s/2 <= 3U under the stated guards.
    # Model z_w as positive rationals with sum z_w <= 2 and s<=U.
    # round(x)=floor(x+1/2) <= x+1/2.
    for U in range(2, 200):
        for s in range(1, min(U, 20) + 1):
            # worst case: sum z_w = 2
            total = Fraction(2 * U, 1) + Fraction(s, 2)
            assert total <= Fraction(3 * U, 1)


def check_representative_instances(CQ: int, Q: int) -> None:
    K = K_Q(Q)
    # Representative admissible instances satisfying (1) and (D).
    for L in [2, 3, 4, 5, 8, 16]:
        D = 4 ** L
        # choose h satisfying (D)
        h_min = max(L, ceil((L * D) ** 0.25), ceil(L * ((V ** L) ** 0.5)))
        # ensure (D)
        h_candidates = [h_min, h_min + 1, h_min + 10]
        for h in h_candidates:
            if h < L:
                continue
            if h ** 4 < L * D:
                continue
            if h ** 2 < L * L * (V ** L):
                continue
            for t in [3, 4, 9]:
                n = CQ * (h ** 4) * t // L + 1
                # U definition: largest integer with CQ*U^4*t <= n*L
                U = 0
                # monotone search (small h here)
                lo, hi = h, n + L + 1
                while lo <= hi:
                    mid = (lo + hi) // 2
                    if CQ * (mid ** 4) * t <= n * L:
                        U = mid
                        lo = mid + 1
                    else:
                        hi = mid - 1
                assert U >= h
                assert CQ * (U ** 4) * t <= n * L
                assert CQ * ((U + 1) ** 4) * t > n * L
                # guards
                assert D <= n // 4
                n1 = n // 2
                n2 = n - n1
                a = t + 2 * L + 8
                # Bernstein guard
                # Need n1 >= 16384*U^2*V^L*a. Use rational comparison.
                lhs = Fraction(n1, 1)
                rhs = Fraction(16384 * (U ** 2) * a, 1) * (V ** L)
                assert lhs >= rhs
                # Chebyshev/fine-stage guard
                g = t + 4
                assert n2 >= 2 * g
                m = n2 // g
                assert m >= Fraction(n, 4 * g)
                assert Fraction(m, 1) >= Fraction(16384 * K * (U ** 4), L)
                # Sec 6 weaker guard
                assert Fraction(m, 1) >= Fraction(1024 * (U ** 4), L)


def check_q_monotone() -> None:
    for Q in range(1, 8):
        assert K_Q(Q + 1) > K_Q(Q)
        assert C_Q(Q + 1) > C_Q(Q)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    def CQ(Q: int) -> int:
        return C_Q_mutated(Q) if args.mutate else C_Q(Q)

    # Q=1 covers (A),(B),(E) and Q>=1 covers (C).
    for Q in [1, 2, 4, 8]:
        cq = CQ(Q)
        check_bernstein_guard(cq)
        check_chebyshev_guard(cq, Q)
        check_small_guards(cq)
        check_representative_instances(cq, Q)
    check_u_bound()
    check_v_density()
    check_event_count_bound()
    check_q_monotone()
    print("OK")


if __name__ == "__main__":
    main()
