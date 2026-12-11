#!/usr/bin/env python3
"""Finite checks for docs/research/middle-band4-c1-length-506.md.

Standard library only. Exact integer/Fraction arithmetic wherever the
claim is rational; floating point appears only in explicitly labelled
exponential-rate comparisons whose margins are enormous (the exponents
involve L0 = 2**40).

Blocks:
 1. L0 constants: a = ceil(sqrt(33 L b)), 24a <= L/64, 24a <= 2L/5 - 1,
    and the integer form of the monotonicity helper inequalities
 2. band arithmetic: ceil(6L/5) <= L^2, and K > L^2 at L0 via V >= 21/20
 3. good-anchor / filter exponent inequalities (exact exponent compare)
 4. threshold constants (exact Fractions): lambda^2*24 - lambda >= 15
 5. reciprocal rounding at both endpoints, exact Fractions
 6. ceiling/guard arithmetic on exact integer instances
 7. matching bound: greedy maximal matching >= L/3 for all shifts,
    small L (finite evidence for the combinatorial bound proved in text)
 8. Chernoff constants for the planted-Markov existence lemma (float)
 9. existence union bound at L0 (float, enormous margin)
10. Chebyshev constant 512/C2 = 1/64 (exact)
"""

from __future__ import annotations

import math
from fractions import Fraction

L0 = 2**40
C2 = 32768
G = 65536  # = 2*C2


def ceil_sqrt(n: int) -> int:
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def b_of(L: int) -> int:
    return (L - 1).bit_length()  # ceil(log2 L) for L >= 1


def a_of(L: int) -> int:
    return ceil_sqrt(33 * L * b_of(L))


def main() -> None:
    # 1. constants at L0
    L = L0
    b = b_of(L)
    a = a_of(L)
    assert b == 40, b
    assert a * a >= 33 * L * b and (a - 1) * (a - 1) < 33 * L * b
    assert 1536 * a <= L, "24a <= L/64"
    assert 120 * a <= 2 * L - 5, "24a <= 2L/5 - 1"
    # helper: 3072 * sqrt(66) <= L0^(3/8), integer form L^3 >= (3072^2*66)^4
    assert L**3 >= (3072**2 * 66) ** 4
    # b <= 2 L^(1/4) at L0: 40 <= 2*1024
    assert b <= 2 * 1024
    print(f"L0_constants: b={b};a={a};24a_le_Lover64=1;24a_le_2Lover5_minus1=1")

    # 2. band arithmetic and K > L^2 at L0
    for small in range(2, 201):
        assert (6 * small + 4) // 5 <= small * small
    # ceil(6L/5) <= L^2 at L0 (exact): 6L <= 5 L^2 (+rounding)
    assert 6 * L0 + 4 <= 5 * L0 * L0
    # V >= 21/20 exactly
    assert Fraction(3307, 3136) >= Fraction(21, 20)
    # (21/20)^20 >= 2 exactly
    assert 21**20 >= 2 * 20**20
    # float log check (labelled): 2^(L/20 - 1) > L^2 at L0
    margin_K = (L0 / 20 - 1) * math.log(2) - 2 * math.log(L0)
    assert margin_K > 10**6
    print(f"band_K: ceil6L5_le_L2_L2_200=199;K_gt_L2_at_L0_floatmargin={margin_K:.3e}")

    # 3. exponent inequalities (exact integer exponent comparisons)
    for bb in range(1, 201):
        # good anchor: failure <= 2^(1-64b) <= 1/64
        assert 1 - 64 * bb <= -6
        # filter eta <= 2^(1-3234b) <= 2^(-11-4b) <= 1/(2048 h^2)
        assert 1 - 3234 * bb <= -11 - 4 * bb
    print("exponents: good_anchor_le_1over64=1;eta_le_1over2048h2=1;b=1..200")

    # 4. threshold constants, exact
    lam = Fraction(14, 15)
    p0 = Fraction(29, 300)
    assert Fraction(1, 20) * (1 + lam) == p0
    assert 24 * lam * lam - lam >= 15
    assert lam < 1
    print("thresholds: p0=29/300;24lambda^2-lambda>=15=1")

    # 5. reciprocal rounding, exact at both endpoints
    for h in range(2, 5001):
        for sgn in (1, -1):
            z = Fraction(1, h) + sgn * Fraction(1, 8 * h * h)
            assert abs(1 / z - h) < Fraction(1, 2)
    print("reciprocal_rounding: h=2..5000 both_endpoints=10000")

    # 6. ceiling / guard arithmetic on exact instances
    cases = 0
    for LL in (2, 3, 5, 9, 17, 40):
        for B in (LL, LL + 3, 2 * LL + 5):
            for tt in (3, 4, 8):
                base = (G * B**4 * tt + LL - 1) // LL
                for mult in (1, 2, 7, 100):
                    n = base * mult
                    # U = max u with u^4 * G * tt <= n * LL
                    lo, hi = 0, n * LL + 1
                    while lo + 1 < hi:
                        mid = (lo + hi) // 2
                        if mid**4 * G * tt <= n * LL:
                            lo = mid
                        else:
                            hi = mid
                    U = lo
                    assert U >= B, (LL, B, tt, n, U)
                    assert tt * (1 + C2 * U**3) <= n, (LL, B, tt, n, U)
                    cases += 1
    print(f"ceiling_guard: cases={cases};U_ge_B_and_guard=1")

    # 7. matching bound (finite evidence): greedy maximal matching >= L/3
    checked = 0
    for LL in range(5, 61):
        h_lo = (6 * LL + 4) // 5
        for h in range(h_lo, 2 * LL + 1):
            for d in range(1, h):
                edges = [(i % h, (d + i) % h) for i in range(LL)]
                deg = [0] * h
                for (u, v) in edges:
                    deg[u] += 1
                    deg[v] += 1
                assert max(deg) <= 2
                used = [False] * h
                msize = 0
                for (u, v) in edges:
                    if not used[u] and not used[v]:
                        used[u] = used[v] = True
                        msize += 1
                assert 3 * msize >= LL, (LL, h, d, msize)
                checked += 1
    print(f"matching_bound: shift_cases={checked};greedy_ge_Lover3=1")

    # 8. Chernoff constants (float, labelled; margins printed)
    c_lower = 1 / 16 + math.log(1 - (1 - math.exp(-1)) / 8)
    assert c_lower <= -1 / 64, c_lower
    c_upper = -1 / 5 + math.log(Fraction(7, 8) + Fraction(1, 8) * math.e)
    # math.log on a Fraction works via float conversion in the expression above
    assert c_upper <= -1 / 256, c_upper
    print(f"chernoff_constants: lower={c_lower:.6f}<=-0.015625;upper={c_upper:.6f}<=-0.003906")

    # 9. existence union bound at L0 (float, labelled)
    Lf = float(L0)
    # failure <= 4L^2 exp(-L/192) + exp(-L/64) + exp(-L/256); each term log:
    t1 = math.log(4.0) + 2 * math.log(Lf) - Lf / 192
    t2 = -Lf / 64
    t3 = -Lf / 256
    assert max(t1, t2, t3) < -10
    print(f"existence_union_at_L0: max_log_term={max(t1, t2, t3):.3e}<-10")

    # 10. Chebyshev constant, exact
    assert Fraction(512, C2) == Fraction(1, 64)
    assert G == 2 * C2
    print("chebyshev: 512/C2=1/64;G=2*C2=65536")

    print("OK: middle-band4 C1 length checks passed")


if __name__ == "__main__":
    main()
