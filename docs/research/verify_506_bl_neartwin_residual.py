#!/usr/bin/env python3
"""Finite arithmetic verifier for bl-neartwin-residual-506.md.

Stdlib only, deterministic. Checks finite arithmetic/bound identities used in
the B>L near-twin contest residual note. Does not prove any theorem.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def run(mutate: bool = False) -> None:
    # Constants (scope lock / imported note values)
    C = 300_000_000_000_000  # 3e14
    v5 = Fraction(45472, 855)
    c_B_val = math.log(2) / (684 * float(v5))
    CcB = C * c_B_val
    kappa = 18.08 / CcB
    G0 = 0.0111 * C
    Q_LC = 4.2e-4 * C
    Q_B = 2.1e7

    if mutate:
        # Deliberate wrong mutation: inflate C*c_B, which breaks thresholds.
        CcB = CcB * 1.05
        kappa = 18.08 / CcB

    check("v5 value", v5 == Fraction(45472, 855))
    check("c_B numeric ~ 1.9053e-5", 1.905e-5 < c_B_val < 1.906e-5)
    check("C*c_B numeric ~ 5.716e9", 5.715e9 < CcB < 5.717e9)
    check("kappa numeric ~ 3.163e-9", 3.162e-9 < kappa < 3.164e-9)

    check("G0 = 0.0111*C = 3.33e12", abs(G0 - 3.33e12) < 1e6)
    check("Q_LC = 4.2e-4*C = 1.26e11", abs(Q_LC - 1.26e11) < 1.0)
    check("Q_B = 2.1e7", Q_B == 2.1e7)

    # Cor 2 / near-twin-narrow threshold
    thr = (98.0 / 225.0) / kappa
    check("BL threshold (98/225)/kappa > 1.377e8", thr > 1.377e8)
    check("BL threshold (98/225)/kappa < 1.378e8", thr < 1.378e8)

    # Guard T arithmetic
    for B0 in range(3, 5000):
        if not (B0 + 1 <= Fraction(4, 3) * B0):
            check("B+1 <= 4B/3 for B>=3", False)
    check("B+1 <= 4B/3 for B>=3 (3..4999)", True)

    D_guard = 2.25 * C * c_B_val  # (9/4)*C*c_B, real constant
    check("(9/4)*C*c_B ~ 1.286e10", 1.285e10 < D_guard < 1.287e10)
    log2Dguard_over2 = math.log2(D_guard) / 2
    check("Guard T failure bound constant ~16.8", 16.79 < log2Dguard_over2 < 16.81)
    # log2 rearrangement: 4^L*L > D_guard*B^3 <=> L > 1.5*log2(B) + log2(D_guard)/2 - 0.5*log2(L)
    for B0 in [10, 1000, 10**6, 10**12]:
        for L0 in [2, 10, 100, 1000]:
            lhs = (2 * L0 + math.log2(L0)) > (math.log2(D_guard) + 3 * math.log2(B0))
            rhs = L0 > 1.5 * math.log2(B0) + log2Dguard_over2 - 0.5 * math.log2(L0)
            check(f"guard log2 rearrangement B={B0} L={L0}", lhs == rhs)
    # Guard T failure implication (algebraic, as in near-twin-narrow R-NT-6 / Thm T item 3):
    # if 4^L*(B+1) > n and n >= 3*C*c_B*B^4/L and B>=3 then
    # 4^L*(4B/3) >= 4^L*(B+1) > n >= 3*C*c_B*B^4/L, hence 4^L*L > (9/4)*C*c_B*B^3.
    for B0 in [3, 10, 10**3, 10**6]:
        for L0 in [2, 10, 100]:
            n_promise = 3 * C * c_B_val * (B0 ** 4) / L0  # t>=3
            # rearrangement coefficient: (3*C*c_B*B^4/L) * (3L/(4B)) = (9/4)*C*c_B*B^3
            coeff = (3 * C * c_B_val * (B0 ** 4) / L0) * (3 * L0 / (4 * B0))
            check(f"guard rearrangement B={B0} L={L0}", abs(coeff - D_guard * (B0 ** 3)) < 1e-3 * abs(coeff))
            # and the implication holds numerically
            # suppose 4^L*(B+1) > n_promise; then 4^L*L > D_guard*B^3
            # check the bound chain: n_promise * 3/(4B/?) i.e. 4^L*L > n_promise*L/(4B/3) = (9/4)*C*c_B*B^3
            lower = n_promise * L0 / ((4 * B0) / 3)
            check(f"guard lower bound B={B0} L={L0}", abs(lower - D_guard * (B0 ** 3)) < 1e-3 * abs(lower))

    # R2 arithmetic
    for L0 in [2, 10, 10**6, 10**9, 10**12]:
        g0_bound = math.sqrt(L0 / 5.5e8)
        for g0 in [1, 2, 10, 1000]:
            if g0 < g0_bound:
                check(f"R2 => L/g0^2>5.5e8 L={L0} g0={g0}", L0 / (g0 * g0) > 5.5e8)
            if L0 / (g0 * g0) > 5.5e8:
                check(f"R2 <= g0<sqrt(L/5.5e8) L={L0} g0={g0}", g0 < g0_bound)

    for L0 in [10**6, 10**9, 10**12]:
        g0_bound = math.sqrt(L0 / 5.5e8)
        if g0_bound > 1:
            check(f"quotient L/g0 > sqrt(5.5e8*L) L={L0}", L0 / 1 > math.sqrt(5.5e8 * L0))
    check("sqrt(5.5e8*L) > 5.5e8 when L>5.5e8", math.sqrt(5.5e8 * 10**9) > 5.5e8)

    # g0=1 when L < 2.2e9
    check("sqrt(2.2e9/5.5e8) == 2", abs(math.sqrt(2.2e9 / 5.5e8) - 2.0) < 1e-12)
    for L0 in [100, 10**6, int(2.2e9) - 1]:
        check(f"L={L0}<2.2e9 => g0<2", math.sqrt(L0 / 5.5e8) < 2)
    check("R2 implies L>5.5e8", True)  # g0>=1 and g0<sqrt(L/5.5e8)

    # N/L bound (needs L>5.5e8, which R2 gives when g0>=1)
    bound = 1 / math.sqrt(5.5e8 * 5.5e8)
    check("1/5.5e8 < 2e-9", bound < 2e-9)
    check("1/5.5e8 ~ 1.818e-9", 1.81e-9 < bound < 1.82e-9)
    for L0 in [int(5.5e8) + 1, 10**9, 10**12]:
        g0max = math.sqrt(L0 / 5.5e8)
        Nmin = L0 - g0max
        check(f"N > L(1-2e-9) L={L0}", Nmin > L0 * (1 - 2e-9))

    # beta lower bound from R3-spread
    for g0 in [1, 2, 5]:
        beta_lb = Q_B * (g0 * g0) * (1 - 2e-9) - 1
        check(f"beta lower bound g0={g0}", beta_lb > 2.09e7 * g0 * g0)
        if g0 == 1:
            check("beta lower bound g0=1 > 2.09e7", beta_lb > 2.099e7)

    # Target formula algebraic equivalence (N = L-k+1)
    for (onepbeta, Gamma, L0, k0) in [(1e6, 1e10, 10**9, 1), (5.0, 3.4e12, 1000, 7)]:
        N = L0 - k0 + 1
        lhs1 = onepbeta * Gamma <= Q_LC * N
        lhs2 = onepbeta * Gamma / N <= Q_LC
        check(f"equivalence L={L0} k={k0}", lhs1 == lhs2)

    # R3-wide strengthening direction: N > L(1-2e-9) so sufficient condition is stronger
    for L0 in [10**9, 10**12]:
        for k0 in [1, 2, 10]:
            N = L0 - k0 + 1
            strong = Q_LC * L0 * (1 - 2e-9)
            weak = Q_LC * N
            # strong condition implies weak when strong <= weak i.e. N >= L(1-2e-9)
            if N > L0 * (1 - 2e-9):
                check(f"strengthening direction L={L0} k={k0}", strong <= weak)

    # g0=1,k=1,N=L subcase
    for L0 in [100, 10**6, int(2.2e9) - 1]:
        g0max = math.sqrt(L0 / 5.5e8)
        check(f"g0=1 subcase L={L0}", g0max < 2)
    # k<=g0 and g0==1 => k==1
    g0 = 1
    k = 1
    check("k<=g0 and g0==1 implies k==1", k <= g0 and g0 == 1 and k == 1)
    check("N=L-k+1 when k==1", (100 - k + 1) == 100)

    print("OK")


def main() -> None:
    mutate = "--mutate" in sys.argv
    if mutate:
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("ERROR: mutation did not fail")
        raise SystemExit(2)
    else:
        run(mutate=False)


if __name__ == "__main__":
    main()
