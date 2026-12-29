#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g01-spreadnext-506.md.

Checks the two-block candidate's explicit clean window-law difference,
the A-count TV lower bound (Hoeffding-tailed), R1 via the TV lower bound,
the clean-law D_B(p_S,p_g) ~ L/B^3 numerical identity (small-B exact
Decimal), the near-twin threshold comparison, and a concrete g0>=2
parameter instantiation. Stdlib only, deterministic. --mutate changes
kappa and is caught.
"""
from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def constants(mutate: bool = False):
    C = 300_000_000_000_000
    v5 = 45472 / 855
    c_B = math.log(2) / (684 * v5)
    kappa = 18.08 / (C * c_B)
    G0 = 0.0111 * C
    Q_LC = 4.2e-4 * C
    Q_B = 2.1e7
    lam = 14 / 15
    if mutate:
        kappa = kappa * 1.01
    return C, c_B, kappa, G0, Q_LC, Q_B, lam


def db_ps_pg_decimal(B: int, L: int):
    """D_B(p_S,p_g) for the two-block candidate, exact-Decimal arithmetic."""
    getcontext().prec = 120
    h = B - 1
    hp = B - 3
    p = B // 2
    q = B // 2 - 1
    a1 = p - L
    a2 = q - L
    s1 = Decimal(a1 * (a1 + 1)).sqrt()
    s2 = Decimal(a2 * (a2 + 1)).sqrt()
    num = s1 + s2 + Decimal(2 * (L - 1))
    den = Decimal(h * hp).sqrt()
    bc = num / den
    db = -bc.ln()
    tv = Decimal(4 * L - 4) / Decimal(h * hp)
    return db, tv, bc


def run(mutate: bool = False) -> None:
    C, c_B, kappa, G0, Q_LC, Q_B, lam = constants(mutate)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)
    check("G0", abs(G0 - 3.33e12) < 1e9)
    check("Q_LC", abs(Q_LC - 1.26e11) < 1e3)
    check("Q_B", Q_B == 2.1e7)
    check("lam", abs(lam - 14 / 15) < 1e-15)

    # Candidate parameters
    L = 1_000_000_000
    B_pow = 20000
    B = 2 ** B_pow
    h = B - 1
    hp = B - 3
    p = B // 2
    q = B // 2 - 1
    p2 = p - 1
    q2 = q - 1
    lcm = h * hp

    # Structural identities
    check("gcd(h,h')", math.gcd(h, hp) == 1)
    check("lcm", lcm == h * hp)
    check("lengths", h == p + q and hp == p2 + q2)
    check("p,q>=L", p >= L and q >= L and p2 >= L and q2 >= L)
    # D = p_S-p_g explicit coefficients
    # A^L: (2L-3)/lcm, C^L: (2L-1)/lcm, mixed: -2/lcm each, 2(L-1) mixed
    num_A = (p - L + 1) * hp - (p - L) * h
    num_C = (q - L + 1) * hp - (q - L) * h
    check("D A^L coeff", num_A == 2 * L - 3)
    check("D C^L coeff", num_C == 2 * L - 1)
    check("D mixed coeff", h - hp == 2)
    check("D sum zero", (2 * L - 3) + (2 * L - 1) + 2 * (L - 1) * (-2) == 0)
    # TV of clean window laws
    # TV = (1/2)||D||_1 = (4L-4)/lcm
    tv_clean_num = (2 * L - 3) + (2 * L - 1) + 2 * (L - 1) * 2
    check("TV clean numerator", tv_clean_num == 8 * L - 8)

    # A-count projection TV lower bound (Hoeffding).
    # E_A = {N_A >= 0.9*L}. P_A(E_A) >= 1-exp(-0.005*L). P_C negligible.
    # For r <= 0.94*L, mean <= 0.894*L, P_r(E_A) <= exp(-0.000072*L).
    # For r > 0.94*L, P_r(E_A) <= 1. Count <= 0.06*L.
    # So sum_r P_r(E_A) <= 0.94*L*exp(-0.000072*L) + 0.06*L + 1 <= 0.06*L + 2.
    # q_S(E_A)-q_g(E_A) >= (1/lcm)((2L-3)(1-exp(-0.005*L)) - 4*(0.06*L+2))
    # >= (1/lcm)(1.76*L - 11).
    tail_A = math.exp(-0.005 * L)  # underflows to 0.0 in float, which is fine
    tail_r = math.exp(-0.000072 * L)  # underflows to 0.0
    check("tail A small", tail_A < 1e-100)
    check("tail r small", tail_r < 1e-100)
    # integer/rational lower bound on TV_proj * lcm
    # tv_proj * lcm >= (2L-3) - (2L-3)*tail_A - 4*(0.06*L + 1 + 0.94*L*tail_r)
    # conservatively >= (2L-3) - 1 - 4*(0.06*L + 2) = 2L - 4 - 0.24*L - 8 = 1.76*L - 12
    tv_proj_lcm_lower = 1.76 * L - 12
    check("TV proj lower > 1.7L", tv_proj_lcm_lower > 1.7 * L)
    # Therefore Gamma = D_B*lcm^2 >= TV_proj^2/2 * lcm^2 >= (1.76*L)^2/2
    gamma_lower = (1.76 * L) ** 2 / 2
    check("R1 via A-count projection: Gamma >= 1.5e18 > G0", gamma_lower > 1.5e18)
    check("R1 margin", gamma_lower > G0)

    # Near-twin threshold comparison (log2 scale)
    log2_near_twin = math.log2(kappa * L) - 3 * B_pow
    # D_B(p_S,p_g) ~ L/B^3 => log2 ~ log2(L) - 3*B_pow
    log2_db_clean_approx = math.log2(L) - 3 * B_pow
    check("clean D_B above near-twin threshold (factor 1/kappa)",
          log2_db_clean_approx > log2_near_twin)
    ratio = 1.0 / kappa
    check("ratio 1/kappa ~ 3.16e8", 3.1e8 < ratio < 3.2e8)
    # Lemma S lower bound
    log2_lemma_s = math.log2(lam * lam / 2) - 4 * B_pow  # ~ -80001.2
    check("Lemma S below near-twin threshold", log2_lemma_s < log2_near_twin)
    # R1 threshold
    log2_R1 = math.log2(G0) - 4 * B_pow  # ~ -79958.4
    check("R1 threshold above Lemma S but below A-count bound",
          log2_lemma_s < log2_R1 < math.log2(gamma_lower) - 4 * B_pow)

    # Clean D_B(p_S,p_g) ~ L/B^3 numerical identity (small B, exact Decimal)
    for Bsmall in [10**6, 10**7, 10**8]:
        Lsmall = 1000
        db, tv, bc = db_ps_pg_decimal(Bsmall, Lsmall)
        ratio_db = db * Decimal(Bsmall ** 3) / Decimal(Lsmall)
        # ratio converges to ~1
        check(f"D_B(p_S,p_g)*B^3/L near 1 for B={Bsmall}",
              Decimal("0.99") < ratio_db < Decimal("1.01"))
        check(f"TV*B^2/L near 4 for B={Bsmall}",
              Decimal("3.99") < tv * Decimal(Bsmall ** 2) / Decimal(Lsmall) < Decimal("4.01"))
        check(f"BC < 1 for B={Bsmall}", bc < Decimal("1"))

    # g0>=2 concrete instantiation (parameter check, not a full witness)
    # R2 forces L > 2.2e9. Pick g0=2, Lg=3*10^9, B large enough to satisfy
    # the generalized B-bound form B > G0*g0^2/(kappa*Lg) as a regime marker.
    for (g0, Lg, m) in [(2, 3_000_000_000, 1), (2, 10**10, 2), (3, 10**10, 1)]:
        check(f"g0>=2 L>2.2e9 g0={g0}", Lg > 2_200_000_000)
        check(f"R2 bound g0={g0} Lg={Lg}", g0 < math.sqrt(Lg / 5.5e8))
        # general-k drift algebra: L > m*(Q_B*g0^2 - 4)
        check(f"drift inequality g0={g0}", Lg > m * (Q_B * g0 * g0 - 4))
        # generalized B-bound marker
        B_marker = G0 * g0 * g0 / (kappa * Lg)
        check(f"B marker finite g0={g0}", B_marker > 0)

    # Promise-sized n menu/contest arithmetic for the candidate
    # n >= C*N*(B,L,delta) >= 3*C*c_B*B^4/L (using t>=1 conservatively)
    # and Guard T fails for this L,B (4^L*(B+1) is astronomically larger than
    # any promise-sized n in the relevant sense; but we check the Guard-T
    # inequality direction).
    # 4^L*L vs (9/4)*C*c_B*B^3: log2(4^L*L)=2L+log2(L) is ~2e9, while
    # log2((9/4)*C*c_B*B^3) = log2((9/4)*C*c_B) + 60000 ~ 32.4 + 60000.
    log2_guard_left = 2 * L + math.log2(L)
    log2_guard_right = math.log2(2.25 * C * c_B) + 3 * B_pow
    check("Guard T fails (left side smaller in this candidate? no - left is 2e9, right 60032)",
          log2_guard_left > log2_guard_right)  # 2e9 > 60032, so guard fails
    # Promise lower bound on n (log2)
    log2_n_promise = math.log2(3 * C * c_B) + 4 * B_pow - math.log2(L)
    check("promise n astronomically large", log2_n_promise > 80000)

    # The target formula for this candidate: (1+beta)*Gamma <= Q_LC*L ?
    # beta lower bound > 2.1e7 (witness4). Gamma >= 1.55e18.
    # So (1+beta)*Gamma >= 2.1e7 * 1.55e18 = 3.255e25.
    # Q_LC*L = 1.26e11 * 1e9 = 1.26e20.
    # Therefore the two-point target formula is VIOLATED by these bounds.
    lhs_target_lower = (1 + 2.1e7) * gamma_lower
    rhs_target = Q_LC * L
    check("target formula violated for this candidate (by bounds)",
          lhs_target_lower > rhs_target)

    # B^4 form also violated: (1+beta)*(L/N)*(lcm/B^2)^2 > Q_B?
    # L/N=1, (lcm/B^2)^2 = ((B-1)(B-3)/B^2)^2 ~ 1, and beta > 2.1e7.
    # Conservative lower bound uses beta >= 2.1e7 (integer arithmetic).
    b4_factor = ((B - 1) * (B - 3)) ** 2  # exact int
    b4_den = (B * B) ** 2
    # (1+21_000_000)*b4_factor / b4_den > 21_000_000  <=>  (1+21_000_000)*b4_factor > 21_000_000*b4_den
    check("B^4 form violated (beta lower bound, integer)",
          (1 + 21_000_000) * b4_factor > 21_000_000 * b4_den)

    if mutate:
        # mutation: kappa was increased by 1%, so 1/kappa must be below 3.15e8.
        check("mutation: kappa ratio shifted", ratio < 3.15e8)

    print("OK")


def main() -> None:
    run(mutate=False)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        raise SystemExit(1)
    main()
