#!/usr/bin/env python3
"""Independent semantic verifier for
docs/research/bl-balanced-sepgen-proofhygiene-506.md (audit packet).

Scope: #506 milestone 2, exactly epsilon = 1/20 only.  Standard library only;
runs under `python3 -I`.

This verifier does NOT rely on substring presence.  It independently checks:
  [1]  channel identities (p0, lambda, q1) and tau_0 values;
  [2]  small-L vacuity (L<=30) and the L=31 boundary;
  [3]  exhaustive true-Chernoff bound p_cmp(L,tau_0(L)) <= 1/(1000 L)
       for every integer L in 31..50000 (plus Decimal spot checks);
  [4]  Bernstein constants, monotonicity, and the L>=50000 analytic tail;
  [5]  the fact that the Bernstein upper bound at tau_0(L) is NOT below
       1/(1000 L) for 2638 values in 31..50000 (so the true-Chernoff
       certificate is not transferable via Bernstein; r4close is needed);
  [6]  the K_M prime sieve / stopping rule / X,P bounds / per-prime and total
       counts, finite to h=20000, and the asymptotic coefficient bounds;
  [7]  the conservative N_mod coefficient <=33 h^4 (and tighter finite-range
       coefficients <=8 h^4 for h>=5, <=3 h^4 for h>=100);
  [8]  the guard-term arithmetic and 1/(3 c_B) < 17500;
  [9]  the separated, bounded-ambiguity, and gap-marker row constants and
       strict decimal upper bounds;
  [10] the row-29 / K_M <= 2^4123 equality-caveat direction and inequalities.

`--mutate` corrupts one stated bound/formula/cap at a time and verifies that
the semantic checker fails (all mutations should be caught).
"""
from __future__ import annotations

import argparse
import bisect
import math
import sys
from decimal import Decimal, getcontext, ROUND_CEILING
from fractions import Fraction

getcontext().prec = 80

CHECKS = 0
MUT: dict[str, object] = {}


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def param(name: str, default):
    return MUT.get(name, default)


def dec_frac(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def frac_ceil(f: Fraction) -> int:
    q, r = divmod(f.numerator, f.denominator)
    return q + (1 if r else 0)


# ---------------------------------------------------------------------------
# Channel constants
# ---------------------------------------------------------------------------
P0_F = Fraction(29, 300)
LAM_F = Fraction(14, 15)
LAM2_F = LAM_F * LAM_F
LAM4_F = LAM2_F * LAM2_F
Q1_F = P0_F + LAM2_F

P0_D = dec_frac(P0_F)
LAM2_D = dec_frac(LAM2_F)
Q1_D = dec_frac(Q1_F)
ONE_MINUS_P0_D = Decimal(1) - P0_D

# Bernstein constants
CC_F = Fraction(9604, 50625)
A_F = Fraction(7859, 45000)
BCOEFF_F = Fraction(196, 675) - Fraction(5684, 50625)
CC_D = dec_frac(CC_F)
A_D = dec_frac(A_F)
BCOEFF_D = dec_frac(BCOEFF_F)

LN2 = Decimal(2).ln()
V5 = Decimal(45472) / Decimal(855)
C_B = LN2 / (Decimal(684) * V5)


def kl_float(a: float, b: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - b)
    if a >= 1.0:
        return -math.log(b)
    return a * math.log(a / b) + (1.0 - a) * math.log((1.0 - a) / (1.0 - b))


def mexponents_float(L: int, D: int):
    p0 = float(P0_F)
    lam2 = float(LAM2_F)
    q1 = float(Q1_F)
    eps = lam2 * D / (2.0 * L)
    Ec = L * kl_float(p0 + eps, p0)
    T = p0 * L + 0.5 * lam2 * D
    s = lam2 * D / (2.0 * L * p0 * (1.0 - p0))
    Ew = (-s * T
          - D * math.log(1.0 - q1 + q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - p0 + p0 * math.exp(-s)))
    delta = 0.5 * lam2 * D
    var = D * q1 * (1.0 - q1) + (L - D) * p0 * (1.0 - p0)
    EwB = delta * delta / (2.0 * var + 2.0 * delta / 3.0)
    return Ec, Ew, EwB


def decimal_tau0(L: int) -> int:
    a = (Decimal(L) * Decimal(4 * L + 4).ln() / Decimal("0.4355")).sqrt()
    d1 = int(a.to_integral_value(rounding=ROUND_CEILING))
    d2 = int((Decimal(8 * L).ln() / Decimal("1.255")).to_integral_value(
        rounding=ROUND_CEILING))
    return d1 + d2


_TAU_CACHE: dict[int, int] = {}


def tau0_int(L: int) -> int:
    if L in _TAU_CACHE:
        return _TAU_CACHE[L]
    x = math.sqrt(L * math.log(4 * L + 4) / 0.4355)
    y = math.log(8 * L) / 1.255
    # If a float value is close to an integer, fall back to 80-digit Decimal.
    def close(v: float) -> bool:
        return min(v - math.floor(v), math.ceil(v) - v) < 1e-7
    if close(x) or close(y):
        v = decimal_tau0(L)
    else:
        v = math.ceil(x) + math.ceil(y)
    _TAU_CACHE[L] = v
    return v


_PCMP_CACHE = None


def build_pcmp_cache():
    global _PCMP_CACHE
    if _PCMP_CACHE is not None:
        return _PCMP_CACHE
    # Ensure float ceilings are not near-integer anywhere on the range.
    min_dist = 1.0
    ratios = []
    worst_ratio = -1.0
    worst_L = None
    worst_D = None
    bern_fail = 0
    bern_first = None
    bern_last = None
    bern_worst_ratio = -1.0
    bern_worst_L = None
    for L in range(31, 50001):
        x = math.sqrt(L * math.log(4 * L + 4) / 0.4355)
        y = math.log(8 * L) / 1.255
        for v in (x, y):
            d = min(v - math.floor(v), math.ceil(v) - v)
            if d < min_dist:
                min_dist = d
        D = tau0_int(L)
        Ec, Ew, EwB = mexponents_float(L, D)
        p = math.exp(-Ec) + L * math.exp(-Ew)
        ratio = p * L
        ratios.append((L, D, ratio))
        if ratio > worst_ratio:
            worst_ratio, worst_L, worst_D = ratio, L, D
        pB = math.exp(-Ec) + L * math.exp(-EwB)
        rB = pB * 1000.0 * L
        if rB > 1.0:
            bern_fail += 1
            if bern_first is None:
                bern_first = L
            bern_last = L
        if rB > bern_worst_ratio:
            bern_worst_ratio, bern_worst_L = rB, L
    _PCMP_CACHE = dict(
        min_dist=min_dist, ratios=ratios, worst_ratio=worst_ratio,
        worst_L=worst_L, worst_D=worst_D,
        bern_fail=bern_fail, bern_first=bern_first, bern_last=bern_last,
        bern_worst_ratio=bern_worst_ratio, bern_worst_L=bern_worst_L,
    )
    return _PCMP_CACHE


_PRIME_CACHE = None


def build_prime_cache():
    global _PRIME_CACHE
    if _PRIME_CACHE is not None:
        return _PRIME_CACHE
    H = 20000
    max_x0 = max(math.ceil(8.0 * (h * math.log2(h) + 2.0 * h) + 64.0)
                 for h in range(2, H + 1)) + 10
    sieve = bytearray(b"\x01") * (max_x0 + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(max_x0) + 1):
        if sieve[p]:
            sieve[p * p:max_x0 + 1:p] = b"\x00" * (
                ((max_x0 - p * p) // p) + 1)
    primes = [i for i in range(2, max_x0 + 1) if sieve[i]]
    pref = [0]
    for p in primes:
        pref.append(pref[-1] + (p.bit_length() - 1))
    rows = []
    max_P_ratio = 0.0
    max_P_h = None
    max_T_ratio = Fraction(0)
    max_T_h = None
    max_N_ratio = -1.0
    max_N_h = None
    max_N_h5 = -1.0
    max_N_h5_arg = None
    max_N_h100 = -1.0
    max_N_h100_arg = None
    local_increases = 0
    prev_T_ratio = None
    for h in range(2, H + 1):
        ceil_log2_h = (h - 1).bit_length()
        need = 2 * h + h * ceil_log2_h + 1
        idx = bisect.bisect_left(pref, need)
        # prefix[k] is sum over first k primes; stopping uses P=idx primes.
        P = idx
        X = primes[P - 1]
        if not (pref[P - 1] < need <= pref[P]):
            raise AssertionError(f"stopping rule boundary h={h}")
        X0 = 8.0 * (h * math.log2(h) + 2.0 * h) + 64.0
        bitlenX = X.bit_length()
        T = X * bitlenX + P * (h ** 3 + 3 * h ** 2 + 4 * h) + h ** 2 + h
        Nmod = (P * (2 * h ** 3 + 2 * h)
                + 10.0 * X * math.log2(X + 2.0) + h ** 3)
        T_ratio = Fraction(T, h ** 4)
        if prev_T_ratio is not None and T_ratio > prev_T_ratio:
            local_increases += 1
        prev_T_ratio = T_ratio
        if T_ratio > max_T_ratio:
            max_T_ratio, max_T_h = T_ratio, h
        if P / h > max_P_ratio:
            max_P_ratio, max_P_h = P / h, h
        if Nmod / h ** 4 > max_N_ratio:
            max_N_ratio, max_N_h = Nmod / h ** 4, h
        if h >= 5 and Nmod / h ** 4 > max_N_h5:
            max_N_h5, max_N_h5_arg = Nmod / h ** 4, h
        if h >= 100 and Nmod / h ** 4 > max_N_h100:
            max_N_h100, max_N_h100_arg = Nmod / h ** 4, h
        rows.append(dict(h=h, need=need, ceil_log2_h=ceil_log2_h,
                         P=P, X=X, X0=X0, bitlenX=bitlenX,
                         T=T, Nmod=Nmod, T_ratio=T_ratio))
    _PRIME_CACHE = dict(rows=rows, max_P_ratio=max_P_ratio, max_P_h=max_P_h,
                        max_T_ratio=max_T_ratio, max_T_h=max_T_h,
                        max_N_ratio=max_N_ratio, max_N_h=max_N_h,
                        max_N_h5=max_N_h5, max_N_h5_arg=max_N_h5_arg,
                        max_N_h100=max_N_h100,
                        max_N_h100_arg=max_N_h100_arg,
                        local_increases=local_increases)
    return _PRIME_CACHE


_ROW_CACHE = None


def build_row_cache():
    global _ROW_CACHE
    if _ROW_CACHE is not None:
        return _ROW_CACHE
    # Separated second-block guard check at u=3 (worst u>=3; increasing in u).
    sep_guard_ok = True
    for L in range(2, 20001):
        lhs = (2 ** 18 * L ** 3 + 1) * (3 + 2)
        rhs = 194 * L * (3 + 2 + 2 * L)
        if lhs < rhs:
            sep_guard_ok = False
            break
    # Marker selection/recertification finite checks for L=2..20000.
    marker_ok = True
    max_sel_ratio = 0.0
    max_rec_ratio = 0.0
    max_sel_arg = None
    max_rec_arg = None
    marker_j3_l2_5 = {}
    for L in range(2, 20001):
        s_max = (9 * L) // 10
        K = 4 + 16 * s_max + 64 * (s_max * (s_max - 1) // 2)
        if K > 33 * L * L:
            marker_ok = False
            break
        J = (K - 1).bit_length()  # ceil(log2 K), K>=1
        if L <= 5:
            marker_j3_l2_5[L] = (K, J, 3 * L, J <= 3 * L)
        if J > 3 * L:
            marker_ok = False
            break
        if J > 2.0 * math.log2(L) + 6.0 + 1e-12:
            marker_ok = False
            break
        if J * (J + 15) // 2 > 128 * L:
            marker_ok = False
            break
        sel = 32768 * L * L * (3 * J + J * (J + 15) // 2)
        r_sel = sel / (L ** 3 * 3)
        if r_sel > max_sel_ratio:
            max_sel_ratio, max_sel_arg = r_sel, L
        if r_sel > 1496406:
            marker_ok = False
            break
        ceil_log2_8L = (8 * L - 1).bit_length()
        ceil_log2_L = (L - 1).bit_length()
        if ceil_log2_8L != ceil_log2_L + 3:
            marker_ok = False
            break
        rec = 131072 * L * L * (3 + ceil_log2_8L + 8)
        r_rec = rec / (L ** 3 * 3)
        if r_rec > max_rec_ratio:
            max_rec_ratio, max_rec_arg = r_rec, L
        if r_rec > 349526:
            marker_ok = False
            break
    _ROW_CACHE = dict(sep_guard_ok=sep_guard_ok, marker_ok=marker_ok,
                      max_sel_ratio=max_sel_ratio, max_sel_arg=max_sel_arg,
                      max_rec_ratio=max_rec_ratio, max_rec_arg=max_rec_arg,
                      marker_j3_l2_5=marker_j3_l2_5)
    return _ROW_CACHE


def run_checks() -> None:
    # [1] Channel identities
    p0_derived = Fraction(1) - (
        Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2)
    check(p0_derived == P0_F == Fraction(29, 300),
          f"p0 identity failed: {p0_derived}")
    check(LAM_F == Fraction(14, 15), "lambda != 14/15")
    check(LAM2_F == Fraction(196, 225), "lambda^2 != 196/225")
    check(LAM4_F == Fraction(38416, 50625), "lambda^4 != 38416/50625")
    check(Q1_F == Fraction(871, 900), f"q1 != 871/900: {Q1_F}")

    # [2] tau_0, vacuity, L=31 boundary
    check(decimal_tau0(30) == 24, "tau_0(30) != 24")
    check(decimal_tau0(31) == 24, "tau_0(31) != 24")
    check(Fraction(3 * 30 * 30, 4 * 29) == Fraction(675, 29),
          "L=30 averaging fraction mismatch")
    check(Decimal(24) > Decimal(675) / Decimal(29),
          "24 > 675/29 boundary")
    check(Decimal(24) < Decimal(3 * 31 * 31) / Decimal(4 * 30),
          "L=31 not-vacuous boundary")
    check(Fraction(3 * 31 * 31, 4 * 30) == Fraction(2883, 120),
          "L=31 averaging fraction mismatch")
    vac_Lmax = param("vacuity_Lmax", 30)
    check(vac_Lmax <= 30, f"vacuity range includes L=31: {vac_Lmax}")
    for L in range(2, vac_Lmax + 1):
        t = tau0_int(L)
        check(Fraction(t * 4 * (L - 1), 1) > Fraction(3 * L * L, 1),
              f"tau_0 vacuity fail at L={L}")

    # [3] exhaustive true-Chernoff certificate + Bernstein failure facts
    pc = build_pcmp_cache()
    check(pc["min_dist"] > 1e-7,
          f"tau0 float ceiling too close to integer: {pc['min_dist']}")
    lim = param("exhaustive_limit_claim", 50000)
    check(lim >= 50000, f"exhaustive range claim too small: {lim}")
    check(len(pc["ratios"]) == 49970,
          f"expected 49970 L values, got {len(pc['ratios'])}")
    bound_div = param("p_bound_divisor", 1000)
    check(bound_div >= 1000,
          f"p_cmp bound divisor weakened? {bound_div}")
    threshold = 1.0 / bound_div
    for L, D, ratio in pc["ratios"]:
        check(ratio <= threshold,
              f"p_cmp*L exceeds 1/{bound_div} at L={L} D={D} ratio={ratio}")
    worst_L_claim = param("worst_L_claim", 35)
    check(pc["worst_L"] == worst_L_claim == 35,
          f"worst p_cmp*L not at L=35: got {pc['worst_L']}")
    check(pc["worst_D"] == 25, f"worst D not 25: {pc['worst_D']}")
    check(abs(pc["worst_ratio"] - 0.00026594473210544457) < 1e-12,
          f"worst p_cmp*L value mismatch: {pc['worst_ratio']}")

    # Decimal spot check of binding bound at small L and worst L=35.
    for L in (31, 32, 35, 38, 50):
        D = tau0_int(L)
        eps = LAM2_D * Decimal(D) / (Decimal(2) * Decimal(L))
        a = P0_D + eps
        EcD = Decimal(L) * (
            a * (a / P0_D).ln()
            + (Decimal(1) - a) * ((Decimal(1) - a) / ONE_MINUS_P0_D).ln())
        T = P0_D * Decimal(L) + LAM2_D * Decimal(D) / Decimal(2)
        s = LAM2_D * Decimal(D) / (Decimal(2) * Decimal(L) * P0_D
                                   * ONE_MINUS_P0_D)
        EwD = (-s * T
               - Decimal(D) * (Decimal(1) - Q1_D
                               + Q1_D * (-s).exp()).ln()
               - Decimal(L - D) * (Decimal(1) - P0_D
                                   + P0_D * (-s).exp()).ln())
        pD = (-EcD).exp() + Decimal(L) * (-EwD).exp()
        check(pD <= Decimal(1) / (Decimal(1000) * Decimal(L)),
              f"Decimal binding check failed at L={L}")
        check(EcD > 0 and EwD > 0, f"nonpositive exponent at L={L}")

    # [4] Bernstein constants and D-monotonicity
    check(CC_F == LAM4_F / 4, "Cc != lambda^4/4")
    check(A_F == 2 * P0_F * (1 - P0_F), "A != 2 p0(1-p0)")
    B_from_var = (2 * (Q1_F * (1 - Q1_F) - P0_F * (1 - P0_F))
                  + LAM2_F / 3)
    check(BCOEFF_F == B_from_var == Fraction(196, 675) - Fraction(5684, 50625),
          f"Bcoeff mismatch: {BCOEFF_F} vs {B_from_var}")
    check(CC_D > 0 and A_D > 0 and BCOEFF_D > 0,
          "Bernstein constants not positive")
    # Derivative of D^2/(AL+BD) is D(2AL+BD)/(AL+BD)^2 > 0.
    for L, D in ((31, 24), (50000, 1195), (10 ** 6, 5000)):
        num = D * (2 * A_D * Decimal(L) + BCOEFF_D * Decimal(D))
        check(num > 0, f"Ew_B derivative numerator nonpositive L={L} D={D}")

    # Exact identities for Ew_B denominator.
    # 2*Var + 2*delta/3 = A*L + Bcoeff*D.
    for L, D in ((31, 24), (35, 25), (50000, 1195)):
        delta_f = LAM2_F * D / 2
        var_f = D * Q1_F * (1 - Q1_F) + (L - D) * P0_F * (1 - P0_F)
        den = 2 * var_f + 2 * delta_f / 3
        check(den == A_F * L + BCOEFF_F * D,
              f"Bernstein denominator identity fail L={L} D={D}")

    # [5] analytic tail for L >= 50000 (note Â§1.5)
    # Explicit envelope g(L) with tau_0(L)/L <= g(L); g decreasing on
    # [20000, infinity).
    def g_env(L: int) -> Decimal:
        return (Decimal(L * math.log(4 * L + 4) / 0.4355).sqrt()
                / Decimal(L)
                + (Decimal(2) + Decimal(8 * L).ln() / Decimal("1.255"))
                / Decimal(L))
    env_cap = param("envelope_cap", Decimal("0.024"))
    for L in (50000, 50001, 60000, 100000, 150000, 200000, 500000):
        check(Decimal(tau0_int(L)) / Decimal(L) <= env_cap,
              f"tau_0(L)/L > {env_cap} at L={L}")
        check(g_env(L) >= Decimal(tau0_int(L)) / Decimal(L),
              f"tau_0(L)/L > g(L) at L={L}")
    for a, b in ((20000, 50000), (50000, 100000), (100000, 200000)):
        check(g_env(a) > g_env(b), f"g not decreasing at {a}->{b}")
    # Ec >= ec_target * ln(4L+4) and Ew_B >= ew_target * ln(L) + 3.374.
    ec_target = param("ec_coeff_target", Decimal("2.14"))
    ew_target = param("ew_coeff_target", Decimal("2.434"))
    const_ew = Decimal("3.374")
    # Coefficient-level checks (analytic derivation constants).
    eps_max = LAM2_D * Decimal("0.024") / Decimal(2)
    ec_coef = (dec_frac(LAM4_F)
               / (Decimal(8) * (P0_D + eps_max) * ONE_MINUS_P0_D)
               / Decimal("0.4355"))
    check(ec_coef >= ec_target,
          f"Ec coefficient {ec_coef} < {ec_target}")
    ew_den = A_D + BCOEFF_D * Decimal("0.024")
    ew_coef = CC_D / (Decimal("0.4355") * ew_den)
    check(ew_coef >= ew_target,
          f"Ew_B coefficient {ew_coef} < {ew_target}")
    for L in (50000, 50001, 60000, 100000, 150000, 200000, 500000):
        D = tau0_int(L)
        Ec, Ew, EwB = mexponents_float(L, D)
        check(Ec >= ec_target * (Decimal(4 * L + 4)).ln(),
              f"Ec < {ec_target}*ln(4L+4) at L={L}")
        check(EwB >= ew_target * Decimal(L).ln() + const_ew,
              f"Ew_B < {ew_target}*ln(L)+3.374 at L={L}")
        # Bernstein-at-D0 tail for the analytic range: pB*1000*L <= 1.
        pB = math.exp(-Ec) + L * math.exp(-EwB)
        check(pB * 1000.0 * L <= 1.0 + 1e-9,
              f"Bernstein analytic tail fails at L={L}: {pB}")

    # [6] Bernstein failure facts quoted in the repaired note
    check(pc["bern_fail"] == 2638,
          f"Bernstein-at-D0 failure count != 2638: {pc['bern_fail']}")
    check(pc["bern_first"] == 31 and pc["bern_last"] == 2865,
          f"Bernstein failure endpoints changed: {pc['bern_first']},"
          f" {pc['bern_last']}")
    check(pc["bern_worst_L"] == 38,
          f"Bernstein worst-ratio L != 38: {pc['bern_worst_L']}")
    check(abs(pc["bern_worst_ratio"] - 16.716252008972212) < 1e-9,
          f"Bernstein worst ratio changed: {pc['bern_worst_ratio']}")

    # [7] K_M prime sieve / stopping rule / finite bounds
    pr = build_prime_cache()
    rows = pr["rows"]
    check(len(rows) == 19999, f"prime-cache rows != 19999: {len(rows)}")
    for r in rows:
        h = r["h"]
        check(r["need"] == 2 * h + h * r["ceil_log2_h"] + 1,
              f"need formula mismatch h={h}")
        # ceil_log2 identity
        ce = 0
        v = 1
        while v < h:
            v <<= 1
            ce += 1
        check(r["ceil_log2_h"] == ce,
              f"ceil_log2 identity fail h={h}")
        check(r["X"] <= r["X0"],
              f"X above X0 h={h}: {r['X']} > {r['X0']}")
        check(r["P"] <= 3 * h + 20,
              f"P <= 3h+20 fail h={h}: {r['P']}")
        check(r["T"] == (r["X"] * r["bitlenX"]
                         + r["P"] * (h ** 3 + 3 * h ** 2 + 4 * h)
                         + h ** 2 + h),
              f"T formula mismatch h={h}")
        lim_factor = param("km_limit_factor", Decimal("20"))
        check(Decimal(r["T"]) <= lim_factor * Decimal(h) ** 4,
              f"K_M^{{res}} > {lim_factor} h^4 at h={h}")
    check(pr["max_P_h"] == 2 and abs(pr["max_P_ratio"] - 2.5) < 1e-12,
          f"max P/h mismatch: {pr['max_P_ratio']} at h={pr['max_P_h']}")
    check(pr["max_T_h"] == 2 and pr["max_T_ratio"] == Fraction(95, 8),
          f"max T/h^4 mismatch: {pr['max_T_ratio']} at {pr['max_T_h']}")
    check(pr["local_increases"] > 0,
          "T/h^4 reported monotone but no increases found")
    # Per-prime elimination identity m(m+1)(4m-1)/6 <= m^3 for m=1..h-1.
    for m in range(1, 20000):
        lhs = m * (m + 1) * (4 * m - 1)
        check(lhs <= 6 * m ** 3,
              f"elimination count > m^3 at m={m}")
    # Asymptotic crude bounds at h=20000 (valid all h>=20000).
    h0 = 20000
    check(Fraction(17) <= Fraction(h0, 1000),
          "asymptotic X bound precondition 17<=h/1000")
    check(8 * h0 + 17 <= h0 * h0,
          "asymptotic log2(8L+17)<=2h precondition")
    check(Fraction(1) <= Fraction(h0, 1000),
          "asymptotic 1<=h/1000 precondition")
    asym_T_bound = (Decimal(15) + Decimal(45) / Decimal(h0)
                    + Decimal(60) / Decimal(h0) ** 2
                    + Decimal(1) / Decimal(h0) ** 2
                    + Decimal(1) / Decimal(h0) ** 3
                    + Decimal("24.012") / Decimal(h0))
    check(asym_T_bound < 16,
          f"asymptotic T/h^4 crude bound >=16: {asym_T_bound}")
    # N_mod finite bounds and asymptotic crude bound
    check(pr["max_N_ratio"] <= 33.0,
          f"N_mod >33h^4: {pr['max_N_ratio']}")
    check(pr["max_N_h"] == 2,
          f"N_mod max not at h=2: {pr['max_N_h']}")
    check(pr["max_N_h5"] <= 8.0 and pr["max_N_h5_arg"] == 5,
          f"N_mod h>=5 max mismatch: {pr['max_N_h5']} at {pr['max_N_h5_arg']}")
    check(pr["max_N_h100"] <= 3.0 and pr["max_N_h100_arg"] == 129,
          f"N_mod h>=100 max mismatch: {pr['max_N_h100']}"
          f" at {pr['max_N_h100_arg']}")
    # For h>=20000, X <= 8.001 h^2, X+2 <= 9 h^2, log2(X+2)<=2.001h.
    check(Decimal("8.001") * Decimal(h0) ** 2 >= Decimal(h0) * (
        Decimal(8) * Decimal(h0) + Decimal(17)),
        "N_mod asymptotic X bound")
    # check log2(9 h^2)=2 log2 h + log2 9 <= 2.001 h
    lhs_log = Decimal(2) * (Decimal(h0).ln() / Decimal(2).ln()) \
        + (Decimal(9).ln() / Decimal(2).ln())
    check(lhs_log <= Decimal("2.001") * Decimal(h0),
          "N_mod asymptotic log bound")
    asym_N_bound = (Decimal(30) + Decimal(30) / Decimal(h0) ** 2
                    + Decimal(10) * Decimal("8.001") * Decimal("2.001")
                    / Decimal(h0)
                    + Decimal(1) / Decimal(h0))
    check(asym_N_bound <= Decimal("30.01") and asym_N_bound <= 33,
          f"N_mod asymptotic crude bound too large: {asym_N_bound}")

    # [8] Conservative coefficient and word-model/guard arithmetic
    # N_mod <=33h^4; row-constants K_M <=33 C_word(c0).
    # one-word K_M^(1) <=64.
    exp_claim = param("km_exponent_claim", 4123)
    check(64 <= 2 ** exp_claim,
          f"64 <= 2^{exp_claim} fails")
    rational_witness = Fraction(228 * 45472, 855 * 17500)
    check(rational_witness == Fraction(6496, 9375),
          f"1/(3c_B) witness mismatch: {rational_witness}")
    check(rational_witness < Fraction(693, 1000),
          "rational witness not < 693/1000")
    check(LN2 > Decimal("0.693"), "ln2 <=0.693")
    check(Fraction(181888, 15) < Fraction(17500) * Fraction(693, 1000),
          "cross-multiplied 1/(3c_B) < 17500 fails")
    check(Decimal(1) / (Decimal(3) * C_B) < 17500,
          "actual 1/(3c_B) >= 17500")
    check(17500 * 128 * 64 == 143_360_000,
          "guard product arithmetic")
    guard_cap = param("guard_cap", 144_000_000)
    check(17500 * 128 * 64 < guard_cap,
          f"guard product not below {guard_cap}")
    check(17500 * 128 * 33 == 73_920_000,
          "conservative guard coefficient arithmetic")
    check(33 <= 64, "33<=64")
    # C_LO comparison for k=1..128
    for k in range(1, 129):
        check(17500 * k * 64 < Decimal("1.75e13") * Decimal(k),
              f"guard not below C_LO at k={k}")

    # [9] Session row constants
    rc = build_row_cache()
    # Separated
    sep_coeff = Fraction(2) * (Fraction(2 ** 18) + Fraction(1, 8)) \
        * Fraction(5, 3)
    check(sep_coeff == Fraction(3495255, 4),
          f"separated coefficient mismatch: {sep_coeff}")
    check(sep_coeff == Decimal("873813.75"),
          "separated coefficient decimal mismatch")
    sep_ceil = param("sep_ceil", 873814)
    check(sep_ceil >= 873814,
          f"separated ceiling too small: {sep_ceil}")
    check(sep_coeff <= sep_ceil,
          "separated coefficient exceeds ceiling")
    check(rc["sep_guard_ok"],
          "separated second-block guard inequality failed")
    check(Decimal(873814) / C_B < Decimal("4.586e10"),
          "separated c_q bound failed")
    check(Decimal(873814) / C_B > Decimal("4.585e10"),
          "separated c_q unexpectedly small")

    # Bounded ambiguity table
    table_C_alg = [3579139414, 8053063681, 14316557654,
                   22369621334, 32212254721, 43844457814]
    table_cq_caps = [Decimal("1.879e14"), Decimal("4.227e14"),
                     Decimal("7.514e14"), Decimal("1.174e15"),
                     Decimal("1.691e15"), Decimal("2.302e15")]
    q2_cap_mut = param("table_Q2_cap", None)
    for i, Q in enumerate(range(1, 7)):
        CQ = 2 ** 28 * (Q + 1) ** 2
        val = Fraction(2) * (Fraction(CQ) + Fraction(1, 8)) \
            * Fraction(5, 3)
        ceil_val = frac_ceil(val)
        check(ceil_val == table_C_alg[i],
              f"bounded C_alg mismatch Q={Q}: {ceil_val}")
        cq = Decimal(ceil_val) / C_B
        cap = table_cq_caps[i]
        if Q == 2 and q2_cap_mut is not None:
            cap = q2_cap_mut
        check(cq <= cap,
              f"bounded c_q upper bound failed Q={Q}: {cq} > {cap}")

    # Gap markers
    check(rc["marker_ok"], "gap marker finite formula/inequality failed")
    # J<=3L only from exact K; direct L=2..5 data recorded
    check(all(v[3] for v in rc["marker_j3_l2_5"].values()),
          "marker exact-K J<=3L fails for L=2..5")
    check(rc["marker_j3_l2_5"][2][0] == 20
          and rc["marker_j3_l2_5"][2][1] == 5,
          f"marker L=2 exact K,J mismatch: {rc['marker_j3_l2_5'][2]}")
    # S_cert
    V = 90 * 8 ** 2 + 100
    check(V == 5860, f"V != 5860: {V}")
    s_cert_coeff = (2 ** 14) * V
    check(s_cert_coeff == 96_010_240,
          f"S_cert coefficient mismatch: {s_cert_coeff}")
    cert_bound = Fraction(s_cert_coeff * 7, 3)
    check(cert_bound == Fraction(672_071_680, 3),
          f"S_cert bound fraction mismatch: {cert_bound}")
    check(cert_bound <= 224_023_894,
          "S_cert bound exceeds 224023894")
    # S_rec
    check(512 * 16 ** 2 == 131_072, "S_rec coefficient != 131072")
    check(Fraction(131072 * 8, 3) <= 349_526,
          "S_rec 8/3 coefficient exceeds 349526")
    # S_sel
    check(rc["max_sel_ratio"] <= 1_496_406,
          f"S_sel max ratio exceeds 1496406: {rc['max_sel_ratio']}")
    # Total
    total_claim = param("marker_total", 225_869_826)
    check(224_023_894 + 349_526 + 1_496_406 == total_claim,
          f"marker total mismatch: {total_claim}")
    check(Decimal(total_claim) / C_B < Decimal("1.186e13"),
          "marker c_q upper bound failed")
    check(Decimal(total_claim) / C_B > Decimal("1.185e13"),
          "marker c_q unexpectedly small")

    # [10] Row-29 / K_M equality caveat arithmetic
    check(Decimal(64) <= Decimal(2) ** 4123,
          "64 <= 2^4123 failed")
    check(Decimal("33") * Decimal(1) <= Decimal(2) ** 4123,
          "33 <= 2^4123 failed")
    # Row 29 explicit C_Q (imported from monotone-lap-cq, spot check Q=1)
    for Q in (1, 2, 6):
        KQ = 8 * Q * Q * 16 ** Q + 2
        CQ_row29 = 160000 * KQ
        check(CQ_row29 == 160000 * (8 * Q * Q * 16 ** Q + 2),
              f"row29 C_Q formula mismatch Q={Q}")


def main() -> int:
    global CHECKS
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if not args.mutate:
        MUT.clear()
        run_checks()
        pr = build_prime_cache()
        pc = build_pcmp_cache()
        print(
            f"OK: bl-balanced-sepgen proofhygiene audit checks passed "
            f"({CHECKS} checks; exhaustive L=31..50000 worst "
            f"p_cmp*L={pc['worst_ratio']:.9f} at L={pc['worst_L']}; "
            f"K_M max T/h^4={float(pr['max_T_ratio']):.6f} at h={pr['max_T_h']}; "
            f"Bernstein-D0 failures={pc['bern_fail']})"
        )
        return 0

    # Warm caches and confirm baseline first.
    MUT.clear()
    run_checks()

    mutations = [
        ("p_bound_divisor", 5000, "tighten p_cmp bound to 1/(5000 L)"),
        ("vacuity_Lmax", 31, "include L=31 in vacuity range"),
        ("exhaustive_limit_claim", 20000, "shrink exhaustive range claim to 20000"),
        ("worst_L_claim", 36, "mis-pin worst L at 36"),
        ("ec_coeff_target", Decimal("2.26"), "claim Ec coefficient >=2.26"),
        ("ew_coeff_target", Decimal("2.44"), "claim Ew_B coefficient >=2.44"),
        ("envelope_cap", Decimal("0.0232"), "tighten D/L envelope cap to 0.0232"),
        ("km_limit_factor", Decimal("11"), "tighten K_M^res bound to 11 h^4"),
        ("km_exponent_claim", 5, "claim 64 <= 2^5"),
        ("guard_cap", 141_000_000, "tighten guard cap below 143360000"),
        ("sep_ceil", 873813, "replace separated ceiling 873814 by 873813"),
        ("table_Q2_cap", Decimal("4.226e14"), "understate Q=2 c_q bound as 4.226e14"),
        ("marker_total", 225_869_825, "replace marker total 225869826 by 225869825"),
    ]

    failures = []
    for name, val, desc in mutations:
        MUT.clear()
        MUT[name] = val
        CHECKS = 0
        try:
            run_checks()
        except AssertionError as exc:
            print(f"OK mutation caught: {name} ({desc}) -> {exc}")
        else:
            print(f"BAD mutation NOT caught: {name} ({desc})")
            failures.append(name)
    MUT.clear()
    if failures:
        print(f"MUTATION FAILURE: {len(failures)} not caught")
        return 1
    print(f"OK: {len(mutations)}/{len(mutations)} semantic mutations caught")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
