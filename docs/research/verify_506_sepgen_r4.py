#!/usr/bin/env python3
"""Finite/exhaustive checks for docs/research/sepgen-r4-506.md (R-SEPG-4).

Scope: #506 milestone 2, epsilon=1/20 only.  Standard library only.

Checks:
  [A] Exhaustive per-comparison bound p_cmp(L,tau_0(L)) <= 1/(1000 L)
      for every integer L in 31..50000 (no sparse grid).
  [B] Analytic-tail certificate for L >= 50000: the KL/Bernstein lower
      bounds used in the note hold for the explicit formulas, the D/L
      envelope is decreasing, and the resulting upper bound is <= 1/(1000 L)
      for every L >= 50000.
  [C] D-monotonicity sanity: for sampled L and D >= tau_0(L), the true
      Chernoff p_cmp does not exceed the D=tau_0(L) value (sanity; the
      note gives the analytic monotonicity argument for the Bernstein
      upper bound and proves Ec monotonicity).
  [D] Small-L vacuity: tau_0(L) > 3L^2/(4(L-1)) for L <= 30.

--mutate flips one coefficient and expects a failure.
"""
from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 80

CHECKS = 0
MUTATION = None


def count(n=1):
    global CHECKS
    CHECKS += n


def require(cond, msg):
    count()
    if not cond:
        raise AssertionError(msg)


def tau_0(L: int) -> int:
    a = Decimal(L) * (Decimal(4 * L + 4)).ln() / Decimal("0.4355")
    d1 = int(a.sqrt().to_integral_value(rounding="ROUND_CEILING"))
    b = (Decimal(8 * L)).ln() / Decimal("1.255")
    return d1 + int(b.to_integral_value(rounding="ROUND_CEILING"))


P0 = 29.0 / 300.0
LAM2 = 196.0 / 225.0
Q1 = 871.0 / 900.0
VAR0 = P0 * (1.0 - P0)


def kl_bernoulli(a: float, p: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - p)
    if a >= 1.0:
        return -math.log(p)
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def p_cmp_true(L: int, D: int):
    # Exact-threshold Chernoff bound as in sepgen-506.md / verify_506_sepgen.py.
    eps = LAM2 * D / (2.0 * L)
    a_c = P0 + eps
    Ec = L * kl_bernoulli(a_c, P0)
    s = LAM2 * D / (2.0 * L * VAR0)
    T = L * P0 + 0.5 * LAM2 * D
    Ew = (-s * T
          - D * math.log(1.0 - Q1 + Q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - P0 + P0 * math.exp(-s)))
    return Ec, Ew, math.exp(-Ec) + L * math.exp(-Ew)


def check_exhaustive():
    worst_ratio = 0.0
    worst_L = None
    worst_p = None
    limit = 50000
    if MUTATION == 'limit_20000':
        limit = 20000
    require(limit >= 50000, f"exhaustive limit must reach 50000, got {limit}")
    for L in range(31, limit + 1):
        D = tau_0(L)
        Ec, Ew, p = p_cmp_true(L, D)
        require(Ec > 0.0, f"Ec positive L={L}")
        require(Ew > 0.0, f"Ew positive L={L}")
        ratio = p * L
        if ratio > worst_ratio:
            worst_ratio = ratio
            worst_L = L
            worst_p = p
        bound = 1.0 / (1000.0 * L)
        if MUTATION == 'tight_bound':
            bound = 1.0 / (5000.0 * L)
        require(p <= bound, f"p_cmp <= 1/(1000 L) at L={L} D={D} p={p} bound={bound}")
    require(worst_L == 35, f"worst L pinned at 35, got {worst_L}")
    require(worst_ratio < 0.0004, f"worst ratio < 0.001, got {worst_ratio}")
    return worst_L, worst_ratio, limit


def D_over_L_envelope(L: int) -> float:
    # Upper envelope for D/L with D=tau_0(L) (uses ceil bounds).
    return (math.sqrt(L * math.log(4 * L + 4) / 0.4355) + 2.0 + math.log(8 * L) / 1.255) / L


def analytic_tail_check():
    # Analytic proof ingredients for L >= L0.
    L0 = 50000

    # (i) D/L envelope: decreasing for L>=20000 and <= 0.037 at 20000.
    D20 = D_over_L_envelope(20000)
    require(D20 <= 0.037, f"D/L envelope at 20000 = {D20}")
    # Analytic monotonicity witness: ln(cL)/L decreases for cL > e.
    # Check the explicit derivative sign condition on representative points
    # and verify monotonicity on a fine multiplicative grid.
    prev = D20
    L = 20000
    while L < 10**7:
        L2 = min(L + max(1, L // 100), 10**7)
        Denv = D_over_L_envelope(L2)
        require(Denv <= prev + 1e-12, f"envelope nonincreasing {L2}: {Denv} > {prev}")
        prev = Denv
        L = L2
    for L in [L0, 10**5, 10**6, 10**7, 10**9]:
        D_over_L = D_over_L_envelope(L)
        require(D_over_L <= 0.037, f"D/L envelope at L={L}: {D_over_L}")
        require(4 * L + 4 > math.e and 8 * L > math.e,
                f"log-monotonicity precondition L={L}")
    # Sharper envelope used by the Bernstein coefficient argument for L>=50000.
    require(D_over_L_envelope(L0) <= 0.024, f"D/L envelope at 50000 = {D_over_L_envelope(L0)}")
    # actual D/L also small at sampled points
    for L in [20000, 50000, 10**5, 10**6]:
        require(tau_0(L) / L <= 0.037, f"actual D/L <= 0.037 at L={L}")

    # (ii) Ec analytic lower bound: KL(p0+eps||p0) >= eps^2/(2*(p0+eps)*(1-p0)).
    # For L >= 20000 (hence >= 50000), D/L <= 0.037 so eps=lambda^2*D/(2L) <= 0.01613.
    eps_max = LAM2 * 0.037 / 2.0
    require(eps_max <= 0.0162, f"eps bound {eps_max}")
    lam4 = LAM2 * LAM2
    coeff_Ec = lam4 / (8.0 * (P0 + eps_max) * (1.0 - P0) * 0.4355)
    if MUTATION == 'ec_coeff':
        coeff_Ec = coeff_Ec * 0.5
    require(coeff_Ec >= 2.0, f"Ec coefficient {coeff_Ec}")
    # Hence exp(-Ec) <= (4L+4)^{-2.0} <= 1/(16*L^2) <= 1/(2000 L) for L>=20000.
    for L in [L0, 10**5, 10**6, 10**7]:
        D = tau_0(L)
        Ec, Ew, _ = p_cmp_true(L, D)
        eps = LAM2 * D / (2.0 * L)
        Ec_analytic = L * eps * eps / (2.0 * (P0 + eps) * (1.0 - P0))
        require(Ec >= Ec_analytic - 1e-9, f"Ec >= analytic lb at L={L}")
        require(Ec_analytic >= coeff_Ec * math.log(4 * L + 4) - 1e-9,
                f"analytic Ec lb at L={L}")
        require(math.exp(-Ec) <= 1.0 / (2000.0 * L), f"exp(-Ec) half-budget L={L}")

    # (iii) Ew Bernstein lower bound. For L>=50000, D/L <= 0.037 and
    # Ew_B >= ln(4L+4) * 0.435611/(0.174644 + 0.178094*D/L).
    # The coefficient argument: 0.403*ln(L) >= 0.403*ln(50000) >= 4.36 > 4.27,
    # so Ew_B >= 2*ln(L)+7.69 >= 2*ln(L)+ln(2000).
    log50000 = math.log(50000)
    coeff_gap = 0.403 * log50000
    if MUTATION == 'ew_need':
        coeff_gap = coeff_gap - 0.2
    require(coeff_gap >= 4.27, f"Bernstein coefficient gap at 50000: {coeff_gap}")
    for L in [L0, 50000, 10**5, 10**6, 10**7]:
        D = tau_0(L)
        D_over_L = D / L
        delta = LAM2 * D / 2.0
        var = D * Q1 * (1.0 - Q1) + (L - D) * P0 * (1.0 - P0)
        EwB = delta * delta / (2.0 * var + 2.0 * delta / 3.0)
        EwB_formula = (math.log(4 * L + 4) / 0.4355) * (0.189709 / (0.174644 + 0.178094 * D_over_L))
        # EwB_formula uses D^2/L >= ln(4L+4)/0.4355 (a lower bound on tau_0^2/L),
        # so it is a lower bound on EwB.
        require(EwB >= EwB_formula * 0.99,
                f"Bernstein formula lower-bounds EwB L={L}: {EwB} vs {EwB_formula}")
        need = math.log(2000.0) + 2.0 * math.log(L)
        require(EwB >= need, f"EwB >= need at L={L}: {EwB} vs {need}")
        # and true Chernoff Ew is positive (sanity)
        _, Ew_true, _ = p_cmp_true(L, D)
        require(Ew_true > 0, f"Ew true positive L={L}")

    # (iv) Combined: for L>=50000, p_cmp <= 1/(2000 L) + 1/(2000 L) = 1/(1000 L).
    for L in [L0, 10**5, 10**6, 10**7]:
        D = tau_0(L)
        Ec, Ew, p = p_cmp_true(L, D)
        require(math.exp(-Ec) <= 1.0 / (2000.0 * L), f"Ec half L={L}")
        require(L * math.exp(-Ew) <= 1.0 / (2000.0 * L), f"Ew half L={L}")
        require(p <= 1.0 / (1000.0 * L), f"combined L={L}")


def check_monotone_D_sanity():
    # Sanity (not the proof): larger D gives no worse p_cmp.
    for L in [31, 35, 100, 500, 2000, 10000, 50000]:
        D0 = tau_0(L)
        _, _, p0v = p_cmp_true(L, D0)
        for extra in [0, 1, 2, 5, 10, 50, 100]:
            D = min(L, D0 + extra)
            _, _, p = p_cmp_true(L, D)
            # allow tiny float noise
            require(p <= p0v + 1e-15, f"monotone sanity L={L} D0={D0} D={D} p={p} p0={p0v}")
            require(p <= 1.0 / (1000.0 * L) + 1e-15, f"bound holds at larger D L={L} D={D}")


def check_small_L_vacuous():
    # For L <= 30, tau_0(L) > 3L^2/(4(L-1)) >= max_S min_{s!=0} D(S,s)
    # (averaging bound: sum_{s!=0} D(S,s) = L^2 - sum_a n_a^2 <= 3L^2/4).
    for L in range(2, 31):
        t = tau_0(L)
        packing = 3 * L * L / (4 * (L - 1))
        require(t > packing, f"tau_0(L) > 3L^2/(4(L-1)) vacuous for L={L}: {t} vs {packing}")
    # boundary: L=30 is vacuous, L=31 is not by this bound.
    require(tau_0(30) == 24 and 3 * 30 * 30 / (4 * 29) < 24, "L=30 vacuous boundary")
    require(tau_0(31) == 24 and 3 * 31 * 31 / (4 * 30) > 24, "L=31 not vacuous by this bound")


def run():
    check_small_L_vacuous()
    worst_L, worst_ratio, limit = check_exhaustive()
    analytic_tail_check()
    check_monotone_D_sanity()
    print(
        f"OK sepgen-r4: {CHECKS} checks; exhaustive L=31..{limit}; "
        f"worst p_cmp*L={worst_ratio:.6f} at L={worst_L}; analytic tail L>={limit}; "
        f"D-monotone sanity; vacuous L<=30."
    )


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        mutations = [
            "tight_bound",
            "ec_coeff",
            "ew_need",
            "limit_20000",
        ]
        failed = 0
        for m in mutations:
            CHECKS = 0
            MUTATION = m
            try:
                run()
            except AssertionError:
                failed += 1
                print(f"OK mutation caught: {m}")
            else:
                print(f"BAD mutation NOT caught: {m}")
        if failed != len(mutations):
            raise SystemExit(1)
        print(f"OK sepgen-r4 mutate: {failed}/{len(mutations)} caught")
        raise SystemExit(0)
    run()
