#!/usr/bin/env python3
"""Explicit-constant verification for the sepgen per-comparison bound (R-SEPG-4).

Scope: #506 milestone 2, epsilon = 1/20 only.  Standard library only.
"""
from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 80

CHECKS = 0
MUTATION = None


def count(n: int = 1) -> None:
    global CHECKS
    CHECKS += n


def require(cond: bool, msg: str) -> None:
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


def kl_bernoulli(a: float, p: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - p)
    if a >= 1.0:
        return -math.log(p)
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def p_cmp_true(L: int, D: int) -> tuple[float, float, float]:
    eps = LAM2 * D / (2.0 * L)
    a_c = P0 + eps
    Ec = L * kl_bernoulli(a_c, P0)
    s = LAM2 * D / (2.0 * L * P0 * (1.0 - P0))
    T = L * P0 + 0.5 * LAM2 * D
    Ew = (-s * T
          - D * math.log(1.0 - Q1 + Q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - P0 + P0 * math.exp(-s)))
    return Ec, Ew, math.exp(-Ec) + L * math.exp(-Ew)


def check_constants() -> None:
    require(abs(LAM2 - (14.0 / 15.0) ** 2) < 1e-15, "lambda^2 = (14/15)^2")
    require(abs(Q1 - (P0 + LAM2)) < 1e-15, "q1 = p0 + lambda^2")
    require(abs(P0 - 29.0 / 300.0) < 1e-15, "p0 = 29/300")
    require(tau_0(30) == 24, "tau_0(30) = 24")
    require(tau_0(31) == 24, "tau_0(31) = 24")
    require(tau_0(35) == 25, "tau_0(35) = 25")


def check_vacuity() -> None:
    for L in range(2, 31):
        t = tau_0(L)
        packing = 3.0 * L * L / (4.0 * (L - 1))
        require(t > packing, f"vacuous L={L}: tau_0={t} packing={packing}")


def check_finite() -> tuple[int, float, int]:
    limit = 50000
    if MUTATION == "limit_20000":
        limit = 20000
    require(limit >= 50000, f"exhaustive limit must reach 50000, got {limit}")

    worst_ratio = 0.0
    worst_L = 31
    for L in range(31, limit + 1):
        D = tau_0(L)
        Ec, Ew, p = p_cmp_true(L, D)
        require(Ec > 0.0, f"Ec positive L={L}")
        require(Ew > 0.0, f"Ew positive L={L}")
        bound = 1.0 / (1000.0 * L)
        if MUTATION == "tight_bound":
            bound = 1.0 / (5000.0 * L)
        require(p <= bound, f"p_cmp <= 1/(1000 L) at L={L} D={D} p={p}")
        ratio = p * L
        if ratio > worst_ratio:
            worst_ratio = ratio
            worst_L = L
    require(worst_L == 35, f"worst L pinned at 35, got {worst_L}")
    require(worst_ratio < 0.0004, f"worst ratio < 0.0004, got {worst_ratio}")
    return worst_L, worst_ratio, limit


def D_over_L_envelope(L: int) -> float:
    return (math.sqrt(L * math.log(4 * L + 4) / 0.4355) + 2.0 + math.log(8 * L) / 1.255) / L


def check_analytic() -> None:
    L0 = 50000
    require(D_over_L_envelope(20000) <= 0.037, "D/L envelope at 20000")
    require(D_over_L_envelope(L0) <= 0.024, "D/L envelope at 50000")
    prev = D_over_L_envelope(20000)
    L = 20000
    while L < 10**7:
        L2 = min(L + max(1, L // 100), 10**7)
        cur = D_over_L_envelope(L2)
        require(cur <= prev + 1e-12, f"envelope nonincreasing at {L2}")
        prev = cur
        L = L2

    eps_max = LAM2 * 0.037 / 2.0
    require(eps_max <= 0.0162, f"eps bound {eps_max}")
    lam4 = LAM2 * LAM2
    coeff_Ec = lam4 / (8.0 * (P0 + eps_max) * (1.0 - P0) * 0.4355)
    if MUTATION == "ec_coeff":
        coeff_Ec *= 0.5
    require(coeff_Ec >= 2.0, f"Ec coefficient {coeff_Ec}")

    coeff_gap = 0.403 * math.log(50000)
    if MUTATION == "ew_need":
        coeff_gap -= 0.2
    require(coeff_gap >= 4.27, f"Bernstein coefficient gap {coeff_gap}")

    for L in [L0, 10**5, 10**6, 10**7]:
        D = tau_0(L)
        delta = LAM2 * D / 2.0
        var = D * Q1 * (1.0 - Q1) + (L - D) * P0 * (1.0 - P0)
        EwB = delta * delta / (2.0 * var + 2.0 * delta / 3.0)
        need = math.log(2000.0) + 2.0 * math.log(L)
        require(EwB >= need, f"EwB >= need at L={L}: {EwB} vs {need}")
        Ec, Ew, p = p_cmp_true(L, D)
        require(math.exp(-Ec) <= 1.0 / (2000.0 * L), f"Ec half-budget L={L}")
        require(L * math.exp(-Ew) <= 1.0 / (2000.0 * L), f"Ew half-budget L={L}")
        require(p <= 1.0 / (1000.0 * L), f"combined bound L={L}")


def run() -> None:
    check_constants()
    check_vacuity()
    worst_L, worst_ratio, limit = check_finite()
    check_analytic()
    print(
        f"OK sepgen-bound: {CHECKS} checks; constants; vacuous L<=30; "
        f"exhaustive L=31..{limit}; worst p_cmp*L={worst_ratio:.6f} at L={worst_L}; "
        f"analytic tail L>={limit}."
    )


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        mutations = ["tight_bound", "ec_coeff", "ew_need", "limit_20000"]
        failed = 0
        for m in mutations:
            global CHECKS, MUTATION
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
            return 1
        print(f"OK sepgen-bound mutate: {failed}/{len(mutations)} caught")
        return 0
    run()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
