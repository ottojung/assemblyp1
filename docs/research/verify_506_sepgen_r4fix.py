#!/usr/bin/env python3
"""Finite/exhaustive checks for docs/research/sepgen-r4fix-506.md (R-SEPG-4 fix).

Scope: #506 milestone 2, epsilon=1/20 only.  Standard library only.

Checks:
  [A] Exhaustive "max at D0": for L=31..2000, p_cmp(L,D) <= p_cmp(L,tau_0(L))
      for every D with tau_0(L) <= D <= L.
  [B] Boundary values for L=31..50000: p_cmp(L,L) <= 1/(1000 L) (large-D region).
  [C] Analytic ingredients: F'(u)>0 on [0,u0] (initial decrease);
      D0/L <= u0 for L>=31; L*exp(-Ew(L,L)) <= 1/(2000 L) for L>=50000 (sampled);
      and p_cmp(L,D0) <= 1/(1000 L) for L=31..50000 (binding value).
  [D] Small-L vacuity: tau_0(L) > 3L^2/(4(L-1)) for L <= 30.

--mutate flips one ingredient and expects a failure.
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
U0 = 0.8639675295472267  # root where F'(u)=0 (argmax of Ew(u))


def kl_bernoulli(a: float, p: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - p)
    if a >= 1.0:
        return -math.log(p)
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def p_cmp_true(L: int, D: int):
    eps = LAM2 * D / (2.0 * L)
    a_c = P0 + eps
    Ec = L * kl_bernoulli(a_c, P0)
    s = LAM2 * D / (2.0 * L * VAR0)
    T = L * P0 + 0.5 * LAM2 * D
    Ew = (-s * T
          - D * math.log(1.0 - Q1 + Q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - P0 + P0 * math.exp(-s)))
    return Ec, Ew, math.exp(-Ec) + L * math.exp(-Ew)


def F_of(u: float) -> float:
    s = (LAM2 / (2.0 * VAR0)) * u
    t = P0 + LAM2 * u / 2.0
    return -s * t - u * math.log(1.0 - Q1 + Q1 * math.exp(-s)) - (1.0 - u) * math.log(1.0 - P0 + P0 * math.exp(-s))


def check_max_at_D0():
    limit = 2000
    for L in range(31, limit + 1):
        D0 = tau_0(L)
        Ec0, Ew0, p0 = p_cmp_true(L, D0)
        if MUTATION == 'max_at_d0':
            p0 = p0 / 2.0
        for D in range(D0, L + 1):
            Ec, Ew, p = p_cmp_true(L, D)
            require(p <= p0 + 1e-15, f"p > p0 at L={L} D={D}: {p} > {p0}")
    count()
    return limit


def check_boundary_values():
    for L in range(31, 50001):
        Ec, Ew, p = p_cmp_true(L, L)
        require(p <= 1.0 / (1000.0 * L) + 1e-18,
                f"boundary p(L,L) L={L} p={p}")
    # binding value at D0
    binding_factor = 1000.0
    if MUTATION == 'binding_tight':
        binding_factor = 5000.0
    for L in range(31, 50001):
        Ec, Ew, p = p_cmp_true(L, tau_0(L))
        require(p <= 1.0 / (binding_factor * L) + 1e-18,
                f"binding p(D0) L={L} p={p}")
    count()


def check_analytic_ingredients():
    h = 1e-6
    u0_eff = 0.5 if MUTATION == 'u0_small' else U0
    for i in range(0, int(u0_eff * 1000) + 1):
        u = i / 1000.0
        if u + h > 1.0:
            break
        if u - h < 0:
            dF = (F_of(u + h) - F_of(u)) / h
        else:
            dF = (F_of(u + h) - F_of(u - h)) / (2 * h)
        require(dF >= -1e-7, f"F' negative at u={u}: {dF}")
    for L in list(range(31, 101)) + [500, 1000, 5000, 10000, 50000, 100000, 1000000]:
        D0 = tau_0(L)
        ratio = D0 / L
        require(ratio <= u0_eff + 1e-12, f"D0/L > U0 at L={L}: {ratio}")
    for L in [50000, 100000, 1000000]:
        Ec, Ew, p = p_cmp_true(L, L)
        term = L * math.exp(-Ew)
        require(term <= 1.0 / (2000.0 * L), f"L*exp(-Ew(L,L)) half-budget L={L}: {term}")
    count()


def check_small_L_vacuous():
    factor = 1
    if MUTATION == 'vacuity_tight':
        factor = 2
    for L in range(2, 31):
        t = tau_0(L)
        packing = 3 * L * L / (4 * (L - 1))
        require(t > factor * packing, f"tau_0(L) > {factor}*3L^2/(4(L-1)) vacuous for L={L}: {t} vs {packing}")
    if MUTATION != 'vacuity_tight':
        require(tau_0(30) == 24 and 3 * 30 * 30 / (4 * 29) < 24, "L=30 vacuous boundary")
        require(tau_0(31) == 24 and 3 * 31 * 31 / (4 * 30) > 24, "L=31 not vacuous by this bound")


def run():
    check_small_L_vacuous()
    limit_max = check_max_at_D0()
    check_boundary_values()
    check_analytic_ingredients()
    print(
        f"OK sepgen-r4fix: {CHECKS} checks; max-at-D0 L=31..{limit_max}; "
        f"boundary L<=50000; analytic ingredients; vacuous L<=30."
    )


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        mutations = [
            "max_at_d0",
            "binding_tight",
            "u0_small",
            "vacuity_tight",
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
        print(f"OK sepgen-r4fix mutate: {failed}/{len(mutations)} caught")
        raise SystemExit(0)
    run()
