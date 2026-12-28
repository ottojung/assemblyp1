#!/usr/bin/env python3
"""Finite/exhaustive + analytic checks for docs/research/sepgen-r4close-506.md (R-SEPG-4 close).

Scope: #506 milestone 2, epsilon=1/20 only.  Standard library only.

Checks:
  [A] Exhaustive "max at D0" for L=31..2000: p_cmp(L,D) <= p_cmp(L,tau_0(L))
      for every D with tau_0(L) <= D <= L.
  [B] B(L) <= p_cmp(L,tau_0(L)) for L=31..50000, where
      B(L) = exp(-Ec(L,u0*L)) + L*exp(-Ew(L,L)) (large-D-region upper bound).
  [C] Binding value p_cmp(L,tau_0(L)) <= 1/(1000 L) for L=31..50000.
  [D] Analytic ingredients (high precision):
        (i)   c1*L >= 3*ln(L)+ln(2) and c2*L >= 4*ln(L)+ln(2) for L>=31,
              where c1=KL(p0+lambda^2*u0/2||p0), c2=F(1); hence B(L) <= L^-3.
        (ii)  D0/L <= u0 for L>=31 (sampled).
        (iii) F'(u) >= 0 on [0,u0] (grid).
        (iv)  Ec(tau_0(L)) <= 3*ln(L) for L>=50000 (sampled high precision),
              hence L^-3 <= exp(-Ec(tau_0(L))).
        (v)   D0^2/L <= ln(4L+4)/0.4355 + 1 for L>=50000 (sampled).
  [E] Small-L vacuity: tau_0(L) > 3L^2/(4(L-1)) for L <= 30.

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
U0 = 0.8639675295472267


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

def Fp_of(u: float) -> float:
    """Analytic derivative of F (w.r.t. u)."""
    s = (LAM2 / (2.0 * VAR0)) * u
    A = 1.0 - Q1 + Q1 * math.exp(-s)
    B = 1.0 - P0 + P0 * math.exp(-s)
    return math.log(B / A) + (LAM2 / (2.0 * VAR0)) * (-(P0 + LAM2 * u)
            + u * Q1 * math.exp(-s) / A
            + (1.0 - u) * P0 * math.exp(-s) / B)


def check_max_at_D0():
    limit = 2000
    for L in range(31, limit + 1):
        D0 = tau_0(L)
        Ec0, Ew0, p0 = p_cmp_true(L, D0)
        if MUTATION == "max_at_d0":
            p0 = p0 / 2.0
        for D in range(D0, L + 1):
            Ec, Ew, p = p_cmp_true(L, D)
            require(p <= p0 + 1e-15, f"p > p0 at L={L} D={D}: {p} > {p0}")
    count()
    return limit


def check_B_le_p0():
    binding_factor = 1000.0
    for L in range(31, 50001):
        D0 = tau_0(L)
        Ec0, Ew0, p0v = p_cmp_true(L, D0)
        # B(L)
        Ec_u = L * kl_bernoulli(P0 + LAM2 * (U0 * L) / (2.0 * L), P0)
        Ew_L = p_cmp_true(L, L)[1]
        B = math.exp(-Ec_u) + L * math.exp(-Ew_L)
        if MUTATION == "b_le_p0":
            B = B * 10.0
        require(B <= p0v + 1e-18, f"B > p0 at L={L}: {B} > {p0v}")
    # binding p0 <= 1/(1000 L)
    bf = 1000.0
    if MUTATION == "binding_tight":
        bf = 5000.0
    for L in range(31, 50001):
        Ec, Ew, p = p_cmp_true(L, tau_0(L))
        require(p <= 1.0 / (bf * L) + 1e-18,
                f"binding p(D0) L={L} p={p}")
    count()


def check_analytic_ingredients():
    # (i) c1, c2 high precision
    getcontext().prec = 80
    P0d = Decimal(29) / Decimal(300)
    LAM2d = Decimal(196) / Decimal(225)
    Q1d = Decimal(871) / Decimal(900)
    VAR0d = P0d * (Decimal(1) - P0d)
    U0d = Decimal(str(U0))
    eps1 = LAM2d * U0d / Decimal(2)
    a1 = P0d + eps1

    def KL(a, p):
        return a * (a / p).ln() + (Decimal(1) - a) * ((Decimal(1) - a) / (Decimal(1) - p)).ln()

    c1 = KL(a1, P0d)

    def Fdec(u):
        s = (LAM2d / (Decimal(2) * VAR0d)) * u
        t = P0d + LAM2d * u / Decimal(2)
        term1 = -s * t
        term2 = -u * (Decimal(1) - Q1d + Q1d * (-s).exp()).ln()
        term3 = -(Decimal(1) - u) * (Decimal(1) - P0d + P0d * (-s).exp()).ln()
        return term1 + term2 + term3

    c2 = Fdec(Decimal(1))

    # Monotonicity of c1*L - (3*ln L + ln2) and c2*L - (4*ln L + ln2):
    # derivatives are c1 - 3/L and c2 - 4/L, increasing in L for L>=31.
    require(c1 >= Decimal(3) / Decimal(31), "c1 not >= 3/31; c1*L inequality not monotone")
    require(c2 >= Decimal(4) / Decimal(31), "c2 not >= 4/31; c2*L inequality not monotone")

    u0_eff = Decimal("0.5") if MUTATION == "u0_small" else U0d
    # check c1,c2 inequalities for L=31.. (sampled + endpoint) using Decimal
    for L in [31, 32, 35, 100, 1000, 50000]:
        Ld = Decimal(L)
        lhs1 = c1 * Ld
        rhs1 = Decimal(3) * Ld.ln() + Decimal(2).ln()
        require(lhs1 >= rhs1, f"c1*L < 3lnL+ln2 at L={L}")
        lhs2 = c2 * Ld
        rhs2 = Decimal(4) * Ld.ln() + Decimal(2).ln()
        require(lhs2 >= rhs2, f"c2*L < 4lnL+ln2 at L={L}")
    count()

    # (ii) D0/L <= u0: exhaustive small range + sparse large
    for L in range(31, 1001):
        D0 = tau_0(L)
        ratio = Decimal(D0) / Decimal(L)
        require(ratio <= u0_eff + Decimal("1e-12"), f"D0/L > U0 at L={L}: {ratio}")
    count()
    for L in [5000, 10000, 50000, 100000, 1000000]:
        D0 = tau_0(L)
        ratio = Decimal(D0) / Decimal(L)
        require(ratio <= u0_eff + Decimal("1e-12"), f"D0/L > U0 at L={L}: {ratio}")
    count()

    # (iii) F'(u) >= 0 on [0,u0] and F'(u) <= 0 on [u0,1] (analytic derivative)
    u0f = float(u0_eff)
    grid = 2000
    for i in range(grid + 1):
        uu = u0f * i / grid
        require(Fp_of(uu) >= -1e-9, f"F' negative on [0,u0] at u={uu}: {Fp_of(uu)}")
    for i in range(grid + 1):
        uu = u0f + (1.0 - u0f) * i / grid
        require(Fp_of(uu) <= 1e-9, f"F' positive on [u0,1] at u={uu}: {Fp_of(uu)}")
    count()

    # (iv) Ec(tau_0(L)) <= 3 ln L for L>=50000 (sampled high precision via Decimal bound)
    for L in [50000, 100000, 1000000]:
        D0 = tau_0(L)
        # Taylor bound: Ec <= C * D0^2 / L, C = LAM2^2/(8*P0*(1-P0))
        C = (Decimal(196) / Decimal(225)) ** 2 / (Decimal(8) * (Decimal(29) / Decimal(300)) * (Decimal(271) / Decimal(300)))
        D0d = Decimal(D0)
        Ld = Decimal(L)
        bound_ec = C * (D0d ** 2 / Ld)
        require(bound_ec <= Decimal(3) * Ld.ln(),
                f"Ec(tau0) bound > 3lnL at L={L}: {bound_ec} vs {Decimal(3)*Ld.ln()}")
    count()

    # (v) D0^2/L <= ln(4L+4)/0.4355 + 1 for L>=50000
    for L in [50000, 100000, 1000000]:
        D0 = tau_0(L)
        Ld = Decimal(L)
        lhs = Decimal(D0) ** 2 / Ld
        rhs = (Decimal(4) * Ld + Decimal(4)).ln() / Decimal("0.4355") + Decimal(1)
        require(lhs <= rhs, f"D0^2/L > ln(4L+4)/0.4355+1 at L={L}: {lhs} vs {rhs}")
    count()

    # (vi) Exact-arithmetic (Decimal) spot check of binding value for L=31..60.
    getcontext().prec = 60
    P0d = Decimal(29) / Decimal(300)
    LAM2d = Decimal(196) / Decimal(225)
    Q1d = Decimal(871) / Decimal(900)
    VAR0d = P0d * (Decimal(1) - P0d)

    def kl_dec(a, pp):
        return a * (a / pp).ln() + (Decimal(1) - a) * ((Decimal(1) - a) / (Decimal(1) - pp)).ln()

    def p_cmp_dec(L, D):
        eps = LAM2d * Decimal(D) / (Decimal(2) * Decimal(L))
        a = P0d + eps
        Ec = Decimal(L) * kl_dec(a, P0d)
        ss = LAM2d * Decimal(D) / (Decimal(2) * Decimal(L) * VAR0d)
        Ew = (-ss * (Decimal(L) * P0d + LAM2d * Decimal(D) / Decimal(2))
              - Decimal(D) * (Decimal(1) - Q1d + Q1d * (-ss).exp()).ln()
              - Decimal(L - D) * (Decimal(1) - P0d + P0d * (-ss).exp()).ln())
        return (-Ec).exp() + Decimal(L) * (-Ew).exp()

    for L in range(31, 61):
        D0 = tau_0(L)
        pdec = p_cmp_dec(L, D0)
        require(pdec <= Decimal(1) / (Decimal(1000) * Decimal(L)) + Decimal("1e-40"),
                f"exact binding p(D0) L={L}: {pdec}")
    count()


def check_small_L_vacuous():
    factor = 1
    if MUTATION == "vacuity_tight":
        factor = 2
    for L in range(2, 31):
        t = tau_0(L)
        # Exact integer form of t > factor * 3 L^2 / (4 (L-1)).
        require(4 * t * (L - 1) > 3 * factor * L * L,
                f"tau_0(L) > {factor}*3L^2/(4(L-1)) vacuous for L={L}: {t}")
    if MUTATION != "vacuity_tight":
        require(tau_0(30) == 24 and 4 * 24 * 29 > 3 * 30 * 30, "L=30 vacuous boundary")
        require(tau_0(31) == 24 and 4 * 24 * 30 < 3 * 31 * 31, "L=31 not vacuous by this bound")


def run():
    check_small_L_vacuous()
    limit_max = check_max_at_D0()
    check_B_le_p0()
    check_analytic_ingredients()
    print(
        f"OK sepgen-r4close: {CHECKS} checks; max-at-D0 L=31..{limit_max}; "
        f"B<=p0 and binding L<=50000; analytic ingredients; vacuous L<=30."
    )


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        mutations = [
            "max_at_d0",
            "b_le_p0",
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
        print(f"OK sepgen-r4close mutate: {failed}/{len(mutations)} caught")
        raise SystemExit(0)
    run()
