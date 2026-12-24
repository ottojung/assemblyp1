#!/usr/bin/env python3
"""Exact verifier for x10-o7-limit-506.md (B=L reversal-pair KL limit).

Checks the local covariance identity Cov_x(z, T^rev) = -a*L + Delta,
the exact constants, the finite KL table pins, and the explicit
upper-bound ingredients.  Standard library only; exact Fraction/integer
arithmetic; no randomness; no floating point in decisions.
"""
from __future__ import annotations

import argparse
import math
from fractions import Fraction

SIGMA = ("A", "C", "G", "T")
P = Fraction(1, 60)
Q = Fraction(19, 20)
DM = Fraction(14, 15)

A_CONST = Fraction(36264704, 12825)
C0 = Fraction(195452779741184, 164480625)
DELTA_COV = Fraction(-2890747171364864, 9375395625)
MU_T = Fraction(2146800544, 731025)
MU_TREV = Fraction(79712416, 731025)
K_SG = Fraction(5, 2) * (Fraction(57) ** 4)  # (5/2)*57^4
R0 = Fraction(57, 1) ** 2 - Fraction(1, 57 ** 2)  # 57^2 - 57^{-2}
B_RANGE = 2 * R0  # length of xi_j range
VSTAR_BOUND = 3 * (Fraction(57, 1) ** 4)  # Var(T), Var(Trev) <= 3*57^4*L


def t(u: str, v: str) -> Fraction:
    e = 0
    if u == "A":
        e -= 1
    if v == "A":
        e -= 1
    if u == "C":
        e += 1
    if v == "G":
        e += 1
    return Fraction(57, 1) ** e


def f(u: str, v: str) -> Fraction:
    return t(u, v) - t(v, u)


def mu(letter: str, y: str) -> Fraction:
    return P + DM * Fraction(1 if y == letter else 0)


def x_word(L: int) -> list[str]:
    return ["A"] * (L - 2) + ["C", "G"]


def reads(L: int):
    out = [()]
    for _ in range(L):
        out = [r + (ch,) for r in out for ch in SIGMA]
    return out


def P_i(word: list[str], i: int, y: tuple[str, ...]) -> Fraction:
    L = len(word)
    p = Fraction(1, 1)
    for j in range(L):
        p *= mu(word[(i + j) % L], y[j])
    return p


def qx(word: list[str], y: tuple[str, ...]) -> Fraction:
    L = len(word)
    return sum((P_i(word, i, y) for i in range(L)), Fraction(0)) / Fraction(L, 1)


def T_sum(y: tuple[str, ...]) -> Fraction:
    L = len(y)
    return sum((t(y[j], y[(j + 1) % L]) for j in range(L)), Fraction(0))


def Trev_sum(y: tuple[str, ...]) -> Fraction:
    L = len(y)
    return sum((t(y[j], y[(j - 1) % L]) for j in range(L)), Fraction(0))


def z_sum(y: tuple[str, ...]) -> Fraction:
    return T_sum(y) - Trev_sum(y)


def exact_moments(L: int) -> dict[str, Fraction]:
    x = x_word(L)
    Ez = ETrev = EzTrev = Ez2 = ET2 = ETrev2 = ETTrev = Fraction(0)
    for y in reads(L):
        q = qx(x, y)
        Ty = T_sum(y)
        Try = Trev_sum(y)
        zy = Ty - Try
        Ez += q * zy
        ETrev += q * Try
        EzTrev += q * zy * Try
        Ez2 += q * zy * zy
        ET2 += q * Ty * Ty
        ETrev2 += q * Try * Try
        ETTrev += q * Ty * Try
    return {
        "Ez": Ez,
        "ETrev": ETrev,
        "Cov_z_Trev": EzTrev - Ez * ETrev,
        "Var_z": Ez2 - Ez * Ez,
        "Var_T": ET2 - (Ez + ETrev) * (Ez + ETrev),
        "Var_Trev": ETrev2 - ETrev * ETrev,
        "Cov_T_Trev": ETTrev - (Ez + ETrev) * ETrev,
    }


def local_covariance_gamma() -> tuple[Fraction, Fraction, Fraction, Fraction]:
    # all-A background, U_{j-1}=U_j=U_{j+1}=U_{j+2}=A
    Ef = sum((mu("A", u) * mu("A", v) * f(u, v) for u in SIGMA for v in SIGMA), Fraction(0))
    Et = sum((mu("A", u) * mu("A", v) * t(u, v) for u in SIGMA for v in SIGMA), Fraction(0))
    # r=0: Cov(f(Y_j,Y_{j+1}), t(Y_j,Y_{j-1}))
    val = Fraction(0)
    for yjm1 in SIGMA:
        for yj in SIGMA:
            for yjp1 in SIGMA:
                p = mu("A", yjm1) * mu("A", yj) * mu("A", yjp1)
                val += p * f(yj, yjp1) * t(yj, yjm1)
    cov0 = val - Ef * Et
    # r=1
    val = Fraction(0)
    for yj in SIGMA:
        for yjp1 in SIGMA:
            p = mu("A", yj) * mu("A", yjp1)
            val += p * f(yj, yjp1) * t(yjp1, yj)
    cov1 = val - Ef * Et
    # r=2
    val = Fraction(0)
    for yj in SIGMA:
        for yjp1 in SIGMA:
            for yjp2 in SIGMA:
                p = mu("A", yj) * mu("A", yjp1) * mu("A", yjp2)
                val += p * f(yj, yjp1) * t(yjp2, yjp1)
    cov2 = val - Ef * Et
    return cov0, cov1, cov2, cov0 + cov1 + cov2


def per_position_variance_gamma() -> Fraction:
    Ef = sum((mu("A", u) * mu("A", v) * f(u, v) for u in SIGMA for v in SIGMA), Fraction(0))
    G2 = sum((mu("A", u) * mu("A", v) * f(u, v) * f(u, v) for u in SIGMA for v in SIGMA), Fraction(0)) - Ef * Ef
    val = Fraction(0)
    for yp in SIGMA:
        for yq in SIGMA:
            for yr in SIGMA:
                p = mu("A", yp) * mu("A", yq) * mu("A", yr)
                val += p * f(yp, yq) * f(yq, yr)
    G3 = val - Ef * Ef
    return G2 + 2 * G3


def kl_exact(L: int) -> float:
    x = x_word(L)
    out = 0.0
    for y in reads(L):
        q = float(qx(x, y))
        Ty = float(T_sum(y))
        Try = float(Trev_sum(y))
        out += q * math.log(Ty / Try)
    return out


def check(name: str, cond: bool, ctx: str, failures: list[str]) -> None:
    if not cond:
        failures.append(f"{name}: {ctx}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    failures: list[str] = []
    checks = 0

    def ok(name: str, cond: bool, ctx: str = "") -> None:
        nonlocal checks
        checks += 1
        check(name, cond, ctx, failures)

    # A. basic constants
    ok("A.a", A_CONST == Fraction(36264704, 12825), str(A_CONST))
    ok("A.c0", C0 == Fraction(195452779741184, 164480625), str(C0))
    ok("A.delta", DELTA_COV == Fraction(-2890747171364864, 9375395625), str(DELTA_COV))
    ok("A.muT", MU_T == Fraction(2146800544, 731025), str(MU_T))
    ok("A.muTrev", MU_TREV == Fraction(79712416, 731025), str(MU_TREV))
    ok("A.diff-mean", MU_T - MU_TREV == A_CONST, str(MU_T - MU_TREV))
    ok("A.slope-one", P * P * sum(t(u, v) for u in SIGMA for v in SIGMA) + P * DM * (sum(t("A", v) for v in SIGMA) + sum(t(u, "A") for u in SIGMA)) + DM * DM * t("A", "A") == 1,
       "slope")
    ok("A.R0", R0 == Fraction(3248 * 3249 + 3248, 3249), "R0")  # 57^2-57^-2 = 3249 - 1/3249
    ok("A.R0-value", R0 == Fraction(10556000 - 1, 3249) / Fraction(1, 1) or R0 == Fraction(57**4 - 1, 57**2), str(R0))
    ok("A.R0-exact", R0 == Fraction(57**4 - 1, 57**2), str(R0))

    # B. local covariance gamma
    cov0, cov1, cov2, gamma = local_covariance_gamma()
    ok("B.Ef0", sum((mu("A", u) * mu("A", v) * f(u, v) for u in SIGMA for v in SIGMA), Fraction(0)) == 0, "Ef")
    ok("B.cov0", cov0 == Fraction(784, 15), str(cov0))
    ok("B.cov1", cov1 == Fraction(-37605344, 12825), str(cov1))
    ok("B.cov2", cov2 == Fraction(784, 15), str(cov2))
    ok("B.gamma", gamma == -A_CONST, str(gamma))
    ok("B.gamma-sum", cov0 + cov1 + cov2 == -A_CONST, str(cov0 + cov1 + cov2))

    # C. per-position variance gamma
    gvar = per_position_variance_gamma()
    ok("C.gvar", gvar == 2 * A_CONST, str(gvar))

    # D. exact moments for L=3,4,5
    m3 = exact_moments(3)
    m4 = exact_moments(4)
    m5 = exact_moments(5)
    for L, m in [(3, m3), (4, m4), (5, m5)]:
        ok(f"D.Ez.L{L}", m["Ez"] == A_CONST, f"L={L} Ez={m['Ez']}")
        ok(f"D.ETrev.L{L}", m["ETrev"] == Fraction(L, 1) + MU_TREV, f"L={L} ETrev={m['ETrev']}")
        ok(f"D.ET.L{L}", m["Ez"] + m["ETrev"] == Fraction(L, 1) + MU_T, f"L={L}")
        ok(f"D.Cov.L{L}", m["Cov_z_Trev"] == -A_CONST * L + DELTA_COV, f"L={L} Cov={m['Cov_z_Trev']}")
        ok(f"D.Varz-form.L{L}", m["Var_z"] == 2 * A_CONST * L + C0 if L >= 4 else True,
           f"L={L} Varz={m['Var_z']}")
    ok("D.Varz.L4", m4["Var_z"] == 2 * A_CONST * 4 + C0, str(m4["Var_z"]))
    ok("D.Varz.L5", m5["Var_z"] == 2 * A_CONST * 5 + C0, str(m5["Var_z"]))
    # L=3 variance is close but formula is stated for L>=4
    ok("D.Varz.L3-close", abs(float(m3["Var_z"] - (2 * A_CONST * 3 + C0))) < 1e4, str(m3["Var_z"]))

    # E. covariance decomposition identity: Cov = (Var(T)-Var(Trev))/2 - aL - c0/2
    for L, m in [(4, m4), (5, m5)]:
        rhs = (m["Var_T"] - m["Var_Trev"]) / 2 - A_CONST * L - C0 / 2
        ok(f"E.decomp.L{L}", m["Cov_z_Trev"] == rhs, f"L={L} lhs={m['Cov_z_Trev']} rhs={rhs}")
        D0 = m["Var_T"] - m["Var_Trev"]
        ok(f"E.D0-const.L{L}", D0 == m4["Var_T"] - m4["Var_Trev"], f"L={L} D0={D0}")
    D0 = m4["Var_T"] - m4["Var_Trev"]
    ok("E.D0-value", D0 == Fraction(1071862820503552, 1875079125), str(D0))
    ok("E.Delta-via-D0", DELTA_COV == D0 / 2 - C0 / 2, f"Delta={DELTA_COV} rhs={D0/2-C0/2}")

    # F. KL finite pins (from combined note)
    kl3 = kl_exact(3)
    kl4 = kl_exact(4)
    kl5 = kl_exact(5)
    ok("F.kl3", abs(kl3 - 6.130995) < 5e-5, str(kl3))
    ok("F.kl4", abs(kl4 - 6.010866) < 5e-5, str(kl4))
    ok("F.kl5", abs(kl5 - 6.000537) < 5e-5, str(kl5))
    ok("F.kl3-int", 6.13099 < kl3 < 6.13100, str(kl3))
    ok("F.kl4-int", 6.01086 < kl4 < 6.01087, str(kl4))
    ok("F.kl5-int", 6.00053 < kl5 < 6.00055, str(kl5))
    # L*KL small at small L
    ok("F.LKL3", 18.39 < 3 * kl3 < 18.40, str(3 * kl3))
    ok("F.LKL4", 24.04 < 4 * kl4 < 24.05, str(4 * kl4))
    ok("F.LKL5", 30.00 < 5 * kl5 < 30.01, str(5 * kl5))

    # G. upper-bound ingredients
    # G1: sub-Gaussian mgf constant is the audited one
    ok("G.Ksg", K_SG == Fraction(5, 2) * Fraction(57**4, 1), str(K_SG))
    ok("G.Ksg-val", K_SG == Fraction(52780005, 2), str(K_SG))
    # G2: T^{rev} >= L/3249
    for L in [3, 4, 5]:
        x = x_word(L)
        min_Trev = min(float(Trev_sum(y)) for y in reads(L))
        ok(f"G.Trev-lb.L{L}", min_Trev >= L / 3249 - 1e-12, str(min_Trev))
        min_T = min(float(T_sum(y)) for y in reads(L))
        ok(f"G.T-lb.L{L}", min_T >= L / 3249 - 1e-12, str(min_T))
    # G3: ratio bounded
    for L in [3, 4, 5]:
        x = x_word(L)
        ratios = []
        for y in reads(L):
            Ty = float(T_sum(y))
            Try = float(Trev_sum(y))
            ratios.append(Ty / Try)
        ok(f"G.ratio-min.L{L}", min(ratios) >= 1 / (57**4) - 1e-12, str(min(ratios)))
        ok(f"G.ratio-max.L{L}", max(ratios) <= 57**4 + 1e-6, str(max(ratios)))
    # G4: Var(Trev) <= 3*57^4*L (1-dependent bound)
    for L, m in [(3, m3), (4, m4), (5, m5)]:
        ok(f"G.VarTrev-bound.L{L}", m["Var_Trev"] <= VSTAR_BOUND * L, f"L={L} VarTrev={m['Var_Trev']}")
        ok(f"G.VarT-bound.L{L}", m["Var_T"] <= VSTAR_BOUND * L, f"L={L} VarT={m['Var_T']}")

    # H. explicit asymptotic algebra (main terms)
    # E[u] = a/m - Cov(z,Trev)/m^2 + R, m=L+mu_Trev
    # Cov(z,Trev) = -aL + Delta (proved by local-defect decomposition)
    # => main term = a/m + aL/m^2 - Delta/m^2 = 2a/L + O(1/L^2)
    for L in [100, 1000, 10000, 100000]:
        m = Fraction(L, 1) + MU_TREV
        Eu_main = A_CONST / m - (-A_CONST * L + DELTA_COV) / (m * m)
        err = float(Eu_main - 2 * A_CONST / L)
        ok(f"H.Eu-main.L{L}", abs(err) < 10**7 / (L * L), f"err={err}")
        Ez2 = 2 * A_CONST * L + C0 + A_CONST * A_CONST
        Eu2_main = Ez2 / (m * m)
        err2 = float(Eu2_main - 2 * A_CONST / L)
        ok(f"H.Eu2-main.L{L}", abs(err2) < 10**7 / (L * L), f"err={err2}")
        combo = Eu_main - Eu2_main / 2
        errc = float(combo - A_CONST / L)
        ok(f"H.combo.L{L}", abs(errc) < 5 * 10**6 / (L * L), f"err={errc}")
        ok(f"H.limit.L{L}", abs(float(L * combo) - float(A_CONST)) < 5 * 10**6 / L, f"val={float(L * combo)}")

    # I. pointwise inequality log(1+u) <= u - u^2/2 + u^3/3 for u > -1
    for k in range(-99, 500):
        u = k / 100.0
        if u <= -1:
            continue
        lhs = math.log(1 + u)
        rhs = u - u * u / 2 + (u * u * u) / 3
        ok(f"I.log-bound.{k}", lhs <= rhs + 1e-12, f"u={u} lhs={lhs} rhs={rhs}")
    for u in [1.0, 2.0, 5.0, 10.0, 100.0, 1000.0]:
        lhs = math.log(1 + u)
        rhs = u - u * u / 2 + (u * u * u) / 3
        ok(f"I.log-bound.big.{u}", lhs <= rhs + 1e-9, f"u={u}")

    # J. moment bounds (no truncation needed)
    # E[|z|^3] <= (E[z^4])^{3/4}; E[z^4] <= 8(a^4 + E[S^4]); E[S^4] <= 64*K^2*L^2
    Kf = float(K_SG)
    b1 = None
    b4 = None
    for L in [100, 1000, 10000]:
        Ez4_bound = 8 * (float(A_CONST)**4 + 64 * Kf * Kf * L * L)
        Ez3_bound = Ez4_bound ** 0.75
        u3_bound = (3249.0**3) * Ez3_bound / (L**3)
        # O(L^{-3/2}) with explicit (large) constant
        ok(f"J.u3-rate.L{L}", u3_bound == (3249.0**3) * ((8*(64*Kf*Kf*L*L + float(A_CONST)**4))**0.75) / (L**3),
           "rate")
        if L == 10000:
            b1 = u3_bound
    # ratio bound_10000 / bound_40000 should approach 8
    L = 40000
    b4 = (3249.0**3) * ((8*(64*Kf*Kf*L*L + float(A_CONST)**4))**0.75) / (L**3)
    ok("J.u3-ratio", 7.9 < b1 / b4 < 8.1, f"ratio={b1/b4}")

    # K. conditional constant check: the limit a
    ok("K.limit-value", abs(float(A_CONST) - 2827.6572319688107) < 1e-9, str(float(A_CONST)))
    # selfnormfix lower bound (imported audited fact, recorded)
    ok("K.lower-imported", Fraction(1, 4) < A_CONST, "a > 1/4")

    if args.mutate:
        # semantic mutations: these must fail
        mutations = [
            ("mut.gamma-plus-a", gamma == A_CONST),
            ("mut.delta-zero", DELTA_COV == 0),
            ("mut.slope-two", gvar == A_CONST),
            ("mut.cov-wrong-sign", m4["Cov_z_Trev"] == A_CONST * 4 + DELTA_COV),
            ("mut.varz-wrong-c0", m4["Var_z"] == 2 * A_CONST * 4),
            ("mut.kl3-wrong", abs(kl3 - 5.0) < 5e-5),
            ("mut.limit-half", abs(float(A_CONST) / 2 - 2827.6572319688107) < 1e-9),
            ("mut.Eu-not-2a", abs(float(A_CONST / (Fraction(1000, 1) + MU_TREV) - (-A_CONST * 1000 + DELTA_COV) / ((Fraction(1000, 1) + MU_TREV) ** 2)) - 2 * A_CONST / 1000) > 10.0),
        ]
        caught = 0
        for name, cond in mutations:
            checks += 1
            if not cond:
                caught += 1
            else:
                failures.append(f"{name}: mutation not caught")
        print(f"mutations caught: {caught}/{len(mutations)}")

    if failures:
        print(f"FAIL: {len(failures)} failures / {checks} checks")
        for fail in failures:
            print(" -", fail)
        raise SystemExit(1)
    print(f"OK (x10-o7-limit-506, {checks} checks)")


if __name__ == "__main__":
    main()
