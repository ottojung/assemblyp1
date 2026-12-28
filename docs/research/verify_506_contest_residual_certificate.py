#!/usr/bin/env python3
"""Finite verifier for contest-residual-certificate-506.md.

Stdlib only, deterministic. Checks finite arithmetic/logic of the certificate
checklist (constants, route conditions, S4/S5 equivalence, synthetic pass/fail
examples). Does NOT prove the imported theorems or discharge any real residual.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


# Fixed parameters (scope lock)
C = 300_000_000_000_000  # 3e14
V5 = Fraction(45472, 855)
C_B = math.log(2) / (684 * float(V5))
CCB = C * C_B
KAPPA = 18.08 / CCB
G0 = 0.0111 * C
Q_LC = 4.2e-4 * C
Q_B = 2.1e7
BL_THRESHOLD = (98.0 / 225.0) / KAPPA
D_GUARD = 2.25 * C * C_B  # (9/4)*C*c_B


def route_d1_same_length(len_s: int, len_g: int) -> bool:
    return len_s == len_g


def route_d2_bl_small(B: int, L: int) -> bool:
    return B * L <= BL_THRESHOLD


def route_d3_not_near_twin(D_B: float, L: int, B: int) -> bool:
    return D_B >= KAPPA * L / (B ** 3)


def route_d4_guard_t(L: int, B: int, n: int) -> bool:
    return (4 ** L) * (B + 1) <= n


def route_d5_low_gain(gamma: float) -> bool:
    return gamma <= G0


def route_d6_marginal_auto(L: int, lcm: int, B: int) -> bool:
    return (L * (lcm ** 2) / (B ** 4)) <= 5.5e8


def route_d7_equal_l1(law_s: dict, law_g: dict) -> bool:
    return law_s == law_g


def spread_pass(beta: float, gamma: float, L: int, k: int) -> bool:
    N = L - k + 1
    if N <= 0:
        return False
    return (1.0 + beta) * gamma <= Q_LC * N


def spread_pass_ratio(beta: float, gamma: float, N: int) -> bool:
    if N <= 0:
        return False
    return (1.0 + beta) * gamma / N <= Q_LC


def check_constants(mutate: bool = False) -> None:
    ccb = CCB
    kappa = KAPPA
    g0 = G0
    qlc = Q_LC
    bl = BL_THRESHOLD
    dg = D_GUARD
    if mutate:
        # wrong mutation: shrink Q_LC, making SPREAD harder and breaking identity
        qlc = qlc * 0.5
    check("c_B range", 1.905e-5 < C_B < 1.906e-5)
    check("C*c_B range", 5.715e9 < ccb < 5.717e9)
    check("kappa range", 3.162e-9 < kappa < 3.164e-9)
    check("G0", abs(g0 - 3.33e12) < 1e6)
    check("Q_LC", abs(qlc - 1.26e11) < 1.0)
    check("Q_B", Q_B == 2.1e7)
    check("BL threshold lower", bl > 1.377e8)
    check("BL threshold upper", bl < 1.378e8)
    check("D_guard range", 1.285e10 < dg < 1.287e10)
    # Guard T implication arithmetic: under promise, 4^L*(B+1)>n => 4^L*L > D_guard*B^3
    for B in [3, 10, 1000, 10**6]:
        for L in [2, 5, 20, 100]:
            n_promise = 3 * C * C_B * (B ** 4) / L
            lower = n_promise * L / ((4 * B) / 3)
            check(f"guard implication B={B} L={L}", abs(lower - D_GUARD * (B ** 3)) < 1e-6 * abs(lower))
            lhs = 2 * L + math.log2(L) > math.log2(D_GUARD) + 3 * math.log2(B)
            rhs = L > 1.5 * math.log2(B) + math.log2(D_GUARD) / 2 - 0.5 * math.log2(L)
            check(f"guard rearrangement B={B} L={L}", lhs == rhs)


def check_d_routes(mutate: bool = False) -> None:
    # D1
    check("D1 pass", route_d1_same_length(10, 10))
    check("D1 fail", not route_d1_same_length(10, 11))
    # D2
    check("D2 pass small", route_d2_bl_small(100, 100))  # 10000 <= 1.377e8
    check("D2 fail large", not route_d2_bl_small(20000, 20000))
    # D3: boundary
    B, L = 1000, 100
    thr = KAPPA * L / (B ** 3)
    check("D3 pass at threshold", route_d3_not_near_twin(thr, L, B))
    check("D3 pass above", route_d3_not_near_twin(thr * 1.1, L, B))
    check("D3 fail below", not route_d3_not_near_twin(thr * 0.9, L, B))
    # D4
    check("D4 pass", route_d4_guard_t(4, 10, (4 ** 4) * 11))
    check("D4 fail", not route_d4_guard_t(20, 10, 100))
    # D5
    check("D5 pass", route_d5_low_gain(G0))
    check("D5 fail", not route_d5_low_gain(G0 * 1.0001))
    # D6: arithmetic of L*lcm^2/B^4
    # sample: L=10,B=100,lcm=1000 => 10*10^6/10^8 = 0.1 <=5.5e8
    check("D6 pass sample", route_d6_marginal_auto(10, 1000, 100))
    # large case: L=10^9? but need integers; use moderate values
    check("D6 fail sample", not route_d6_marginal_auto(10**6, 10**12, 1000))  # 10^6*10^24/10^12 huge
    # D7
    check("D7 pass", route_d7_equal_l1({"A": 1, "C": 2}, {"A": 1, "C": 2}))
    check("D7 fail", not route_d7_equal_l1({"A": 1, "C": 2}, {"A": 2, "C": 1}))

    # D1 arithmetic consequence sanity (Cor 1 exact chain): for same length h<=B,
    # D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa/B^2 >= kappa*L/B^3.
    # The middle inequality 98/225 > kappa is a constant fact; the last uses L<=B.
    # This holds generally (not only in the D2 B*L<=BL_THRESHOLD regime).
    check("D1 constant 98/225 > kappa", 98.0 / 225.0 > KAPPA)
    for B in [2, 10, 1000, 10**6, 10**7]:
        for h in range(max(2, B - 3), B + 1):
            for L in range(2, min(h, 50) + 1):
                h_term = 98.0 / 225.0 / (h * h)
                b_term = 98.0 / 225.0 / (B * B)
                kappa_b = KAPPA / (B * B)
                kappa_l = KAPPA * L / (B ** 3)
                check(f"D1 chain h>=B B={B} h={h} L={L}", h_term >= b_term)
                check(f"D1 chain const B={B} h={h} L={L}", b_term > kappa_b)
                check(f"D1 chain L<=B B={B} h={h} L={L}", kappa_b >= kappa_l)
                check(f"D1 exclusion B={B} h={h} L={L}", h_term > kappa_l)




def check_spread_logic(mutate: bool = False) -> None:
    qlc = Q_LC
    if mutate:
        # wrong mutation: inflate Q_LC so a bad certificate would pass
        qlc = Q_LC * 1000

    def sp(beta, gamma, L, k, q=qlc):
        N = L - k + 1
        if N <= 0:
            return False
        return (1.0 + beta) * gamma <= q * N

    def spr(beta, gamma, N, q=qlc):
        if N <= 0:
            return False
        return (1.0 + beta) * gamma / N <= q

    # S4/S5 equivalence
    cases = [
        (0.0, 1.0, 100, 1),
        (2.5, 1e9, 1000, 1),
        (2.09e7, 3.4e12, 10**6, 1),
        (10.0, qlc * 50 / 11.0, 100, 51),
    ]
    for beta, gamma, L, k in cases:
        N = L - k + 1
        a = sp(beta, gamma, L, k)
        b = spr(beta, gamma, N)
        check(f"S4/S5 equiv L={L} k={k}", a == b)

    # Synthetic PASS SPREAD certificate (g0=1,k=1 specialization)
    L = 1000
    k = 1
    beta = 100.0
    gamma = qlc * L / (1.0 + beta)  # exactly at boundary
    check("SPREAD pass boundary", sp(beta, gamma, L, k))
    check("SPREAD pass below", sp(beta, gamma * 0.999, L, k))
    check("SPREAD fail above", not sp(beta, gamma * 1.001, L, k))

    # Synthetic FAIL: a residual-like spread
    beta_res = 2.1e7
    gamma_res = 3.4e12  # > G0
    L2 = 10**6
    check("SPREAD fail residual-like", not sp(beta_res, gamma_res, L2, 1))

    # g0=1,k=1 specialization: L < 2.2e9 => g0 bound < 2
    for L in [2, 100, 10**6, 10**9, int(2.2e9) - 1]:
        g0_bound = math.sqrt(L / 5.5e8)
        check(f"g0=1 forced L={L}", g0_bound < 2.0)
        check(f"k<=g0 means k=1 when g0=1 L={L}", 1 <= math.floor(g0_bound) or g0_bound < 2)
    # boundary where g0 could be 2
    L = int(2.2e9) + 10**7
    g0_bound = math.sqrt(L / 5.5e8)
    check("g0 may be >1 for large L", g0_bound >= 2.0)

    # Specialization formula equivalence: (1+beta_{lcm D_1})*D_B*lcm^2 <= Q_LC*L
    D_B = 1e-20
    lcmv = 10**12
    beta = 5.0
    gamma = D_B * (lcmv ** 2)
    L = 5000
    k = 1
    check("specialization eq", sp(beta, gamma, L, k) == ((1 + beta) * D_B * lcmv * lcmv <= qlc * L))

    if mutate:
        # If mutation didn't already break something, force a failure.
        check("mutated spread should fail", not sp(2.1e7, 3.4e12, 10**6, 1))


def check_certificate_objects(mutate: bool = False) -> None:
    # A synthetic PASS certificate (D6 route) for a concrete-shaped pair.
    cert = {
        "S_len": 1001,
        "g_len": 1002,
        "L": 100,
        "B": 2000,
        "delta": 0.125,
        "n": 10**30,
        "route": "D6",
        "lcm": 1001 * 1002 // math.gcd(1001, 1002),
    }
    # P0
    check("cert P0 B>L", cert["B"] > cert["L"] >= 2)
    check("cert P0 lengths", cert["L"] <= cert["S_len"] <= cert["B"] and cert["L"] <= cert["g_len"] <= cert["B"])
    check("cert P1 delta", 0 < cert["delta"] <= 1 / 8)
    # D6
    passes = route_d6_marginal_auto(cert["L"], cert["lcm"], cert["B"])
    check("cert D6 passes", passes)

    # A synthetic FAIL certificate: nothing discharged, spread fails.
    bad = {
        "L": 10**6,
        "B": 10**7,
        "k": 1,
        "beta": 3.0e7,
        "gamma": 4.0e12,
        "lcm": 3 * 10**15,  # D6: 10^6 * 9e30 / 10^28 = 9e8 > 5.5e8
    }
    check("bad cert in remaining subcase by D6", not route_d6_marginal_auto(bad["L"], bad["lcm"], bad["B"]))
    check("bad cert spread fails", not spread_pass(bad["beta"], bad["gamma"], bad["L"], bad["k"]))

    # A synthetic PASS spread certificate
    good = {"L": 10**6, "k": 1, "beta": 10.0, "gamma": 1.0e15}
    # 11 * 1e15 = 1.1e16 <= 1.26e11 * 10^6 = 1.26e17 : passes
    check("good spread passes", spread_pass(good["beta"], good["gamma"], good["L"], good["k"]))




def run(mutate: bool = False) -> None:
    check_constants(mutate=False)
    check_d_routes(mutate=False)
    check_spread_logic(mutate=False)
    check_certificate_objects(mutate=False)
    if mutate:
        # Mutation surface (non-vacuousness demo): inflate Q_LC in SPREAD logic only.
        # Constant identities / D-route implications are not mutation-tested.
        check_spread_logic(mutate=True)


def main() -> None:
    mutate = "--mutate" in sys.argv[1:]
    try:
        run(mutate=mutate)
    except AssertionError as e:
        if mutate:
            print(f"MUTATION FAIL: {e}")
            raise SystemExit(1)
        raise
    if mutate:
        print("ERROR: mutation did not fail")
        raise SystemExit(2)
    print("OK")


if __name__ == "__main__":
    main()
