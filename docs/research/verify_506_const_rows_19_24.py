#!/usr/bin/env python3
"""Verifier for docs/research/const-rows-19-24-506.md.

Checks the explicit arithmetic/inequalities recorded for map rows 19-24.
Does NOT rerun the source verifiers; it sanity-checks the stated constants
and the conservative GEM sample bound derived from source formulas.

Usage:
  python3 -I docs/research/verify_506_const_rows_19_24.py
  python3 -I docs/research/verify_506_const_rows_19_24.py --mutate
"""
from __future__ import annotations

import math
import sys


def check(name: str, cond: bool, block: str, failures: list[str]) -> None:
    if not cond:
        failures.append(f"{block}: {name}")


def C_Q(Q: int) -> int:
    return (2**28) * (Q + 1) ** 2


def gem_selection_samples(L: int, t: int) -> int:
    # K and J as in the note
    s_max = (9 * L) // 10
    K = 4 + 16 * s_max + 64 * (s_max * (s_max - 1) // 2)
    J = math.ceil(math.log2(K))
    m_j_coeff = 2 * 8**2 * 256  # 32768
    total = 0
    for j in range(J):
        total += m_j_coeff * (L**2) * (t + j + 8)
    return total


def gem_cert_samples(L: int, t: int) -> int:
    V = 90 * (8**2) + 100  # 5860
    m = (2**14) * V * (L**3)
    g = t + 4
    return g * m


def gem_rec_samples(L: int, t: int) -> int:
    R4 = 16
    m_rec = 512 * (R4**2) * (L**2) * (t + math.ceil(math.log2(8 * L)) + 8)
    return m_rec


def run_checks(mutant: str | None = None) -> list[str]:
    failures: list[str] = []

    # Block A: BALC C_Q values (rows 19-23 are Q=2..6)
    b = "A"
    expected = {
        1: 1_073_741_824,
        2: 2_415_919_104,
        3: 4_294_967_296,
        4: 6_710_886_400,
        5: 9_663_676_416,
        6: 13_153_337_344,
    }
    if mutant == "A":
        expected[4] = 6_710_886_401
    for Q, val in expected.items():
        check(f"C_Q formula Q={Q}", C_Q(Q) == val, b, failures)
    # monotone in Q
    for Q in range(1, 6):
        check(f"C_Q monotone Q={Q}<Q+1", C_Q(Q) < C_Q(Q + 1), b, failures)
    # certificate-half sample count formula
    # n >= 2*(m+1)*g, m=C_Q*L^3, g=t+2
    Q, L, t = 3, 100, 5
    m = C_Q(Q) * (L**3)
    g = t + 2
    n_needed = 2 * (m + 1) * g
    check("cert-half formula positive", n_needed > 0, b, failures)
    check("cert-half formula matches components", n_needed == 2 * (4_294_967_296 * 10**6 + 1) * 7, b, failures)

    # Block B: BALC failure probabilities
    b = "B"
    group_fail = 1 / 64 + 1 / 64
    check("group failure = 1/32", group_fail == 1 / 32, b, failures)
    # majority: 2^g * (1/16)^(g/2) = 2^-g
    ok = True
    for g in range(1, 200):
        p = (2**g) * ((1 / 16) ** (g / 2))
        if mutant == "B" and g == 10:
            p = 1.0
        if abs(p - 2 ** (-g)) > 1e-12:
            ok = False
            check(f"majority identity g={g}", False, b, failures)
            break
    if ok:
        check("majority identity g=1..199", True, b, failures)
    # 2^-g <= delta/4 when g=t+2, delta=2^-t
    ok2 = True
    for t in range(1, 200):
        g = t + 2
        delta = 2 ** (-t)
        if mutant == "B2" and t == 10:
            delta = 0.0
        if not (2 ** (-g) <= delta / 4 + 1e-15):
            ok2 = False
            check(f"2^-g <= delta/4 t={t}", False, b, failures)
            break
    if ok2:
        check("2^-g <= delta/4 for t=1..199", True, b, failures)

    # Block C: GEM component constants
    b = "C"
    R = 8
    m_j_coeff = 2 * R**2 * 256
    if mutant == "C":
        m_j_coeff = 32769
    check("m_j coeff 32768", m_j_coeff == 32768, b, failures)
    V = 90 * R**2 + 100
    check("V = 5860", V == 5860, b, failures)
    m_cert_coeff = (2**14) * V
    check("cert m coeff 96,010,240", m_cert_coeff == 96_010_240, b, failures)
    R4 = 16
    m_rec_coeff = 512 * R4**2
    check("m_rec coeff 131,072", m_rec_coeff == 131_072, b, failures)
    # failures
    sel_fail = 6 * 2 ** (-7)  # at t=0 reference; actual 6*2^(-t-7)
    check("selection failure coeff 6*2^-7 < 2^-4", sel_fail < 2 ** (-4), b, failures)
    check("selection failure identity", 6 * 2 ** (-7) == 0.046875, b, failures)
    total_fail_t3 = 2 ** (-3 - 4) + 2 ** (-3 - 4) + 2 ** (-3 - 7)
    check("total failure t=3 < 2^-3", total_fail_t3 < 2 ** (-3), b, failures)
    check("total failure t=3 value", abs(total_fail_t3 - (1 / 128 + 1 / 128 + 1 / 1024)) < 1e-15, b, failures)

    # Block D: GEM conservative sufficient constant C_GEM
    b = "D"
    # Check the stated upper bounds over a wide range.
    sel_bound = 480_598
    cert_bound = 224_023_894
    rec_bound = 3_932_160
    total_bound = 228_436_652
    if mutant == "D":
        total_bound = 200_000_000
    check("component sum", sel_bound + cert_bound + rec_bound == total_bound, b, failures)

    # Verify selection bound: 32768*L^2*sum_{j=0}^{J-1}(t+j+8) <= sel_bound * L^3 * t
    ok_sel = True
    worst_sel = (0, 0, 0.0)
    for L in range(2, 200000):
        s_max = (9 * L) // 10
        K = 4 + 16 * s_max + 64 * (s_max * (s_max - 1) // 2)
        J = math.ceil(math.log2(K))
        # worst over t>=3 is t=3
        t = 3
        s = 32768 * (L**2) * sum(t + j + 8 for j in range(J))
        ratio = s / (L**3 * t)
        if ratio > worst_sel[2]:
            worst_sel = (L, t, ratio)
        if s > sel_bound * (L**3) * t:
            ok_sel = False
            check(f"selection bound L={L}", False, b, failures)
            break
    if ok_sel:
        check("selection bound L=2..199999,t=3 (worst t)", True, b, failures)
    check("selection worst ratio <= bound", worst_sel[2] <= sel_bound, b, failures)

    # certification bound: (t+4)*96,010,240*L^3 <= cert_bound * L^3 * t
    ok_cert = True
    for t in range(3, 1000):
        val = (t + 4) * 96_010_240
        if val > cert_bound * t:
            ok_cert = False
            check(f"cert bound t={t}", False, b, failures)
            break
    if ok_cert:
        check("cert bound t=3..999", True, b, failures)
    check("cert worst at t=3", (3 + 4) * 96_010_240 <= cert_bound * 3, b, failures)

    # reconstruction bound
    ok_rec = True
    worst_rec = (0, 0.0)
    for L in range(2, 200000):
        J2 = math.ceil(math.log2(8 * L)) + 8
        t = 3
        val = 131_072 * (L**2) * (t + J2)
        ratio = val / (L**3 * t)
        if ratio > worst_rec[1]:
            worst_rec = (L, ratio)
        if val > rec_bound * (L**3) * t:
            ok_rec = False
            check(f"rec bound L={L}", False, b, failures)
            break
    if ok_rec:
        check("reconstruction bound L=2..199999,t=3", True, b, failures)
    check("rec worst ratio <= bound", worst_rec[1] <= rec_bound, b, failures)

    # combined explicit check for small L,t grid
    ok_total = True
    for L in range(2, 200):
        for t in range(3, 50):
            total = gem_selection_samples(L, t) + gem_cert_samples(L, t) + gem_rec_samples(L, t)
            if total > total_bound * (L**3) * t:
                ok_total = False
                check(f"total bound L={L},t={t}", False, b, failures)
                break
        if not ok_total:
            break
    if ok_total:
        check("total bound exact formula L=2..199,t=3..49", True, b, failures)

    # Block E: BALC structural numeric sanity
    b = "E"
    # A_Q lists from note
    A_near = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
    A_full = {1: 26, 2: 34, 3: 46, 4: 61, 5: 80, 6: 103}
    if mutant == "E":
        A_near[2] = 50
    check("A_near Q=2..6", [A_near[q] for q in range(2, 7)] == [51, 53, 56, 56, 57], b, failures)
    check("A_full Q=2..6", [A_full[q] for q in range(2, 7)] == [34, 46, 61, 80, 103], b, failures)
    # fallback implication 12(Q+1)*a_h >= 24*sqrt(32*L*b) > 5*(sqrt(103*L*b)+1) for L>=2
    ok_imp = True
    for L in range(2, 5000):
        b_log = math.ceil(math.log2(L))
        a = math.ceil(math.sqrt(16 * L * b_log))
        # 12(Q+1)*a_h >= 24*a_h for Q>=1 and a_h >= a (near-full)
        # the note uses: 12(Q+1)a_h >= 24 sqrt(32 L b) > 5(sqrt(103 L b)+1)
        lhs = 24 * math.sqrt(32 * L * b_log)
        rhs = 5 * (math.sqrt(103 * L * b_log) + 1)
        if not (lhs > rhs):
            ok_imp = False
            check(f"fallback implication L={L}", False, b, failures)
            break
    if ok_imp:
        check("fallback numeric implication L=2..4999", True, b, failures)
    # threshold spacing: 12(Q+1)*lambda^2 - lambda > 8Q+7 for Q>=1
    lam = 14 / 15
    ok_th = True
    for Q in range(1, 20):
        lhs = 12 * (Q + 1) * lam**2 - lam
        rhs = 8 * Q + 7
        if mutant == "E2" and Q == 3:
            rhs = 100
        if not (lhs > rhs):
            ok_th = False
            check(f"threshold separation Q={Q}", False, b, failures)
            break
    if ok_th:
        check("threshold separation Q=1..19", True, b, failures)

    return failures


def main() -> int:
    mutant = None
    if "--mutate" in sys.argv:
        mutations = ["A", "B", "B2", "C", "D", "E", "E2"]
        caught = 0
        for m in mutations:
            failures = run_checks(mutant=m)
            if failures:
                caught += 1
            else:
                print(f"MUTATION NOT CAUGHT: {m}")
                return 1
        print(f"OK: --mutate caught {caught}/{len(mutations)} mutations")
        return 0

    failures = run_checks()
    if failures:
        for f in failures:
            print(f"FAIL: {f}")
        return 1
    print("OK: const-rows-19-24-506 checks passed (5 blocks: A-E)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
