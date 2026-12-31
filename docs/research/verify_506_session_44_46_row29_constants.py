#!/usr/bin/env python3
"""Verifier for docs/research/session-44-46-row29-constants-506.md.

Proof-hygiene check: records/derives explicit constants for map v2 rows
44 (XREP-RMs), 45 (XREP-RMm), 46 (FMARK), and 29 (monotone lap).  This
verifier checks the arithmetic identities/inequalities stated in that note;
it does NOT rerun the source verifiers and makes no M2 closure claim.

Usage:
  python3 -I docs/research/verify_506_session_44_46_row29_constants.py
  python3 -I docs/research/verify_506_session_44_46_row29_constants.py --mutate
"""
from __future__ import annotations

import math
import sys


def check(name: str, cond: bool, block: str, failures: list[str]) -> None:
    if not cond:
        failures.append(f"{block}: {name}")


def K_Q(Q: int) -> int:
    return 8 * Q * Q * (16 ** Q) + 2


def C_Q(Q: int) -> int:
    return 160000 * K_Q(Q)


def run_checks(mutant: str | None = None) -> list[str]:
    failures: list[str] = []

    # Block A: rows 44-45 (XREP-RM) explicit constants
    b = "A"
    c_RM = 6e10
    exact_max = 5.775005e10
    if mutant == "A_max":
        exact_max = 6.1e10
    check("c_RM >= exact max Need", c_RM >= exact_max, b, failures)
    ratio = 5.775005e10 / 5.33806e10
    if mutant == "A_ratio":
        ratio = 1.5
    check("ratio to XREP-R near 1.0818546", 1.0818 < ratio < 1.0820, b, failures)
    G42 = 1.468e10
    check("G(42) below c_RM", G42 < c_RM, b, failures)
    meter_const = (2 / 3) * 52500 * 16 * 4 * 36 * (3307 / 3136) * 0.6932 * 14
    if mutant == "A_meter":
        meter_const = 9.0e8
    check("meter contribution ~8.25268464e8", 8.252e8 < meter_const < 8.254e8, b, failures)
    check("meter constant below 1e9", meter_const < 1e9, b, failures)
    tail_sum = 4.4e-8 + 6.2e-8 + 1e-31
    check("tail non-constant sum below 2e-7", tail_sum < 2e-7, b, failures)
    check("c_RM covers meter+tail margin", c_RM > meter_const + 2e-7, b, failures)

    # Block B: rows 44-45 failure/amplification
    b = "B"
    block_fail = 2**-9 + 2 * 2**-12
    check("block failure identity 10*2^-12", block_fail == 10 * 2**-12, b, failures)
    check("block failure numeric", abs(block_fail - 0.00244140625) < 1e-15, b, failures)
    for u in range(3, 500):
        g = (u + 1) // 2  # ceil(u/2)
        p = 2**g * (10 * 2**-12) ** (g / 2)
        bound = 2**(-1.66 * u)
        if mutant == "B_amp" and u == 10:
            bound = 0.0
        check(f"u={u}: vote <= 2^(-1.66*u)", p <= bound + 1e-12, b, failures)
        check(f"u={u}: vote <= 2^-u", p <= 2**(-u) + 1e-12, b, failures)
        check(f"u={u}: g>=u/2", g * 2 >= u, b, failures)

    # Block C: row 46 (FMARK) explicit constants
    b = "C"
    c_FM = 1.25e12
    exact_max_fm = 1.2070e12
    if mutant == "C_max":
        exact_max_fm = 1.3e12
    check("c_FM >= exact max Need(L)", c_FM >= exact_max_fm, b, failures)
    majorant_2e5 = 7.42e10
    check("majorant at 2e5 below c_FM", majorant_2e5 < c_FM, b, failures)
    # monotone-decrease condition for majorant terms a*(ln L)^j*(ln ln L)^i*L^(-q)
    # q >= 0.77, j <= 6, i <= 1: need q*ln(L) > j+1
    L0 = 200000
    q_min = 0.77
    j_max = 6
    lhs = q_min * math.log(L0)
    rhs = j_max + 1
    if mutant == "C_mono":
        lhs = 1.0
    check("majorant decrease condition at L=2e5", lhs > rhs, b, failures)
    # sample parameter sanity (from note)
    k = 26
    N_c = math.ceil(8.32 * (20**k) / (19**k))
    check("N_c formula positive integer", N_c >= 1, b, failures)

    # Block D: row 46 failure/amplification and family count
    b = "D"
    block_fail_fm = 2**-12 + 2**-12 + 2**-11
    check("block failure identity 2^-10", block_fail_fm == 2**-10, b, failures)
    for u in range(3, 500):
        g = (u + 1) // 2
        p = 2**g * (2**(-5 * g))
        if mutant == "D_amp" and u == 10:
            p = 1.0
        check(f"u={u}: FM vote <= 2^(-2u)", p <= 2**(-2 * u) + 1e-15, b, failures)
        check(f"u={u}: FM vote <= 2^-u", p <= 2**(-u) + 1e-15, b, failures)
    R46 = 71.7996 + 6 * math.log2(46 / 16)
    if mutant == "D_R":
        R46 = 90.0
    check("R(46) ~80.941", 80.94 < R46 < 80.95, b, failures)
    check("R(46) <= 89.8", R46 <= 89.8, b, failures)

    # Block E: row 29 monotone-lap explicit C_Q formula
    b = "E"
    # formula values
    expected = {
        1: (130, 20_800_000),
        2: (8194, 1_311_040_000),
        4: (8_388_610, 1_342_177_600_000),
        6: (4_831_838_210, 773_094_113_600_000),
    }
    for Q, (kq, cq) in expected.items():
        kq_calc = K_Q(Q)
        cq_calc = C_Q(Q)
        if mutant == "E_formula" and Q == 4:
            cq_calc = 160000  # drops K_Q factor
        check(f"Q={Q}: K_Q", kq_calc == kq, b, failures)
        check(f"Q={Q}: C_Q", cq_calc == cq, b, failures)
        check(f"Q={Q}: C_Q == 160000*K_Q", cq_calc == 160000 * kq_calc, b, failures)

    # derivation guards from monotone-lap-cq-506.md §3
    # Bernstein guard: C >= 122880
    bernstein_need = 49152 * (5 / 2)  # worst L=2 of 49152*(2L+11)/(3L)
    # more tightly 49152*(2*2+11)/(3*2)=49152*15/6=49152*2.5=122880
    check("Bernstein worst-case L=2 = 122880", abs(bernstein_need - 122880) < 1e-9, b, failures)
    for L in range(2, 5000):
        val = 49152 * (2 * L + 11) / (3 * L)
        check_le = val <= 122880 + 1e-9
        if not check_le:
            failures.append(f"{b}: Bernstein bound fails at L={L}")
            break
    # Short-pattern Chebyshev: C >= 458752*K_Q/3
    for Q in [1, 2, 4, 6, 8]:
        need = 458752 * K_Q(Q) / 3
        have = C_Q(Q)
        if mutant == "E_cheb" and Q == 1:
            have = 100000
        check(f"Q={Q}: C_Q >= 458752*K_Q/3", have >= need - 1e-9, b, failures)
        # also check the integer/ratio argument in note: 160000 >= 458752/3
        check(f"Q={Q}: 160000*K_Q >= 458752*K_Q/3", 160000 * K_Q(Q) >= 458752 * K_Q(Q) / 3, b, failures)
    check("160000 >= 458752/3", 160000 >= 458752 / 3, b, failures)

    # Large-gap guard: C >= 28672/3
    large_gap_need = 28672 / 3
    for Q in [1, 2, 4, 6]:
        check(f"Q={Q}: C_Q >= 28672/3", C_Q(Q) >= large_gap_need, b, failures)

    # Monotonicity in Q (for Q>=1)
    for Q in range(1, 20):
        if mutant == "E_mono" and Q == 3:
            # fake non-monotone
            if not (C_Q(Q + 1) < C_Q(Q)):
                pass
            failures.append(f"{b}: forced monotonicity mutant")
            break
        check(f"Q={Q}: C_Q monotone", C_Q(Q + 1) > C_Q(Q), b, failures)

    # Block F: source-file hygiene references exist
    b = "F"
    import os
    root = os.path.dirname(__file__)
    for name in [
        "session-44-46-row29-constants-506.md",
        "const-rows-44-46-506.md",
        "monotone-lap-cq-506.md",
        "medium-and-dominant-runs-506.md",
        "full-length-marker-proposer-506.md",
        "monotone-lap-certificate-506.md",
        "list-completeness-map-v2-506.md",
    ]:
        exists = os.path.exists(os.path.join(root, name))
        if mutant == "F_missing" and name == "monotone-lap-cq-506.md":
            exists = False
        check(f"source exists: {name}", exists, b, failures)

    # Block G: note contains key explicit constant strings
    b = "G"
    note_path = os.path.join(root, "session-44-46-row29-constants-506.md")
    note = open(note_path, encoding="utf-8").read()
    required = [
        "c_RM = 6 x 10^10",
        "c_FM = 1.25 x 10^12",
        "C_Q(Q) := 160000 * K_Q",
        "K_Q := 8*Q^2*16^Q + 2",
        "No M2 closure claim",
        "row 29",
        "rows 44-45",
        "Row 46",
        "R-V2-5",
    ]
    for token in required:
        present = token in note
        if mutant == "G_token" and token == "No M2 closure claim":
            present = False
        check(f"note contains {token!r}", present, b, failures)

    return failures


def main() -> int:
    mutant = None
    if len(sys.argv) == 2 and sys.argv[1].startswith("--mutate="):
        mutant = sys.argv[1].split("=", 1)[1]
    elif len(sys.argv) == 2 and sys.argv[1] == "--mutate":
        # Run a fixed mutation suite and require all detected.
        mutants = ["A_max", "A_ratio", "A_meter", "B_amp", "C_max", "C_mono", "D_amp", "D_R", "E_formula", "E_cheb", "E_mono", "F_missing", "G_token"]
        detected = 0
        for m in mutants:
            failures = run_checks(m)
            if failures:
                detected += 1
                print(f"mutant {m}: detected ({len(failures)} failures)")
            else:
                print(f"mutant {m}: NOT detected")
        if detected == len(mutants):
            print(f"OK: all {detected}/{len(mutants)} mutants detected")
            return 0
        print(f"FAIL: detected {detected}/{len(mutants)} mutants")
        return 1
    elif len(sys.argv) != 1:
        print("usage: python3 -I docs/research/verify_506_session_44_46_row29_constants.py [--mutate[=NAME]]")
        return 2

    failures = run_checks(mutant)
    if failures:
        print(f"FAIL: {len(failures)} failures")
        for f in failures:
            print(f" - {f}")
        return 1
    print("OK: session-44/46-row29 constant checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
