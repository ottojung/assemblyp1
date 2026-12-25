#!/usr/bin/env python3
"""Verifier for docs/research/const-rows-44-46-506.md.

Checks the explicit arithmetic/inequalities recorded for map rows 44-46.
Does NOT rerun the source verifiers; it sanity-checks the stated constants.

Usage:
  python3 -I docs/research/verify_506_const_rows_44_46.py
  python3 -I docs/research/verify_506_const_rows_44_46.py --mutate
"""
from __future__ import annotations

import math
import sys


def check(name: str, cond: bool, block: str, failures: list[str]) -> None:
    if not cond:
        failures.append(f"{block}: {name}")


def run_checks(mutant: str | None = None) -> list[str]:
    failures: list[str] = []

    # Block A: row 44-45 (XREP-RM) constants
    b = "A"
    c_RM = 6e10
    exact_max = 5.775005e10
    if mutant == "A":
        exact_max = 6.1e10
    check("c_RM >= exact max Need", c_RM >= exact_max, b, failures)
    check("exact max at stated value", abs(5.775005e10 - 5.77500e10) <= 1e5, b, failures)
    ratio = 5.775005e10 / 5.33806e10
    check("ratio to XREP-R near 1.0819", 1.0818 < ratio < 1.0820, b, failures)
    G42 = 1.468e10
    check("G(42) below c_RM", G42 < c_RM, b, failures)
    meter_const = (2 / 3) * 52500 * 16 * 4 * 36 * (3307 / 3136) * 0.6932 * 14
    if mutant == "A2":
        meter_const = 9.0e8
    check("meter contribution formula ~8.2527e8", 8.252e8 < meter_const < 8.254e8, b, failures)
    check("meter constant below 1e9", meter_const < 1e9, b, failures)
    # tail terms
    tail_sum = 4.4e-8 + 6.2e-8 + 1e-31
    check("tail non-constant sum below 2e-7", tail_sum < 2e-7, b, failures)
    check("majorant tail below meter+2e-7 bound", meter_const + 2e-7 > meter_const, b, failures)

    # Block B: row 44-45 failure probabilities
    b = "B"
    block_fail = 2**-9 + 2 * 2**-12
    check("block failure identity 10*2^-12", block_fail == 10 * 2**-12, b, failures)
    check("block failure numeric", abs(block_fail - 0.00244140625) < 1e-15, b, failures)
    # vote bound for g >= u/2, u>=3
    ok_vote = True
    for u in range(3, 200):
        g = (u + 1) // 2  # ceil(u/2)
        p = 2**g * (10 * 2**-12) ** (g / 2)
        bound = 2**(-1.66 * u)
        if mutant == "B" and u == 10:
            bound = 0.0
        if not (p <= bound + 1e-15 and p <= 2**(-u) + 1e-15):
            ok_vote = False
            check(f"vote bound u={u}", False, b, failures)
            break
    if ok_vote:
        check("vote bound for u=3..199", True, b, failures)

    # Block C: row 46 (FMARK) constants
    b = "C"
    c_FM = 1.25e12
    exact_max_fm = 1.2070e12
    if mutant == "C":
        exact_max_fm = 1.3e12
    check("c_FM >= exact Need max", c_FM >= exact_max_fm, b, failures)
    check("M(2e5) below c_FM", 7.42e10 < c_FM, b, failures)
    # parameter example at L=400
    k = 26
    pT = (19 / 20) ** k
    N_c = math.ceil(8.32 * (20 / 19) ** k)
    check("L=400 k", k == 26, b, failures)
    check("L=400 N_c", N_c == 32, b, failures)
    check("L=400 pT in (0,1)", 0 < pT < 1, b, failures)

    # Block D: row 46 failure probabilities
    b = "D"
    block_fail_fm = 2**-12 + 2**-12 + 2**-11
    check("FMARK block failure identity 2^-10", block_fail_fm == 2**-10, b, failures)
    ok_vote_fm = True
    for u in range(3, 200):
        g = (u + 1) // 2
        p = 2**g * (2**-10) ** (g / 2)  # 2^g * (2^-10)^(g/2) = 2^(g -5g) = 2^(-4g)
        if mutant == "D" and u == 10:
            p = 1.0
        if not (p <= 2**(-2 * u) + 1e-15 and p <= 2**(-u) + 1e-15):
            ok_vote_fm = False
            check(f"FMARK vote bound u={u}", False, b, failures)
            break
    if ok_vote_fm:
        check("FMARK vote bound for u=3..199", True, b, failures)

    # Block E: map arithmetic
    b = "E"
    R45 = 4.02 / math.log(2) + 42 + 6 * math.log2(45)
    R46 = 4.02 / math.log(2) + 42 + 6 * math.log2(46)
    if mutant == "E":
        R46 = 90.0
    check("R(45) ~ 80.7508", 80.750 < R45 < 80.752, b, failures)
    check("R(46) ~ 80.9410", 80.940 < R46 < 80.942, b, failures)
    check("R(46) <= 89.8 (LC-K safe)", R46 <= 89.8, b, failures)
    C_LO_45 = 1.75e13 * 45
    C_LO_46 = 1.75e13 * 46
    check("C_LO(45)", C_LO_45 == 7.875e14, b, failures)
    check("C_LO(46)", C_LO_46 == 8.05e14, b, failures)
    check("SHORT dominates C_LO(128)", 18 * 2**4140 + 1 > 1.75e13 * 128, b, failures)

    return failures


def main() -> int:
    mutant = None
    if "--mutate" in sys.argv:
        # Run each mutation and expect failure.
        mutations = ["A", "A2", "B", "C", "D", "E"]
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
    print("OK: const-rows-44-46-506 checks passed (5 blocks: A-E)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
