#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-weighted-obstruction-506.md.

Stdlib only. Runs from docs/research/ with python3 -I.
"""

from __future__ import annotations

import argparse
import math
import os
import sys

NOTE = "bal-pairmeter-weighted-obstruction-506.md"
AUDIT_NOTE = "bal-pairmeter-weighted-obstruction-audit-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


def channel_mats():
    alphabet = ["A", "C", "G", "T"]

    def M(a, y):
        return 59 / 56 if a == y else -1 / 56

    def K(y, x):
        return 19 / 20 if y == x else 1 / 60

    def A(a, b, x):
        return sum(K(y, x) * M(a, y) * M(b, y) for y in alphabet)

    return alphabet, A


def v2_four(alphabet, A, w4):
    # w4 order: (AA, CC, AC, CA)
    pairs = [("A", "A"), ("C", "C"), ("A", "C"), ("C", "A")]
    best = -1.0
    best_r = None
    for r1 in alphabet:
        for r2 in alphabet:
            val = 0.0
            for i, (q1, q2) in enumerate(pairs):
                for j, (p1, p2) in enumerate(pairs):
                    val += w4[i] * w4[j] * A(q1, p1, r1) * A(q2, p2, r2)
            if val > best:
                best = val
                best_r = (r1, r2)
    return best, best_r


def constants():
    ln8192 = math.log(8192)
    L, p, h = 1000, 2, 5000
    m = p * ((L - 1) // p)
    cB = 1 / 52500
    const_m = 54 * ln8192 * L / (m * cB)
    const_L = 54 * ln8192 / cB
    return {"ln8192": ln8192, "L": L, "p": p, "h": h, "m": m, "cB": cB, "const_m": const_m, "const_L": const_L}


def block_a_scope() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base, NOTE), encoding="utf-8") as f:
        text = f.read()
    needles = [
        "epsilon = 1/20",
        "unknown length",
        "h >= L >= 2",
        "estimator receives neither h nor B",
        "N_A <= C N*(B,L,delta)",
        "worst-case word-RAM `O(nL)` for `n >= 1`",
        "No closure claim for milestone 2",
    ]
    for needle in needles:
        if needle not in text:
            fail("A", f"scope/discipline phrase missing: {needle}")
    ok("A: scope lock and no-closure phrases present")


def block_b_counterexample(ctx: dict) -> None:
    alphabet, A = channel_mats()
    w = (1, 1, -1, -1)  # AA,CC,AC,CA
    delta = 26 * (w[0] + w[1] - w[2] - w[3])
    if delta != 104:
        fail("B", f"delta mismatch: {delta}")
    v2, r = v2_four(alphabet, A, w)
    if r != ("A", "A"):
        fail("B", f"maximizing reference changed: {r}")
    if abs(v2 - 1.2314205018742188) > 1e-9:
        fail("B", f"V2 mismatch: {v2}")
    ratio_m = ctx["const_m"] * v2 / (delta * delta)
    if abs(ratio_m - 2914.2783942830865) > 1e-6:
        fail("B", f"ratio mismatch: {ratio_m}")
    # This is below the note's claimed universal lower bound.
    if not (ratio_m < 9828.57):
        fail("B", f"counterexample ratio not below claimed bound: {ratio_m}")
    # But it does not refute budget infeasibility.
    if not (ratio_m > 1):
        fail("B", "counterexample unexpectedly <= 1")
    ok(f"B: counterexample (1,1,-1,-1) ratio_m={ratio_m:.3f} < 9828.57 but > 1")


def block_c_m_l_mismatch(ctx: dict) -> None:
    V2_min = 1.0403400438619326
    delta_mag = 52
    ratio_m = ctx["const_m"] * V2_min / (delta_mag * delta_mag)
    ratio_L = ctx["const_L"] * V2_min / (delta_mag * delta_mag)
    if abs(ratio_m - 9848.270376918026) > 1e-6:
        fail("C", f"m-ratio mismatch: {ratio_m}")
    if abs(ratio_L - 9828.57383616419) > 1e-6:
        fail("C", f"L-ratio mismatch: {ratio_L}")
    # The note uses m-formula but states 9828.57.
    note_formula_uses_m = abs(ctx["const_m"] - 25597133.60675028) < 1e-3
    if not note_formula_uses_m:
        fail("C", "m constant drift")
    ok(f"C: m/L mismatch confirmed (ratio_m={ratio_m:.3f}, ratio_L={ratio_L:.3f})")


def block_d_false_equality() -> None:
    V2_min = 1.0403400438619326
    delta_mag = 52
    lhs = V2_min / (delta_mag * delta_mag)
    rhs = 1 / 2599
    if abs(lhs - rhs) < 1e-12:
        fail("D", "equality unexpectedly true")
    if abs((2599 * V2_min) - 2704) < 1e-9:
        fail("D", "2599*V2_min unexpectedly equals 2704")
    # but close, so note's '...000' is misleading
    if abs(lhs - rhs) > 1e-4:
        fail("D", "values not in expected near-miss range")
    ok("D: 1.0403400438619326/52^2 != 1/2599 (false equality in note)")


def block_e_verifier_coverage() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(base, "verify_506_bal_pairmeter_weighted_obstruction.py")
    with open(path, encoding="utf-8") as f:
        text = f.read()
    # The verifier never computes V2 for weighted combinations / no Bmat.
    forbidden_evidence = ["Bmat", "max_r", "Rayleigh", "counterexample"]
    for token in forbidden_evidence:
        if token in text:
            fail("E", f"verifier unexpectedly contains weighted-V2 evidence token: {token}")
    # It does contain the circular baseline check.
    if "V2_min = 1.0403400438619326" not in text:
        fail("E", "expected hardcoded baseline missing (audit assumption changed)")
    ok("E: source verifier lacks weighted-V2/continuous-bound coverage")


def block_l_links() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    for rel in [NOTE, AUDIT_NOTE, "bal-pairmeter-weighted-obstruction-506.md",
                "verify_506_bal_pairmeter_weighted_obstruction.py",
                "bl-balanced-bal-pairmeter-candidate-506.md",
                "joint-input-linear-goal-506.md"]:
        if not os.path.exists(os.path.join(base, rel)):
            fail("L", f"missing local file: {rel}")
    ok("L: local links/files present")


def run_all() -> int:
    ctx = constants()
    block_a_scope()
    block_b_counterexample(ctx)
    block_c_m_l_mismatch(ctx)
    block_d_false_equality()
    block_e_verifier_coverage()
    block_l_links()
    print("OK: bal-pairmeter-weighted-obstruction-audit-506 checks passed (A-E,L)")
    return 0


def mutate() -> int:
    ctx = constants()
    alphabet, A = channel_mats()
    # B mutation: wrong weight vector should not produce the counterexample ratio.
    v2_bad, _ = v2_four(alphabet, A, (1, 1, 0, 0))
    ratio_bad = ctx["const_m"] * v2_bad / (52 * 52)
    if ratio_bad < 9828.57:
        print("MUTATION B NOT CAUGHT")
        return 2
    # C mutation: swapping m/L would hide mismatch.
    V2_min = 1.0403400438619326
    ratio_m = ctx["const_m"] * V2_min / (52 * 52)
    ratio_L = ctx["const_L"] * V2_min / (52 * 52)
    if abs(ratio_m - ratio_L) < 1e-6:
        print("MUTATION C NOT CAUGHT")
        return 2
    # D mutation: exact equality would be bad.
    if abs((1.0403400438619326 / 2704) - (1 / 2599)) < 1e-12:
        print("MUTATION D NOT CAUGHT")
        return 2
    # E mutation: source verifier should not claim Rayleigh bound.
    base = os.path.dirname(__file__)
    with open(os.path.join(base, "verify_506_bal_pairmeter_weighted_obstruction.py"), encoding="utf-8") as f:
        text = f.read()
    if "Rayleigh" in text:
        print("MUTATION E NOT CAUGHT")
        return 2
    print("OK: mutation checks caught (B,C,D,E)")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        if args.mutate:
            return mutate()
        return run_all()
    except AssertionError as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
