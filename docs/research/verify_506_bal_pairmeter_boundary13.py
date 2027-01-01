#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary13-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os
import sys

NOTE = "bal-pairmeter-boundary13-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


# ---------------------------------------------------------------------------
# Channel V2({AA,CC}) finite evaluation (same as combined notes)
# ---------------------------------------------------------------------------

K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs):
    worst = -1.0
    worst_r = None
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for q in Qpairs:
                        g += M(q[0], y1) * M(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
                worst_r = (r1, r2)
    return worst, worst_r


V2_COMBINED_STORED = 1.1130441254945858


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    H_floor = 18 * ln8192 * L / (m * c_B)
    H_D = (9 / 2) * ln8192 * L / (m * c_B)
    v2, _ = v2_for_set(["AA", "CC"])
    return {
        "rho": rho,
        "R": R,
        "c_B": c_B,
        "ln8192": ln8192,
        "L": L,
        "p": p,
        "m": m,
        "H_floor": H_floor,
        "H_D": H_D,
        "V2": v2,
    }


# Combined route-D coefficients (note section 2)

def D_Dcomb(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - (9 / 2) * h ** 3 / c["m"]


def A_Dcomb(h: int, c: dict) -> float:
    return (27 / 8) * c["V2"] * h ** 4 / c["m"]


def B_Dcomb(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 0.5) * h ** 2


def t_star_Dcomb(h: int, c: dict) -> int:
    d = D_Dcomb(h, c)
    if d <= 0:
        raise ValueError("D_Dcomb<=0")
    a = A_Dcomb(h, c)
    b = B_Dcomb(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq_Dcomb(h: int, t: int, c: dict) -> bool:
    d = D_Dcomb(h, c)
    if d <= 0:
        return False
    return A_Dcomb(h, c) / (t * t) + B_Dcomb(h, c) / t <= d


def holds_quad_Dcomb(h: int, t: int, c: dict) -> bool:
    d = D_Dcomb(h, c)
    if d <= 0:
        return False
    return d * t * t - B_Dcomb(h, c) * t - A_Dcomb(h, c) >= 0


# Reference: single route-D (AA) and combined route-A for comparisons

def t_star_Dsingle(h: int, c: dict) -> int:
    d = c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - (9 / 2) * h ** 3 / c["m"]
    if d <= 0:
        raise ValueError("D_Dsingle<=0")
    a = (27 / 2) * (c["rho"] ** 2) * h ** 4 / c["m"]
    b = (c["R"] ** 2 + 1) * h ** 2
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def t_star_Acomb(h: int, c: dict) -> int:
    d = c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 18 * h ** 3 / c["m"]
    if d <= 0:
        raise ValueError("D_Acomb<=0")
    a = 54 * c["V2"] * h ** 4 / (4 * c["m"])
    b = (2 * c["R"] ** 2 + 1) * h ** 2
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------


def check_a_constants(mut: bool) -> None:
    c = constants()
    v2 = c["V2"]
    H_D = c["H_D"]
    if mut:
        H_D = c["H_floor"] / 2  # wrong floor factor
    if not abs(v2 - V2_COMBINED_STORED) < 1e-12:
        fail("A", f"V2 mismatch: {v2} vs {V2_COMBINED_STORED}")
    # floor identity H_D = H_floor/4
    if not abs(H_D - c["H_floor"] / 4) < 1e-9:
        fail("A", "H_D != H_floor/4")
    # H_D formula value
    expected_HD = (9 / 2) * c["ln8192"] * c["L"] / (c["m"] * c["c_B"])
    if not abs(c["H_D"] - expected_HD) < 1e-6:
        fail("A", "H_D formula mismatch")
    # sanity: H_D is just above 2,133,094
    if not (2_133_094 < c["H_D"] < 2_133_095):
        fail("A", f"H_D out of expected range: {c['H_D']}")
    # D_Dcomb sign at floor
    h_floor_int = int(math.floor(c["H_D"]))
    if D_Dcomb(h_floor_int, c) > 0:
        fail("A", "D_Dcomb should be <=0 at floor(h_D)")
    if D_Dcomb(h_floor_int + 2, c) <= 0:
        fail("A", "D_Dcomb should be >0 just above H_D")
    ok("A: constants, H_D = H_floor/4, V2({AA,CC}) finite evaluation")


def check_b_family(mut: bool) -> None:
    c = constants()
    # BAL-AC family identities for Q={AA,CC}
    for w in [2, 3, 10, 100, 5_000_000]:
        h = 2 * w
        for t in [1, max(1, w // 3), w - 1]:
            if t < 1 or t > w - 1:
                continue
            f_Q = 2 * t
            n_Q = 0
            delta_Q = c["p"] * f_Q - n_Q * h
            expected_delta = 4 * t
            if mut:
                expected_delta = 2 * t  # wrong (route-A style)
            if delta_Q != expected_delta:
                fail("B", f"delta_Q != {expected_delta} at w={w},t={t}")
            # spatial condition automatic: m*V_Q <= delta_Q^2 reduces to h>=1/4
            # via V_Q <= f_Q^2/(h*m)
            lhs_spatial = (f_Q ** 2) / h  # = m*V_Q upper bound contribution
            rhs_spatial = delta_Q ** 2
            if lhs_spatial > rhs_spatial:
                fail("B", f"spatial condition violated at w={w},t={t}")
            # equivalently h >= 1/4
            if h < 1 / 4:
                fail("B", "h<1/4 impossible")
    ok("B: BAL-AC family identities (n_Q=0,f_Q=2t,delta_Q=4t,spatial automatic)")


def check_c_boundary(mut: bool) -> None:
    c = constants()
    # h=10^7 witness
    h = 10_000_000
    ts = t_star_Dcomb(h, c)
    expected_ts = 1505
    if mut:
        expected_ts = 1504  # wrong boundary
    if ts != expected_ts:
        fail("C", f"t_star_Dcomb(10^7)={ts} != {expected_ts}")
    if holds_ineq_Dcomb(h, 1504, c):
        fail("C", "t=1504 should fail at h=10^7")
    if not holds_ineq_Dcomb(h, 1505, c):
        fail("C", "t=1505 should pass at h=10^7")
    # comparison: strictly below single route-D and combined route-A
    ts_single = t_star_Dsingle(h, c)
    ts_acomb = t_star_Acomb(h, c)
    if ts_single != 3008:
        fail("C", f"t_star_Dsingle(10^7)={ts_single} != 3008")
    if ts_acomb != 6967:
        fail("C", f"t_star_Acomb(10^7)={ts_acomb} != 6967")
    if not (ts < ts_single and ts < ts_acomb):
        fail("C", "combined route-D should be below single route-D and combined route-A")

    # 2*H_floor case
    h2 = 2 * int(c["H_floor"])  # 17,064,754
    ts2 = t_star_Dcomb(h2, c)
    if ts2 != 1427:
        fail("C", f"t_star_Dcomb(2*H_floor)={ts2} != 1427")
    if t_star_Dsingle(h2, c) != 2852:
        fail("C", "t_star_Dsingle(2*H_floor) mismatch")
    if t_star_Acomb(h2, c) != 3775:
        fail("C", "t_star_Acomb(2*H_floor) mismatch")
    if not (ts2 < 2852 and ts2 < 3775):
        fail("C", "2*H_floor comparison failed")

    # just above H_D: empty
    h_just = 2_133_096
    if D_Dcomb(h_just, c) <= 0:
        fail("C", "D_Dcomb should be >0 at 2,133,096")
    ts_just = t_star_Dcomb(h_just, c)
    if ts_just != 1_574_312:
        fail("C", f"t_star_Dcomb(2,133,096)={ts_just} != 1574312")
    w_minus_1 = h_just // 2 - 1
    if ts_just <= w_minus_1:
        fail("C", "just-above-floor case should be empty (t_star > w-1)")

    # floor obstruction
    h_floor = int(math.floor(c["H_D"]))
    if D_Dcomb(h_floor, c) > 0:
        fail("C", "floor h should have D_Dcomb<=0")

    # monotone tail at h=10^7
    for t in range(ts, ts + 50):
        if not holds_ineq_Dcomb(h, t, c):
            fail("C", f"monotone tail broken at t={t}")
    ok("C: exact boundary (1504/1505 tight, comparisons, just-above-floor empty, monotone tail)")


def check_d_equivalence(mut: bool) -> None:
    c = constants()
    # quadratic equivalence to original inequality on sampled cases
    sample_h = [10_000_000, 17_064_754, 2_133_096, 3_000_000, 8_532_378, 9_000_000]
    for h in sample_h:
        d = D_Dcomb(h, c)
        # sample t values including around root when d>0
        t_vals = [1, 2, 10, 100, 1000, 1500, 1505, 3008, 6967, h // 4]
        if d > 0:
            ts = t_star_Dcomb(h, c)
            t_vals.extend([max(1, ts - 1), ts, ts + 1])
        for t in t_vals:
            if t < 1:
                continue
            ineq = holds_ineq_Dcomb(h, t, c)
            quad = holds_quad_Dcomb(h, t, c)
            if mut and h == 10_000_000 and t == 1505:
                quad = not quad  # force mismatch
            if ineq != quad:
                fail("D", f"quadratic/original mismatch at h={h},t={t}: ineq={ineq} quad={quad}")
            # also verify direct algebraic rearrangement when d>0
            if d > 0:
                direct = d >= A_Dcomb(h, c) / (t * t) + B_Dcomb(h, c) / t
                quad2 = d * t * t - B_Dcomb(h, c) * t - A_Dcomb(h, c) >= 0
                if direct != quad2:
                    fail("D", f"rearrangement mismatch at h={h},t={t}")
    # check negative-d case returns False consistently
    h_bad = int(math.floor(c["H_D"]))
    for t in [1, 10, 1000, 10**6]:
        if holds_ineq_Dcomb(h_bad, t, c) or holds_quad_Dcomb(h_bad, t, c):
            fail("D", f"floor case should be False at h={h_bad},t={t}")
    ok("D: quadratic/original equivalence on sampled cases + floor False")


def check_l_links(mut: bool) -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    with open(note_path, "r", encoding="utf-8") as f:
        text = f.read()
    refs = [
        "bal-pairmeter-routeD-exact-boundary-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-pairmeter-combined-certified-subclass-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary13.py",
    ]
    if mut:
        refs = refs + ["bal-pairmeter-nonexistent-boundary13-506.md"]
    for ref in refs:
        if ref not in text:
            fail("L", f"note missing reference: {ref}")
        if not os.path.exists(os.path.join(base, ref)):
            fail("L", f"referenced file missing: {ref}")
    markers = [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
    ]
    if mut:
        markers = markers + ["THIS_MARKER_DOES_NOT_EXIST_506"]
    for marker in markers:
        if marker not in text:
            fail("L", f"missing no-closure marker: {marker}")
    ok("L: local links resolve and no-closure markers present")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()

    checks = [
        ("A", check_a_constants),
        ("B", check_b_family),
        ("C", check_c_boundary),
        ("D", check_d_equivalence),
        ("L", check_l_links),
    ]

    if args.mutate:
        caught = 0
        for name, fn in checks:
            try:
                fn(True)
            except Exception:
                caught += 1
            else:
                print(f"[missed] {name} mutation not caught")
        if caught != len(checks):
            raise SystemExit(f"mutation check: caught {caught}/{len(checks)}")
        print(f"mutation check: caught {caught}/{len(checks)}")
        return

    for _, fn in checks:
        fn(False)
    print("BAL pair-meter boundary13 verifier: PASS")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print(f"FAIL: {e}", file=sys.stderr)
        raise SystemExit(1)
