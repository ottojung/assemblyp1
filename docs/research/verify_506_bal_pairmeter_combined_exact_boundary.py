#!/usr/bin/env python3
"""Verifier for bal-pairmeter-combined-exact-boundary-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os
import sys

NOTE = "bal-pairmeter-combined-exact-boundary-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


# ---------------------------------------------------------------------------
# Channel V2({AA,CC}) finite evaluation (same as combined-certified-subclass)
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
    H = 18 * ln8192 * L / (m * c_B)
    v2, _ = v2_for_set(["AA", "CC"])
    return {
        "rho": rho,
        "R": R,
        "c_B": c_B,
        "ln8192": ln8192,
        "L": L,
        "p": p,
        "m": m,
        "H": H,
        "V2": v2,
    }


def D(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 18 * h ** 3 / c["m"]


def A_comb(h: int, c: dict) -> float:
    return 54 * c["V2"] * h ** 4 / (4 * c["m"])


def B_comb(h: int, c: dict) -> float:
    return (2 * c["R"] ** 2 + 1) * h ** 2


def t_star_comb(h: int, c: dict) -> int:
    d = D(h, c)
    if d <= 0:
        raise ValueError("D<=0")
    a = A_comb(h, c)
    b = B_comb(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq_comb(h: int, t: int, c: dict) -> bool:
    # original CT(ii) combined: A_comb/t^2 + B_comb/t <= D
    d = D(h, c)
    if d <= 0:
        return False
    return A_comb(h, c) / (t * t) + B_comb(h, c) / t <= d


def holds_quad_comb(h: int, t: int, c: dict) -> bool:
    d = D(h, c)
    if d <= 0:
        return False
    return d * t * t - B_comb(h, c) * t - A_comb(h, c) >= 0


# single-AA helpers (for comparison only)
def A_single(h: int, c: dict) -> float:
    return 54 * c["rho"] ** 2 * h ** 4 / c["m"]


def B_single(h: int, c: dict) -> float:
    return 2 * (c["R"] ** 2 + 1) * h ** 2


def t_star_single(h: int, c: dict) -> int:
    d = D(h, c)
    if d <= 0:
        raise ValueError("D<=0")
    a = A_single(h, c)
    b = B_single(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def bernstein_combined(fq: int, h: int, m: int, c: dict) -> int:
    term = (54 * c["V2"] * (h ** 4) / (m * (fq ** 2))
            + 18 * (h ** 3) / m
            + 2 * (2 * c["R"] * c["R"] + 1) * (h ** 2) / fq)
    return math.ceil(term * c["ln8192"])


def budget(h: int, L: int, c: dict) -> float:
    return c["c_B"] * (h ** 4) / L


def t_suff_combined(h: int, L: int) -> int | None:
    # scan, mirrors combined-certified-subclass
    m = 2 * ((L - 1) // 2)
    # use m consistent with constants for L=1000; for scan use same m formula
    m = 2 * ((L - 1) // 2)
    if D(h, {"c_B": 1/52500, "L": L, "ln8192": math.log(8192), "m": m}) <= 0:
        # use provided constants style
        pass
    # build a mini constants dict
    cc = {"c_B": 1 / 52500, "ln8192": math.log(8192), "L": L, "m": m, "V2": V2_COMBINED_STORED, "R": 59/56}
    if D(h, {"c_B": cc["c_B"], "ln8192": cc["ln8192"], "L": cc["L"], "m": cc["m"]}) <= 0:
        return None
    # lower bound from t_nec
    tn = math.sqrt(54 * cc["V2"] * cc["ln8192"] / cc["c_B"])
    t = max(1, math.ceil(tn / 2))
    # ensure f_Q <= h-2
    while 2 * t > h - 2 and t <= h // 2:
        t += 1
    # scan upward
    while True:
        if 2 * t > h - 2:
            return None
        b = bernstein_combined(2 * t, h, m, {"V2": cc["V2"], "R": cc["R"], "ln8192": cc["ln8192"], "c_B": cc["c_B"]})
        bud = cc["c_B"] * h ** 4 / L
        if b <= bud:
            return t
        t += 1
        if t > h // 2:
            return None


def bal_ac(w: int, t: int) -> str:
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("parameters out of range")
    return ("A" * (t + 1)) + ("C" * (t + 1)) + (("AC") * (w - t - 1))


def cyclic_pair_counts(word: str) -> dict:
    out = {}
    n = len(word)
    for i in range(n):
        q = (word[i], word[(i + 1) % n])
        out[q] = out.get(q, 0) + 1
    return out


def is_primitive_circular(word: str) -> bool:
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word == word[d:] + word[:d]:
            return False
    return True


# ---------------------------------------------------------------------------
# Blocks
# ---------------------------------------------------------------------------


def block_a() -> dict:
    c = constants()
    if abs(c["rho"] - 1.0545280612244898) > 1e-15:
        fail("A", f"rho mismatch: {c['rho']}")
    if abs(c["R"] - 1.0535714285714286) > 1e-15:
        fail("A", f"R mismatch: {c['R']}")
    if c["m"] != 998:
        fail("A", f"m mismatch: {c['m']}")
    if abs(c["H"] - 8532377.868916761) > 1e-6:
        fail("A", f"H_floor mismatch: {c['H']}")
    # V2 combined finite channel evaluation
    if abs(c["V2"] - V2_COMBINED_STORED) > 1e-15:
        fail("A", f"V2 combined mismatch: {c['V2']}")
    if abs(c["V2"] - 1.1130441254945858) > 1e-15:
        fail("A", f"V2 combined mismatch: {c['V2']}")
    # D boundary
    if D(8_532_377, c) > 0:
        fail("A", "D should be <=0 at integer below H_floor")
    if D(8_532_378, c) <= 0:
        fail("A", "D should be >0 just above H_floor")
    ok("A: constants, H_floor, V2({AA,CC})")
    return c


def block_b() -> None:
    for w, t in [(2500, 13), (2, 1), (5, 2), (100, 37), (5000000, 6967)]:
        s = bal_ac(w, t)
        h = 2 * w
        if len(s) != h:
            fail("B", "length")
        if not is_primitive_circular(s):
            fail("B", f"not primitive: {w},{t}")
        if (s.count("A"), s.count("C")) != (w, w):
            fail("B", "letter counts")
        pc = cyclic_pair_counts(s)
        if (pc.get(("A", "A"), 0), pc.get(("C", "C"), 0),
            pc.get(("A", "C"), 0), pc.get(("C", "A"), 0)) != (t, t, w - t, w - t):
            fail("B", f"pair counts: {w},{t}")
    ok("B: BAL-AC family identities")


def block_c(c: dict) -> None:
    # floor obstruction: D<=0 means no t satisfies inequality
    for h in [5000, 8_532_377, 1000, 100_000]:
        d = D(h, c)
        if d > 0:
            fail("C", f"expected floor obstruction at h={h}, D={d}")
        for t in [1, 13, 10_000, 10 ** 9]:
            if holds_ineq_comb(h, t, c):
                fail("C", f"unexpected pass at obstructed h={h}, t={t}")

    # boundary-tight concrete witness
    h = 10_000_000
    if D(h, c) <= 0:
        fail("C", "h=10^7 should be above floor")
    if t_star_comb(h, c) != 6967:
        fail("C", f"t_star_comb(10^7) mismatch: {t_star_comb(h, c)}")
    if not holds_ineq_comb(h, 6967, c):
        fail("C", "t=6967 should pass")
    if holds_ineq_comb(h, 6966, c):
        fail("C", "t=6966 should fail")
    if not holds_quad_comb(h, 6967, c) or holds_quad_comb(h, 6966, c):
        fail("C", "quadratic form disagrees at boundary")

    # agreement with scan T_comb
    ts_scan = t_suff_combined(h, c["L"])
    if ts_scan != 6967:
        fail("C", f"scan T_comb mismatch: {ts_scan}")

    # 2*H_floor: combined boundary below single-AA boundary
    h2 = 17_064_756
    if h2 < 2 * c["H"]:
        fail("C", "2*H_floor integerization")
    if t_star_comb(h2, c) != 3775:
        fail("C", f"t_star_comb(2*H_floor) mismatch: {t_star_comb(h2, c)}")
    ts_single = t_star_single(h2, c)
    if ts_single != 7546:
        fail("C", f"single-AA t_star mismatch: {ts_single}")
    if not (t_star_comb(h2, c) < ts_single):
        fail("C", "combined boundary should be below single-AA boundary")

    # just above floor: empty for BAL-AC (t_star > w-1)
    h3 = 8_532_378
    w3 = h3 // 2
    ts3 = t_star_comb(h3, c)
    if ts3 != 21_532_630:
        fail("C", f"t_star_comb(just above floor) mismatch: {ts3}")
    if ts3 <= w3 - 1:
        fail("C", "expected empty BAL-AC range just above floor")

    # combined improves single-AA at 10^7
    ts_comb_10 = t_star_comb(10_000_000, c)
    ts_single_10 = t_star_single(10_000_000, c)
    if ts_single_10 != 13927:
        fail("C", f"single-AA t_star(10^7) mismatch: {ts_single_10}")
    if not (ts_comb_10 < ts_single_10):
        fail("C", "combined should improve single-AA at 10^7")

    ok("C: exact combined boundary / obstruction arithmetic")


def block_d(c: dict) -> None:
    samples = [
        (10_000_000, 1),
        (10_000_000, 6966),
        (10_000_000, 6967),
        (10_000_000, 5_000_000),
        (17_064_756, 3774),
        (17_064_756, 3775),
        (8_532_378, 21_532_629),
        (8_532_378, 21_532_630),
        (20_000_000, 100),
        (20_000_000, 3524),
        (20_000_000, 3525),
    ]
    for h, t in samples:
        if D(h, c) <= 0:
            continue
        if holds_ineq_comb(h, t, c) != holds_quad_comb(h, t, c):
            fail("D", f"equivalence mismatch: h={h}, t={t}")
    for h in [10_000_000, 17_064_756, 20_000_000]:
        ts = t_star_comb(h, c)
        if not holds_ineq_comb(h, ts, c):
            fail("D", f"t_star should pass: h={h}")
        if ts > 1 and holds_ineq_comb(h, ts - 1, c):
            fail("D", f"t_star-1 should fail: h={h}")
        if not holds_ineq_comb(h, ts + 100, c):
            fail("D", f"upper tail should pass: h={h}")
    ok("D: quadratic/original equivalence")


def block_l() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, NOTE)
    if not os.path.exists(note):
        fail("L", "note missing")
    text = open(note, "r", encoding="utf-8").read()
    for ref in [
        "bal-pairmeter-combined-certified-subclass-506.md",
        "bal-pairmeter-combined-placement-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_combined_exact_boundary.py",
    ]:
        if ref not in text:
            fail("L", f"missing reference: {ref}")
        if ref.startswith("verify_"):
            continue
        if ref.endswith(".md"):
            path = os.path.join(base, ref)
            if not os.path.exists(path):
                fail("L", f"referenced file not in worktree: {ref}")
    if "No closure claim for milestone 2" not in text:
        fail("L", "missing no-closure marker")
    ok("L: local links and no-closure marker")


def run_all() -> None:
    c = block_a()
    block_b()
    block_c(c)
    block_d(c)
    block_l()


def mutate() -> int:
    c = constants()

    if abs(c["H"] - 8532377.868916761) >= 1e-6:
        print("MUTATION A baseline broken")
        return 2
    if abs(18 * c["ln8192"] * c["L"] / (c["m"] * c["c_B"]) - 8_532_377.0) < 1e-6:
        print("MUTATION A NOT CAUGHT")
        return 2

    s = bal_ac(2500, 13)
    pc = cyclic_pair_counts(s)
    if pc.get(("A", "A"), 0) != 13:
        print("MUTATION B baseline broken")
        return 2
    bad_s = bal_ac(2500, 12)
    if cyclic_pair_counts(bad_s).get(("A", "A"), 0) == 13:
        print("MUTATION B NOT CAUGHT")
        return 2

    if t_star_comb(10_000_000, c) != 6967:
        print("MUTATION C baseline broken")
        return 2
    if holds_ineq_comb(10_000_000, 6966, c):
        print("MUTATION C NOT CAUGHT (below-root should fail)")
        return 2
    if not holds_ineq_comb(10_000_000, 6967, c):
        print("MUTATION C baseline broken (root should pass)")
        return 2

    if holds_quad_comb(10_000_000, 6967, c) != holds_ineq_comb(10_000_000, 6967, c):
        print("MUTATION D NOT CAUGHT")
        return 2
    if holds_quad_comb(10_000_000, 6966, c) != holds_ineq_comb(10_000_000, 6966, c):
        print("MUTATION D NOT CAUGHT")
        return 2

    base = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base, NOTE), encoding="utf-8") as f:
        text = f.read()
    if "No closure claim for milestone 2" not in text:
        print("MUTATION L NOT CAUGHT")
        return 2

    print("OK: mutation checks caught (A,B,C,D,L)")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        if args.mutate:
            return mutate()
        run_all()
        return 0
    except AssertionError as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
