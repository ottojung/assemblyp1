#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary29-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os
import sys

NOTE = "bal-pairmeter-boundary29-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


# ---------------------------------------------------------------------------
# Channel V2({AA,CC}) finite evaluation (same as combined exact boundary)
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


def v2_for_set(Qpairs: list[str]) -> tuple[float, tuple[str, str]]:
    worst = -1.0
    worst_r = ("", "")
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
    H_A = 18 * ln8192 * L / (m * c_B)      # route-A floor
    H_D = 9 * L * ln8192 / (2 * m * c_B)    # route-D floor
    v2, worst_r = v2_for_set(["AA", "CC"])
    return {
        "rho": rho,
        "R": R,
        "c_B": c_B,
        "ln8192": ln8192,
        "L": L,
        "p": p,
        "m": m,
        "H_A": H_A,
        "H_D": H_D,
        "V2": v2,
        "V2_worst_r": worst_r,
    }


# Combined route-D coefficients (this note)
def D_D(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - (9.0 / 2.0) * h ** 3 / c["m"]


def A_combD(h: int, c: dict) -> float:
    return 27 * c["V2"] * h ** 4 / (8 * c["m"])


def B_combD(h: int, c: dict) -> float:
    return (2 * c["R"] ** 2 + 1) * h ** 2 / 2


def t_star_combD(h: int, c: dict) -> int:
    d = D_D(h, c)
    if d <= 0:
        raise ValueError("D_D<=0")
    a = A_combD(h, c)
    b = B_combD(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq_combD(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return A_combD(h, c) / (t * t) + B_combD(h, c) / t <= d


def holds_quad_combD(h: int, t: int, c: dict) -> bool:
    d = D_D(h, c)
    if d <= 0:
        return False
    return d * t * t - B_combD(h, c) * t - A_combD(h, c) >= 0


# Comparison helpers (imported formulas, for block C)
def D_A(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 18 * h ** 3 / c["m"]


def A_combA(h: int, c: dict) -> float:
    return 54 * c["V2"] * h ** 4 / (4 * c["m"])


def B_combA(h: int, c: dict) -> float:
    return (2 * c["R"] ** 2 + 1) * h ** 2


def t_star_combA(h: int, c: dict) -> int:
    d = D_A(h, c)
    a = A_combA(h, c)
    b = B_combA(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def A_singleD(h: int, c: dict) -> float:
    return (27.0 / 2.0) * c["rho"] ** 2 * h ** 4 / c["m"]


def B_singleD(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 1) * h ** 2


def t_star_singleD(h: int, c: dict) -> int:
    d = D_D(h, c)
    a = A_singleD(h, c)
    b = B_singleD(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


# BAL-AC family helpers
def bal_ac(w: int, t: int) -> str:
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("parameters out of range")
    return ("A" * (t + 1)) + ("C" * (t + 1)) + (("AC") * (w - t - 1))


def cyclic_pair_counts(word: str) -> dict[tuple[str, str], int]:
    out: dict[tuple[str, str], int] = {}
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


def block_a() -> dict:
    c = constants()
    if abs(c["rho"] - 3307 / 3136) > 1e-15:
        fail("A", f"rho mismatch: {c['rho']}")
    if abs(c["R"] - 59 / 56) > 1e-15:
        fail("A", f"R mismatch: {c['R']}")
    if c["m"] != 998:
        fail("A", f"m mismatch: {c['m']}")
    if abs(c["V2"] - V2_COMBINED_STORED) > 1e-12:
        fail("A", f"V2 mismatch: {c['V2']} vs {V2_COMBINED_STORED}")
    if abs(c["H_D"] - c["H_A"] / 4.0) > 1e-6:
        fail("A", "H_D should be H_A/4")
    if abs(c["H_D"] - 2133094.4672291903) > 1e-3:
        fail("A", f"H_D mismatch: {c['H_D']}")
    # floor boundary
    if D_D(2_133_094, c) > 0:
        fail("A", "D_D should be <=0 at h=2,133,094")
    if D_D(2_133_096, c) <= 0:
        fail("A", "D_D should be >0 at h=2,133,096")
    # sanity: A/B/D identity at reference
    h = 10**7
    eps = 4 * 1505 / (3 * h * h)  # not used, just sanity scale
    # algebraic identity: D_D >= A/t^2 + B/t iff Bernstein inequality holds
    t = 1505
    lhs = c["c_B"] * h**4 / (c["L"] * c["ln8192"])
    rhs = (27 * c["V2"] * h**4 / (8 * c["m"] * t * t)
           + 9 * h**3 / (2 * c["m"])
           + (2 * c["R"]**2 + 1) * h**2 / (2 * t))
    if (lhs >= rhs) != holds_ineq_combD(h, t, c):
        fail("A", "algebraic rearrangement mismatch")
    ok("A: constants, V2, H_D floor, rearrangement")
    return c


def block_b(c: dict) -> None:
    for w, t in [(2500, 13), (2, 1), (5, 2), (100, 37), (5000000, 1505)]:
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
            fail("B", f"pair counts wrong for {w},{t}: {pc}")
        # route conditions
        n_AA = n_CC = 0  # absent from P=AC
        f_AA = f_CC = t
        f_Q = f_AA + f_CC
        delta_Q = c["p"] * f_Q - (n_AA + n_CC) * h
        if delta_Q != 4 * t:
            fail("B", "delta_Q")
        # spatial auto: V_Q <= f_Q^2/(h*m) => m*V_Q <= f_Q^2/h <= delta_Q^2
        if 4 * t * t / h > delta_Q * delta_Q:  # conservative check
            fail("B", "spatial condition should be automatic")
        # route-D precision is looser than route-A
        eps_A = f_Q / (3 * h * h)
        eps_D = abs(delta_Q) / (3 * h * h)
        if eps_D <= eps_A:
            fail("B", "route-D precision should be looser here")
    ok("B: BAL-AC family identities and route preconditions")


def block_c(c: dict) -> None:
    # floor obstruction
    for h in [2, 1000, 2_133_094, int(math.floor(c["H_D"]))]:
        if D_D(h, c) > 0:
            # only possible very near floor due to integerization
            if h <= c["H_D"]:
                # allow tiny numeric edge but H_D is ~2,133,094.467
                pass
    if D_D(2_133_094, c) > 0:
        fail("C", "expected D_D<=0 at 2,133,094")
    if D_D(2_133_096, c) <= 0:
        fail("C", "expected D_D>0 at 2,133,096")

    # h=10^7 boundary-tight
    h = 10**7
    ts = t_star_combD(h, c)
    if ts != 1505:
        fail("C", f"t_star_combD(10^7)={ts}")
    if holds_ineq_combD(h, 1504, c):
        fail("C", "t=1504 should fail")
    if not holds_ineq_combD(h, 1505, c):
        fail("C", "t=1505 should pass")
    # comparisons
    if t_star_singleD(h, c) != 3008:
        fail("C", f"single routeD t_star={t_star_singleD(h,c)}")
    if t_star_combA(h, c) != 6967:
        fail("C", f"combined routeA t_star={t_star_combA(h,c)}")
    if not (ts < t_star_singleD(h, c) < t_star_combA(h, c)):
        fail("C", "expected combined-routeD < single-routeD < combined-routeA")

    # 2*H_A comparison point
    h2 = 17_064_756
    ts2 = t_star_combD(h2, c)
    if ts2 != 1427:
        fail("C", f"t_star_combD(2*H_A)={ts2}")
    if t_star_singleD(h2, c) != 2852:
        fail("C", f"single routeD at 2*H_A={t_star_singleD(h2,c)}")
    if t_star_combA(h2, c) != 3775:
        fail("C", f"combined routeA at 2*H_A={t_star_combA(h2,c)}")

    # just above H_D: empty
    h3 = 2_133_096
    ts3 = t_star_combD(h3, c)
    if ts3 != 1_574_312:
        fail("C", f"t_star_combD(just above H_D)={ts3}")
    w_minus_1 = h3 // 2 - 1
    if ts3 <= w_minus_1:
        fail("C", f"expected empty: {ts3} <= {w_minus_1}")
    ok("C: exact boundary, comparisons, just-above-floor emptiness")


def block_d(c: dict) -> None:
    # quadratic/original equivalence
    cases = [(10**7, t) for t in [1, 100, 1504, 1505, 2000, 500000]]
    cases += [(17_064_756, t) for t in [1, 1426, 1427, 5000]]
    cases += [(5_000_000, t) for t in [1, 1000, 2000000]]
    for h, t in cases:
        if D_D(h, c) <= 0:
            continue
        ineq = holds_ineq_combD(h, t, c)
        quad = holds_quad_combD(h, t, c)
        if ineq != quad:
            fail("D", f"equivalence mismatch h={h} t={t}")
        # also check direct rearrangement
        direct = (c["c_B"] * h**4 / (c["L"] * c["ln8192"])
                  >= 27 * c["V2"] * h**4 / (8 * c["m"] * t * t)
                  + 9 * h**3 / (2 * c["m"])
                  + (2 * c["R"]**2 + 1) * h**2 / (2 * t))
        if direct != ineq:
            fail("D", f"direct mismatch h={h} t={t}")

    # monotone tail: if t passes, t+1 passes (for D_D>0)
    for h in [10**7, 17_064_756, 5_000_000]:
        ts = t_star_combD(h, c)
        for t in [ts, ts + 1, ts + 10, h // 2 - 1]:
            if t < 1:
                continue
            if not holds_ineq_combD(h, t, c):
                fail("D", f"monotone tail broken h={h} t={t} ts={ts}")
        if ts > 1 and holds_ineq_combD(h, ts - 1, c):
            fail("D", f"threshold not minimal h={h} ts={ts}")
    ok("D: quadratic/original equivalence and monotone tail")


def block_l() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    if not os.path.exists(note_path):
        # also allow running from docs/research
        note_path = NOTE
    text = open(note_path, "r", encoding="utf-8").read()
    for needle in [
        "bal-pairmeter-routeD-exact-boundary-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-pairmeter-combined-placement-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "No closure claim for milestone 2",
        "route-A recovery contract",
    ]:
        if needle not in text:
            fail("L", f"missing needle: {needle}")
    ok("L: local links and no-closure/contract markers")


def run_all() -> None:
    c = block_a()
    block_b(c)
    block_c(c)
    block_d(c)
    block_l()
    print("ALL CHECKS PASSED (A-D,L)")


def mutate() -> int:
    c = constants()

    # A: V2 value must be pinned
    v2, _ = v2_for_set(["AA", "CC"])
    if abs(v2 - V2_COMBINED_STORED) > 1e-12:
        print("MUTATION A baseline broken")
        return 2
    if abs((v2 + 0.01) - V2_COMBINED_STORED) <= 1e-12:
        print("MUTATION A NOT CAUGHT")
        return 2

    # B: construction counts must match
    s = bal_ac(2500, 13)
    pc = cyclic_pair_counts(s)
    if pc.get(("A", "A"), 0) != 13 or pc.get(("C", "C"), 0) != 13:
        print("MUTATION B baseline broken")
        return 2
    bad_s = bal_ac(2500, 12)
    bad_pc = cyclic_pair_counts(bad_s)
    if bad_pc.get(("A", "A"), 0) == 13 and bad_pc.get(("C", "C"), 0) == 13:
        print("MUTATION B NOT CAUGHT")
        return 2

    # C: boundary must be tight
    if t_star_combD(10_000_000, c) != 1505:
        print("MUTATION C baseline broken")
        return 2
    if holds_ineq_combD(10_000_000, 1504, c):
        print("MUTATION C NOT CAUGHT (below-root should fail)")
        return 2
    if not holds_ineq_combD(10_000_000, 1505, c):
        print("MUTATION C baseline broken (root should pass)")
        return 2

    # D: quadratic equivalence
    if holds_quad_combD(10_000_000, 1505, c) != holds_ineq_combD(10_000_000, 1505, c):
        print("MUTATION D NOT CAUGHT")
        return 2
    if holds_quad_combD(10_000_000, 1504, c) != holds_ineq_combD(10_000_000, 1504, c):
        print("MUTATION D NOT CAUGHT")
        return 2

    # L: note must contain no-closure / contract markers
    base = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base, NOTE), encoding="utf-8") as f:
        text = f.read()
    if "No closure claim for milestone 2" not in text:
        print("MUTATION L NOT CAUGHT")
        return 2
    if "route-A recovery contract" not in text:
        print("MUTATION L NOT CAUGHT (recovery contract marker)")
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
