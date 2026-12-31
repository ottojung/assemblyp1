#!/usr/bin/env python3
"""Verifier for bal-pairmeter-routeD-exact-boundary-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os
import sys

NOTE = "bal-pairmeter-routeD-exact-boundary-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    H_A = 18 * ln8192 * L / (m * c_B)          # route-A floor
    H_D = 9 * L * ln8192 / (2 * m * c_B)        # route-D floor = H_A/4
    return {"rho": rho, "R": R, "c_B": c_B, "ln8192": ln8192,
            "L": L, "p": p, "m": m, "H_A": H_A, "H_D": H_D}


def D(h: int, c: dict) -> float:
    return c["c_B"] * h**4 / (c["L"] * c["ln8192"]) - (9.0 / 2.0) * h**3 / c["m"]


def Acoef(h: int, c: dict) -> float:
    return (27.0 / 2.0) * c["rho"] ** 2 * h**4 / c["m"]


def Bcoef(h: int, c: dict) -> float:
    return (c["R"] ** 2 + 1) * h**2


def t_star(h: int, c: dict) -> int:
    d = D(h, c)
    if d <= 0:
        raise ValueError("D<=0")
    a = Acoef(h, c)
    b = Bcoef(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq(h: int, t: int, c: dict) -> bool:
    return Acoef(h, c) / (t * t) + Bcoef(h, c) / t <= D(h, c)


def holds_quad(h: int, t: int, c: dict) -> bool:
    return D(h, c) * t * t - Bcoef(h, c) * t - Acoef(h, c) >= 0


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
    if c["m"] != 998:
        fail("A", f"m mismatch: {c['m']}")
    if abs(c["H_D"] - c["H_A"] / 4.0) > 1e-6:
        fail("A", "H_D should be H_A/4")
    # H_D numeric
    if abs(c["H_D"] - 2133094.4672291903) > 1e-6:
        fail("A", f"H_D mismatch: {c['H_D']}")
    # floor boundary: D<=0 below, D>0 just above (even h)
    if D(2_133_094, c) > 0:
        fail("A", "D should be <=0 at h just below H_D")
    if D(2_133_096, c) <= 0:
        fail("A", "D should be >0 just above H_D")
    ok("A: constants and H_D floor")
    return c


def block_b() -> None:
    for w, t in [(2500, 13), (2, 1), (5, 2), (100, 37), (5000000, 13927)]:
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
    for h in [5000, 2_133_094, 1000, 100_000]:
        d = D(h, c)
        if d > 0:
            fail("C", f"expected floor obstruction at h={h}, D={d}")
        for t in [1, 13, 10_000, 10**9]:
            if holds_ineq(h, t, c):
                fail("C", f"unexpected pass at obstructed h={h}, t={t}")

    # boundary-tight concrete witness
    h = 10_000_000
    if D(h, c) <= 0:
        fail("C", "h=10^7 should be above floor")
    if t_star(h, c) != 3008:
        fail("C", f"t_star(10^7) mismatch: {t_star(h, c)}")
    if not holds_ineq(h, 3008, c):
        fail("C", "t=3008 should pass")
    if holds_ineq(h, 3007, c):
        fail("C", "t=3007 should fail")
    if not holds_quad(h, 3008, c) or holds_quad(h, 3007, c):
        fail("C", "quadratic form disagrees at boundary")

    # 2*H_D comparison
    h2 = 4_266_190  # >= 2*H_D
    if h2 < 2 * c["H_D"]:
        fail("C", "2*H_D integerization")
    ts2 = t_star(h2, c)
    # threshold must be nonempty: ts2 <= h2//2 - 1
    if ts2 > h2 // 2 - 1:
        fail("C", f"2*H_D should be nonempty: ts={ts2}, w-1={h2//2-1}")

    # just above floor: empty for BAL-AC
    h3 = 2_133_096
    w3 = h3 // 2
    ts3 = t_star(h3, c)
    if ts3 != 3_147_107:
        fail("C", f"t_star(just above floor) mismatch: {ts3}")
    if ts3 <= w3 - 1:
        fail("C", "expected empty BAL-AC range just above floor")

    ok("C: exact boundary / obstruction arithmetic")


def block_d(c: dict) -> None:
    samples = [
        (10_000_000, 1),
        (10_000_000, 3007),
        (10_000_000, 3008),
        (10_000_000, 5_000_000),
        (4_266_190, 1000),
        (4_266_190, 500000),
        (2_133_096, 3_147_106),
        (2_133_096, 3_147_107),
        (20_000_000, 100),
        (20_000_000, 1500),
        (20_000_000, 2000),
    ]
    for h, t in samples:
        if D(h, c) <= 0:
            continue
        if holds_ineq(h, t, c) != holds_quad(h, t, c):
            fail("D", f"equivalence mismatch: h={h}, t={t}")
    for h in [10_000_000, 4_266_190, 20_000_000]:
        ts = t_star(h, c)
        if not holds_ineq(h, ts, c):
            fail("D", f"t_star should pass: h={h}")
        if ts > 1 and holds_ineq(h, ts - 1, c):
            fail("D", f"t_star-1 should fail: h={h}")
        if not holds_ineq(h, ts + 100, c):
            fail("D", f"upper tail should pass: h={h}")
    ok("D: quadratic/original equivalence")


def block_l() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, NOTE)
    if not os.path.exists(note):
        fail("L", "note missing")
    text = open(note, "r", encoding="utf-8").read()
    for ref in [
        "bal-meter-506.md",
        "bal-combined-pair-budget-506.md",
        "medium-and-dominant-runs-506.md",
        "xreprm-remaining-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        if ref not in text:
            fail("L", f"missing reference: {ref}")
    for ref in ["verify_506_bal_pairmeter_routeD_exact_boundary.py"]:
        if ref not in text:
            fail("L", f"missing self-reference: {ref}")
    ok("L: local links")


def run_all() -> None:
    c = block_a()
    block_b()
    block_c(c)
    block_d(c)
    block_l()


def mutate() -> int:
    c = constants()

    # A: H_D must match
    if abs(c["H_D"] - 2133094.4672291903) >= 1e-6:
        print("MUTATION A baseline broken")
        return 2
    if abs(c["H_D"] - 2_133_094.0) < 1e-6:
        print("MUTATION A NOT CAUGHT")
        return 2

    # B: construction counts must match
    s = bal_ac(2500, 13)
    pc = cyclic_pair_counts(s)
    if pc.get(("A", "A"), 0) != 13:
        print("MUTATION B baseline broken")
        return 2
    bad_s = bal_ac(2500, 12)
    if cyclic_pair_counts(bad_s).get(("A", "A"), 0) == 13:
        print("MUTATION B NOT CAUGHT")
        return 2

    # C: boundary must be tight at the concrete witness
    if t_star(10_000_000, c) != 3008:
        print("MUTATION C baseline broken")
        return 2
    if holds_ineq(10_000_000, 3007, c):
        print("MUTATION C NOT CAUGHT (below-root should fail)")
        return 2
    if not holds_ineq(10_000_000, 3008, c):
        print("MUTATION C baseline broken (root should pass)")
        return 2

    # D: quadratic equivalence / tail
    if holds_quad(10_000_000, 3008, c) != holds_ineq(10_000_000, 3008, c):
        print("MUTATION D NOT CAUGHT")
        return 2
    if holds_quad(10_000_000, 3007, c) != holds_ineq(10_000_000, 3007, c):
        print("MUTATION D NOT CAUGHT")
        return 2

    # L: note must contain no-closure claim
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
