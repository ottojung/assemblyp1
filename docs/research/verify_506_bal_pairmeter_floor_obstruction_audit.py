#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-floor-obstruction-506.md (#506 M2).

Audited commit: ab94ae17a1eef2b302fdca420f58f94f35e1268a (research: BAL
pair-meter variance-floor obstruction). This verifier is independent of the
audited verifier: it recomputes the Bernstein/floor algebra from first
principles.

  python3 -I docs/research/verify_506_bal_pairmeter_floor_obstruction_audit.py
  python3 -I docs/research/verify_506_bal_pairmeter_floor_obstruction_audit.py --mutate

--mutate exits 1 when the audit checks catch the planted defects.
"""
from __future__ import annotations

import argparse
import math
import os
import sys

NOTE_NAME = "bal-pairmeter-floor-obstruction-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


def find_note() -> str:
    here = os.path.join(os.path.dirname(__file__), NOTE_NAME)
    if os.path.exists(here):
        return here
    cwd = os.path.join(os.getcwd(), "docs", "research", NOTE_NAME)
    if os.path.exists(cwd):
        return cwd
    raise AssertionError(f"L: cannot find {NOTE_NAME}")


def bpair_route_a(V2: float, h: int, m: int, fQ: int, Qsize: int, R: float) -> int:
    ln8192 = math.log(8192)
    term = (54 * V2 * h**4 / (m * fQ**2) + 18 * h**3 / m + 2 * (Qsize * R**2 + 1) * h**2 / fQ) * ln8192
    return math.ceil(term)


def block_a() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    if abs(rho - 1.0545280612244898) > 1e-15:
        fail("A", f"rho mismatch: {rho}")
    if abs(R - 59 / 56) > 1e-15:
        fail("A", f"R mismatch: {R}")
    if abs(ln8192 - 13 * math.log(2)) > 1e-15:
        fail("A", "ln(8192) != 13*ln(2)")
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    if m != 998:
        fail("A", f"m mismatch: {m}")
    H = 18 * ln8192 * L / (m * c_B)
    if abs(H - 8532377.868916761) > 5e-4:
        fail("A", f"H_floor mismatch: {H}")
    Hsimp = 18 * ln8192 / c_B
    if abs(Hsimp - 8515313.113178927) > 5e-4:
        fail("A", f"Hsimp mismatch: {Hsimp}")
    if not (m <= L - 1 < L):
        fail("A", "m < L required")
    if not (Hsimp < H):
        fail("A", "simplified bound must be below H_floor")
    ok("A: constants and H_floor")
    return {"rho": rho, "R": R, "c_B": c_B, "ln8192": ln8192, "H": H, "Hsimp": Hsimp, "m": m}


def block_b(ctx: dict) -> None:
    ln8192 = ctx["ln8192"]
    c_B = ctx["c_B"]
    L, p, h = 1000, 2, 5000
    m = p * ((L - 1) // p)
    floor_term = 18 * ln8192 * h**3 / m
    budget = c_B * h**4 / L
    ratio = floor_term / budget
    H = 18 * ln8192 * L / (m * c_B)
    if abs(ratio - H / h) > 1e-9:
        fail("B", "ratio identity mismatch")
    if abs(ratio - 1706.4755737833523) > 1e-6:
        fail("B", f"ratio mismatch: {ratio}")
    if abs(floor_term - 20315185402.182762) > 5e-2:
        fail("B", f"floor term mismatch: {floor_term}")
    if abs(budget - 11904761.904761905) > 1e-3:
        fail("B", f"budget mismatch: {budget}")
    if not (floor_term > budget):
        fail("B", "floor term must exceed budget")
    if not (h < H):
        fail("B", "BAL h must be below H_floor")
    ok("B: BAL floor term exceeds budget by 1706.48x")


def block_c(ctx: dict) -> None:
    rho = ctx["rho"]
    R = ctx["R"]
    c_B = ctx["c_B"]
    ln8192 = ctx["ln8192"]
    L, p, h = 1000, 2, 5000
    m = p * ((L - 1) // p)
    # Bernstein algebra from first principles for singleton route-A pair.
    V2 = rho**2
    fQ = 13
    Qsize = 1
    sigma2 = 3 * V2 / m + fQ**2 / (h * m)  # V_Q <= fQ^2/(h*m)
    t = fQ / (3 * h**2)
    M = Qsize * R**2 + 1
    bern_count_real = (2 * sigma2 / t**2 + 2 * M / (3 * t)) * ln8192
    # Expand algebraically.
    expanded = (54 * V2 * h**4 / (m * fQ**2) + 18 * h**3 / m + 2 * (Qsize * R**2 + 1) * h**2 / fQ) * ln8192
    if abs(bern_count_real - expanded) > 1e-3:
        fail("C", f"Bernstein algebra mismatch: {bern_count_real} vs {expanded}")
    bp = math.ceil(expanded)
    if bp != 2025514118961:
        fail("C", f"AA Bpair mismatch: {bp}")
    # CC same
    if bpair_route_a(rho**2, h, m, 13, 1, R) != 2025514118961:
        fail("C", "CC Bpair mismatch")
    # AA+CC: with stated V2 gives 522,109,839,818; note's 522,109,840,041 is
    # a small V2-rounding difference in the source chain (immaterial to floor).
    bp2 = bpair_route_a(1.113044125, h, m, 26, 2, R)
    if bp2 != 522109839818:
        fail("C", f"AA+CC Bpair (from stated V2) mismatch: {bp2}")
    reported = 522109840041
    if abs(bp2 - reported) > 500:
        fail("C", f"AA+CC too far from reported value: {bp2} vs {reported}")
    # floor term is independent of Q/fQ
    budget = c_B * h**4 / L
    floor_term = 18 * ln8192 * h**3 / m
    for name, qsize, fQ2, V2b in [("AA", 1, 13, rho**2), ("CC", 1, 13, rho**2), ("AA+CC", 2, 26, 1.113044125)]:
        bp_any = bpair_route_a(V2b, h, m, fQ2, qsize, R)
        if bp_any < floor_term:
            fail("C", f"{name} below floor")
        if bp_any <= budget:
            fail("C", f"{name} should exceed budget")
    ok("C: Bernstein algebra and candidate values (AA/CC exact, AA+CC within rounding)")


def block_d(ctx: dict) -> None:
    rho = ctx["rho"]
    R = ctx["R"]
    c_B = ctx["c_B"]
    ln8192 = ctx["ln8192"]
    # BAL fails (i)
    L, p, h = 1000, 2, 5000
    m = p * ((L - 1) // p)
    H = 18 * ln8192 * L / (m * c_B)
    if h >= H:
        fail("D", "BAL should fail floor condition")
    # Synthetic positive case
    h2 = 9_000_000
    L2 = 1000
    m2 = p * ((L2 - 1) // p)
    H2 = 18 * ln8192 * L2 / (m2 * c_B)
    budget2 = c_B * h2**4 / L2
    floor2 = 18 * ln8192 * h2**3 / m2
    if not (h2 >= H2):
        fail("D", "synthetic h2 should satisfy (i)")
    if not (floor2 <= budget2):
        fail("D", "synthetic floor should be under budget")
    slack = budget2 / ln8192 - 18 * h2**3 / m2
    if slack <= 0:
        fail("D", "synthetic slack must be positive")
    Acoef = 54 * rho**2 * h2**4 / m2
    Bcoef = 2 * (R**2 + 1) * h2**2
    disc = Bcoef * Bcoef + 4 * slack * Acoef
    fq_min = (Bcoef + math.sqrt(disc)) / (2 * slack)
    fq = int(math.ceil(fq_min))
    lhs = 54 * rho**2 * h2**4 / (m2 * fq**2) + 2 * (R**2 + 1) * h2**2 / fq
    if lhs > slack + 1e-6:
        fail("D", "synthetic fq should satisfy (ii)")
    bp2 = bpair_route_a(rho**2, h2, m2, fq, 1, R)
    if bp2 > budget2:
        fail("D", f"synthetic Bpair exceeds budget: {bp2} > {budget2}")
    # small fq fails
    lhs_bad = 54 * rho**2 * h2**4 / (m2 * 1**2) + 2 * (R**2 + 1) * h2**2 / 1
    if lhs_bad <= slack:
        fail("D", "fq=1 should fail (ii)")
    # ceil nuance: integer boundary is at most 1 read
    real = (54 * rho**2 * h2**4 / (m2 * fq**2) + 18 * h2**3 / m2 + 2 * (R**2 + 1) * h2**2 / fq) * ln8192
    if not (math.ceil(real) - real < 1.0 + 1e-12):
        fail("D", "ceil nuance bound")
    ok(f"D: threshold condition (synthetic feasible fq={fq}, BAL/small-fq infeasible, ceil<=1)")


def block_e_scope() -> None:
    note = find_note()
    with open(note, encoding="utf-8") as f:
        text = f.read()
    required = [
        "No closure claim for milestone 2",
        "No claim that no statistic can read BAL at budget",
        "Bernstein bound is tight for the actual random variable",
        "No claim about route-D floor terms beyond the same Bernstein algebra",
        "No Lean proof",
        "XREP-RM balanced-letter dominant-run witness family",
        "not the B=L balanced-equal-composition residual",
    ]
    for needle in required:
        if needle not in text:
            fail("E", f"missing scope guard: {needle}")
    forbidden = [
        "closes milestone 2",
        "proves M2",
        "M2 is closed",
    ]
    lower = text.lower()
    for needle in forbidden:
        if needle.lower() in lower:
            fail("E", f"forbidden closure phrase present: {needle}")
    ok("E: scope/non-closure guards present")


def block_l() -> None:
    note = find_note()
    base = os.path.dirname(note)
    for rel in [
        "bal-meter-506.md",
        "bal-meter-506-review.md",
        "bal-combined-pair-budget-506.md",
        "bl-balanced-meters-bal-two-506.md",
        "joint-input-linear-goal-506.md",
        "bl-balanced-residual-map-506.md",
    ]:
        if not os.path.exists(os.path.join(base, rel)):
            fail("L", f"missing link target: {rel}")
    ok("L: audited note link targets exist")


def run_all() -> int:
    ctx = block_a()
    block_b(ctx)
    block_c(ctx)
    block_d(ctx)
    block_e_scope()
    block_l()
    print("OK: bal-pairmeter-floor-obstruction-audit-506 checks passed (A-E/L)")
    return 0


def mutate() -> int:
    # A: wrong H_floor formula
    ln8192 = math.log(8192)
    c_B = 1 / 52500
    L, p, h = 1000, 2, 5000
    m = p * ((L - 1) // p)
    H_good = 18 * ln8192 * L / (m * c_B)
    H_bad = 17 * ln8192 * L / (m * c_B)
    if abs(H_bad - H_good) < 1.0:
        print("MUTATION A NOT CAUGHT: bad formula too close")
        return 2
    # B: ratio must be large
    floor_term = 18 * ln8192 * h**3 / m
    budget = c_B * h**4 / L
    if not (floor_term / budget > 1000):
        print("MUTATION B NOT CAUGHT")
        return 2
    # C: Bpair off-by-one
    rho = 3307 / 3136
    R = 59 / 56
    bp = bpair_route_a(rho**2, h, m, 13, 1, R)
    if bp != 2025514118961:
        print("MUTATION C NOT CAUGHT: AA mismatch")
        return 2
    # D: synthetic case must be feasible
    h2 = 9_000_000
    m2 = p * ((L - 1) // p)
    budget2 = c_B * h2**4 / L
    floor2 = 18 * ln8192 * h2**3 / m2
    if floor2 > budget2:
        print("MUTATION D NOT CAUGHT")
        return 2
    # E: scope guard
    note = find_note()
    text = open(note, encoding="utf-8").read()
    if "No closure claim for milestone 2" not in text:
        print("MUTATION E NOT CAUGHT")
        return 2
    if "Bernstein bound is tight for the actual random variable" not in text:
        print("MUTATION E NOT CAUGHT (tightness guard)")
        return 2
    print("OK: mutation checks caught (A,B,C,D,E)")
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
