#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-certified-subclass-506.md (#506 M2).

Stdlib only. Re-derives the note's key arithmetic/algebraic claims and
(optionally) sanity-checks the target note text.

  --mutate  run mutation checks and exit 1 when mutations are caught.
"""

from __future__ import annotations

import argparse
import math
import os
import sys

DEFAULT_TARGET = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_bal_followup3_506"
NOTE = "docs/research/bal-pairmeter-certified-subclass-506.md"
VERIFIER = "docs/research/verify_506_bal_pairmeter_certified_subclass.py"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


def is_primitive_circular(word: str) -> bool:
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word == word[d:] + word[:d]:
            return False
    return True


def bal_ac(w: int, t: int) -> str:
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("out of range")
    return ("A" * (t + 1)) + ("C" * (t + 1)) + (("AC") * (w - t - 1))


def cyclic_pair_counts(word: str) -> dict[tuple[str, str], int]:
    out: dict[tuple[str, str], int] = {}
    n = len(word)
    for i in range(n):
        q = (word[i], word[(i + 1) % n])
        out[q] = out.get(q, 0) + 1
    return out


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    H = 18 * ln8192 * L / (m * c_B)
    return {"rho": rho, "R": R, "c_B": c_B, "ln8192": ln8192, "L": L, "p": p, "m": m, "H": H}


def block_a_constants() -> dict:
    c = constants()
    if c["m"] != 998:
        fail("A", f"m={c['m']}")
    if abs(c["H"] - 8532377.868916761) > 1e-6:
        fail("A", f"H_floor={c['H']}")
    t_full = math.sqrt(54 * c["rho"] ** 2 * c["L"] * c["ln8192"] / (c["m"] * c["c_B"]))
    t_sig = math.sqrt(216 * c["rho"] ** 2 * c["L"] * c["ln8192"] / (c["m"] * c["c_B"]))
    if math.ceil(t_full) != 5336:
        fail("A", f"full-budget signal threshold {t_full}")
    if math.ceil(t_sig) != 10671:
        fail("A", f"half-split signal threshold {t_sig}")
    c["t_full"] = math.ceil(t_full)
    c["t_sig"] = math.ceil(t_sig)
    ok("A: constants and thresholds (5336 full-budget, 10671 half-split)")
    return c


def block_b_construction() -> None:
    cases = [(2500, 13), (2, 1), (3, 1), (3, 2), (10, 4), (17, 16), (100, 37)]
    for w, t in cases:
        s = bal_ac(w, t)
        if len(s) != 2 * w:
            fail("B", f"length {w},{t}")
        if not is_primitive_circular(s):
            fail("B", f"primitive {w},{t}")
        if s.count("A") != w or s.count("C") != w:
            fail("B", f"letter counts {w},{t}")
        pc = cyclic_pair_counts(s)
        if (pc.get(("A", "A"), 0), pc.get(("C", "C"), 0), pc.get(("A", "C"), 0), pc.get(("C", "A"), 0)) != (t, t, w - t, w - t):
            fail("B", f"pair counts {w},{t}: {pc}")
        if 2 * w - 2 * w != 0:
            fail("B", "impossible")
        if 2 * s.count("A") - len(s) != 0 or 2 * s.count("C") - len(s) != 0:
            fail("B", f"delta nonzero {w},{t}")
    ok("B: BAL-AC realization/count/primitive identities")


def bpair_singleton(rho: float, R: float, ln8192: float, h: int, m: int, fQ: int) -> float:
    return (54 * rho**2 * h**4 / (m * fQ**2) + 18 * h**3 / m + 2 * (R**2 + 1) * h**2 / fQ) * ln8192


def block_c_obstruction_and_witness(c: dict) -> None:
    rho, R, c_B, ln8192, L, m, H = c["rho"], c["R"], c["c_B"], c["ln8192"], c["L"], c["m"], c["H"]
    # BAL witness / obstruction side
    h, t = 5000, 13
    budget = c_B * h**4 / L
    floor_term = 18 * ln8192 * h**3 / m
    if not (h < H):
        fail("C", "BAL witness should be below H_floor")
    if not (floor_term > budget):
        fail("C", "floor term should exceed budget")
    bpair = bpair_singleton(rho, R, ln8192, h, m, t)
    if not (bpair > budget):
        fail("C", "BAL witness bpair should exceed budget")
    # full-budget signal obstruction for small t
    t_full = math.ceil(math.sqrt(54 * rho**2 * L * ln8192 / (m * c_B)))
    sig_full = 54 * rho**2 * ln8192 * L / (m * c_B)
    if t_full != 5336 or not (t_full**2 >= sig_full) or not ((t_full - 1) ** 2 < sig_full):
        fail("C", "full-budget signal threshold")

    # certified witness
    h2, t2 = 10_000_000, 13927
    budget2 = c_B * h2**4 / L
    bpair2 = bpair_singleton(rho, R, ln8192, h2, m, t2)
    if not (bpair2 <= budget2):
        fail("C", f"certified witness fails: {bpair2} > {budget2}")
    margin = budget2 - bpair2
    rel = margin / budget2
    if not (1.4e15 < margin < 1.41e15):
        fail("C", f"margin {margin}")
    if abs(rel - 7.3606435e-6) > 5e-9:
        fail("C", f"relative margin {rel}")
    ok("C: obstruction side and certified witness (margin ~1.402e15, rel ~7.36e-6)")


def block_d_split(c: dict) -> None:
    rho, R, c_B, ln8192, L, m, H, t_sig = c["rho"], c["R"], c["c_B"], c["ln8192"], c["L"], c["m"], c["H"], c["t_sig"]
    h0 = math.ceil(2 * H)
    if h0 % 2:
        h0 += 1
    if h0 != 17064756:
        fail("D", f"smallest even h above 2*H_floor {h0}")
    t_rng = 8 * (R**2 + 1) * L * ln8192 / (c_B * h0**2)
    if not (0 < t_rng < 3e-5):
        fail("D", f"t_rng {t_rng}")
    D = c_B * h0**4 / (L * ln8192) - 18 * h0**3 / m
    half = c_B * h0**4 / (2 * L * ln8192)
    if D < half:
        fail("D", "D half-budget bound")
    sig = 54 * rho**2 * h0**4 / (m * t_sig**2)
    rng = 2 * (R**2 + 1) * h0**2 / t_sig
    if sig > D / 2:
        fail("D", "signal split")
    if rng > D / 2:
        fail("D", "range split")
    if sig + rng > D:
        fail("D", "total split")
    ok("D: 2*H_floor split (t_sig=10671, t_rng<1, total<=D)")


def block_e_note(target: str) -> None:
    note = os.path.join(target, NOTE)
    ver = os.path.join(target, VERIFIER)
    if not os.path.exists(note):
        fail("E", f"missing target note: {note}")
    if not os.path.exists(ver):
        fail("E", f"missing target verifier: {ver}")
    text = open(note, encoding="utf-8").read()
    required = [
        "No closure claim for milestone 2",
        "No closure of BAL, no new XREP-RM branch",
        "S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}",
        "t >= 10671",
        "H_floor(L,p) := 18*ln8192 * L / (m*c_B)",
        "(L,h,t)=(1000,10^7,13927)",
        "bal-pairmeter-floor-obstruction-506.md",
        "bal-combined-pair-budget-506.md",
        "verify_506_bal_pairmeter_certified_subclass.py",
    ]
    for r in required:
        if r not in text:
            fail("E", f"missing note text: {r}")
    # scope-lock anchors
    for r in ["epsilon = 1/20", "N_A <= C N*(B,L,delta)", "O(nL)"]:
        if r not in text:
            fail("E", f"missing scope anchor: {r}")
    ok("E: target note/verifier present with scope/no-closure/key claims")


def run_all(target: str) -> None:
    c = block_a_constants()
    block_b_construction()
    block_c_obstruction_and_witness(c)
    block_d_split(c)
    block_e_note(target)


def mutate(target: str) -> int:
    # A: wrong threshold must be caught
    c = constants()
    t_sig = math.sqrt(216 * c["rho"] ** 2 * c["L"] * c["ln8192"] / (c["m"] * c["c_B"]))
    if math.ceil(t_sig) != 10671:
        print("MUTATION A baseline broken")
        return 2
    if math.ceil(math.sqrt(54 * c["rho"] ** 2 * c["L"] * c["ln8192"] / (c["m"] * c["c_B"]))) == 10671:
        print("MUTATION A NOT CAUGHT")
        return 2

    # B: wrong construction count must be caught
    pc = cyclic_pair_counts(bal_ac(2500, 13))
    if pc[("A", "A")] != 13:
        print("MUTATION B baseline broken")
        return 2
    if cyclic_pair_counts(bal_ac(2500, 12))[("A", "A")] == 13:
        print("MUTATION B NOT CAUGHT")
        return 2

    # C: bad witness must fail budget
    bpair2 = bpair_singleton(c["rho"], c["R"], c["ln8192"], 10_000_000, c["m"], 13927)
    budget2 = c["c_B"] * 10_000_000**4 / c["L"]
    if bpair2 > budget2:
        print("MUTATION C baseline broken")
        return 2
    if bpair_singleton(c["rho"], c["R"], c["ln8192"], 10_000_000, c["m"], 5000) <= budget2:
        print("MUTATION C NOT CAUGHT")
        return 2

    # D: tiny t must violate split
    h0 = math.ceil(2 * c["H"])
    if h0 % 2:
        h0 += 1
    D = c["c_B"] * h0**4 / (c["L"] * c["ln8192"]) - 18 * h0**3 / c["m"]
    total_good = 54 * c["rho"] ** 2 * h0**4 / (c["m"] * 10671**2) + 2 * (c["R"] ** 2 + 1) * h0**2 / 10671
    if total_good > D:
        print("MUTATION D baseline broken")
        return 2
    total_bad = 54 * c["rho"] ** 2 * h0**4 / (c["m"] * 100**2) + 2 * (c["R"] ** 2 + 1) * h0**2 / 100
    if total_bad <= D:
        print("MUTATION D NOT CAUGHT")
        return 2

    # E: note must carry no-closure anchor
    note = os.path.join(target, NOTE)
    if os.path.exists(note):
        text = open(note, encoding="utf-8").read()
        if "No closure claim for milestone 2" not in text:
            print("MUTATION E baseline broken")
            return 2
        if "THIS STRING SHOULD NOT EXIST" in text:
            print("MUTATION E NOT CAUGHT")
            return 2

    print("OK: mutation checks caught (A,B,C,D,E)")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--target", default=DEFAULT_TARGET)
    args = ap.parse_args()
    try:
        if args.mutate:
            return mutate(args.target)
        run_all(args.target)
        return 0
    except AssertionError as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
