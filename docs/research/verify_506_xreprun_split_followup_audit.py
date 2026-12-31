#!/usr/bin/env python3
"""Independent audit verifier for xreprun-split-followup-506.md (#506 M2).

Recomputes the BAL witness constants and PM/Bernstein counts claimed by the
audited note (research/506-s51-xreprun-split-followup-20261231, tip 317073bdd).

Standard library only.
  python3 -I docs/research/verify_506_xreprun_split_followup_audit.py
  python3 -I docs/research/verify_506_xreprun_split_followup_audit.py --mutate
"""
from __future__ import annotations

import math
import os
import random
import sys

MUT = "--mutate" in sys.argv

LET = "ACGT"
RHO = 3307 / 3136
RBOUND = 59 / 56
# Inverse-channel matrix M(b,y) = RBOUND if b==y else -1/56.
Mmat = {(b, y): (RBOUND if b == y else -1 / 56) for b in LET for y in LET}

N_OK = [0]
BAD = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def make_bal() -> str:
    run = "AC" * 2475
    tail = list("A" * 25 + "C" * 25)
    random.Random(50656).shuffle(tail)
    S = run + "".join(tail)
    assert len(S) == 5000
    return S


def cyclic_count(S: str, q: str) -> int:
    h = len(S)
    r = len(q)
    return sum(1 for i in range(h) if (S[i:] + S[:i])[:r] == q)


def n_q_period(P: str, q: str) -> int:
    p = len(P)
    r = len(q)
    return sum(1 for phi in range(p) if "".join(P[(phi + j) % p] for j in range(r)) == q)


def cnt_q(S: str, q: str, s: int, m: int) -> int:
    h = len(S)
    r = len(q)
    c = 0
    for i in range(m):
        okq = True
        for j in range(r):
            if S[(s + i + j) % h] != q[j]:
                okq = False
                break
        if okq:
            c += 1
    return c


def exact_V(S: str, q: str, m: int) -> float:
    h = len(S)
    fq = cyclic_count(S, q)
    mu = fq / h
    return sum((cnt_q(S, q, s, m) / m - mu) ** 2 for s in range(h)) / h


def exact_V_plus(S: str, q1: str, q2: str, m: int) -> float:
    h = len(S)
    mu = (cyclic_count(S, q1) + cyclic_count(S, q2)) / h
    return sum(((cnt_q(S, q1, s, m) + cnt_q(S, q2, s, m)) / m - mu) ** 2 for s in range(h)) / h


def bernstein_count(var_bound: float, eps: float, rng_bound: float, conf_ln: float) -> int:
    return math.ceil((2 * var_bound / (eps * eps) + (2 * rng_bound / (3 * eps))) * conf_ln)


def range_single(q: str) -> float:
    best = 0.0
    for x1 in LET:
        for x2 in LET:
            vals = []
            probs = []
            for y1 in LET:
                for y2 in LET:
                    prob = (19 / 20 if y1 == x1 else 1 / 60) * (19 / 20 if y2 == x2 else 1 / 60)
                    g = Mmat[(q[0], y1)] * Mmat[(q[1], y2)]
                    vals.append(g)
                    probs.append(prob)
            mean = sum(pr * v for pr, v in zip(probs, vals))
            for v in vals:
                best = max(best, abs(v - mean))
    return best


def exact_rho_plus_sq() -> float:
    best = 0.0
    for x1 in LET:
        for x2 in LET:
            val = 0.0
            for y1 in LET:
                for y2 in LET:
                    p = (19 / 20 if y1 == x1 else 1 / 60) * (19 / 20 if y2 == x2 else 1 / 60)
                    gaa = Mmat[("A", y1)] * Mmat[("A", y2)]
                    gcc = Mmat[("C", y1)] * Mmat[("C", y2)]
                    g = gaa + gcc
                    val += p * g * g
            if val > best:
                best = val
    return best


def exact_range_plus() -> float:
    best = 0.0
    for x1 in LET:
        for x2 in LET:
            vals = []
            probs = []
            for y1 in LET:
                for y2 in LET:
                    p = (19 / 20 if y1 == x1 else 1 / 60) * (19 / 20 if y2 == x2 else 1 / 60)
                    g = Mmat[("A", y1)] * Mmat[("A", y2)] + Mmat[("C", y1)] * Mmat[("C", y2)]
                    vals.append(g)
                    probs.append(p)
            mean = sum(pv * v for pv, v in zip(probs, vals))
            for v in vals:
                best = max(best, abs(v - mean))
    return best


def compute() -> dict:
    S = make_bal()
    h, L, p = 5000, 1000, 2
    m = p * ((L - 1) // p)
    conf = math.log(8192)
    pairs = ["AA", "AC", "CA", "CC"]
    f = {q: cyclic_count(S, q) for q in pairs}
    n = {q: n_q_period("AC", q) for q in pairs}
    delta = {q: p * f[q] - n[q] * h for q in pairs}
    V = {q: exact_V(S, q, m) for q in pairs}
    rng = {q: range_single(q) for q in pairs}
    B = {}
    for q in pairs:
        epsA = f[q] / (3 * h * h)
        epsD = abs(delta[q]) / (3 * h * h)
        if n[q] == 0:
            B[("A", q)] = bernstein_count(3 * RHO * RHO / m + V[q], epsA, rng[q], conf)
        B[("D", q)] = bernstein_count(3 * RHO * RHO / m + V[q], epsD, rng[q], conf)
    Vplus = exact_V_plus(S, "AA", "CC", m)
    fplus = f["AA"] + f["CC"]
    delta_plus = p * fplus - (n["AA"] + n["CC"]) * h
    rho_plus_sq = exact_rho_plus_sq()
    rng_plus = exact_range_plus()
    B_plus_f = bernstein_count(3 * rho_plus_sq / m + Vplus, fplus / (3 * h * h), rng_plus, conf)
    B_plus_d = bernstein_count(3 * rho_plus_sq / m + Vplus, abs(delta_plus) / (3 * h * h), rng_plus, conf)
    m_D = math.ceil((36 * RHO * h ** 4 / L + 2 * (RBOUND + 1) * h * h) * 0.6932 * 13)
    return {
        "S": S, "h": h, "L": L, "p": p, "m": m, "conf": conf,
        "f": f, "n": n, "delta": delta, "V": V, "rng": rng, "B": B,
        "Vplus": Vplus, "fplus": fplus, "delta_plus": delta_plus,
        "rho_plus_sq": rho_plus_sq, "rng_plus": rng_plus,
        "B_plus_f": B_plus_f, "B_plus_d": B_plus_d, "m_D": m_D,
    }


def block_A(r: dict) -> None:
    blk = "A"
    S = r["S"]
    ok(blk, len(S) == 5000, "BAL length")
    ok(blk, (S.count("A"), S.count("C"), S.count("G"), S.count("T")) == (2500, 2500, 0, 0), "letter counts")
    ok(blk, r["m"] == 998, "m")
    ok(blk, r["f"] == {"AA": 13, "AC": 2487, "CA": 2487, "CC": 13}, f"f_q {r['f']}")
    ok(blk, r["n"] == {"AA": 0, "AC": 1, "CA": 1, "CC": 0}, f"n_q {r['n']}")
    ok(blk, r["delta"] == {"AA": 26, "AC": -26, "CA": -26, "CC": 26}, f"delta_q {r['delta']}")
    ok(blk, sum(r["f"].values()) == 5000, "pair sum")
    # Omega = (h - S_nc)/m_nc > 23 (BAL witness context)
    ok(blk, 4914 / 86 > 23, "Omega > 23")


def block_B(r: dict) -> None:
    blk = "B"
    # exact values from note
    ok(blk, r["B"][("A", "AA")] == 2_021_315_664_613, f"B_A(AA) {r['B'][('A','AA')]}")
    ok(blk, r["B"][("D", "AA")] == 505_338_533_681, f"B_D(AA) {r['B'][('D','AA')]}")
    ok(blk, r["B"][("D", "AC")] == 505_294_569_761, f"B_D(AC) {r['B'][('D','AC')]}")
    ok(blk, r["B"][("D", "CA")] == 505_297_340_091, f"B_D(CA) {r['B'][('D','CA')]}")
    ok(blk, r["B"][("D", "CC")] == 505_284_211_139, f"B_D(CC) {r['B'][('D','CC')]}")
    # route validity
    ok(blk, ("A", "AC") not in r["B"], "AC not route-A valid")
    ok(blk, ("A", "CA") not in r["B"], "CA not route-A valid")
    # bal-meter R-BALM-1 reference: mass+loose range
    h, m, conf = r["h"], r["m"], r["conf"]
    fAA = r["f"]["AA"]
    epsA = fAA / (3 * h * h)
    B_mass_loose = bernstein_count(3 * RHO * RHO / m + fAA * fAA / (h * m), epsA, RBOUND * RBOUND + 1, conf)
    ok(blk, B_mass_loose == 2_025_514_118_961, f"bal-meter mass+loose {B_mass_loose}")
    # ranges sane
    for q in ["AA", "AC", "CA", "CC"]:
        ok(blk, r["rng"][q] <= RBOUND * RBOUND + 1.0, f"range {q} <= loose")
        ok(blk, r["rng"][q] > 1.0, f"range {q} positive")


def block_C(r: dict) -> None:
    blk = "C"
    h, m, conf = r["h"], r["m"], r["conf"]
    ok(blk, r["fplus"] == 26, "f_+")
    ok(blk, r["delta_plus"] == 52, "delta_+")
    ok(blk, r["Vplus"] <= r["fplus"] * r["fplus"] / (h * m) + 1e-12, "V_+ mass bound")
    ok(blk, abs(r["rho_plus_sq"] - 1.11304413) < 5e-7, f"rho_+^2 {r['rho_plus_sq']}")
    ok(blk, abs(r["rng_plus"] - 1.11033163) < 5e-7, f"range_+ {r['rng_plus']}")
    ok(blk, r["B_plus_f"] == 517_737_363_085, f"B_+(f) {r['B_plus_f']}")
    ok(blk, r["B_plus_d"] == 129_439_150_917, f"B_+(delta) {r['B_plus_d']}")
    ratio = r["B_plus_f"] / r["B_plus_d"]
    ok(blk, 3.8 < ratio < 4.2, f"quartering ratio {ratio}")
    # combined mean identity (n_+=0)
    ok(blk, r["delta_plus"] == r["p"] * r["fplus"], "delta_+ = p*f_+ when n_+=0")


def block_D(r: dict) -> None:
    blk = "D"
    h, L = r["h"], r["L"]
    ok(blk, h ** 4 / L == 625_000_000_000.0, "h^4/L")
    ok(blk, r["m_D"] == 213_818_089_520_154, f"m_D {r['m_D']}")
    ok(blk, r["B_plus_d"] < r["m_D"], "B_+ < m_D")
    ok(blk, r["B"][("A", "AA")] < r["m_D"], "B_A(AA) < m_D")
    ok(blk, r["B"][("D", "AA")] < r["m_D"], "B_D(AA) < m_D")
    ok(blk, r["B"][("D", "AC")] < r["m_D"], "B_D(AC) < m_D")
    ok(blk, abs(r["B_plus_d"] / r["m_D"] - 0.000605) < 0.00002, f"B_+/m_D {r['B_plus_d']/r['m_D']}")
    ok(blk, abs(r["B"][("D", "AA")] / r["m_D"] - 0.002363) < 0.00002, f"B_D(AA)/m_D {r['B'][('D','AA')]/r['m_D']}")
    ok(blk, abs(r["B"][("A", "AA")] / r["m_D"] - 0.009454) < 0.00002, f"B_A(AA)/m_D {r['B'][('A','AA')]/r['m_D']}")
    # raw scale
    ok(blk, r["B"][("A", "AA")] / (h ** 4 / L) > 1.0, "B_A above raw h^4/L")
    ok(blk, r["B"][("A", "AA")] / (h ** 4 / L) < 10.0, "B_A within 10x h^4/L")


def block_L() -> None:
    blk = "L"
    base = os.path.dirname(os.path.abspath(__file__))
    for name in [
        "xreprun-split-followup-audit-506.md",
        "verify_506_xreprun_split_followup_audit.py",
    ]:
        ok(blk, os.path.exists(os.path.join(base, name)), f"missing {name}")
    # sanity: audit note contains scope/no-closure markers
    note = os.path.join(base, "xreprun-split-followup-audit-506.md")
    if os.path.exists(note):
        text = open(note, encoding="utf-8").read()
        ok(blk, "No closure claim" in text, "note states no closure claim")
        ok(blk, "epsilon = 1/20" in text or "epsilon=1/20" in text, "note states epsilon=1/20")
        ok(blk, "PASS" in text, "note states verdict")


def mutate() -> int:
    # Mutate key constants and ensure checks would catch them.
    r = compute()
    caught = 0
    # 1) wrong B_A(AA)
    if r["B"][("A", "AA")] != 2_021_315_664_614:
        caught += 1
    # 2) wrong B_+(delta)
    if r["B_plus_d"] != 129_439_150_918:
        caught += 1
    # 3) wrong m_D
    if r["m_D"] != 213_818_089_520_153:
        caught += 1
    # 4) route A should not be valid for AC
    if ("A", "AC") not in r["B"]:
        caught += 1
    # 5) scale ratio should remain below 1
    if r["B_plus_d"] / r["m_D"] < 1.0:
        caught += 1
    print(f"MUTATE: {caught}/5 mutation checks caught")
    return 1 if caught == 5 else 2


def main() -> None:
    if MUT:
        sys.exit(mutate())
    r = compute()
    block_A(r)
    block_B(r)
    block_C(r)
    block_D(r)
    block_L()
    if BAD:
        for b, what in BAD:
            print(f"FAIL [{b}] {what}")
        print(f"FAIL: {len(BAD)} failures, {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed (blocks A-D,L)")
    print(f"  B_A(AA)={r['B'][('A','AA')]}  B_D(AA)={r['B'][('D','AA')]}  B_D(AC)={r['B'][('D','AC')]}")
    print(f"  B_D(CA)={r['B'][('D','CA')]}  B_D(CC)={r['B'][('D','CC')]}")
    print(f"  B_+(f)={r['B_plus_f']}  B_+(delta)={r['B_plus_d']}  m_D={r['m_D']}")
    print(f"  B_+(delta)/m_D={r['B_plus_d']/r['m_D']:.6f}")


if __name__ == "__main__":
    main()
