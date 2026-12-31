#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-highp-inst-506.md (#506 M2).

Checks the finite/arithmetic claims in commit 587cac4e3 (BL-balanced HIGH-P
certified family note/verifier) without trusting the original verifier's
reported pass count beyond reproducing it.

Run:
  python3 -I docs/research/verify_506_bl_balanced_highp_inst_audit.py [--mutate]
"""
from __future__ import annotations

import math
import os
import random
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402
import verify_506_highp_witness as VHP  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


RHO = F(3307, 3136)
R = F(59, 56)
LN8192 = math.log(8192)
LETTERS = "ACGT"
BUDGET_C = F(1, 52500)
L = 1000


def make_instance(seed: int, base_len: int, period: int, run_len: int, split: int):
    rng = random.Random(seed)
    base = VPR.rnd_word(rng, base_len)
    while True:
        P = VPR.rnd_word(rng, period)
        if VPR.is_prim(P):
            break
    S = base[:split] + VPR.periodic(P, 0, run_len) + base[split:]
    return S, P


def pair_stats_exact(S: str, P: str):
    h = len(S)
    p = len(P)
    m = p * ((L - 1) // p)
    f = Counter(S[i] + S[(i + 1) % h] for i in range(h))
    n = Counter(P[i] + P[(i + 1) % p] for i in range(p))
    out = {}
    for a in LETTERS:
        for b in LETTERS:
            q = a + b
            fq = f[q]
            nq = n[q]
            dq = p * fq - nq * h
            occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
            cnt = sum(occ[i] for i in range(m))
            mu = F(fq, h)
            Vq = (F(cnt, m) - mu) * (F(cnt, m) - mu)
            for s in range(1, h):
                cnt -= occ[s - 1]
                cnt += occ[(s + m - 1) % h]
                Vq += (F(cnt, m) - mu) * (F(cnt, m) - mu)
            Vq = Vq / h
            out[q] = (fq, nq, dq, Vq)
    return out, m


def route_d_cost_float(h: int, m: int, dq: int, Vq_float: float) -> int:
    term = (54 * float(RHO * RHO) * h**4 / (m * dq * dq)
            + 18 * Vq_float * h**4 / (dq * dq)
            + 2 * (float(R * R) + 1) * h * h / abs(dq))
    return math.ceil(term * LN8192)


S0, P0, _base0 = VHP.make_highp()
FAMILY = [
    ("HIGH-P", S0, P0),
    ("HIGH-P-v2-seed50643", *make_instance(50643, 4000, 300, 1100, 2000)),
    ("HIGH-P-v3-seed50644", *make_instance(50644, 4000, 300, 1100, 2000)),
]
EXPECTED = {
    "HIGH-P": dict(h=5100, p=300, J_lo=0, r1_lo=False, J_hi=1, member_hi=True, best_q="CC", best_delta=-43800, best_B=244896),
    "HIGH-P-v2-seed50643": dict(h=5100, p=300, J_lo=0, r1_lo=False, J_hi=1, member_hi=True, best_q="GG", best_delta=-50700, best_B=184941),
    "HIGH-P-v3-seed50644": dict(h=5100, p=300, J_lo=0, r1_lo=False, J_hi=1, member_hi=True, best_q="AC", best_delta=-40800, best_B=279556),
}


def block_A():
    blk = "A"
    # Original verifier passes and mutate fails.
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "verify_506_bl_balanced_highp_inst.py")],
                       capture_output=True, text=True)
    ok(blk, r.returncode == 0, f"original verifier exits 0: {r.stdout.strip()} {r.stderr.strip()}")
    ok(blk, "110 checks passed" in r.stdout, f"original verifier reports 110 checks: {r.stdout.strip()}")
    rm = subprocess.run([sys.executable, "-I", os.path.join(HERE, "verify_506_bl_balanced_highp_inst.py"), "--mutate"],
                        capture_output=True, text=True)
    ok(blk, rm.returncode == 1, f"original --mutate exits 1: rc={rm.returncode}")
    out = rm.stdout + rm.stderr
    for tag in ["MUT: family size", "MUT: low J", "MUT: B", "MUT: pure repetition primitive", "MUT: missing link"]:
        ok(blk, tag in out, f"mutate catches {tag}")
    if MUT:
        ok(blk, rm.returncode == 0, "MUT: mutate should fail")


def block_B():
    blk = "B"
    ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
    ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
    names = [x[0] for x in FAMILY]
    ok(blk, names == ["HIGH-P", "HIGH-P-v2-seed50643", "HIGH-P-v3-seed50644"], "family names/order")
    ok(blk, FAMILY[0][1] == S0 and FAMILY[0][2] == P0, "HIGH-P matches VHP.make_highp()")
    for name, S, P in FAMILY:
        e = EXPECTED[name]
        ok(blk, len(S) == e["h"] and len(P) == e["p"], f"{name} h,p")
        ok(blk, VPR.is_prim(S) and VPR.is_prim(P), f"{name} S,P primitive")
        ok(blk, VPR.p_low(L) < len(P) <= VPR.p_high(L), f"{name} period in (p_R,L/2]")
        ok(blk, e["h"] >= 2 * L, f"{name} h>=2L")
        lo = VPR.rr_analysis(S, L, VPR.p_low(L), VPR.kS(len(S), L))
        hi = VPR.rr_analysis(S, L, VPR.p_high(L), VPR.kS(len(S), L))
        ok(blk, lo["c506"] is True, f"{name} in C_506")
        ok(blk, lo["J"] == e["J_lo"] and lo["r1"] is e["r1_lo"], f"{name} low threshold")
        ok(blk, hi["member"] is e["member_hi"] and hi["J"] == e["J_hi"] and hi.get("r7") is True, f"{name} high threshold")
        ok(blk, any(c["p"] == len(P) for c in hi["classes"].values()), f"{name} high-threshold class period p")
    if MUT:
        ok(blk, VPR.p_low(L) == 250, "MUT: p_R")


def block_C():
    blk = "C"
    for name, S, P in FAMILY:
        e = EXPECTED[name]
        h = len(S)
        p = len(P)
        stats, m = pair_stats_exact(S, P)
        ok(blk, m == 900, f"{name} m=900")
        ok(blk, p <= h / 4, f"{name} p<=h/4")
        ok(blk, all(stats[q][1] > 0 for q in stats), f"{name} all n_q>0")
        ok(blk, all(stats[q][2] != 0 for q in stats), f"{name} all delta_q!=0")
        ok(blk, all(m * stats[q][3] <= stats[q][2] * stats[q][2] for q in stats), f"{name} route D cond all 16 (exact rational Vq)")
        # independent best-cost recomputation
        best = None
        for q, (fq, nq, dq, Vq) in stats.items():
            B = route_d_cost_float(h, m, dq, float(Vq))
            if best is None or B < best[2]:
                best = (q, dq, B)
        assert best is not None
        ok(blk, best[0] == e["best_q"], f"{name} best pair {best[0]}")
        ok(blk, best[1] == e["best_delta"], f"{name} best delta {best[1]}")
        ok(blk, best[2] == e["best_B"], f"{name} best B {best[2]}")
        budget = float(BUDGET_C) * h**4 / L
        ok(blk, best[2] <= budget, f"{name} under budget")
    if MUT:
        ok(blk, EXPECTED["HIGH-P"]["best_B"] == 1, "MUT: best B")


def block_D():
    blk = "D"
    # Formula/constant sanity: Bernstein route-D formula matches manual derivation.
    h, p = 5100, 300
    m = 900
    # Use HIGH-P CC as anchor.
    stats, _ = pair_stats_exact(S0, P0)
    fq, nq, dq, Vq = stats["CC"]
    ok(blk, dq == p * fq - nq * h, "delta identity CC")
    ok(blk, dq == -43800, "CC delta")
    # manual formula
    t_num = 54 * float(RHO * RHO) * h**4 / (m * dq * dq) + 18 * float(Vq) * h**4 / (dq * dq) + 2 * (float(R * R) + 1) * h * h / abs(dq)
    B = math.ceil(t_num * LN8192)
    ok(blk, B == 244896, f"manual Bernstein gives 244896 (got {B})")
    # budget exact
    ok(blk, BUDGET_C == F(1, 52500), "c_B convention")
    budget = BUDGET_C * F(h**4, L)
    ok(blk, budget == F(90202680, 7), "budget value exact 90202680/7")
    ok(blk, B < float(budget), "CC under budget")
    # margin
    ok(blk, F(4 * p, 11) < F(p, 2), "rounding margin 4p/11 < p/2")
    ok(blk, F(4 * p, 11) == F(1200, 11), "margin value")
    if MUT:
        ok(blk, B == 244897, "MUT: Bernstein")


def block_E():
    blk = "E"
    # balanced boundary algebra
    stats, _ = pair_stats_exact(S0, P0)
    h, p = 5100, 300
    for q, (fq, nq, dq, Vq) in stats.items():
        ok(blk, dq == p * fq - nq * h, f"delta identity {q}")
        ok(blk, (dq == 0) == (p * fq == nq * h), f"balanced iff {q}")
    # pure repetition non-primitive
    Ptoy = "AAC"
    Stoy = Ptoy * 4
    ok(blk, not VPR.is_prim(Stoy), "pure repetition non-primitive")
    ok(blk, VPR.is_prim(Ptoy), "Ptoy primitive")
    # BHP-W
    Swit = "AAACAC"
    Pwit = "AAC"
    ok(blk, VPR.is_prim(Swit) and VPR.is_prim(Pwit), "BHP-W primitive")
    h2, p2 = len(Swit), len(Pwit)
    f2 = Counter(Swit[i] + Swit[(i + 1) % h2] for i in range(h2))
    n2 = Counter(Pwit[i] + Pwit[(i + 1) % p2] for i in range(p2))
    ok(blk, all(p2 * f2[a+b] - n2[a+b] * h2 == 0 for a in LETTERS for b in LETTERS), "BHP-W all delta_q==0")
    # BHP-W is not C_506(1000) (too short) - scope guard, not a defect
    ok(blk, len(Swit) < 1000, "BHP-W is small-parameter witness only")
    if MUT:
        ok(blk, VPR.is_prim(Stoy), "MUT: pure repetition")


def block_F():
    blk = "F"
    note = os.path.join(HERE, "bl-balanced-highp-inst-506.md")
    text = open(note, encoding="utf-8").read()
    for needle in [
        "not audited, not Lean-checked",
        "no milestone-2 closure claim",
        "No new theorem",
        "finite certified family",
        "does not add an XREP-RM branch",
        "no `c_RM` change",
        "remains open",
    ]:
        ok(blk, needle.lower() in text.lower(), f"scope marker present: {needle}")
    for rel in [
        "bl-balanced-highp-inst-506.md",
        "verify_506_bl_balanced_highp_inst.py",
        "bal-highp-506.md",
        "balanced-highp-witness-506.md",
        "balanced-highp-period-506.md",
        "highp-witness-506.md",
        "bal-meter-506.md",
        "verify_506_bal_highp.py",
        "verify_506_highp_witness.py",
        "verify_506_periodic_run_counts.py",
    ]:
        ok(blk, os.path.exists(os.path.join(HERE, rel)), f"link target exists: {rel}")
    if MUT:
        ok(blk, "M2 closure proved" in text, "MUT: scope marker")


def main():
    for fn in (block_A, block_B, block_C, block_D, block_E, block_F):
        fn()
    if BAD:
        for b, w in BAD:
            print(f"FAIL {b}: {w}")
        print(f"FAILED: {len(BAD)} failures / {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed (6 blocks: A B C D E F)")


if __name__ == "__main__":
    main()
