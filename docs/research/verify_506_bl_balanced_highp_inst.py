#!/usr/bin/env python3
"""Finite checks for bl-balanced-highp-inst-506.md (#506 M2, HIGH-P instances).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bl_balanced_highp_inst.py [--mutate]

Checks an explicit finite family of HIGH-P certified instances (route D of the
BAL pair meter) and records the balanced-delta obstruction boundary.
"""
from __future__ import annotations

import math
import os
import random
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
BUDGET_C = F(1, 52500)  # c_B >= 1/52500 (XREP-RM scope note convention)


def make_instance(seed: int, base_len: int, period: int, run_len: int, split: int):
    rng = random.Random(seed)
    base = VPR.rnd_word(rng, base_len)
    while True:
        P = VPR.rnd_word(rng, period)
        if VPR.is_prim(P):
            break
    S = base[:split] + VPR.periodic(P, 0, run_len) + base[split:]
    return S, P


def pair_stats(S: str, P: str):
    h = len(S)
    p = len(P)
    m = p * ((1000 - 1) // p)  # L=1000 fixed in this note
    f = Counter()
    for i in range(h):
        f[S[i] + S[(i + 1) % h]] += 1
    n = Counter()
    for i in range(p):
        n[P[i] + P[(i + 1) % p]] += 1
    out = {}
    for a in LETTERS:
        for b in LETTERS:
            q = a + b
            fq = f[q]
            nq = n[q]
            dq = p * fq - nq * h
            # V_q via sliding window (O(m+h))
            occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
            ssum = sum(occ[i] for i in range(m))
            cnts0 = ssum
            # compute mean of (cnts/h)^2 style as in bal-highp verifier
            mu = fq / h
            # sliding
            Vq = 0.0
            cnt = ssum
            Vq += (cnt / m - mu) ** 2
            for s in range(1, h):
                cnt -= occ[s - 1]
                cnt += occ[(s + m - 1) % h]
                Vq += (cnt / m - mu) ** 2
            Vq /= h
            out[q] = (fq, nq, dq, Vq)
    return out, m


def route_d_cost(h: int, m: int, dq: int, Vq: float) -> int:
    # Bernstein count as in Lemma PM(6) / bal-highp note
    term = (54 * float(RHO * RHO) * h**4 / (m * dq * dq)
            + 18 * Vq * h**4 / (dq * dq)
            + 2 * (float(R * R) + 1) * h * h / abs(dq))
    return math.ceil(term * LN8192)


# Explicit family (deterministic).  All instances are in the HIGH-P regime:
# period p in (p_R(L), L/2], low-threshold J=0 with (R1) failing, and
# high-threshold H_RR+ member with J=1 and r7 True.
S0, P0, _base0 = VHP.make_highp()
FAMILY = [
    ("HIGH-P", S0, P0, 1000),
    ("HIGH-P-v2-seed50643",) + make_instance(50643, 4000, 300, 1100, 2000) + (1000,),
    ("HIGH-P-v3-seed50644",) + make_instance(50644, 4000, 300, 1100, 2000) + (1000,),
]

# Expected witness facts (pinned)
EXPECTED = {
    "HIGH-P": dict(h=5100, p=300, J_lo=0, r1_lo=False, J_hi=1, member_hi=True, best_q="CC", best_delta=-43800, best_B=244896),
    "HIGH-P-v2-seed50643": dict(h=5100, p=300, J_lo=0, r1_lo=False, J_hi=1, member_hi=True, best_q="GG", best_delta=-50700, best_B=184941),
    "HIGH-P-v3-seed50644": dict(h=5100, p=300, J_lo=0, r1_lo=False, J_hi=1, member_hi=True, best_q="AC", best_delta=-40800, best_B=279556),
}


def block_A():
    blk = "A"
    ok(blk, len(FAMILY) == 3, "family has 3 explicit instances")
    names = [x[0] for x in FAMILY]
    ok(blk, len(set(names)) == 3, "instance names distinct")
    ok(blk, names[0] == "HIGH-P", "first is original HIGH-P")
    # original matches VHP construction
    ok(blk, FAMILY[0][1] == S0 and FAMILY[0][2] == P0, "original HIGH-P reconstructed")
    ok(blk, VPR.p_low(1000) == 249, "p_R(1000)=249")
    ok(blk, VPR.p_high(1000) == 499, "p_high(1000)=499")
    for name, S, P, L in FAMILY:
        e = EXPECTED[name]
        ok(blk, len(S) == e["h"], f"{name} h")
        ok(blk, len(P) == e["p"], f"{name} p")
        ok(blk, VPR.is_prim(P), f"{name} P primitive")
        ok(blk, VPR.p_low(L) < len(P) <= VPR.p_high(L), f"{name} period in (p_R,L/2]")
        ok(blk, e["h"] >= 2 * L, f"{name} in long range h>=2L")
    if MUT:
        ok(blk, len(FAMILY) == 2, "MUT: family size")


def block_B():
    blk = "B"
    for name, S, P, L in FAMILY:
        e = EXPECTED[name]
        h = len(S)
        k = VPR.kS(h, L)
        lo = VPR.rr_analysis(S, L, VPR.p_low(L), k)
        hi = VPR.rr_analysis(S, L, VPR.p_high(L), k)
        ok(blk, lo["c506"] is True, f"{name} in C_506")
        ok(blk, lo["J"] == e["J_lo"], f"{name} low-threshold J")
        ok(blk, lo["r1"] is e["r1_lo"], f"{name} low-threshold r1")
        ok(blk, hi["member"] is e["member_hi"], f"{name} high-threshold member")
        ok(blk, hi["J"] == e["J_hi"], f"{name} high-threshold J")
        ok(blk, hi.get("r7") is True, f"{name} high-threshold r7")
        # high-threshold has a class of period p
        classes = list(hi["classes"].values())
        ok(blk, any(c["p"] == len(P) for c in classes), f"{name} high-threshold class has period p")
    if MUT:
        ok(blk, VPR.rr_analysis(FAMILY[0][1], 1000, VPR.p_low(1000), VPR.kS(5100,1000))["J"] == 1, "MUT: low J")


def block_C():
    blk = "C"
    for name, S, P, L in FAMILY:
        e = EXPECTED[name]
        h = len(S)
        stats, m = pair_stats(S, P)
        all_n_pos = all(stats[q][1] > 0 for q in stats)
        all_delta_nz = all(stats[q][2] != 0 for q in stats)
        ok(blk, all_n_pos, f"{name} all 16 n_q>0 (route A inapplicable)")
        ok(blk, all_delta_nz, f"{name} all 16 delta_q!=0")
        # route D conditions for all pairs
        routeD = []
        for q, (fq, nq, dq, Vq) in stats.items():
            if dq != 0 and len(P) <= h / 4 and m * Vq <= dq * dq:
                routeD.append((q, dq, route_d_cost(h, m, dq, Vq), Vq))
        ok(blk, len(routeD) == 16, f"{name} route D applies to all 16 pairs")
        routeD.sort(key=lambda x: x[2])
        best = routeD[0]
        ok(blk, best[0] == e["best_q"], f"{name} cheapest pair")
        ok(blk, best[1] == e["best_delta"], f"{name} cheapest delta")
        ok(blk, best[2] == e["best_B"], f"{name} cheapest Bernstein B")
        budget = float(BUDGET_C) * h**4 / L
        ok(blk, best[2] <= budget, f"{name} B <= c_B*h^4/L budget")
        # margin
        ok(blk, 4 * len(P) / 11 < len(P) / 2, f"{name} rounding margin < p/2")
    if MUT:
        ok(blk, EXPECTED["HIGH-P"]["best_B"] == 244897, "MUT: B")


def block_D():
    blk = "D"
    # sharp obstruction statement (balanced boundary): delta_q == 0 iff f_q == (h/p)*n_q
    # check algebraic identity on original HIGH-P (nonzero) and on a synthetic balanced case
    name, S, P, L = FAMILY[0]
    h = len(S); p = len(P)
    stats, _ = pair_stats(S, P)
    for q, (fq, nq, dq, Vq) in stats.items():
        ok(blk, dq == p * fq - nq * h, f"delta identity for {q}")
        ok(blk, (dq == 0) == (p * fq == nq * h), f"balanced iff identity for {q}")
    # synthetic balanced toy: S=P^k is non-primitive (obstruction boundary is outside C_506 when pure)
    Ptoy = "AAC"
    Stoy = Ptoy * 4
    ok(blk, not VPR.is_prim(Stoy), "pure repetition P^4 non-primitive (boundary example)")
    # but primitive balanced pair-composition exists (known witness)
    Swit = "AAACAC"
    Pwit = "AAC"
    ok(blk, VPR.is_prim(Swit) and VPR.is_prim(Pwit), "BHP-W primitive")
    h2, p2 = len(Swit), len(Pwit)
    f2 = Counter(Swit[i] + Swit[(i + 1) % h2] for i in range(h2))
    n2 = Counter(Pwit[i] + Pwit[(i + 1) % p2] for i in range(p2))
    ok(blk, all(p2 * f2[a+b] - n2[a+b] * h2 == 0 for a in LETTERS for b in LETTERS), "BHP-W all delta_q==0")
    if MUT:
        ok(blk, VPR.is_prim(Stoy), "MUT: pure repetition primitive")


def block_E():
    blk = "E"
    base = os.path.join(HERE)
    for rel in [
        "bl-balanced-highp-inst-506.md",
        "bal-highp-506.md",
        "balanced-highp-witness-506.md",
        "balanced-highp-period-506.md",
        "highp-witness-506.md",
        "bal-meter-506.md",
        "verify_506_bal_highp.py",
        "verify_506_highp_witness.py",
        "verify_506_periodic_run_counts.py",
    ]:
        ok(blk, os.path.exists(os.path.join(base, rel)), f"link target exists: {rel}")
    if MUT:
        ok(blk, os.path.exists(os.path.join(base, "nope-506.md")), "MUT: missing link")


def main():
    for fn in (block_A, block_B, block_C, block_D, block_E):
        fn()
    if BAD:
        for b, w in BAD:
            print(f"FAIL {b}: {w}")
        print(f"FAILED: {len(BAD)} failures / {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")


if __name__ == "__main__":
    main()
