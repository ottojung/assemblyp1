#!/usr/bin/env python3
"""Finite checks for highp-period-family-506.md (#506, M2).

Explicit finite family HP(p) of HIGH-P-style instances at L=1000,h=5100
for p in {260,300,340,380,420,460,499} (all in (p_R(L), p_high(L)]).

Checks (finite): construction/primitivity/C_506; low-threshold structural
obstruction (J=0, R1 fails) and high-threshold H_RR+ membership; pair
route-D certificate candidate (all delta_q!=0, mV_q<=delta_q^2) with
Bernstein costs and budget comparison.

Scope: epsilon=1/20 M2 only. No closure claim, no new XREP-RM branch.
"""
import os
import sys
import math
import random
from collections import Counter
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))

RHO = F(3307, 3136)
R = F(59, 56)
LN8192 = math.log(8192)
LETTERS = "ACGT"
PAIRS = [a + b for a in LETTERS for b in LETTERS]

L = 1000
H = 5100
SEED = 50642
BASE_LEN = 4000
RUN_LEN = 1100
START = 2000
PS = [260, 300, 340, 380, 420, 460, 499]

C_B = F(1, 52500)  # current budget constant lower bound used in notes
BUDGET = float(C_B) * (H ** 4) / L


def make_hp(p, L=L, h=H, seed=SEED, base_len=BASE_LEN, run_len=RUN_LEN, start=START):
    rng = random.Random(seed)
    base = [rng.choice(LETTERS) for _ in range(base_len)]
    P = None
    for _ in range(200000):
        cand = ''.join(rng.choice(LETTERS) for _ in range(p))
        if VPR.is_prim(cand):
            P = cand
            break
    if P is None:
        raise RuntimeError(f"no primitive P found for p={p}")
    S = base[:start] + list((P * (run_len // p + 2))[:run_len]) + base[start:]
    S = ''.join(S)
    assert len(S) == h
    return S, P


def pair_stats(S, P, p):
    h = len(S)
    f = Counter()
    for i in range(h):
        f[S[i] + S[(i + 1) % h]] += 1
    n = Counter()
    for i in range(p):
        n[P[i] + P[(i + 1) % p]] += 1
    m = p * ((L - 1) // p)
    out = {}
    for q in PAIRS:
        occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
        ssum = sum(occ[i] for i in range(m))
        cnts = [0] * h
        cnts[0] = ssum
        for s in range(1, h):
            ssum -= occ[s - 1]
            ssum += occ[(s + m - 1) % h]
            cnts[s] = ssum
        fq = f[q]
        mu = fq / h
        Vq = sum((cnts[s] / m - mu) ** 2 for s in range(h)) / h
        dq = p * fq - n[q] * h
        out[q] = (fq, n[q], dq, Vq, m)
    return out


def route_d_cost(qstats, q, h=H):
    fq, nq, dq, Vq, m = qstats[q]
    ad = abs(dq)
    if ad == 0:
        return None
    rho2 = float(RHO * RHO)
    R2p1 = float(R * R + 1)
    term1 = 54 * rho2 * (h ** 4) / (m * ad * ad)
    term2 = 18 * Vq * (h ** 4) / (ad * ad)
    term3 = 2 * R2p1 * (h ** 2) / ad
    return math.ceil((term1 + term2 + term3) * LN8192)


# ---------------------------------------------------------------------------
# Block A: construction / parameters / low-threshold obstruction
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
ok(blk, H == 5100 and L == 1000, "fixed H,L")
FAMILY = {}
for p in PS:
    S, P = make_hp(p)
    FAMILY[p] = (S, P)
    ok(blk, len(P) == p, f"p={p}: |P|")
    ok(blk, VPR.is_prim(P), f"p={p}: P primitive")
    ok(blk, VPR.is_prim(S), f"p={p}: S primitive")
    khp = VPR.kS(H, L)
    lo = VPR.rr_analysis(S, L, VPR.p_low(L), khp, need_c506=True)
    ok(blk, lo["c506"] is True, f"p={p}: S in C_506(1000)")
    ok(blk, lo["J"] == 0, f"p={p}: low threshold J=0")
    ok(blk, lo["r1"] is False, f"p={p}: low threshold R1 fails")
    ok(blk, lo["r2"] is True, f"p={p}: low threshold R2 holds")
    ok(blk, lo["gap"] is True, f"p={p}: low threshold R3M/gap holds")
    ok(blk, lo["r5"] is True, f"p={p}: low threshold R5 holds")
    ok(blk, lo["r6"] is True, f"p={p}: low threshold R6+ holds")
    ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), f"p={p}: in high-period range")

if MUT:
    ok(blk, VPR.p_low(L) == 250, "MUT A: p_R")

# ---------------------------------------------------------------------------
# Block B: high-threshold common membership / R7 split
# ---------------------------------------------------------------------------
blk = "B"
R7_EXPECT = {260: True, 300: True, 340: False, 380: False, 420: False, 460: False, 499: False}
for p in PS:
    S, P = FAMILY[p]
    khp = VPR.kS(H, L)
    hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp, need_c506=True)
    ok(blk, hi["member"] is True, f"p={p}: high threshold common member")
    ok(blk, hi["J"] == 1, f"p={p}: high threshold J=1")
    ok(blk, hi["r1"] and hi["r2"] and hi["gap"] and hi["r6"], f"p={p}: R1,R2,R3M,R6+")
    ok(blk, hi["r5"] is True, f"p={p}: R5")
    ok(blk, hi["dom"] is True, f"p={p}: R4 dominance")
    ok(blk, hi["c506"] is True, f"p={p}: c506")
    ok(blk, hi["r7"] is R7_EXPECT[p], f"p={p}: R7 == {R7_EXPECT[p]}")
    classes = list(hi["classes"].values())
    ok(blk, len(classes) == 1 and classes[0]["p"] == p, f"p={p}: unique class period p")

if MUT:
    ok(blk, R7_EXPECT[340] is True, "MUT B: R7 split")

# ---------------------------------------------------------------------------
# Block C: pair route-D certificate candidate (all checked members)
# ---------------------------------------------------------------------------
blk = "C"
SUMMARY = {}
for p in PS:
    S, P = FAMILY[p]
    st = pair_stats(S, P, p)
    m = p * ((L - 1) // p)
    ok(blk, all(st[q][1] > 0 for q in PAIRS), f"p={p}: all n_q>0")
    nonzero = [q for q in PAIRS if st[q][2] != 0]
    ok(blk, len(nonzero) == 16, f"p={p}: all delta_q!=0")
    cond = all(m * st[q][3] <= st[q][2] * st[q][2] for q in PAIRS)
    ok(blk, cond, f"p={p}: mV_q <= delta_q^2 for all pairs")
    costs = {q: route_d_cost(st, q) for q in PAIRS}
    best_q = min(PAIRS, key=lambda q: costs[q])
    best_cost = costs[best_q]
    best_ad = abs(st[best_q][2])
    ok(blk, best_cost <= BUDGET, f"p={p}: cheapest route-D cost within budget")
    ok(blk, m == p * ((L - 1) // p), f"p={p}: m formula")
    SUMMARY[p] = (best_q, best_ad, best_cost, m)

# spot-check known HIGH-P p=300 values
ok(blk, SUMMARY[300][0] == "CC", "p=300 cheapest pair is CC")
ok(blk, SUMMARY[300][1] == 43800, "p=300 |delta_CC|=43800")
ok(blk, SUMMARY[300][2] == 244896, "p=300 B_D(CC)=244896")

if MUT:
    ok(blk, SUMMARY[300][2] == 244897, "MUT C: cost")

# ---------------------------------------------------------------------------
# Block D: local links
# ---------------------------------------------------------------------------
blk = "D"
note = os.path.join(HERE, "highp-period-family-506.md")
text = open(note).read() if os.path.exists(note) else ""
for ref in [
    "joint-input-linear-goal-506.md",
    "highp-witness-506.md",
    "bal-highp-506.md",
    "m2-highp-followup-506.md",
    "balanced-highp-period-506.md",
    "periodic-run-counts-506.md",
    "xreprm-remaining-506.md",
    "list-completeness-map-v2-506.md",
    "verify_506_highp_period_family.py",
]:
    target = os.path.join(HERE, ref)
    ok(blk, os.path.exists(target), f"target exists: {ref}")
    if text:
        ok(blk, ref in text, f"note references {ref}")

if MUT:
    ok(blk, os.path.exists(os.path.join(HERE, "nope-506.md")), "MUT D: missing")

# ---------------------------------------------------------------------------
# Summary / outcome
# ---------------------------------------------------------------------------
print("HIGH-P period family (L=1000,h=5100,seed=50642,run_len=1100)")
print(f"tau_low=p_R(L)={VPR.p_low(L)} tau_high=p_high(L)={VPR.p_high(L)} budget={BUDGET:.2f}")
for p in PS:
    bq, bd, bc, m = SUMMARY[p]
    r7 = R7_EXPECT[p]
    print(f"p={p:3d} m={m:3d} best={bq} |delta|={bd} B_D={bc} within_budget={bc<=BUDGET} R7={r7}")

if BAD:
    for blk, what in BAD:
        print(f"FAIL [{blk}] {what}")
    print(f"Summary: {N_OK[0]} checks, {len(BAD)} failures")
    sys.exit(1)
else:
    print(f"OK: {N_OK[0]} checks passed (4 blocks: A B C D)")
    sys.exit(0)
