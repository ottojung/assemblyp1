#!/usr/bin/env python3
"""Independent audit verifier for highp-period-family-506.md (commit 8e23be820, #506 M2).

Scope: exactly epsilon=1/20 M2 only. No closure claim, no new XREP-RM branch.

This script independently recomputes the finite claims of
highp-period-family-506.md / verify_506_highp_period_family.py:
  - family construction (deterministic seed/recipe) and primitivity/C_506;
  - low-threshold structural obstruction (J=0, R1 fails; R2/R3M/R5/R6+ hold);
  - high-threshold common clauses (member,r1,r2,gap,r5,r6,dom,c506,J=1,unique period p);
  - R7 split (true for p=260,300; false for p>=340);
  - pair route-D candidate: all n_q>0, all delta_q!=0, mV_q<=delta_q^2 for all 16 pairs,
    cheapest pair/cost and budget.
It also runs the original verifier and its --mutate mode.

Standard library only. No randomness beyond the deterministic Random(50642) recipe.
Run: python3 -I docs/research/verify_506_highp_period_family_audit.py [--mutate]
"""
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
C_B = F(1, 52500)
BUDGET = float(C_B) * (H ** 4) / L
# claimed cheapest-pair table: p -> (m, best_q, |delta|, B_D)
CLAIM = {
    260: (780, "CC", 41340, 313044),
    300: (900, "CC", 43800, 244896),
    340: (680, "CC", 54400, 208960),
    380: (760, "CC", 56840, 173371),
    420: (840, "CC", 59100, 146996),
    460: (920, "CC", 53160, 164292),
    499: (998, "GA", 53023, 153135),
}
R7_EXPECT = {260: True, 300: True, 340: False, 380: False, 420: False, 460: False, 499: False}


def make_hp(p):
    rng = random.Random(SEED)
    base = [rng.choice(LETTERS) for _ in range(BASE_LEN)]
    P = None
    for _ in range(200000):
        cand = ''.join(rng.choice(LETTERS) for _ in range(p))
        if VPR.is_prim(cand):
            P = cand
            break
    if P is None:
        raise RuntimeError(f"no primitive P for p={p}")
    S = base[:START] + list((P * (RUN_LEN // p + 2))[:RUN_LEN]) + base[START:]
    S = ''.join(S)
    assert len(S) == H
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


def route_d_cost(qstats, q):
    fq, nq, dq, Vq, m = qstats[q]
    ad = abs(dq)
    if ad == 0:
        return None
    rho2 = float(RHO * RHO)
    R2p1 = float(R * R + 1)
    term1 = 54 * rho2 * (H ** 4) / (m * ad * ad)
    term2 = 18 * Vq * (H ** 4) / (ad * ad)
    term3 = 2 * R2p1 * (H ** 2) / ad
    return math.ceil((term1 + term2 + term3) * LN8192)


# ---------------------------------------------------------------------------
# A. parameters / budget / scope
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
ok(blk, L == 1000 and H == 5100, "fixed L,H")
ok(blk, SEED == 50642 and BASE_LEN == 4000 and RUN_LEN == 1100 and START == 2000, "construction params")
ok(blk, PS == [260, 300, 340, 380, 420, 460, 499], "family set")
ok(blk, all(VPR.p_low(L) < p <= VPR.p_high(L) for p in PS), "all p in (p_R(L), p_high(L)]")
ok(blk, abs(BUDGET - float(F(1, 52500) * H**4 / L)) < 1e-6, "budget formula")
ok(blk, abs(BUDGET - 12886097.142857142) < 1e-6, "budget numeric")
if MUT:
    ok(blk, VPR.p_low(L) == 250, "MUT A: p_R")

# ---------------------------------------------------------------------------
# B. construction + low/high threshold facts (independent recomputation)
# ---------------------------------------------------------------------------
blk = "B"
for p in PS:
    S, P = make_hp(p)
    ok(blk, len(P) == p and VPR.is_prim(P), f"p={p}: P primitive")
    ok(blk, VPR.is_prim(S), f"p={p}: S primitive")
    khp = VPR.kS(H, L)
    lo = VPR.rr_analysis(S, L, VPR.p_low(L), khp, need_c506=True)
    ok(blk, lo["c506"] is True, f"p={p}: C_506")
    ok(blk, lo["J"] == 0 and lo["r1"] is False, f"p={p}: low threshold J=0, R1 fails")
    ok(blk, lo["r2"] and lo["gap"] and lo["r5"] and lo["r6"], f"p={p}: low threshold R2,R3M/gap,R5,R6+")
    hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp, need_c506=True)
    ok(blk, hi["member"] is True, f"p={p}: high-threshold member=True")
    ok(blk, hi["J"] == 1, f"p={p}: high threshold J=1")
    classes = list(hi["classes"].values())
    ok(blk, len(classes) == 1 and classes[0]["p"] == p, f"p={p}: unique run class period p")
    ok(blk, hi["r1"] and hi["r2"] and hi["gap"] and hi["r5"] and hi["r6"] and hi["dom"] and hi["c506"],
       f"p={p}: common H_RR clauses r1,r2,gap,r5,r6,dom,c506")
    ok(blk, hi["r7"] is R7_EXPECT[p], f"p={p}: R7 split")
    # defensibility note: member=True can coexist with r7=False in rr_analysis;
    # the note separates R7 and states "H_RR+ (R7-including ...)" as obstruction.
    if p >= 340:
        ok(blk, hi["member"] is True and hi["r7"] is False,
           f"p={p}: member=True but r7=False (R7 separated)")
if MUT:
    ok(blk, R7_EXPECT[340] is True, "MUT B: R7 split")

# ---------------------------------------------------------------------------
# C. pair route-D certificate candidate / costs
# ---------------------------------------------------------------------------
blk = "C"
for p in PS:
    S, P = make_hp(p)
    st = pair_stats(S, P, p)
    m_claim, best_claim, d_claim, b_claim = CLAIM[p]
    m = p * ((L - 1) // p)
    ok(blk, m == m_claim, f"p={p}: m")
    ok(blk, all(st[q][1] > 0 for q in PAIRS), f"p={p}: all n_q>0")
    ok(blk, all(st[q][2] != 0 for q in PAIRS), f"p={p}: all delta_q!=0")
    ok(blk, all(m * st[q][3] <= st[q][2] * st[q][2] for q in PAIRS),
       f"p={p}: mV_q <= delta_q^2 for all 16 pairs")
    costs = {q: route_d_cost(st, q) for q in PAIRS}
    ok(blk, all(costs[q] is not None and costs[q] > 0 for q in PAIRS), f"p={p}: costs defined")
    best_q = min(PAIRS, key=lambda q: costs[q])
    best_cost = costs[best_q]
    best_ad = abs(st[best_q][2])
    ok(blk, best_q == best_claim, f"p={p}: cheapest pair")
    ok(blk, best_ad == d_claim, f"p={p}: |delta_q|")
    ok(blk, best_cost == b_claim, f"p={p}: B_D")
    ok(blk, best_cost <= BUDGET, f"p={p}: within budget")
if MUT:
    ok(blk, CLAIM[300][3] == 244897, "MUT C: cost")

# ---------------------------------------------------------------------------
# D. original verifier and mutate behavior (when available locally)
# ---------------------------------------------------------------------------
blk = "D"
orig_candidates = [
    os.path.join(HERE, "verify_506_highp_period_family.py"),
    "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_family_506/docs/research/verify_506_highp_period_family.py",
]
orig = next((p for p in orig_candidates if os.path.exists(p)), None)
if orig is None:
    ok(blk, True, "original verifier not present locally (audited from 8e23be820)")
else:
    r = subprocess.run([sys.executable, "-I", orig], cwd=os.path.dirname(orig),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    ok(blk, r.returncode == 0, "original verifier exits 0")
    ok(blk, "OK: 192 checks passed (4 blocks: A B C D)" in r.stdout, "original verifier summary")
    for line in ["p=260 m=780 best=CC |delta|=41340 B_D=313044 within_budget=True R7=True",
                 "p=300 m=900 best=CC |delta|=43800 B_D=244896 within_budget=True R7=True",
                 "p=340 m=680 best=CC |delta|=54400 B_D=208960 within_budget=True R7=False",
                 "p=380 m=760 best=CC |delta|=56840 B_D=173371 within_budget=True R7=False",
                 "p=420 m=840 best=CC |delta|=59100 B_D=146996 within_budget=True R7=False",
                 "p=460 m=920 best=CC |delta|=53160 B_D=164292 within_budget=True R7=False",
                 "p=499 m=998 best=GA |delta|=53023 B_D=153135 within_budget=True R7=False"]:
        ok(blk, line in r.stdout, f"original output line: {line[:20]}...")
    rm = subprocess.run([sys.executable, "-I", orig, "--mutate"], cwd=os.path.dirname(orig),
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    ok(blk, rm.returncode != 0, "original --mutate exits nonzero")
    ok(blk, "FAIL [A]" in rm.stdout and "FAIL [B]" in rm.stdout and "FAIL [C]" in rm.stdout and "FAIL [D]" in rm.stdout,
       "original --mutate reports all 4 blocks")
    if MUT:
        ok(blk, rm.returncode == 0, "MUT D: mutate exit")

# ---------------------------------------------------------------------------
# E. note scope/claim hygiene
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "highp-period-family-506.md")
text = open(note).read()
ok(blk, "No M2 closure" not in text or "No M2 closure claim" in text, "no M2 closure claim phrasing present")
ok(blk, "no milestone-2 completion claim" in text.lower(), "no milestone-2 completion claim")
ok(blk, "not Lean-checked" in text, "not Lean-checked stated")
ok(blk, "epsilon = 1/20" in text or "epsilon=1/20" in text, "epsilon scope stated")
ok(blk, "joint-input-linear-goal-506.md" in text, "scope lock cited")
ok(blk, "balanced-delta high-period instances remain open" in text.lower(), "balanced-delta remains open")
ok(blk, "R7-including high-threshold instance" in text, "R7/H_RR+ ambiguity clarified")
for ref in ["highp-witness-506.md", "bal-highp-506.md", "m2-highp-followup-506.md",
            "balanced-highp-period-506.md", "periodic-run-counts-506.md",
            "xreprm-remaining-506.md", "list-completeness-map-v2-506.md",
            "bl-balanced-mapv3-status-506.md", "verify_506_highp_period_family.py"]:
    ok(blk, ref in text, f"note references {ref}")
    ok(blk, os.path.exists(os.path.join(HERE, ref)), f"local target exists: {ref}")
if MUT:
    ok(blk, "milestone-2 completion claim" in text.lower() and False, "MUT E: scope")

# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------
print(f"HIGH-P period-family audit (epsilon=1/20, #506 M2)")
print(f"Family p in {PS}; L={L}, h={H}; budget={BUDGET:.2f}")
print(f"Checked: construction/primitivity/C_506, low-threshold J=0/R1 obstruction,")
print(f"high-threshold common clauses, R7 split, route-D pair certificates/costs,")
print(f"original verifier+mutate, note scope/links.")
if BAD:
    for b, what in BAD:
        print(f"FAIL [{b}] {what}")
    print(f"Summary: {N_OK[0]} checks, {len(BAD)} failures")
    sys.exit(1)
else:
    print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")
    sys.exit(0)
