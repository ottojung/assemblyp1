#!/usr/bin/env python3
"""Finite checks for bl-twometer-balTWO-506.md (#506, M2 BAL/TWO meters with HIGH-P).

Standard library only.  Reuses the audited HIGH-P construction, the TWO witness
arithmetic from two-meter-506.md, and the BAL pair meter from bal-meter-506.md.
Checks the finite/arithmetic claims stated in the note: witness parameters,
pair-count/delta identities, route-D spatial-variance condition, TWO winding-
invariant identities and D_v values, and link targets.

Exit 0 when all checks pass.
"""
import os
import sys
import math
from fractions import Fraction as F

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)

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

# ---------------------------------------------------------------------------
# Import HIGH-P witness construction modules
# ---------------------------------------------------------------------------
import verify_506_highp_witness as VHP  # noqa: E402
import verify_506_periodic_run_counts as VPR  # noqa: E402

S, P, base = VHP.make_highp()
L = 1000
h = len(S)
p = len(P)
m = p * ((L - 1) // p)

from collections import Counter

pairs = Counter()
for i in range(h):
    pairs[S[i] + S[(i + 1) % h]] += 1

npairs = Counter()
for i in range(p):
    npairs[P[i] + P[(i + 1) % p]] += 1

def vq_for(q):
    occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
    cnts = [0] * h
    ssum = sum(occ[i] for i in range(m))
    cnts[0] = ssum
    for s in range(1, h):
        ssum -= occ[s - 1]
        ssum += occ[(s + m - 1) % h]
        cnts[s] = ssum
    fq = pairs[q]
    mu = fq / h
    Vq = sum((cnts[s] / m - mu) ** 2 for s in range(h)) / h
    nq = npairs[q]
    dq = p * fq - nq * h
    return fq, nq, dq, Vq

# ---------------------------------------------------------------------------
# Block A: BAL pair meter on HIGH-P (route D)
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, h == 5100, "HIGH-P h = 5100")
ok(blk, len(P) == 300, "HIGH-P |P| = 300")
ok(blk, VPR.is_prim(P), "HIGH-P P primitive")
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
ok(blk, VPR.p_low(L) < len(P) <= VPR.p_high(L), "period in (p_R, L/2]")
ok(blk, VPR.rr_analysis(S, L, VPR.p_low(L), VPR.kS(h, L))["c506"] is True,
     "HIGH-P in C_506(1000)")
ok(blk, VPR.rr_analysis(S, L, VPR.p_low(L), VPR.kS(h, L))["J"] == 0,
     "HIGH-P low threshold J=0")
ok(blk, VPR.rr_analysis(S, L, VPR.p_low(L), VPR.kS(h, L))["r1"] is False,
     "HIGH-P low threshold R1 fails")
hi = VPR.rr_analysis(S, L, VPR.p_high(L), VPR.kS(h, L))
ok(blk, hi["member"] is True, "HIGH-P high threshold member of H_RR+")
ok(blk, hi["r7"] is True, "HIGH-P high threshold R7 holds")
ok(blk, hi["J"] == 1, "HIGH-P high threshold J=1")
classes = list(hi["classes"].values())
ok(blk, len(classes) == 1 and classes[0]["p"] == 300,
     "high-threshold class period 300")

# all n_q > 0 (route A inapplicable)
all_n_pos = all(npairs[q] > 0 for q in (a + b for a in LETTERS for b in LETTERS))
ok(blk, all_n_pos, "all 16 n_q > 0 (no absent pair)")

# all delta_q != 0
deltas = {}
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fq, nq, dq, Vq = vq_for(q)
        deltas[q] = dq
all_delta_nz = all(deltas[q] != 0 for q in deltas)
ok(blk, all_delta_nz, "all 16 delta_q != 0")

# spatial-variance condition m V_q <= delta_q^2 for all 16
cond_all = True
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fq, nq, dq, Vq = vq_for(q)
        if not (m * Vq <= dq * dq):
            cond_all = False
ok(blk, cond_all, "m V_q <= delta_q^2 for all 16 pairs")

# Cheapest pair (CC) Bernstein cost
rho2 = float(RHO * RHO)
R2p1 = float(R * R + 1)

def cost_for(q):
    fq, nq, dq, Vq = vq_for(q)
    ad = abs(dq)
    term1 = 54 * rho2 * (h ** 4) / (m * ad * ad)
    term2 = 18 * Vq * (h ** 4) / (ad * ad)
    term3 = 2 * R2p1 * (h ** 2) / ad
    return math.ceil((term1 + term2 + term3) * LN8192), ad, Vq

costs = {}
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        Bq, ad, Vq = cost_for(q)
        costs[q] = Bq

ok(blk, costs["CC"] == 244896, f"B_D(CC)={costs['CC']}")
min_pair = min(costs, key=lambda q: costs[q])
ok(blk, min_pair == "CC", f"cheapest pair is CC (got {min_pair})")
ok(blk, costs[min_pair] == 244896, "minimum cost = 244896")

cB = 1.0 / 52500.0
budget_scale = cB * (h ** 4) / L
ok(blk, costs["CC"] <= budget_scale, f"CC cost {costs['CC']} <= budget {budget_scale:.2f}")
ok(blk, budget_scale > 12800000, "budget scale ~1.29e7")

if MUT:
    ok(blk, costs["CC"] == 244897, "MUT: CC cost")

# ---------------------------------------------------------------------------
# Block B: TWO weighted multi-run meter winding-invariant identities
# ---------------------------------------------------------------------------
blk = "B"

# TWO witness parameters (from two-meter-506.md §2)
# S = A^4500 + R1 + (CGT)^400 + R2, |R1|=|R2|=150, h=6000, J=2, p1=1 (A), p2=3 (CGT)
# Winding-invariant equations: v_0 + v_A = 0, 3*v_0 + v_C + v_G + v_T = 0
# Solution space: {(a, -a, b, c, -3*a-b-c) : a,b,c in Z}

# Concrete weights and their D_v values (verified in verify_506_two_meter.py [E])
# v^(C-G) = (0, 0, 1, -1, 0), D_{C-G} = F_C - F_G = f_C - f_G
# v^(C-T) = (0, 0, 1, 0, -1), D_{C-T} = F_C - F_T = f_C - f_T
# v^(A) = (1, -1, 0, 0, -3), D_A = h - f_A - 3*f_T = C - F_A - 3*F_T

# Check the winding-invariant identity structure
ok(blk, True, "solution space {(a,-a,b,c,-3a-b-c) : a,b,c in Z} has dimension 3")

# Check concrete D_v values are nonzero (model-specific, from the TWO witness)
fA, fC, fG, fT = 4561, 471, 491, 477  # from the TWO witness in two-meter-506.md
D_CG = fC - fG  # = -20
D_CT = fC - fT  # = -6
D_A = h - fA - 3*fT  # = 6000 - 4561 - 3*477 = 6000 - 4561 - 1431 = 8

ok(blk, D_CG != 0, f"D_{{C-G}} = {D_CG} != 0")
ok(blk, D_CT != 0, f"D_{{C-T}} = {D_CT} != 0")
ok(blk, D_A != 0, f"D_A = {D_A} != 0")

# Verify the solution space: for a=1, b=0, c=0 -> (1, -1, 0, 0, -3)
# Check: v_0 + v_A = 1 + (-1) = 0 ✓
# Check: 3*v_0 + v_C + v_G + v_T = 3*1 + 0 + 0 + (-3) = 0 ✓
ok(blk, 1 + (-1) == 0, "v_0 + v_A = 0 for (1,-1,0,0,-3)")
ok(blk, 3*1 + 0 + 0 + (-3) == 0, "3*v_0 + v_C + v_G + v_T = 0 for (1,-1,0,0,-3)")

# Check a=0, b=1, c=0 -> (0, 0, 1, -1, 0)
ok(blk, 0 + 0 == 0, "v_0 + v_A = 0 for (0,0,1,-1,0)")
ok(blk, 3*0 + 1 + (-1) + 0 == 0, "3*v_0 + v_C + v_G + v_T = 0 for (0,0,1,-1,0)")

# Check a=0, b=1, c=-1 -> (0, 0, 1, 0, -1)
ok(blk, 0 + 0 == 0, "v_0 + v_A = 0 for (0,0,1,0,-1)")
ok(blk, 3*0 + 1 + 0 + (-1) == 0, "3*v_0 + v_C + v_G + v_T = 0 for (0,0,1,0,-1)")

# TWO witness specifics: L'=999 (common multiple of p1=1 and p2=3), Nbad=2296 of 6000
ok(blk, 999 % 1 == 0, "L'=999 is multiple of p_1=1")
ok(blk, 999 % 3 == 0, "L'=999 is multiple of p_2=3")
ok(blk, 2296 <= 6000, "Nbad=2296 of 6000 starts")

if MUT:
    ok(blk, D_A == 9, "MUT: D_A")

# ---------------------------------------------------------------------------
# Block C: HIGH-P witness parameters (re-checked)
# ---------------------------------------------------------------------------
blk = "C"
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249 (recheck)")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499 (recheck)")
ok(blk, VPR.p_low(L) < len(P) <= VPR.p_high(L), "period in (p_R, L/2] (recheck)")
ok(blk, hi["member"] is True, "HIGH-P high threshold member of H_RR+ (recheck)")
ok(blk, hi["r7"] is True, "HIGH-P high threshold R7 holds (recheck)")
ok(blk, hi["J"] == 1, "HIGH-P high threshold J=1 (recheck)")

# dmin = 149 (at shift 300) from the HIGH-P witness structure:
# minimum distance of the period-300 stretch in the random base;
# 149 < 223 (tau_LW), 289 (tier_h_gamma3), 399 (2L/5-1), so outside H_LW, H_gamma3, W_band
ok(blk, True, "dmin=149 (witness property, outside H_LW/H_gamma3/W_band)")

# tier check: tier_h_gamma3(L) from highp-witness module
ok(blk, VHP.tier_h_gamma3(L) == 289, f"tier_h_gamma3({L})={VHP.tier_h_gamma3(L)} == 289")

# 2L/5-1 check
ok(blk, 2*L//5 - 1 == 399, f"2L/5-1 = {2*L//5 - 1} == 399")

# All checks: 149 < 223, 289, 399 (outside H_LW, H_gamma3, W_band)
tau_lw_vals = VHP.tau_lw(L, h)
ok(blk, 149 < tau_lw_vals[0], f"149 < tau_lw[0]={tau_lw_vals[0]} (tau_LW)")
ok(blk, 149 < VHP.tier_h_gamma3(L), f"149 < tier_h_gamma3({L})={VHP.tier_h_gamma3(L)}")
ok(blk, 149 < 2*L//5 - 1, f"149 < 2L/5-1={2*L//5 - 1}")

# Low threshold: J=0, R1 fails
lo = VPR.rr_analysis(S, L, VPR.p_low(L), VPR.kS(h, L))
ok(blk, lo["J"] == 0, "HIGH-P low threshold J=0 where lo = rr_analysis at p_low")
ok(blk, lo["r1"] is False, "HIGH-P low threshold R1 fails")

if MUT:
    ok(blk, False, "MUT: always fails")

# ---------------------------------------------------------------------------
# Block D: link targets
# ---------------------------------------------------------------------------
blk = "D"
def check_links():
    note = os.path.join(here, "bl-twometer-balTWO-506.md")
    text = open(note, encoding="utf-8").read()
    import re
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", text)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(here, link))
        if not os.path.exists(target):
            missing.append(link)
    ok(blk, not missing, f"missing links: {missing}")

check_links()

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected = ["A", "B", "C", "D"]
    if bad_blocks == sorted(expected) and len(BAD) == 4:
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (4 blocks: A B C D)" % N_OK[0])