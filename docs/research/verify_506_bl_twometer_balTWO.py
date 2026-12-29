#!/usr/bin/env python3
"""Finite checks for bl-twometer-balTWO-506.md (#506, M2 BAL/TWO meters with HIGH-P).

Standard library only.  Reuses the audited HIGH-P construction, the TWO witness
arithmetic from two-meter-506.md, and the BAL pair meter from bal-meter-506.md.
Checks the finite/arithmetic claims stated in the note: witness parameters,
pair-count/delta identities, route-D spatial-variance condition, TWO winding-
invariant identities, D_v values, exact WM(5) inequalities, and link targets.

Exit 0 when all checks pass.  With --mutate it flips one check per block and
exits 1 after reporting that all four blocks caught their mutation.
"""
import os
import sys
import math
import random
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
    mu = F(fq, h)
    Vq = sum((F(cnts[s], m) - mu) ** 2 for s in range(h)) / h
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

# route-D window / period constants
ok(blk, m == 900, f"m = p*floor((L-1)/p) = {m} == 900")
ok(blk, p <= h // 4, f"p={p} <= h/4={h // 4}")
ok(blk, 8 * p < 11 * p, "route-D margin 4p/11 < p/2")

# all n_q > 0 (route A inapplicable); note states n_q >= 12 for all 16
all_n_pos = all(npairs[q] > 0 for q in (a + b for a in LETTERS for b in LETTERS))
ok(blk, all_n_pos, "all 16 n_q > 0 (no absent pair)")
min_n = min(npairs[q] for q in (a + b for a in LETTERS for b in LETTERS))
ok(blk, min_n >= 12, f"all 16 n_q >= 12 (min {min_n})")

f_cc, n_cc, d_cc, V_cc = vq_for("CC")
ok(blk, f_cc == 347, f"f_CC={f_cc} == 347")
ok(blk, n_cc == 29, f"n_CC={n_cc} == 29")
ok(blk, d_cc == -43800, f"delta_CC={d_cc} == -43800")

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

cB = F(1, 52500)
budget_scale = cB * (h ** 4) / L
ok(blk, costs["CC"] <= budget_scale,
     f"CC cost {costs['CC']} <= budget {float(budget_scale):.2f}")
ok(blk, round(float(budget_scale), 2) == 12886097.14,
     f"budget scale c_B h^4/L = {float(budget_scale):.2f} == 12886097.14")

if MUT:
    ok(blk, costs["CC"] == 244897, "MUT: CC cost")

# ---------------------------------------------------------------------------
# Block B: TWO weighted multi-run meter winding-invariant identities
# ---------------------------------------------------------------------------
blk = "B"

# TWO witness (two-meter-506.md §3): A^4500 + R1 + (CGT)^400 + R2,
# |R1|=|R2|=150, R1,R2 drawn by random.Random(50657), h=6000.
rng_two = random.Random(50657)
R1 = ''.join(rng_two.choice(LETTERS) for _ in range(150))
R2 = ''.join(rng_two.choice(LETTERS) for _ in range(150))
T = ('A' * 4500) + R1 + ('CGT' * 400) + R2
hT = len(T)
fA, fC, fG, fT = (T.count(b) for b in LETTERS)
ok(blk, hT == 6000, f"TWO h = {hT} == 6000")
ok(blk, (fA, fC, fG, fT) == (4561, 471, 491, 477),
     f"TWO letter counts = {(fA, fC, fG, fT)}")

# Winding-invariant equations: v_0 + v_A = 0, 3*v_0 + v_C + v_G + v_T = 0
# Solution space: {(a, -a, b, c, -3*a-b-c) : a,b,c in Z}
def sol(a, b, c):
    return (a, -a, b, c, -3 * a - b - c)

def is_invariant(v):
    v0, vA, vC, vG, vT = v
    return (v0 + vA == 0) and (3 * v0 + vC + vG + vT == 0)

ok(blk, all(is_invariant(sol(a, b, c))
            for a in range(-2, 3) for b in range(-2, 3) for c in range(-2, 3)),
   "solution family (a,-a,b,c,-3a-b-c) satisfies both winding equations")
ok(blk, not is_invariant((0, 1, 0, 0, 0)), "non-invariant weight rejected")
v_cg = (0, 0, 1, -1, 0)
v_ct = (0, 0, 1, 0, -1)
v_a = (1, -1, 0, 0, -3)
ok(blk, v_cg == sol(0, 1, -1) and is_invariant(v_cg), "v^(C-G) invariant")
ok(blk, v_ct == sol(0, 1, 0) and is_invariant(v_ct), "v^(C-T) invariant")
ok(blk, v_a == sol(1, 0, 0) and is_invariant(v_a), "v^(A) invariant")

D_CG = fC - fG
D_CT = fC - fT
D_A = hT - fA - 3 * fT
ok(blk, D_CG == -20, f"D_{{C-G}} = {D_CG} == -20")
ok(blk, D_CT == -6, f"D_{{C-T}} = {D_CT} == -6")
ok(blk, D_A == 8, f"D_A = {D_A} == 8")
ok(blk, D_CG != 0 and D_CT != 0 and D_A != 0, "all three D_v are nonzero")

# L'=999 is a common multiple of p_1=1 and p_2=3.
Lp = 999
ok(blk, math.lcm(1, 3) == 3, "lcm(1,3) = 3")
ok(blk, Lp > 0 and Lp <= L and Lp % 1 == 0 and Lp % 3 == 0,
     "L'=999 is a common multiple of 1 and 3 with L' <= L")

# Good windows lie fully inside A^4500 [0,4500) or (CGT)^400 [4650,5850).
good = 0
bad = 0
for s0 in range(hT):
    if s0 + Lp <= hT:
        in_a = (s0 >= 0 and s0 + Lp <= 4500)
        in_cgt = (s0 >= 4650 and s0 + Lp <= 5850)
        good_win = in_a or in_cgt
    else:
        good_win = False
    if good_win:
        good += 1
    else:
        bad += 1
ok(blk, good == 3704, f"fully-inside windows = {good} == 3704")
ok(blk, bad == 2296, f"Nbad = {bad} == 2296")

# Exact actual Vsp and WM(5) sufficient condition L'*Vsp <= D_v^2*Vsig(v).
IDX = {c: i for i, c in enumerate(LETTERS)}
fcounts = [fA, fC, fG, fT]

def actual_vsp(vb):
    ext = T + T[:Lp]
    c = [0, 0, 0, 0]
    for i in range(Lp):
        c[IDX[ext[i]]] += 1
    mu = F(sum(vb[i] * fcounts[i] for i in range(4)), hT)
    V = F(0)
    for s0 in range(hT):
        Sv = F(sum(vb[i] * c[i] for i in range(4)), Lp)
        V += (Sv - mu) ** 2
        c[IDX[ext[s0]]] -= 1
        c[IDX[ext[s0 + Lp]]] += 1
    return V / hT

vb_cg = v_cg[1:]
vb_a = v_a[1:]
Vsp_cg = actual_vsp(vb_cg)
Vsp_a = actual_vsp(vb_a)
Vsig_cg = sum(abs(x) for x in vb_cg) ** 2
Vsig_a = sum(abs(x) for x in vb_a) ** 2
ok(blk, Lp * Vsp_cg <= D_CG * D_CG * Vsig_cg,
     f"WM(5) holds for C-G: {float(Lp*Vsp_cg):.6g} <= {D_CG*D_CG*Vsig_cg}")
ok(blk, Lp * Vsp_a <= D_A * D_A * Vsig_a,
     f"WM(5) holds for A: {float(Lp*Vsp_a):.6g} <= {D_A*D_A*Vsig_a}")

if MUT:
    ok(blk, D_A == 9, "MUT: D_A")

# ---------------------------------------------------------------------------
# Block C: HIGH-P witness parameters (re-checked)
# ---------------------------------------------------------------------------
blk = "C"

# Deterministic HIGH-P construction: 4000 base letters, first primitive P of
# length 300 from the same RNG, S = base[:2000] + P^inf[0,1100) + base[2000:].
rng_hp = random.Random(50642)
base_c = ''.join(rng_hp.choice(LETTERS) for _ in range(4000))
while True:
    P_c = ''.join(rng_hp.choice(LETTERS) for _ in range(300))
    if VPR.is_prim(P_c):
        break
S_c = base_c[:2000] + VPR.periodic(P_c, 0, 1100) + base_c[2000:]
ok(blk, S == S_c and P == P_c, "deterministic HIGH-P construction reproduces S and P")
ok(blk, len(base) == 4000, "base length 4000")
ok(blk, S[2000:3100] == VPR.periodic(P, 0, 1100), "planted period-300 stretch")

ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249 (recheck)")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499 (recheck)")
ok(blk, VPR.p_low(L) < len(P) <= VPR.p_high(L), "period in (p_R, L/2] (recheck)")
ok(blk, hi["member"] is True, "HIGH-P high threshold member of H_RR+ (recheck)")
ok(blk, hi["r7"] is True, "HIGH-P high threshold R7 holds (recheck)")
ok(blk, hi["J"] == 1, "HIGH-P high threshold J=1 (recheck)")

# Actual dmin by cyclic-window Hamming distance, via the audited helper.
best, bestd, bestx = VHP.dmin_cyclic_windows(S, L)
T_ext = S + S + S[:L + 5]
dist = sum(1 for i in range(L) if T_ext[bestx + i] != T_ext[bestx + bestd + i])
ok(blk, best == 149, f"dmin = {best} == 149")
ok(blk, bestd == 300, f"dmin achieved at shift {bestd} == 300")
ok(blk, dist == best, "reported dmin pair has stated Hamming distance")

# 149 < 223 (tau_LW), 289 (tier_h_gamma3), 399 (2L/5-1): outside rows.
tau_lw_vals = VHP.tau_lw(L, h)
ok(blk, tau_lw_vals[0] == 223, f"tau_LW(1000,5100) = {tau_lw_vals[0]} == 223")
ok(blk, VHP.tier_h_gamma3(L) == 289, f"tier_h_gamma3({L})={VHP.tier_h_gamma3(L)} == 289")
ok(blk, 2 * L // 5 - 1 == 399, f"2L/5-1 = {2 * L // 5 - 1} == 399")
ok(blk, best < tau_lw_vals[0], f"{best} < tau_LW[0]={tau_lw_vals[0]}")
ok(blk, best < VHP.tier_h_gamma3(L), f"{best} < tier_h_gamma3({L})={VHP.tier_h_gamma3(L)}")
ok(blk, best < 2 * L // 5 - 1, f"{best} < 2L/5-1={2 * L // 5 - 1}")

# Low threshold: J=0, R1 fails
lo = VPR.rr_analysis(S, L, VPR.p_low(L), VPR.kS(h, L))
ok(blk, lo["J"] == 0, "HIGH-P low threshold J=0 where lo = rr_analysis at p_low")
ok(blk, lo["r1"] is False, "HIGH-P low threshold R1 fails")

if MUT:
    ok(blk, best == 148, "MUT: dmin")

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
    if MUT:
        missing.append("MUT-nonexistent-link-506.md")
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