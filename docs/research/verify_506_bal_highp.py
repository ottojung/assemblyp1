#!/usr/bin/env python3
"""Finite checks for bal-highp-506.md (#506, M2 BAL pair meter on HIGH-P).

Standard library only.  Reuses the audited HIGH-P construction and the
periodic-run-counts helpers.  Checks the finite/arithmetic claims stated in
the note: witness parameters and pair-count/delta identities, route-D
spatial-variance condition, Bernstein cost arithmetic and budget comparison,
route-D constants, and local link targets.
"""
import os
import sys
import math
import random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402
import verify_506_highp_witness as VHP  # noqa: E402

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
# Block A: witness params + pair counts/deltas + spatial-variance condition
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, h == 5100, "HIGH-P h = 5100")
ok(blk, len(P) == 300, "HIGH-P |P| = 300")
ok(blk, VPR.is_prim(P), "HIGH-P P primitive")
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
ok(blk, VPR.p_low(L) < len(P) <= VPR.p_high(L), "period in (p_R, L/2]")
khp = VPR.kS(h, L)
lo = VPR.rr_analysis(S, L, VPR.p_low(L), khp)
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)
ok(blk, lo["c506"] is True, "HIGH-P in C_506(1000)")
ok(blk, lo["J"] == 0, "HIGH-P low threshold J=0")
ok(blk, lo["r1"] is False, "HIGH-P low threshold R1 fails")
ok(blk, hi["member"] is True, "HIGH-P high threshold member of H_RR+")
ok(blk, hi["r7"] is True, "HIGH-P high threshold R7 holds")
ok(blk, hi["J"] == 1, "HIGH-P high threshold J=1")
classes = list(hi["classes"].values())
ok(blk, len(classes) == 1 and classes[0]["p"] == 300, "high-threshold class period 300")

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

if MUT:
    ok(blk, h == 5101, "MUT: h")

# ---------------------------------------------------------------------------
# Block B: Bernstein cost arithmetic and budget comparison
# ---------------------------------------------------------------------------
blk = "B"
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
# Block C: route-D constants
# ---------------------------------------------------------------------------
blk = "C"
ok(blk, m == 900, f"m={m}")
ok(blk, p == 300, f"p={p}")
ok(blk, p <= h // 4, f"p={p} <= h/4={h//4}")
ok(blk, (4.0 * p / 11.0) < (p / 2.0), "4p/11 < p/2")
ok(blk, (4.0 * p / 11.0) < 150, "margin 4p/11 < 150")

if MUT:
    ok(blk, p == 301, "MUT: p")

# ---------------------------------------------------------------------------
# Block D: link targets
# ---------------------------------------------------------------------------
blk = "D"
def check_links():
    note = os.path.join(HERE, "bal-highp-506.md")
    text = open(note, encoding="utf-8").read()
    import re
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", text)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(HERE, link))
        if not os.path.exists(target):
            missing.append(link)
    ok(blk, not missing, f"missing links: {missing}")

check_links()

if MUT:
    ok(blk, False, "MUT: links")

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
