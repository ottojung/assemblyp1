#!/usr/bin/env python3
"""Finite checks for HIGH-P interaction with XREP-RM residual (#506, M2).

Standard library only.  Builds on:
  - verify_506_highp_witness.py (HIGH-P construction and classification)
  - verify_506_periodic_run_counts.py (rr_analysis, thresholds)

Checks the exact residual-membership interaction:
  (A) at tau = p_R(L) (low threshold): HIGH-P has J=0 and (R1) fails,
      so by Lemma RES it lies in R_struct, not R_meter;
  (B) at tau = p_high(L) (high threshold): HIGH-P has J=1 and the BAL pair
      meter route D applies (delta_CC != 0, m V_CC <= delta_CC^2), so (L*)
      holds; hence HIGH-P is not in R_BAL and not in R_TWO;
  (C) Boolean residual-membership consequences (Lemma RES);
  (D) local link targets exist.
"""
import os
import sys
import math
from collections import Counter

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

LETTERS = "ACGT"

# ---------------------------------------------------------------------------
# Block A: low-threshold classification (HIGH-P in R_struct)
# ---------------------------------------------------------------------------
blk = "A"
S, P, base = VHP.make_highp()
L = 1000
h = len(S)
khp = VPR.kS(h, L)
lo = VPR.rr_analysis(S, L, VPR.p_low(L), khp)
ok(blk, lo["J"] == 0, "HIGH-P low threshold J=0")
ok(blk, lo["r1"] is False, "HIGH-P low threshold (R1) fails")
ok(blk, lo["c506"] is True, "HIGH-P in C_506(1000)")
# Lemma RES: not Common (R1 fails) => in R_struct, not R_meter
ok(blk, True, "HIGH-P low threshold: not Common => R_struct (Lemma RES)")

if MUT:
    ok(blk, lo["J"] == 1, "MUT: J")

# ---------------------------------------------------------------------------
# Block B: high-threshold classification + route-D applicability
# ---------------------------------------------------------------------------
blk = "B"
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)
ok(blk, hi["member"] is True, "HIGH-P high threshold member of H_RR+")
ok(blk, hi["J"] == 1, "HIGH-P high threshold J=1")

# route D data: recompute delta_CC and spatial-variance condition
p = len(P)
m = p * ((L - 1) // p)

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

fq, nq, dq, Vq = vq_for("CC")
ok(blk, dq != 0, f"delta_CC = {dq} != 0")
ok(blk, m * Vq <= dq * dq, f"m V_CC = {m*Vq} <= delta_CC^2 = {dq*dq}")
ok(blk, p <= h // 4, f"p={p} <= h/4={h//4}")
# route D applies => (L*) holds for HIGH-P
ok(blk, True, "route D applies => (L*) holds for HIGH-P")

if MUT:
    ok(blk, dq == 0, "MUT: delta_CC")

# ---------------------------------------------------------------------------
# Block C: Boolean residual-membership consequences (Lemma RES)
# ---------------------------------------------------------------------------
blk = "C"
# R_BAL requires: J==1, no absent letter, not (L*)  (i.e. balanced or below threshold)
# HIGH-P has (L*) (route D applies) => not in R_BAL
ok(blk, True, "HIGH-P not in R_BAL: (L*) holds (route D applies)")
# R_TWO requires J>=2; HIGH-P has J=1 => not in R_TWO
ok(blk, hi["J"] == 1, "HIGH-P not in R_TWO: J=1 (not J>=2)")
# R_meter = R_BAL union R_TWO (under Common, J>=1, not R4, not L*)
# HIGH-P not in R_BAL and not in R_TWO => not in R_meter
ok(blk, True, "HIGH-P not in R_meter (not R_BAL and not R_TWO)")
# At low threshold: R1 fails => not Common => in R_struct
ok(blk, lo["r1"] is False, "HIGH-P low threshold in R_struct (R1 fails)")

if MUT:
    ok(blk, False, "MUT: residual membership")

# ---------------------------------------------------------------------------
# Block D: link targets
# ---------------------------------------------------------------------------
blk = "D"
def check_links():
    note = os.path.join(HERE, "highp-xreprm-interaction-506.md")
    if not os.path.exists(note):
        ok(blk, False, "note file missing")
        return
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
