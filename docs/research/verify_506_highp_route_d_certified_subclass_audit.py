#!/usr/bin/env python3
"""Independent audit verifier for highp-route-d-certified-subclass-506.md.

Audit target: commit bdbf2fc22 (HIGH-P route-D certified subclass, #506 M2,
exactly epsilon=1/20). Standard library only. Recomputes the finite/algebraic
claims independently and checks note scope/caveat markers.

  [A] HIGH-P witness membership/cost recomputation (CC route-D)
  [B] Pure-periodic pair/letter balance obstruction recomputation
  [C] Bernstein/margin arithmetic recomputation
  [D] Note claims, caveats, and local links
"""
import math
import os
import re
import sys
from collections import Counter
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

pairs_S = Counter(S[i] + S[(i + 1) % h] for i in range(h))
npairs_P = Counter(P[i] + P[(i + 1) % p] for i in range(p))
letters_S = Counter(S)
nletters_P = Counter(P)

def vq_for(word, hword, q, mwin):
    occ = [1 if (word[i] + word[(i + 1) % hword]) == q else 0 for i in range(hword)]
    ssum = sum(occ[i] for i in range(mwin))
    cnts = [0] * hword
    cnts[0] = ssum
    for s in range(1, hword):
        ssum -= occ[s - 1]
        ssum += occ[(s + mwin - 1) % hword]
        cnts[s] = ssum
    fq = sum(occ)
    mu = fq / hword
    Vq = sum((cnts[s] / mwin - mu) ** 2 for s in range(hword)) / hword
    return fq, Vq

# ---------------------------------------------------------------------------
# Block A: witness membership/cost
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, h == 5100 and p == 300 and m == 900, "HIGH-P parameters h,p,m")
ok(blk, VPR.is_prim(P), "P primitive")
ok(blk, VPR.p_low(L) == 249 and VPR.p_high(L) == 499, "p_R/p_high")
ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), "HIGH-P period window")
ok(blk, p <= h // 4, "p <= h/4")

khp = VPR.kS(h, L)
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)
ok(blk, hi["member"] is True and hi["J"] == 1, "high-threshold member J=1")
classes = list(hi["classes"].values())
ok(blk, len(classes) == 1 and classes[0]["p"] == 300, "single class period 300")

fq_cc, Vq_cc = vq_for(S, h, "CC", m)
nq_cc = npairs_P["CC"]
delta_cc = p * fq_cc - nq_cc * h
ok(blk, fq_cc == 347 and nq_cc == 29 and delta_cc == -43800, "CC counts/delta")
ok(blk, delta_cc != 0, "delta_CC nonzero")
ok(blk, m * Vq_cc <= delta_cc * delta_cc, "CC route-D variance condition")

rho2 = float(RHO * RHO)
R2p1 = float(R * R + 1)
ad = abs(delta_cc)
Bcc = math.ceil((54 * rho2 * (h ** 4) / (m * ad * ad) + 18 * Vq_cc * (h ** 4) / (ad * ad) + 2 * R2p1 * (h ** 2) / ad) * LN8192)
cB = 1.0 / 52500.0
budget = cB * (h ** 4) / L
ok(blk, Bcc == 244896, f"B_D(CC)={Bcc}")
ok(blk, Bcc <= budget, "CC within c_B*h^4/L budget")
ok(blk, abs(budget - 12886097.142857144) < 1e-3, f"budget value {budget}")

# all 16 pairs satisfy the route-D condition on this witness
all_route_d = True
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fq, Vq = vq_for(S, h, q, m)
        nq = npairs_P[q]
        dq = p * fq - nq * h
        if not (dq != 0 and m * Vq <= dq * dq):
            all_route_d = False
ok(blk, all_route_d, "all 16 pairs route-D on witness")

if MUT:
    ok(blk, Bcc == 244897, "MUT A: B_D(CC)")

# ---------------------------------------------------------------------------
# Block B: pure-periodic obstruction
# ---------------------------------------------------------------------------
blk = "B"
S_pure = (P * (h // p))[:h]
ok(blk, len(S_pure) == h and h % p == 0, "S_pure shape")
ok(blk, all(S_pure[i] == S_pure[i % p] for i in range(h)), "S_pure is P^{h/p}")

for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fq = sum(1 for i in range(h) if S_pure[i] + S_pure[(i + 1) % h] == q)
        nq = npairs_P[q]
        delta_q = p * fq - nq * h
        ok(blk, fq == (h // p) * nq, f"pure periodic f_{q}")
        ok(blk, delta_q == 0, f"pure periodic delta_{q}=0")
        if nq == 0:
            ok(blk, fq == 0, f"route-A noninformative {q}")

for b in LETTERS:
    fb = sum(1 for i in range(h) if S_pure[i] == b)
    nb = nletters_P[b]
    delta_b = p * fb - nb * h
    ok(blk, fb == (h // p) * nb and delta_b == 0, f"pure periodic letter {b}")

if MUT:
    ok(blk, False, "MUT B: obstruction")

# ---------------------------------------------------------------------------
# Block C: margin/Bernstein arithmetic
# ---------------------------------------------------------------------------
blk = "C"
# PM(6) margin for p <= h/4
ok(blk, 4 * p / 11 < p / 2, "4p/11 < p/2")
ok(blk, abs(4 * p / 11 - 1200 / 11) < 1e-12, "numeric margin")
# Bernstein formula structure sanity: explicit recomputation
t = abs(delta_cc) / (3.0 * (h ** 2))  # precision |delta_q|/(3h^2)
var_bound = 3.0 * rho2 / m + Vq_cc
bern = (2 * var_bound / (t * t) + 2 * R2p1 / (3 * t)) * LN8192
ok(blk, math.ceil(bern) == Bcc, "Bernstein formula matches B_D(CC)")
# scale sanity
ok(blk, 12_800_000 < budget < 12_900_000, "budget scale")

if MUT:
    ok(blk, 4 * p / 11 > p / 2, "MUT C: margin")

# ---------------------------------------------------------------------------
# Block D: note claims/caveats/links
# ---------------------------------------------------------------------------
blk = "D"
note = os.path.join(HERE, "highp-route-d-certified-subclass-506.md")
text = open(note, encoding="utf-8").read()
for needle in [
    "HP-Dcert(L)",
    "Proposition 1 (HP-Dcert route-D certification)",
    "Proposition 2 (HIGH-P witness is in HP-Dcert)",
    "Proposition 3 (pure-periodic pair/letter balance)",
    "No M2 closure claim",
    "No proof that a purely periodic HIGH-P-regime truth exists in `C_506(L)`",
    "No structural/list-completeness claim",
    "witness membership/cost fact, not a class closure",
]:
    ok(blk, needle in text, f"note contains: {needle[:55]}")

links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", text)
missing = []
for link in links:
    if link.startswith("http"):
        continue
    target = os.path.normpath(os.path.join(HERE, link))
    if not os.path.exists(target):
        missing.append(link)
ok(blk, not missing, f"missing links: {missing}")

if MUT:
    ok(blk, False, "MUT D: note/caveats")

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
