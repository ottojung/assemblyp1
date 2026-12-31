#!/usr/bin/env python3
"""Finite checks for highp-route-d-certified-subclass-506.md (#506 M2, HIGH-P).

Standard library only.  Reuses the audited HIGH-P construction and periodic-
run-counts helpers.  Checks the finite/arithmetic claims:
  [A] HIGH-P witness is in HP-Dcert(1000) via q=CC (route-D conditions + cost)
  [B] Pure-periodic pair/letter balance obstruction on S_pure = P^{17}
  [C] Route-D margin / budget arithmetic
  [D] Local link targets of the note resolve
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
# Block A: HIGH-P witness is in HP-Dcert(1000) via CC
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, h == 5100, "HIGH-P h=5100")
ok(blk, len(P) == 300, "HIGH-P |P|=300")
ok(blk, VPR.is_prim(P), "P primitive")
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), "period in (p_R, L/2]")
ok(blk, p <= h // 4, "p <= h/4")

khp = VPR.kS(h, L)
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)
ok(blk, hi["member"] is True, "high-threshold member of H_RR+")
ok(blk, hi["J"] == 1, "J=1 at high threshold")
classes = list(hi["classes"].values())
ok(blk, len(classes) == 1 and classes[0]["p"] == 300, "single run class period 300")

# CC route-D condition
fq_cc = pairs_S["CC"]
nq_cc = npairs_P["CC"]
delta_cc = p * fq_cc - nq_cc * h
fq_cc2, Vq_cc = vq_for(S, h, "CC", m)
ok(blk, fq_cc == fq_cc2 == 347, f"f_CC={fq_cc}")
ok(blk, nq_cc == 29, f"n_CC={nq_cc}")
ok(blk, delta_cc == -43800, f"delta_CC={delta_cc}")
ok(blk, delta_cc != 0, "delta_CC != 0")
ok(blk, m * Vq_cc <= delta_cc * delta_cc, "m V_CC <= delta_CC^2")

# cost
rho2 = float(RHO * RHO)
R2p1 = float(R * R + 1)
ad = abs(delta_cc)
Bcc = math.ceil((54 * rho2 * (h ** 4) / (m * ad * ad) + 18 * Vq_cc * (h ** 4) / (ad * ad) + 2 * R2p1 * (h ** 2) / ad) * LN8192)
ok(blk, Bcc == 244896, f"B_D(CC)={Bcc}")
cB = 1.0 / 52500.0
budget = cB * (h ** 4) / L
ok(blk, Bcc <= budget, f"B_D(CC) <= budget {budget:.2f}")

# all 16 pairs satisfy route-D condition (witness fact from bal-highp)
all_route_d = True
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fq, Vq = vq_for(S, h, q, m)
        nq = npairs_P[q]
        dq = p * fq - nq * h
        if not (dq != 0 and m * Vq <= dq * dq):
            all_route_d = False
ok(blk, all_route_d, "all 16 pairs satisfy route-D condition on HIGH-P witness")

if MUT:
    ok(blk, Bcc == 244897, "MUT: B_D(CC)")

# ---------------------------------------------------------------------------
# Block B: Pure-periodic pair/letter balance obstruction
# ---------------------------------------------------------------------------
blk = "B"
S_pure = (P * (h // p))[:h]
ok(blk, len(S_pure) == h, "S_pure length")
ok(blk, h % p == 0, "h multiple of p")
# pair balance
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fq = sum(1 for i in range(h) if S_pure[i] + S_pure[(i + 1) % h] == q)
        nq = npairs_P[q]
        ok(blk, fq == (h // p) * nq, f"pure periodic f_{q} == (h/p)*n_{q}")
        delta_q = p * fq - nq * h
        ok(blk, delta_q == 0, f"pure periodic delta_{q} == 0")
        # route A non-informative: n_q==0 implies f_q==0
        if nq == 0:
            ok(blk, fq == 0, f"absent pair {q} has f_q==0")
# letter balance
for b in LETTERS:
    fb = sum(1 for i in range(h) if S_pure[i] == b)
    nb = nletters_P[b]
    ok(blk, fb == (h // p) * nb, f"pure periodic f_{b} == (h/p)*n_{b}")
    delta_b = p * fb - nb * h
    ok(blk, delta_b == 0, f"pure periodic delta_{b} == 0")

# sanity: S_pure is actually periodic with period p
ok(blk, all(S_pure[i] == S_pure[i % p] for i in range(h)), "S_pure is P^{h/p}")

if MUT:
    ok(blk, False, "MUT: pure periodic balance")

# ---------------------------------------------------------------------------
# Block C: margin / budget arithmetic
# ---------------------------------------------------------------------------
blk = "C"
ok(blk, m == 900, f"m={m}")
ok(blk, p == 300, f"p={p}")
ok(blk, p <= h // 4, "p <= h/4")
ok(blk, 4 * p < 11 * (p / 2) * 2, "4p/11 < p/2 (integer form)")  # 1200 < 1650
ok(blk, (4.0 * p / 11.0) < (p / 2.0), "4p/11 < p/2")
ok(blk, abs(4.0 * p / 11.0 - 1200.0 / 11.0) < 1e-12, "margin value")
ok(blk, budget > 12_800_000, "budget scale > 1.28e7")
ok(blk, budget < 12_900_000, "budget scale < 1.29e7")

if MUT:
    ok(blk, p == 301, "MUT: p")

# ---------------------------------------------------------------------------
# Block D: link targets
# ---------------------------------------------------------------------------
blk = "D"
def check_links():
    note = os.path.join(HERE, "highp-route-d-certified-subclass-506.md")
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
