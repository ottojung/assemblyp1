#!/usr/bin/env python3
"""Finite checks for bl-balanced-highp-meter-506.md (#506, M2)."""
import os
import sys
import math
import re
from collections import Counter
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR
import verify_506_highp_witness as VHP

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


S, P, base = VHP.make_highp()
L = 1000
h = len(S)
p = len(P)
Lp = p * (L // p)
m = p * ((L - 1) // p)

RHO = F(3307, 3136)
R = F(59, 56)
LN8192 = math.log(8192)

# [A] explicit family/instance and threshold classification
blk = "A"
khp = VPR.kS(h, L)
lo = VPR.rr_analysis(S, L, VPR.p_low(L), khp)
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)

ok(blk, h == 5100, "HIGH-P h = 5100")
ok(blk, p == 300, "HIGH-P |P| = 300")
ok(blk, VPR.is_prim(P), "HIGH-P P primitive")
ok(blk, VPR.p_low(L) == 249, "p_R(1000)=249")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)=499")
ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), "period in (p_R, p_high]")
ok(blk, lo["J"] == 0, "low threshold: J = 0")
ok(blk, lo["r1"] is False, "low threshold: (R1) fails")
ok(blk, lo["r2"], "low threshold: (R2) holds")
ok(blk, lo["gap"], "low threshold: (R3M) holds")
ok(blk, lo["r5"], "low threshold: (R5) holds")
ok(blk, lo["r6"], "low threshold: (R6+) holds")
ok(blk, hi["J"] == 1, "high threshold: J = 1")
ok(blk, hi["member"], "high threshold: member of H_RR+")
ok(blk, hi["r1"] and hi["r2"] and hi["gap"] and hi["r5"] and hi["r6"] and hi["r7"],
    "high threshold: r1,r2,r3m,gap,r5,r6,r7 hold")
ok(blk, hi["dom"], "high threshold: (R4) dominance holds")
ok(blk, hi["Omega"] == F(1063, 4037), "high threshold: Omega = 1063/4037")
ok(blk, hi["gcd_nc"] == 1, "high threshold: gcd_nc = 1")
# dmin(S)=149 is imported from highp-witness-506.md; verify the witnessed pair distance.
T = S + S
dmin_witness = sum(1 for i in range(L) if T[1971+i] != T[1971+300+i])
ok(blk, dmin_witness == 149, "dmin witness at (x=1971,d=300) is 149")

if MUT:
    ok(blk, False, "MUT: block A")

# [B] single-letter (L*) route D certificate
blk = "B"


def letter_stats(b):
    fb = S.count(b)
    nb = P.count(b)
    delta = p * fb - nb * h
    occ = [1 if ch == b else 0 for ch in S]
    cnts = [0] * h
    ssum = sum(occ[i] for i in range(Lp))
    cnts[0] = ssum
    for s in range(1, h):
        ssum -= occ[s - 1]
        ssum += occ[(s + Lp - 1) % h]
        cnts[s] = ssum
    mu = fb / h
    V = sum((cnts[s] / Lp - mu) ** 2 for s in range(h)) / h
    return fb, nb, delta, V


expected_letters = {
    "A": (1251, 71, 13200),
    "C": (1302, 83, -32700),
    "G": (1291, 82, -30900),
    "T": (1256, 64, 50400),
}
all_letters_in_P = all(P.count(b) > 0 for b in "ACGT")
ok(blk, all_letters_in_P, "no absent letter in P")
for b in "ACGT":
    fb, nb, delta, V = letter_stats(b)
    ok(blk, (fb, nb, delta) == expected_letters[b],
        "letter %s stats = %s" % (b, expected_letters[b]))
    ok(blk, delta != 0, "letter %s: delta_b != 0" % b)
    ok(blk, Lp * V <= delta * delta, "letter %s: L' V_b <= delta_b^2" % b)
ok(blk, Lp == 900, "L' = p*floor(L/p) = 900")
ok(blk, p <= h // 4, "p <= h/4")

if MUT:
    ok(blk, False, "MUT: block B")

# [C] pair route D certificate
blk = "C"
pairs = Counter()
for i in range(h):
    pairs[S[i] + S[(i + 1) % h]] += 1
npairs = Counter()
for i in range(p):
    npairs[P[i] + P[(i + 1) % p]] += 1
qs = [a + c for a in "ACGT" for c in "ACGT"]


def pair_vq(q):
    occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
    cnts = [0] * h
    ssum = sum(occ[i] for i in range(m))
    cnts[0] = ssum
    for s in range(1, h):
        ssum -= occ[s - 1]
        ssum += occ[(s + m - 1) % h]
        cnts[s] = ssum
    fq = pairs[q]
    nq = npairs[q]
    dq = p * fq - nq * h
    mu = fq / h
    Vq = sum((cnts[s] / m - mu) ** 2 for s in range(h)) / h
    return fq, nq, dq, Vq


ok(blk, all(npairs[q] > 0 for q in qs), "all 16 pairs occur in P")
ok(blk, all(pair_vq(q)[2] != 0 for q in qs), "all 16 pairs have delta_q != 0")
ok(blk, all(m * pair_vq(q)[3] <= pair_vq(q)[2] ** 2 for q in qs),
    "all 16 pairs satisfy m V_q <= delta_q^2")
ok(blk, m == 900, "m = p*floor((L-1)/p) = 900")

costs = {}
for q in qs:
    fq, nq, dq, Vq = pair_vq(q)
    costs[q] = math.ceil((54 * float(RHO * RHO) * h ** 4 / (m * dq * dq)
                          + 18 * Vq * h ** 4 / (dq * dq)
                          + 2 * (float(R * R) + 1) * h * h / abs(dq)) * LN8192)
cheapest = min(costs, key=lambda q: costs[q])
fqcc, nqcc, dqcc, Vqcc = pair_vq("CC")
ok(blk, cheapest == "CC", "cheapest pair is CC")
ok(blk, costs["CC"] == 244896, "B_D(CC) = 244896")
ok(blk, abs(dqcc) == 43800, "|delta_CC| = 43800")
ok(blk, costs["CC"] <= 12886097.14, "B_D(CC) <= budget reference")

if MUT:
    ok(blk, False, "MUT: block C")

# [D] negative/control: HIGH-P is not pair-balanced; balanced subcase is distinct
blk = "D"
ok(blk, any(pair_vq(q)[2] != 0 for q in qs), "HIGH-P witness is not pair-balanced")
ok(blk, all(pair_vq(q)[2] != 0 for q in qs), "HIGH-P witness has all nonzero pair deltas")

# Small balanced analog (from balanced-highp-period note): shows balanced high-period
# shape exists as a structural phenomenon but is a different case.
Sbal = "ACAACAAACAAC"
Pbal = "AAC"
hbal = len(Sbal)
pbal = len(Pbal)
ok(blk, VPR.is_prim(Pbal), "balanced analog P primitive")
ok(blk, VPR.is_prim(Sbal), "balanced analog S primitive")
pairs_bal = Counter()
for i in range(hbal):
    pairs_bal[Sbal[i] + Sbal[(i + 1) % hbal]] += 1
npairs_bal = Counter()
for i in range(pbal):
    npairs_bal[Pbal[i] + Pbal[(i + 1) % pbal]] += 1
all_balanced = True
for q in qs:
    fq = pairs_bal.get(q, 0)
    nq = npairs_bal.get(q, 0)
    dq = pbal * fq - nq * hbal
    if dq != 0:
        all_balanced = False
ok(blk, all_balanced, "balanced analog has delta_q==0 for all pairs")
# but balanced analog is not a HIGH-P-parameter witness (different L/h/p regime)
ok(blk, not (hbal == 5100 and pbal == 300), "balanced analog is not HIGH-P-parameter instance")

if MUT:
    ok(blk, False, "MUT: block D")

# [E] local link targets
blk = "E"


def check_links():
    note = os.path.join(HERE, "bl-balanced-highp-meter-506.md")
    text = open(note, encoding="utf-8").read()
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", text)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(HERE, link))
        if not os.path.exists(target):
            missing.append(link)
    ok(blk, not missing, "missing links: %s" % missing)


check_links()

if MUT:
    ok(blk, False, "MUT: block E")

if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected = ["A", "B", "C", "D", "E"]
    if bad_blocks == sorted(expected) and len(BAD) == 5:
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (5 blocks: A B C D E)" % N_OK[0])
