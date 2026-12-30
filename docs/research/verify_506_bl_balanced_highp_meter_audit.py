#!/usr/bin/env python3
"""Independent audit checks for bl-balanced-highp-meter-506.md (#506, M2).

Standard library only. Runs from docs/research/ (or any cwd) by resolving
paths relative to this file.

  python3 -I verify_506_bl_balanced_highp_meter_audit.py [--mutate]

Exits 0 on PASS, 1 on failure / detected mutations, 2 if a mutation is missed.
"""
from __future__ import annotations

import math
import os
import re
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR
import verify_506_highp_witness as VHP

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# [A] source note/verifier present and scoped
blk = "A"
note_path = os.path.join(HERE, "bl-balanced-highp-meter-506.md")
ver_path = os.path.join(HERE, "verify_506_bl_balanced_highp_meter.py")
note = open(note_path, encoding="utf-8").read()
ver = open(ver_path, encoding="utf-8").read()
for needle in [
    "not audited, not Lean-checked",
    "No new theorem",
    "no milestone-2 completion claim",
    "epsilon = 1/20",
    "M2 only",
    "No branch/c_RM/family-size change",
]:
    ok(blk, needle.lower() in note.lower() or needle in note,
        "scope marker present: %s" % needle)
ok(blk, "def check_links()" in ver or "check_links" in ver, "verifier has link check")
ok(blk, "if MUT:" in ver and "sys.exit(1)" in ver, "verifier has mutate/exit pattern")

if MUT:
    ok(blk, False, "MUT: block A")

# [B] independent HIGH-P instance + threshold classification
blk = "B"
S, P, base = VHP.make_highp()
L = 1000
h = len(S)
p = len(P)
ok(blk, h == 5100, "HIGH-P h")
ok(blk, p == 300, "HIGH-P p")
ok(blk, VPR.is_prim(P), "P primitive")
ok(blk, VPR.p_low(L) == 249, "p_R(1000)")
ok(blk, VPR.p_high(L) == 499, "p_high(1000)")
ok(blk, 249 < p <= 499, "period in high-period range")

khp = VPR.kS(h, L)
lo = VPR.rr_analysis(S, L, VPR.p_low(L), khp)
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)
ok(blk, lo["J"] == 0, "low J==0")
ok(blk, lo["r1"] is False, "low R1 fails")
ok(blk, lo["r2"] and lo["gap"] and lo["r5"] and lo["r6"],
    "low R2/R3M/R5/R6+ hold")
ok(blk, hi["J"] == 1 and hi["member"], "high member J==1")
ok(blk, hi["r1"] and hi["r2"] and hi["gap"] and hi["r5"] and hi["r6"] and hi["r7"],
    "high r1..r7/gap hold")
ok(blk, hi["dom"] and hi["gcd_nc"] == 1, "high dom/gcd")
ok(blk, hi["Omega"] == F(1063, 4037), "high Omega")

# witness pair distance (global dmin is imported from highp-witness verifier)
T = S + S
dmin_witness = sum(1 for i in range(L) if T[1971 + i] != T[1971 + 300 + i])
ok(blk, dmin_witness == 149, "dmin witness distance 149")

if MUT:
    ok(blk, False, "MUT: block B")

# [C] independent single-letter certificate
blk = "C"
Lp = p * (L // p)
ok(blk, Lp == 900, "L'=900")
expected = {
    "A": (1251, 71, 13200),
    "C": (1302, 83, -32700),
    "G": (1291, 82, -30900),
    "T": (1256, 64, 50400),
}
for b in "ACGT":
    fb = S.count(b)
    nb = P.count(b)
    delta = p * fb - nb * h
    ok(blk, (fb, nb, delta) == expected[b], "letter stats %s" % b)
    ok(blk, delta != 0, "letter delta nonzero %s" % b)
    occ = [1 if ch == b else 0 for ch in S]
    ssum = sum(occ[i] for i in range(Lp))
    cnts = [ssum]
    for s in range(1, h):
        ssum -= occ[s - 1]
        ssum += occ[(s + Lp - 1) % h]
        cnts.append(ssum)
    mu = fb / h
    V = sum((cnts[s] / Lp - mu) ** 2 for s in range(h)) / h
    ok(blk, Lp * V <= delta * delta, "L* route D condition %s" % b)

if MUT:
    ok(blk, False, "MUT: block C")

# [D] independent pair certificate + Bernstein formula
blk = "D"
m = p * ((L - 1) // p)
ok(blk, m == 900, "m=900")
pairs = Counter(S[i] + S[(i + 1) % h] for i in range(h))
npairs = Counter(P[i] + P[(i + 1) % p] for i in range(p))
qs = [a + c for a in "ACGT" for c in "ACGT"]
RHO = F(3307, 3136)
R = F(59, 56)
LN8192 = math.log(8192)


def pair_stats(q: str):
    occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
    ssum = sum(occ[i] for i in range(m))
    cnts = [ssum]
    for s in range(1, h):
        ssum -= occ[s - 1]
        ssum += occ[(s + m - 1) % h]
        cnts.append(ssum)
    fq = pairs[q]
    nq = npairs[q]
    dq = p * fq - nq * h
    mu = fq / h
    Vq = sum((cnts[s] / m - mu) ** 2 for s in range(h)) / h
    return fq, nq, dq, Vq


all_occ = True
all_nonzero = True
all_cond = True
costs = {}
for q in qs:
    fq, nq, dq, Vq = pair_stats(q)
    all_occ = all_occ and (nq > 0)
    all_nonzero = all_nonzero and (dq != 0)
    all_cond = all_cond and (m * Vq <= dq * dq)
    costs[q] = math.ceil((54 * float(RHO * RHO) * h ** 4 / (m * dq * dq)
                          + 18 * Vq * h ** 4 / (dq * dq)
                          + 2 * (float(R * R) + 1) * h * h / abs(dq)) * LN8192)
ok(blk, all_occ, "all 16 pairs occur in P")
ok(blk, all_nonzero, "all 16 pair deltas nonzero")
ok(blk, all_cond, "all 16 pairs satisfy m V_q <= delta_q^2")
cheapest = min(costs, key=lambda q: costs[q])
fqcc, nqcc, dqcc, Vqcc = pair_stats("CC")
ok(blk, cheapest == "CC", "cheapest pair CC")
ok(blk, abs(dqcc) == 43800, "|delta_CC|")
ok(blk, costs["CC"] == 244896, "B_D(CC) numeric")
ok(blk, costs["CC"] <= 12886097.14, "B_D(CC) <= budget reference")

# Bernstein algebra sanity (symbolic shape): t=|dq|/(3h^2)
# n >= (2*sigma^2/t^2 + 2*M/(3*t))*ln(8192), sigma^2<=3*rho^2/m + Vq, M=R^2+1
# => 54*rho^2*h^4/(m*dq^2) + 18*Vq*h^4/dq^2 + 2*(R^2+1)*h^2/|dq|
q = "CC"
_, _, dq, Vq = pair_stats(q)
t = abs(dq) / (3 * h * h)
sigma2 = 3 * float(RHO * RHO) / m + Vq
Mbound = float(R * R) + 1
n_bern = (2 * sigma2 / (t * t) + 2 * Mbound / (3 * t)) * LN8192
ok(blk, math.ceil(n_bern) == costs["CC"], "Bernstein formula matches B_D(CC)")

if MUT:
    ok(blk, False, "MUT: block D")

# [E] budget reference provenance (traceable in repo)
blk = "E"
for ref in ["m2-highp-followup-506.md", "bal-highp-506.md"]:
    path = os.path.join(HERE, ref)
    ok(blk, os.path.exists(path), "reference exists: %s" % ref)
    if os.path.exists(path):
        txt = open(path, encoding="utf-8").read()
        ok(blk, "12886097.14" in txt, "budget number present in %s" % ref)
        ok(blk, "244896" in txt, "CC cost present in %s" % ref)

# balanced analog sanity
Sbal = "ACAACAAACAAC"
Pbal = "AAC"
ok(blk, VPR.is_prim(Sbal) and VPR.is_prim(Pbal), "balanced analog primitive")
hbal, pbal = len(Sbal), len(Pbal)
all_zero = True
for q in qs:
    fq = sum(1 for i in range(hbal) if Sbal[i] + Sbal[(i + 1) % hbal] == q)
    nq = sum(1 for i in range(pbal) if Pbal[i] + Pbal[(i + 1) % pbal] == q)
    if pbal * fq - nq * hbal != 0:
        all_zero = False
ok(blk, all_zero, "balanced analog has all pair deltas zero")
ok(blk, not (hbal == 5100 and pbal == 300), "balanced analog not HIGH-P params")

if MUT:
    ok(blk, False, "MUT: block E")

# [F] source verifier passes and its --mutate exits 1
blk = "F"

def run(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=HERE, text=True, capture_output=True)


r = run([sys.executable, "-I", ver_path])
ok(blk, r.returncode == 0, "source verifier exit 0")
ok(blk, "OK: 49 checks passed (5 blocks: A B C D E)" in (r.stdout + r.stderr),
    "source verifier OK line")

r2 = run([sys.executable, "-I", ver_path, "--mutate"])
ok(blk, r2.returncode == 1, "source verifier --mutate exits 1")
ok(blk, "MUTATION: 5/5 blocks caught" in (r2.stdout + r2.stderr),
    "source verifier mutation caught")

if MUT:
    ok(blk, False, "MUT: block F")

if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected = ["A", "B", "C", "D", "E", "F"]
    if bad_blocks == sorted(expected) and len(BAD) == 6:
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (6 blocks: A B C D E F)" % N_OK[0])
