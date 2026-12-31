#!/usr/bin/env python3
"""Independent audit verifier for highp-routed-certified-subclass-506.md (#506 M2).

Standard library only.  Run:
  python3 -I verify_506_highp_routed_subclass_review.py [--mutate]

Audits commit f7e1cdd3's HP-RD note/verifier: recomputes the four-member
family, route-D costs/margins, V_q<=1 bound, balanced-complement identity,
and checks scope markers.  --mutate flips one asserted fact per block; every
block must catch its mutation and the script exits 1.
"""
import math
import os
import random
import re
import sys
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


RHO = 3307.0 / 3136.0
R = 59.0 / 56.0
LN8192 = math.log(8192)
LETTERS = "ACGT"
PAIRS = [a + b for a in LETTERS for b in LETTERS]

L = 1000
H = 5100
P_FIXED = VHP.make_highp()[1]
assert len(P_FIXED) == 300
P_LOW = VPR.p_low(L)
P_HIGH = VPR.p_high(L)
M = len(P_FIXED) * ((L - 1) // len(P_FIXED))
CB = 1.0 / 52500.0
BUDGET = CB * (H ** 4) / L


def make_member(base_seed, run_start=2000, run_len=1100):
    rng = random.Random(base_seed)
    base = VPR.rnd_word(rng, 4000)
    S = base[:run_start] + VPR.periodic(P_FIXED, 0, run_len) + base[run_start:]
    assert len(S) == H
    return S


FAMILY = [
    ("seed50642", make_member(50642)),
    ("seed50643", make_member(50643)),
    ("seed50644", make_member(50644)),
    ("seed50645", make_member(50645)),
]
_Scanon, _, _ = VHP.make_highp()
assert FAMILY[0][1] == _Scanon


def pair_stats(S, P):
    h = len(S)
    p = len(P)
    m = p * ((L - 1) // p)
    pairs = Counter(S[i] + S[(i + 1) % h] for i in range(h))
    npairs = Counter(P[i] + P[(i + 1) % p] for i in range(p))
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
        fq = pairs[q]
        nq = npairs[q]
        dq = p * fq - nq * h
        mu = fq / h
        Vq = sum((cnts[s] / m - mu) ** 2 for s in range(h)) / h
        out[q] = (fq, nq, dq, Vq, cnts)
    return out, m


def best_route_d(stats, h, p, m):
    best = None
    for q in PAIRS:
        fq, nq, dq, Vq, _ = stats[q]
        if dq == 0:
            continue
        if not (m * Vq <= dq * dq):
            continue
        if not (p <= h // 4):
            continue
        term = (54 * RHO * RHO * h**4 / (m * dq * dq)
                + 18 * Vq * h**4 / (dq * dq)
                + 2 * (R * R + 1) * h**2 / abs(dq))
        B = int(math.ceil(term * LN8192))
        if best is None or B < best[1]:
            best = (q, B, dq, Vq)
    return best


# ---------------------------------------------------------------------------
# Block A: structural HIGH-P conditions (including primitivity, R3)
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, H == 5100 and len(P_FIXED) == 300 and M == 900, "fixed params h/p/m")
ok(blk, VPR.is_prim(P_FIXED), "P_FIXED primitive")
ok(blk, P_LOW == 249 and P_HIGH == 499, "p_R/p_high")
ok(blk, P_LOW < 300 <= P_HIGH, "period in HIGH-P range")
ok(blk, 300 <= H // 4, "p <= h/4")
ok(blk, FAMILY[0][1] == _Scanon, "seed50642 is canonical HIGH-P witness")

for name, S in FAMILY:
    ok(blk, len(S) == H, f"{name} length")
    ok(blk, VPR.is_prim(S), f"{name} primitive (R3)")
    lo = VPR.rr_analysis(S, L, P_LOW, VPR.kS(H, L))
    hi = VPR.rr_analysis(S, L, P_HIGH, VPR.kS(H, L))
    ok(blk, lo["c506"] is True, f"{name} low-threshold in C_506")
    ok(blk, lo["J"] == 0, f"{name} low-threshold J=0")
    ok(blk, lo["r1"] is False, f"{name} low-threshold R1 fails")
    ok(blk, hi["member"] is True, f"{name} high-threshold H_RR+ member")
    ok(blk, hi["J"] == 1, f"{name} high-threshold J=1")
    classes = list(hi["classes"].values())
    ok(blk, len(classes) == 1 and classes[0]["p"] == 300, f"{name} one period-300 run class")
    stats, m = pair_stats(S, P_FIXED)
    ok(blk, m == M, f"{name} m=900")
    ok(blk, all(stats[q][1] > 0 for q in PAIRS), f"{name} all n_q>0")
if MUT:
    ok(blk, P_LOW == 250, "MUT: A")

# ---------------------------------------------------------------------------
# Block B: route-D certification and pinned table rows (R2)
# ---------------------------------------------------------------------------
blk = "B"
expected = {
    "seed50642": ("CC", -43800, 0.00018003670952767423, 244896),
    "seed50643": ("CC", -41400, 0.00026354071795748306, 278073),
    "seed50644": ("CC", -33300, 0.00011580665555982823, 407961),
    "seed50645": ("CC", -45900, 0.0002755541031227302, 228960),
}
ok(blk, abs(BUDGET - 12886097.142857142) < 1e-3, f"budget {BUDGET}")
for name, S in FAMILY:
    stats, m = pair_stats(S, P_FIXED)
    best = best_route_d(stats, H, 300, M)
    ok(blk, best is not None, f"{name} route-D applicable pair exists")
    q, B, dq, Vq = best
    eq, edq, eVq, eB = expected[name]
    ok(blk, q == eq, f"{name} best pair {q}")
    ok(blk, dq == edq, f"{name} delta {dq}")
    ok(blk, abs(Vq - eVq) < 1e-15, f"{name} Vq")
    ok(blk, B == eB, f"{name} cost {B}")
    ok(blk, B <= BUDGET, f"{name} within budget")
    # direct route-D conditions
    ok(blk, dq != 0 and m * Vq <= dq * dq, f"{name} route-D condition")
    ok(blk, abs(dq) >= math.ceil(math.sqrt(M)), f"{name} |delta|>=ceil(sqrt(m))")
# margin
ok(blk, (4 * 300 / 11) < (300 / 2), "margin 4p/11 < p/2")
ok(blk, (4 * 300 / 11) < 110, "margin numeric")
if MUT:
    ok(blk, expected["seed50645"][3] == 228961, "MUT: B")

# ---------------------------------------------------------------------------
# Block C: V_q <= 1 correct reason (R1) and sufficient condition
# ---------------------------------------------------------------------------
blk = "C"
# correct reason: cnt_q(s,m)/m in [0,1], f_q/h in [0,1] => difference in [-1,1]
for name, S in FAMILY:
    stats, m = pair_stats(S, P_FIXED)
    h = len(S)
    for q in PAIRS:
        fq, nq, dq, Vq, cnts = stats[q]
        ok(blk, 0.0 <= Vq <= 1.0 + 1e-12, f"{name} {q} Vq in [0,1]")
        mu = fq / h
        ok(blk, 0.0 <= mu <= 1.0, f"{name} {q} f_q/h in [0,1]")
        # sample the actual V_q argument (cnt/m - mu)
        for s in (0, 1, 17, 2000, 4099):
            ratio = cnts[s] / m
            ok(blk, 0.0 <= ratio <= 1.0, f"{name} {q} cnt/m in [0,1] at {s}")
            diff = ratio - mu
            ok(blk, -1.0 - 1e-12 <= diff <= 1.0 + 1e-12, f"{name} {q} diff in [-1,1] at {s}")
        # d_{q,s} is also in [-1,1], but is not the V_q centering quantity
        npq = Counter(P_FIXED[i] + P_FIXED[(i + 1) % len(P_FIXED)] for i in range(len(P_FIXED)))[q]
        for s in (0, 1, 17, 2000, 4099):
            dqs = cnts[s] / m - npq / len(P_FIXED)
            ok(blk, -1.0 - 1e-12 <= dqs <= 1.0 + 1e-12, f"{name} {q} d_qs in [-1,1] at {s}")
        # sufficient condition
        if abs(dq) >= math.ceil(math.sqrt(m)):
            ok(blk, m * Vq <= dq * dq + 1e-9, f"{name} {q} sufficient condition")
if MUT:
    ok(blk, False, "MUT: C")

# ---------------------------------------------------------------------------
# Block D: balanced-complement identity / analog
# ---------------------------------------------------------------------------
blk = "D"
for name, S in FAMILY:
    stats, _ = pair_stats(S, P_FIXED)
    for q in PAIRS:
        fq, nq, dq, Vq, _ = stats[q]
        ok(blk, dq == len(P_FIXED) * fq - nq * H, f"{name} {q} delta identity")
        ok(blk, (dq == 0) == (len(P_FIXED) * fq == nq * H), f"{name} {q} balanced iff")

stats0, _ = pair_stats(FAMILY[0][1], P_FIXED)
ok(blk, all(stats0[q][2] != 0 for q in PAIRS), "canonical witness non-balanced")

Sbal = "ACAACAAACAAC"
Pbal = "AAC"
ok(blk, VPR.is_prim(Sbal) and VPR.is_prim(Pbal), "balanced analog primitive")
for q in PAIRS:
    fq = sum(1 for i in range(12) if Sbal[i] + Sbal[(i + 1) % 12] == q)
    nq = sum(1 for i in range(3) if Pbal[i] + Pbal[(i + 1) % 3] == q)
    ok(blk, 3 * fq - nq * 12 == 0, f"balanced analog delta {q}==0")
r7 = VPR.rr_analysis(Sbal, 7, VPR.p_high(7), VPR.kS(12, 7))
r8 = VPR.rr_analysis(Sbal, 8, VPR.p_high(8), VPR.kS(12, 8))
ok(blk, r7["member"] is True and r7["J"] == 1, "balanced analog J=1 H_RR+ at L=7")
ok(blk, r8["member"] is True, "balanced analog member at L=8")
ok(blk, not (P_LOW < 3 <= P_HIGH), "analog outside HIGH-P L=1000 range")
if MUT:
    ok(blk, stats0["CC"][2] == 0, "MUT: D")

# ---------------------------------------------------------------------------
# Block E: note/verifier scope markers and local links
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "highp-routed-certified-subclass-506.md")
ver = os.path.join(HERE, "verify_506_highp_routed_subclass.py")
ok(blk, os.path.exists(note), "audited note exists")
ok(blk, os.path.exists(ver), "audited verifier exists")
text = open(note, encoding="utf-8").read()
for marker in [
    "No M2 closure",
    "not audited, not Lean-checked",
    "No new theorem, no milestone claim, no Lean claim",
    "No change to `H_RM`, `R_struct`, `R_meter`, `c_RM`",
    "sharp open obstruction/residue",
    "HP-RD(L,h,p)",
    "m*V_q(S) <= delta_q(S)^2",
    "B_D(q) = ceil(",
    "delta_q(S) := p*f_q(S) - n_q(P)*h",
]:
    ok(blk, marker in text, f"note marker: {marker[:50]}")

links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", text)
missing = []
for link in links:
    if link.startswith("http"):
        continue
    target = os.path.normpath(os.path.join(HERE, link))
    if not os.path.exists(target):
        missing.append(link)
ok(blk, not missing, f"missing links: {missing}")

# audit note exists in this worktree
audit_note = os.path.join(HERE, "highp-routed-certified-subclass-audit-review-506.md")
ok(blk, os.path.exists(audit_note), "audit note exists")
if MUT:
    ok(blk, "No M2 closure" not in text, "MUT: E")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected_blocks = ["A", "B", "C", "D", "E"]
    if bad_blocks == sorted(expected_blocks) and len(BAD) == 5:
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected_blocks)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (5 blocks: A B C D E)" % N_OK[0])
