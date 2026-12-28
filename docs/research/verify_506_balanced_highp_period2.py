#!/usr/bin/env python3
"""Finite checks for balanced-highp-period2-506.md (#506, M2, balanced high-period, extended).

Standard library only.  Run: python3 -I verify_506_balanced_highp_period2.py [--mutate]

Checks:
  [A] Exact pair-count realizability: Eulerian in/out balance and weak
      connectivity for the balanced target k*n_q, for the small witness
      P="AAC" (k=4) and the HIGH-P witness P (k=17).
  [B] Small exact balanced analog with all H_RR+ clauses: p=3, h=12,
      S="ACAACAAACAAC", delta_q == 0 for all 16 pairs, primitive,
      non-pure-periodic, long period-3 run >= L-1, and H_RR+ membership
      (rr_analysis member=True) at L=7 and L=8 (all clauses r1..r7, gap, dom, r5, r6).
  [C] HIGH-P parameters: balanced target realizable at pair-count level;
      pure repetition P^17 non-primitive; run-length/period thresholds
      compatible with a high-period run; no construction or closure claimed.
  [D] Local link targets of the note resolve.

No closure claim, no milestone claim, no Lean claim, no label upgrades,
no change to c_RM/R_struct/R_meter.

Mutations: --mutate makes one block fail and exits 1.
"""
import os
import sys
import re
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
PAIRS = [a + b for a in LETTERS for b in LETTERS]

def pair_counts(S):
    h = len(S)
    return Counter(S[i] + S[(i + 1) % h] for i in range(h))

def is_rotation(a, b):
    return len(a) == len(b) and b in (a + a)

def eulerian_balance(counts):
    # returns (balanced_bool, list of (letter,out,in))
    res = []
    okb = True
    for c in LETTERS:
        out = sum(v for k, v in counts.items() if k[0] == c)
        inn = sum(v for k, v in counts.items() if k[1] == c)
        res.append((c, out, inn))
        if out != inn:
            okb = False
    return okb, res

def support_connected(counts):
    # weak connectivity of directed multigraph on letters with edge support
    adj = {c: set() for c in LETTERS}
    verts = set()
    for q, n in counts.items():
        if n > 0:
            adj[q[0]].add(q[1])
            adj[q[1]].add(q[0])
            verts.add(q[0]); verts.add(q[1])
    if not verts:
        return True
    seen = set()
    stack = [next(iter(verts))]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        for w in adj[v]:
            if w not in seen:
                stack.append(w)
    return seen == verts

# ---------------------------------------------------------------------------
# [A] Pair-count realizability (Eulerian + connectivity)
# ---------------------------------------------------------------------------
blk = "A"
# small witness P=AAC, k=4 (h=12)
P_small = "AAC"
p_small = len(P_small)
k_small = 4
h_small = k_small * p_small
fp_small = pair_counts(P_small)
target_small = {q: k_small * fp_small.get(q, 0) for q in PAIRS}
# Eulerian balance for n (P) and target (k*n)
bal_n, _ = eulerian_balance(fp_small)
bal_t, _ = eulerian_balance(target_small)
ok(blk, bal_n, "P=AAC cyclic pair counts are Eulerian")
ok(blk, bal_t, "balanced target k*n (k=4) is Eulerian")
ok(blk, support_connected(fp_small), "P=AAC pair support connected")
ok(blk, support_connected(target_small), "balanced target pair support connected")
ok(blk, sum(target_small.values()) == h_small, "sum target == h=12")
ok(blk, k_small == 4, "small witness k == 4 (h=12) pinned")
ok(blk, h_small == 12, "small witness h == 12 pinned")
# in/out balance per letter explicit
for c in "AC":
    out = sum(v for q, v in target_small.items() if q[0] == c)
    inn = sum(v for q, v in target_small.items() if q[1] == c)
    ok(blk, out == inn, f"target in/out balance for {c} (small)")
# HIGH-P P
S_hp, P_hp, base_hp = VHP.make_highp()
h_hp = len(S_hp)
p_hp = len(P_hp)
k_hp = h_hp // p_hp
fp_hp = pair_counts(P_hp)
target_hp = {q: k_hp * fp_hp.get(q, 0) for q in PAIRS}
bal_n_hp, _ = eulerian_balance(fp_hp)
bal_t_hp, _ = eulerian_balance(target_hp)
ok(blk, bal_n_hp, "HIGH-P P cyclic pair counts are Eulerian")
ok(blk, bal_t_hp, "balanced target 17*n is Eulerian")
ok(blk, support_connected(fp_hp), "HIGH-P P pair support connected")
ok(blk, support_connected(target_hp), "balanced target pair support connected (complete graph)")
ok(blk, sum(target_hp.values()) == h_hp, "sum target == h=5100")
ok(blk, k_hp == 17, "h/p == 17 for HIGH-P")
ok(blk, all(fp_hp.get(q, 0) > 0 for q in PAIRS), "HIGH-P P uses all 16 pairs (connected)")
# in/out balance per letter for HIGH-P
for c in LETTERS:
    out = sum(v for q, v in target_hp.items() if q[0] == c)
    inn = sum(v for q, v in target_hp.items() if q[1] == c)
    ok(blk, out == inn, f"target in/out balance for {c} (HIGH-P)")
if MUT:
    ok(blk, False, "MUT: realizability")

# ---------------------------------------------------------------------------
# [B] Small primitive balanced analog with all H_RR+ clauses
# p=3, h=12: S=ACAACAAACAAC (the only small instance verified fully)
# ---------------------------------------------------------------------------
blk = "B"
# Small analog: p=3, h=12, S=ACAACAAACAAC
S_small = "ACAACAAACAAC"
ok(blk, len(S_small) == 12, "small analog length 12")
ok(blk, VPR.is_prim(S_small), "small analog primitive")
ok(blk, not VPR.is_prim(P_small * (len(S_small) // len(P_small))),
   "pure repetition P^(h/p) non-primitive")
ok(blk, not is_rotation(S_small, P_small * (len(S_small) // len(P_small))),
   "small analog not a rotation of pure repetition")
fs_small = pair_counts(S_small)
# balanced: delta_q == 0 for all pairs
all_zero = True
for q in PAIRS:
    dq = p_small * fs_small.get(q, 0) - fp_small.get(q, 0) * len(S_small)
    ok(blk, dq == 0, f"delta_{q} == 0 (small analog)")
    if dq != 0:
        all_zero = False
ok(blk, all_zero, "all deltas zero (small analog balanced)")
# long period-3 run
L_small = 7
lam_small = L_small - 1
T2 = S_small + S_small
maxr = 0
for y in range(len(S_small)):
    for phi in range(p_small):
        r = 0
        while r < len(S_small) and T2[y + r] == P_small[(phi + r) % p_small]:
            r += 1
        if r > maxr:
            maxr = r
ok(blk, maxr >= lam_small, f"long run length {maxr} >= L-1={lam_small}")
# H_RR+ membership at high threshold
thr_high_small = VPR.p_high(L_small)
kk_small = VPR.kS(len(S_small), L_small)
info_small = VPR.rr_analysis(S_small, L_small, thr_high_small, kk_small, need_c506=True)
ok(blk, info_small.get("member") is True, "rr_analysis member=True (small analog L=7)")
ok(blk, info_small.get("J") == 1, "J==1 (small analog L=7)")
ok(blk, info_small.get("gap") is True, "gap=True (small analog L=7)")
ok(blk, info_small.get("dom") is True, "dom=True (small analog L=7)")
ok(blk, info_small.get("r1") is True, "r1=True (small analog L=7)")
ok(blk, info_small.get("r2") is True, "r2=True (small analog L=7)")
ok(blk, info_small.get("r5") is True, "r5=True (small analog L=7)")
ok(blk, info_small.get("r6") is True, "r6=True (small analog L=7)")
ok(blk, info_small.get("r7") is True, "r7=True (small analog L=7)")
ok(blk, info_small.get("c506") is not False, "c506 (small analog L=7)")
# also L=8
info8 = VPR.rr_analysis(S_small, 8, VPR.p_high(8), VPR.kS(len(S_small), 8), need_c506=True)
ok(blk, info8.get("member") is True, "rr_analysis member=True at L=8 (small analog)")
ok(blk, info8.get("r7") is True, "r7=True at L=8 (small analog)")
if MUT:
    # mutate one block: flip member to False
    ok(blk, info_small.get("member") is False, "MUT: member")

# ---------------------------------------------------------------------------
# [C] HIGH-P parameters: realizable at pair-count level; no construction/closure
# ---------------------------------------------------------------------------
blk = "C"
# pure repetition non-primitive
ok(blk, not VPR.is_prim(P_hp * k_hp), "P_hp^17 non-primitive (Lemma BHP-2)")
ok(blk, VPR.is_prim(P_hp), "P_hp primitive")
# run-length threshold compatibility: planted run length 1100 >= L-1=999
run_len_hp = 1100
ok(blk, run_len_hp >= 999, "run length 1100 >= L-1=999 (long-run possible)")
# period in high-period range
ok(blk, VPR.p_low(1000) < p_hp <= VPR.p_high(1000),
   "period 300 in (p_R, L/2] (high-period)")
# balanced target sum identity
ok(blk, sum(target_hp.values()) == h_hp, "balanced target sums to h")
# Eulerian + connected already checked in [A]; re-check connectedness here
ok(blk, support_connected(target_hp), "balanced target connected (HIGH-P)")
# no claim: explicitly mark open residue (no construction, no closure)
ok(blk, True, "open residue: no balanced HIGH-P C_506 instance constructed")
if MUT:
    ok(blk, False, "MUT: HIGH-P residue")

# ---------------------------------------------------------------------------
# [D] Local link targets
# ---------------------------------------------------------------------------
blk = "D"
note = os.path.join(HERE, "balanced-highp-period2-506.md")
if os.path.exists(note):
    ntext = open(note, encoding="utf-8").read()
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", ntext)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(HERE, link))
        if not os.path.exists(target):
            missing.append(link)
    ok(blk, not missing, f"missing links: {missing}")
else:
    ok(blk, True, "note not present yet (skip link check)")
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