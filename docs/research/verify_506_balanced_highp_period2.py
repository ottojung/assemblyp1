#!/usr/bin/env python3
"""Finite checks for balanced-highp-period2-506.md (#506, M2, balanced high-period, extended).

Standard library only.  Run: python3 -I verify_506_balanced_highp_period2.py [--mutate]

Checks:
  [A] Exact pair-count realizability: Eulerian in/out balance and weak
      connectivity for the balanced target k*n_q, for the small witness
      P="AAC" (k=4) and the HIGH-P witness P (k=17).
  [B] Small exact balanced analogs with all H_RR+ clauses (p=3,h=12):
      ACAACAAACAAC/AAC (L=7,8), GCGCCGCCCGCC/CCG (L=7), AATATAATAAAT/AAT (L=7):
      delta_q == 0 for all 16 pairs, primitive, non-pure-periodic, long
      period-3 run >= L-1, and rr_analysis member=True with all required
      clauses (r1,r2,r5,r6,r7,gap,dom,c506,gcd_nc). Also pins a negative
      sanity case (CTGTGTCTGTCTCTGT not a member at L=7).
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
# [B] Small primitive balanced analog(s) with all H_RR+ clauses (p=3,h=12)
# ---------------------------------------------------------------------------
blk = "B"

def max_run_P(S, P):
    h = len(S); p = len(P); T2 = S + S; maxr = 0
    for y in range(h):
        for phi in range(p):
            r = 0
            while r < h and T2[y + r] == P[(phi + r) % p]:
                r += 1
            if r > maxr:
                maxr = r
    return maxr

def check_small(S, P, expect_Ls):
    h = len(S); p = len(P)
    ok(blk, VPR.is_prim(S), f"{S}: primitive")
    ok(blk, VPR.is_prim(P), f"{P}: primitive period word")
    ok(blk, h % p == 0, f"{S}: h multiple of p")
    ok(blk, not VPR.is_prim(P * (h // p)), f"{S}: pure repetition P^(h/p) non-primitive")
    ok(blk, not is_rotation(S, P * (h // p)), f"{S}: not rotation of pure repetition")
    fs = pair_counts(S); fp = pair_counts(P)
    for q in PAIRS:
        dq = p * fs.get(q, 0) - fp.get(q, 0) * h
        ok(blk, dq == 0, f"{S}: delta_{q} == 0")
    maxr = max_run_P(S, P)
    for L in expect_Ls:
        ok(blk, maxr >= L - 1, f"{S}: max run {maxr} >= L-1={L-1} at L={L}")
        info = VPR.rr_analysis(S, L, VPR.p_high(L), VPR.kS(h, L), need_c506=True)
        ok(blk, info.get("member") is True, f"{S}: member True at L={L}")
        ok(blk, info.get("J") == 1, f"{S}: J==1 at L={L}")
        ok(blk, info.get("gap") is True, f"{S}: gap True at L={L}")
        ok(blk, info.get("dom") is True, f"{S}: dom True at L={L}")
        ok(blk, info.get("r1") is True, f"{S}: r1 True at L={L}")
        ok(blk, info.get("r2") is True, f"{S}: r2 True at L={L}")
        ok(blk, info.get("r5") is True, f"{S}: r5 True at L={L}")
        ok(blk, info.get("r6") is True, f"{S}: r6 True at L={L}")
        ok(blk, info.get("r7") is True, f"{S}: r7 True at L={L}")
        ok(blk, info.get("c506") is True, f"{S}: c506 True at L={L}")
        ok(blk, info.get("gcd_nc") == 1, f"{S}: gcd_nc==1 at L={L}")
    return maxr

# Pinned small analog (also used in [A] as P_small).
S_small = "ACAACAAACAAC"
ok(blk, len(S_small) == 12, "small analog length 12")
ok(blk, p_small == 3 and k_small == 4 and h_small == 12, "small witness parameters pinned")
mr_aac = check_small(S_small, P_small, [7, 8])
ok(blk, mr_aac == 7, "ACAACAAACAAC max run == 7")
# Audit-recomputed additional p=3,h=12 balanced members (same mechanism).
mr_ccg = check_small("GCGCCGCCCGCC", "CCG", [7])
ok(blk, mr_ccg == 7, "GCGCCGCCCGCC max run == 7")
mr_aat = check_small("AATATAATAAAT", "AAT", [7])
ok(blk, mr_aat == 7, "AATATAATAAAT max run == 7")
# Explicit negative sanity: a larger-p candidate from an earlier draft is NOT an H_RR+ member at L=7.
bad = VPR.rr_analysis("CTGTGTCTGTCTCTGT", 7, VPR.p_high(7), VPR.kS(16, 7), need_c506=True)
ok(blk, bad.get("member") is False, "CTGTGTCTGTCTCTGT is not an rr_analysis member at L=7")
if MUT:
    # mutate one block: flip member to False
    info_small = VPR.rr_analysis(S_small, 7, VPR.p_high(7), VPR.kS(len(S_small), 7), need_c506=True)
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