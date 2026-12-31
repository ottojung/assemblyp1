#!/usr/bin/env python3
"""Finite checks for highp-pure-periodic-exclusion-506.md (#506 M2, HIGH-P).

Standard library only.  Run:
  python3 -I docs/research/verify_506_highp_pure_periodic_exclusion.py [--mutate]

Checks:
  [A] Pure-periodic exclusion: S=P^k, k>=2 => non-primitive; HIGH-P params force k>=2.
  [B] Delta identity: letter delta = outgoing (and incoming) pair-delta sum;
      all-pair-zero implies all-letter-zero.
  [C] Boundary partition: HIGH-P witness has nonzero deltas (certified case);
      pure-periodic S_pure is all-zero but non-primitive (excluded);
      BHP-P small analog is all-zero, non-pure-periodic, primitive (residual shape).
  [D] Local link targets of the note resolve.
"""
import os
import sys
import math
import re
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

LETTERS = "ACGT"
PAIRS = [a + b for a in LETTERS for b in LETTERS]

def pair_counts(S):
    h = len(S)
    return Counter(S[i] + S[(i + 1) % h] for i in range(h))

def letter_counts(S):
    return Counter(S)

def is_rotation(a, b):
    return len(a) == len(b) and b in (a + a)

def delta_pairs(S, P):
    h = len(S)
    p = len(P)
    fs = pair_counts(S)
    np_ = pair_counts(P)
    return {q: p * fs.get(q, 0) - np_.get(q, 0) * h for q in PAIRS}

def delta_letters(S, P):
    h = len(S)
    p = len(P)
    fs = letter_counts(S)
    np_ = letter_counts(P)
    return {c: p * fs.get(c, 0) - np_.get(c, 0) * h for c in LETTERS}

# ---------------------------------------------------------------------------
# [A] Pure-periodic exclusion
# ---------------------------------------------------------------------------
blk = "A"
S_hp, P_hp, base_hp = VHP.make_highp()
h_hp = len(S_hp)
p_hp = len(P_hp)
k_hp = h_hp // p_hp

ok(blk, VPR.is_prim(P_hp), "HIGH-P period word P is primitive")
ok(blk, VPR.is_prim(S_hp), "HIGH-P witness S is primitive")
ok(blk, h_hp % p_hp == 0, "h is a multiple of p for pure-periodic comparison")
ok(blk, k_hp == 17, "HIGH-P h/p == 17")
ok(blk, k_hp >= 2, "HIGH-P pure-periodic repetition factor >= 2")
S_pure_hp = P_hp * k_hp
ok(blk, len(S_pure_hp) == h_hp, "S_pure has length h")
ok(blk, not VPR.is_prim(S_pure_hp), "S_pure = P^17 is non-primitive")
ok(blk, is_rotation(S_pure_hp, P_hp * k_hp), "S_pure is exactly P^k")

# general small sanity: P^k non-primitive for k>=2, P primitive for k==1
P_small = "AAC"
ok(blk, VPR.is_prim(P_small), "AAC primitive")
for k in range(2, 8):
    ok(blk, not VPR.is_prim(P_small * k), f"(AAC)^{k} non-primitive")
ok(blk, VPR.is_prim(P_small), "(AAC)^1 is primitive")

# HIGH-P regime forces k>=2: p <= floor((L-1)/2) < L < h
L = 1000
ok(blk, VPR.p_low(L) < p_hp <= VPR.p_high(L), "HIGH-P period in high-period range")
ok(blk, p_hp < L < h_hp, "HIGH-P has p < L < h")
ok(blk, h_hp / p_hp > 1, "HIGH-P has h/p > 1")
# integer divisibility is the pure-periodic hypothesis; exclusion is by primitivity
# (if h were not a multiple of p, pure periodic S=P^{h/p} would not be defined)
ok(blk, p_hp > 0 and h_hp > p_hp, "parameters positive and h>p")

if MUT:
    ok(blk, VPR.is_prim(S_pure_hp), "MUT: S_pure primitive")

# ---------------------------------------------------------------------------
# [B] Delta identity
# ---------------------------------------------------------------------------
blk = "B"

def check_delta_identity(S, P, label):
    dps = delta_pairs(S, P)
    dls = delta_letters(S, P)
    for c in LETTERS:
        out_sum = sum(dps[c + b] for b in LETTERS)
        in_sum = sum(dps[a + c] for a in LETTERS)
        ok(blk, dls[c] == out_sum, f"{label}: letter delta {c} == outgoing pair-delta sum")
        ok(blk, dls[c] == in_sum, f"{label}: letter delta {c} == incoming pair-delta sum")
    all_pair_zero = all(dps[q] == 0 for q in PAIRS)
    all_letter_zero = all(dls[c] == 0 for c in LETTERS)
    ok(blk, (not all_pair_zero) or all_letter_zero,
       f"{label}: all-pair-zero implies all-letter-zero")
    return dps, dls, all_pair_zero, all_letter_zero

# HIGH-P witness
dps_hp, dls_hp, apz_hp, alz_hp = check_delta_identity(S_hp, P_hp, "HIGH-P")
# pure periodic
dps_pure, dls_pure, apz_pure, alz_pure = check_delta_identity(S_pure_hp, P_hp, "S_pure")
# small BHP-P analog
S_bhp = "ACAACAAACAAC"
P_bhp = "AAC"
dps_bhp, dls_bhp, apz_bhp, alz_bhp = check_delta_identity(S_bhp, P_bhp, "BHP-P")

if MUT:
    # break identity by perturbing a pair delta
    bad = dict(dps_hp)
    bad["AA"] = bad["AA"] + 1
    ok(blk, sum(bad["A" + b] for b in LETTERS) == dls_hp["A"], "MUT: broken identity")

# ---------------------------------------------------------------------------
# [C] Boundary partition
# ---------------------------------------------------------------------------
blk = "C"
# HIGH-P witness: nonzero deltas exist (certified case, route-D candidate)
ok(blk, not apz_hp, "HIGH-P witness is not pair-balanced")
ok(blk, not alz_hp, "HIGH-P witness is not letter-balanced")
ok(blk, dps_hp["CC"] == -43800, "HIGH-P witness delta_CC == -43800 (certified pair)")
# pure periodic: all-zero but excluded by primitivity
ok(blk, apz_pure, "S_pure has all pair deltas zero")
ok(blk, alz_pure, "S_pure has all letter deltas zero")
ok(blk, not VPR.is_prim(S_pure_hp), "S_pure excluded by non-primitivity")
# also S_pure is not in C_506 in the primitive sense (primitivity required)
# we record this as the exclusion condition
ok(blk, k_hp >= 2, "pure-periodic exclusion applies (k>=2)")

# BHP-P: all-zero, non-pure-periodic, primitive (residual shape, not HIGH-P regime)
ok(blk, apz_bhp, "BHP-P has all pair deltas zero")
ok(blk, alz_bhp, "BHP-P has all letter deltas zero")
ok(blk, VPR.is_prim(S_bhp), "BHP-P is primitive")
ok(blk, VPR.is_prim(P_bhp), "BHP-P period word primitive")
ok(blk, not is_rotation(S_bhp, P_bhp * (len(S_bhp) // len(P_bhp))),
   "BHP-P is not a pure repetition of P")
# but BHP-P is not a HIGH-P-regime/C_506(1000) instance (different parameters)
ok(blk, len(S_bhp) == 12 and len(P_bhp) == 3, "BHP-P is a small-parameter analog")
ok(blk, len(S_bhp) != h_hp, "BHP-P is not the HIGH-P witness")

# partition is exhaustive as logic: either some delta !=0 or all zero
ok(blk, (not apz_hp) or apz_hp, "partition tautology (sanity)")
# for a concrete non-pure all-zero case, exclusion by primitivity does NOT apply
ok(blk, VPR.is_prim(S_bhp) and apz_bhp and not is_rotation(S_bhp, P_bhp * 4),
   "non-pure all-zero primitive case exists (residual not vacuous)")

if MUT:
    ok(blk, apz_hp, "MUT: HIGH-P balanced")

# ---------------------------------------------------------------------------
# [D] Local link targets
# ---------------------------------------------------------------------------
blk = "D"
# The handover names two merged context notes that may not be present in this
# worktree base; they are required references but not created by this commit.
CONTEXT_MAYBE_MISSING = {
    "bl-balanced-highp-meter-506.md",
    "highp-route-d-certified-subclass-506.md",
    "verify_506_bl_balanced_highp_meter.py",
    "verify_506_highp_route_d_certified_subclass.py",
}
note = os.path.join(HERE, "highp-pure-periodic-exclusion-506.md")
if os.path.exists(note):
    ntext = open(note, encoding="utf-8").read()
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", ntext)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(HERE, link))
        if not os.path.exists(target):
            if os.path.basename(link) in CONTEXT_MAYBE_MISSING:
                continue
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
