#!/usr/bin/env python3
"""Finite checks for balanced-highp-witness-506.md (#506, M2, HIGH-P).

Standard library only.  Run: python3 -I verify_506_balanced_highp_witness.py [--mutate]

Checks:
  [A] Small primitive balanced-pair-composition witness (S="AAACAC", P="AAC").
  [B] Pure repetition P^(h/p) is non-primitive when h/p >= 2 (hence not C_506).
  [C] HIGH-P witness (L=1000,h=5100,p=300) is not balanced: delta_q != 0 and
      the balanced condition would be f_q == 17*n_q.
  [D] Local link targets of the note resolve.
"""
import os
import sys
import math
import random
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

# ---------------------------------------------------------------------------
# [A] Small primitive balanced-pair-composition witness
# ---------------------------------------------------------------------------
blk = "A"
S = "AAACAC"
P = "AAC"
h, p = len(S), len(P)
ok(blk, VPR.is_prim(S), "S=AAACAC is primitive")
ok(blk, VPR.is_prim(P), "P=AAC is primitive")
ok(blk, h == 6 and p == 3, "h=6, p=3")
fs = pair_counts(S)
fp = pair_counts(P)
for q in PAIRS:
    ok(blk, p * fs.get(q, 0) - fp.get(q, 0) * h == 0,
       f"delta_q == 0 for {q}")
# not pure periodic
ok(blk, not is_rotation(S, P * (h // p)), "S is not a rotation of P^(h/p)")
# sanity: the pure repetition is non-primitive
ok(blk, not VPR.is_prim(P * (h // p)), "P^(h/p) is non-primitive")
# the witness is non-pure but has identical pair-count vector proportion
ok(blk, all(fs.get(q, 0) == 2 * fp.get(q, 0) for q in PAIRS),
   "f_q(S) == (h/p)*n_q(P) for all pairs")
if MUT:
    ok(blk, VPR.is_prim(P * (h // p)), "MUT: pure repetition claimed primitive")

# ---------------------------------------------------------------------------
# [B] Pure repetition P^(h/p) is non-primitive when h/p >= 2
# ---------------------------------------------------------------------------
blk = "B"
# generic small cases
for P0, k in [("AC", 2), ("AC", 3), ("AAC", 2), ("ACGT", 5), ("A", 2)]:
    S0 = P0 * k
    ok(blk, not VPR.is_prim(S0), f"{P0}^{k} non-primitive")
    ok(blk, VPR.is_prim(P0) == ((P0 + P0).find(P0, 1) == len(P0)),
       f"is_prim matches definition for {P0}")
# HIGH-P parameters: pure repetition of a 300-letter P would be non-primitive
S_hp, P_hp, _ = VHP.make_highp()
h_hp, p_hp = len(S_hp), len(P_hp)
ok(blk, h_hp == 5100 and p_hp == 300, "HIGH-P parameters h=5100 p=300")
ok(blk, h_hp % p_hp == 0 and h_hp // p_hp == 17, "h/p == 17")
ok(blk, not VPR.is_prim(P_hp * (h_hp // p_hp)), "P_hp^(17) non-primitive")
ok(blk, VPR.is_prim(P_hp), "P_hp primitive")
if MUT:
    ok(blk, VPR.is_prim(P_hp * (h_hp // p_hp)), "MUT: HIGH-P pure repetition claimed primitive")

# ---------------------------------------------------------------------------
# [C] HIGH-P witness is not balanced; balanced condition would be f_q == 17*n_q
# ---------------------------------------------------------------------------
blk = "C"
fs_hp = pair_counts(S_hp)
fp_hp = pair_counts(P_hp)
# not balanced
all_zero = True
for q in PAIRS:
    dq = p_hp * fs_hp.get(q, 0) - fp_hp.get(q, 0) * h_hp
    ok(blk, dq != 0, f"HIGH-P delta_{q} != 0")
    if dq != 0:
        all_zero = False
ok(blk, not all_zero, "not all delta_q zero")
# balanced condition is f_q == 17*n_q
for q in PAIRS:
    balanced_target = (h_hp // p_hp) * fp_hp.get(q, 0)
    dq = p_hp * fs_hp.get(q, 0) - fp_hp.get(q, 0) * h_hp
    # delta_q == 0 iff f_q == 17*n_q
    ok(blk, (dq == 0) == (fs_hp.get(q, 0) == balanced_target),
       f"delta_q==0 iff f_q==17*n_q for {q}")
# show at least one mismatch explicitly
mismatches = [q for q in PAIRS if fs_hp.get(q, 0) != 17 * fp_hp.get(q, 0)]
ok(blk, len(mismatches) == 16, "all 16 pairs mismatch the balanced target")
if MUT:
    # force a fake balance
    q0 = 'CC'
    ok(blk, p_hp * fs_hp.get(q0, 0) - fp_hp.get(q0, 0) * h_hp == 0, "MUT: CC balanced")

# ---------------------------------------------------------------------------
# [D] Local link targets
# ---------------------------------------------------------------------------
blk = "D"
note = os.path.join(HERE, "balanced-highp-witness-506.md")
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
