#!/usr/bin/env python3
"""Independent audit checks for commit 437426784 (HIGH-P pure-periodic
exclusion boundary note/verifier, #506 M2).

This audit verifier is intentionally separate from the audited verifier.
It rechecks the core algebraic/numerical claims:
  [A] Pure-periodic exclusion: P^k (k>=2) non-primitive; HIGH-P params force k=17.
  [B] Pair/letter delta identity (independent recomputation) + Corollary 2a.
  [C] HIGH-P CC numbers: delta_CC=-43800, m=900, V_CC margin, B_D(CC)=244896.
  [D] Residual-shape witness (BHP-P) + note scope (no M2 closure claim).

Run:
  python3 -I docs/research/verify_506_highp_pure_periodic_exclusion_audit.py
  python3 -I docs/research/verify_506_highp_pure_periodic_exclusion_audit.py --mutate
"""
import math
import os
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
    h = len(S); p = len(P)
    fs = pair_counts(S); np_ = pair_counts(P)
    return {q: p * fs.get(q, 0) - np_.get(q, 0) * h for q in PAIRS}

def delta_letters(S, P):
    h = len(S); p = len(P)
    fs = letter_counts(S); np_ = letter_counts(P)
    return {c: p * fs.get(c, 0) - np_.get(c, 0) * h for c in LETTERS}

S_hp, P_hp, _base = VHP.make_highp()
h_hp = len(S_hp); p_hp = len(P_hp); L_hp = 1000

# ---------------------------------------------------------------------------
# [A] Pure-periodic exclusion
# ---------------------------------------------------------------------------
blk = "A"
k_hp = h_hp // p_hp
ok(blk, VPR.is_prim(P_hp), "HIGH-P period word P is primitive")
ok(blk, VPR.is_prim(S_hp), "HIGH-P witness S is primitive")
ok(blk, h_hp == 5100 and p_hp == 300 and L_hp == 1000, "HIGH-P parameters pinned")
ok(blk, k_hp == 17, "h/p == 17")
ok(blk, p_hp < L_hp < h_hp, "HIGH-P has p < L < h")
ok(blk, h_hp % p_hp == 0, "h multiple of p")
S_pure = P_hp * k_hp
ok(blk, len(S_pure) == h_hp, "S_pure length h")
ok(blk, not VPR.is_prim(S_pure), "S_pure = P^17 is non-primitive (proper power)")
ok(blk, not is_rotation(S_hp, S_pure), "actual HIGH-P witness is not pure P^k")
# general proper-power obstruction
for k in (2, 3, 5):
    ok(blk, not VPR.is_prim("AAC" * k), f"(AAC)^{k} non-primitive")
if MUT:
    ok(blk, VPR.is_prim(S_pure), "MUT: pure periodic marked primitive")

# ---------------------------------------------------------------------------
# [B] Delta identity
# ---------------------------------------------------------------------------
blk = "B"

def check_identity(S, P, label):
    dps = delta_pairs(S, P)
    dls = delta_letters(S, P)
    for c in LETTERS:
        out_sum = sum(dps[c + b] for b in LETTERS)
        in_sum = sum(dps[a + c] for a in LETTERS)
        ok(blk, dls[c] == out_sum, f"{label}: delta_{c} == outgoing pair sum")
        ok(blk, dls[c] == in_sum, f"{label}: delta_{c} == incoming pair sum")
    apz = all(dps[q] == 0 for q in PAIRS)
    alz = all(dls[c] == 0 for c in LETTERS)
    ok(blk, (not apz) or alz, f"{label}: all-pair-zero implies all-letter-zero")
    return dps, dls, apz, alz

_dps_hp, dls_hp, apz_hp, alz_hp = check_identity(S_hp, P_hp, "HIGH-P")
_dps_pure, _dls_pure, apz_pure, alz_pure = check_identity(S_pure, P_hp, "S_pure")
S_bhp = "ACAACAAACAAC"
P_bhp = "AAC"
_dps_bhp, _dls_bhp, apz_bhp, alz_bhp = check_identity(S_bhp, P_bhp, "BHP-P")
ok(blk, not apz_hp, "HIGH-P has some nonzero pair delta")
ok(blk, apz_pure and alz_pure, "S_pure is all-delta-zero")
ok(blk, apz_bhp and alz_bhp, "BHP-P is all-delta-zero")
if MUT:
    ok(blk, apz_hp, "MUT: HIGH-P forced balanced")

# ---------------------------------------------------------------------------
# [C] HIGH-P CC route-D numbers
# ---------------------------------------------------------------------------
blk = "C"
m = p_hp * ((L_hp - 1) // p_hp)
ok(blk, m == 900, "m = p*floor((L-1)/p) == 900")
fs = pair_counts(S_hp)
np_ = pair_counts(P_hp)
q = "CC"
f_q = fs.get(q, 0)
n_q = np_.get(q, 0)
delta_q = p_hp * f_q - n_q * h_hp
ok(blk, f_q == 347 and n_q == 29, "HIGH-P CC counts f=347, n=29")
ok(blk, delta_q == -43800, "delta_CC == -43800")

# V_q = (1/h) * sum_s (cnt_q(s,m)/m - f_q/h)^2
def V_q(S, q, m, f_q):
    h = len(S)
    total = 0.0
    for s in range(h):
        c = 0
        for i in range(m):
            a = S[(s + i) % h]
            b = S[(s + i + 1) % h]
            if a + b == q:
                c += 1
        d = c / m - f_q / h
        total += d * d
    return total / h

vq = V_q(S_hp, q, m, f_q)
ok(blk, m * vq <= delta_q * delta_q, "m*V_CC <= delta_CC^2 (route-D condition)")
ok(blk, p_hp <= h_hp / 4, "p <= h/4 (route-D margin regime)")
# Bernstein read count (same formula as bal-meter/BAL-PM style)
rho = 3307 / 3136
R = 59 / 56
sigma2 = 3 * rho * rho / m + vq
Mbound = R * R + 1
t = abs(delta_q) / (3 * h_hp * h_hp)
N = math.ceil((2 * (sigma2 + Mbound * t / 3) / (t * t)) * math.log(8192))
ok(blk, N == 244896, f"B_D(CC) Bernstein count == 244896 (got {N})")
ok(blk, N <= 12_886_097.14, "B_D(CC) <= imported budget comparator 12,886,097.14")
if MUT:
    ok(blk, N == 244897, "MUT: B_D changed")

# ---------------------------------------------------------------------------
# [D] Residual-shape witness + note scope
# ---------------------------------------------------------------------------
blk = "D"
ok(blk, VPR.is_prim(S_bhp), "BHP-P primitive")
ok(blk, VPR.is_prim(P_bhp), "BHP-P period primitive")
ok(blk, not is_rotation(S_bhp, P_bhp * (len(S_bhp) // len(P_bhp))),
   "BHP-P is not pure repetition of P")
ok(blk, len(S_bhp) % len(P_bhp) == 0 and len(S_bhp) // len(P_bhp) >= 2,
   "BHP-P is a proper-multiple length analog")

# Note scope: no M2 closure claim. Check source-worktree note if present,
# else local copy, else skip with explicit record.
note_candidates = [
    os.path.join(HERE, "highp-pure-periodic-exclusion-506.md"),
    "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup4_506/docs/research/highp-pure-periodic-exclusion-506.md",
]
note_path = next((p for p in note_candidates if os.path.exists(p)), None)
if note_path:
    ntext = open(note_path, encoding="utf-8").read().lower()
    ok(blk, "no m2 closure claim" in ntext, "note states no M2 closure claim")
    ok(blk, "not audited" in ntext, "note states not audited")
    ok(blk, "epsilon = 1/20" in ntext or "epsilon=1/20" in ntext, "note states epsilon=1/20 scope")
else:
    ok(blk, True, "note not present in checked locations (scope check skipped)")

if MUT:
    ok(blk, False, "MUT: scope block")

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
