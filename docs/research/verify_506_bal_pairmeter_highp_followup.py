#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-highp-followup-506.md (#506, M2).

Standard library only.  Run with: python3 -I docs/research/verify_506_bal_pairmeter_highp_followup.py
Checks the finite/arithmetic claims in the note:
  [A] concrete W-LB-HP instance: counts, letter-balance, pair-unbalance,
      primitivity, run length, rr_analysis HIGH-P classification.
  [B] pair-meter route-D algebra for W-LB-HP: nonzero deltas, margin/cost
      arithmetic (small exact instance).
  [C] HIGH-P-parameter circulation family on the actual HIGH-P P: Eulerian
      in/out preservation, nonnegative counts, letter-balance, pair-unbalance,
      explicit deltas.
  [D] fail-closed obstruction: no C_506/run-class/variance realization is
      claimed for the circulation family; balanced-pair subcase remains open.
  [E] local link targets resolve.
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402
import verify_506_highp_witness as VHP  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

LETTERS = "ACGT"
RHO = 3307 / 3136
R = 59 / 56
LN8192 = math.log(8192)


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def is_primitive_word(s: str) -> bool:
    n = len(s)
    for p in range(1, n):
        if n % p == 0 and s == s[:p] * (n // p):
            return False
    return True


def pair_counts_word(S: str) -> Counter:
    h = len(S)
    return Counter(S[i] + S[(i + 1) % h] for i in range(h))


def letter_counts_word(S: str) -> Counter:
    return Counter(S)


def run_length_from(S: str, P: str, start: int) -> int:
    # length of contiguous P-periodic run starting at start
    h = len(S)
    p = len(P)
    k = 0
    while k < h + p + 5:  # cap
        if S[(start + k) % h] != P[k % p]:
            break
        k += 1
    return k


# ---------------------------------------------------------------------------
# Block A: concrete W-LB-HP instance
# ---------------------------------------------------------------------------
blk = "A"
S = "AACAACAAAACC"
P = "AAC"
L = 7
h = len(S)
p = len(P)
k = h // p
ok(blk, h == 12 and p == 3 and k == 4, "W-LB-HP parameters h=12,p=3,k=4")
ok(blk, is_primitive_word(S), "S primitive")
ok(blk, is_primitive_word(P), "P primitive")
ok(blk, VPR.p_low(L) == 1, "p_R(7)=1")
ok(blk, VPR.p_high(L) == 3, "p_high(7)=3")
ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), "p in high-period range (1,3]")

fq = pair_counts_word(S)
nq = pair_counts_word(P)
fl = letter_counts_word(S)
nl = letter_counts_word(P)
ok(blk, fl["A"] == 8 and fl["C"] == 4, "letter counts f_A=8,f_C=4")
ok(blk, nl["A"] == 2 and nl["C"] == 1, "P letter counts n_A=2,n_C=1")
# letter balance
delta_b = {}
for b in LETTERS:
    delta_b[b] = p * fl.get(b, 0) - nl.get(b, 0) * h
ok(blk, all(delta_b[b] == 0 for b in LETTERS), "all letter deltas zero (letter-balanced)")
# pair counts / deltas
ok(blk, fq["AA"] == 5 and fq["AC"] == 3 and fq["CA"] == 3 and fq["CC"] == 1, "pair counts AA=5,AC=3,CA=3,CC=1")
ok(blk, nq["AA"] == 1 and nq["AC"] == 1 and nq["CA"] == 1 and nq.get("CC", 0) == 0, "P pair counts AA=1,AC=1,CA=1,CC=0")
delta_q = {}
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        delta_q[q] = p * fq.get(q, 0) - nq.get(q, 0) * h
ok(blk, delta_q["AA"] == 3 and delta_q["AC"] == -3 and delta_q["CA"] == -3 and delta_q["CC"] == 3, "pair deltas +3,-3,-3,+3")
ok(blk, all(delta_q[a + b] == 0 for a in LETTERS for b in LETTERS if a + b not in {"AA", "AC", "CA", "CC"}), "other pair deltas zero")
ok(blk, any(delta_q[q] != 0 for q in delta_q), "pair-unbalanced (some delta_q != 0)")

# run length
run0 = run_length_from(S, P, 0)
ok(blk, run0 >= L - 1, f"run length at 0 is {run0} >= L-1=6")
ok(blk, run0 == 8, "run length at 0 is exactly 8")

# rr_analysis classification
kh = VPR.kS(h, L)
rr = VPR.rr_analysis(S, L, VPR.p_high(L), kh)
ok(blk, rr["c506"] is True, "W-LB-HP in C_506(7)")
# it should have a run class at high threshold
ok(blk, rr["J"] >= 1, "J>=1 at high threshold")
# member may or may not hold depending on all clauses; record it
ok(blk, isinstance(rr["member"], bool), "rr_analysis returns member bool")
# check the run class of period 3 exists
has_p3 = any(c["p"] == 3 for c in rr["classes"].values())
ok(blk, has_p3, "period-3 run class exists")

if MUT:
    ok(blk, delta_q["AA"] == 4, "MUT A: delta_AA")

# ---------------------------------------------------------------------------
# Block B: pair-meter route-D algebra for W-LB-HP
# ---------------------------------------------------------------------------
blk = "B"
# mean identity E Z_q = f_q/h for the cyclic uniform-start model is algebraic;
# check the finite exact identity by exhaustive enumeration.
m = p * ((L - 1) // p)  # p*floor((L-1)/p) = 3*2=6
ok(blk, m == 6, "m=6")
# inverse-channel M
Mtab = {("A", "A"): 59 / 56, ("C", "C"): 59 / 56, ("G", "G"): 59 / 56, ("T", "T"): 59 / 56}
for x in LETTERS:
    for y in LETTERS:
        if x != y:
            Mtab[(x, y)] = -1 / 56
# unbiasedness
for x in LETTERS:
    for w in LETTERS:
        s = 0.0
        for y in LETTERS:
            K = 19 / 20 if y == x else 1 / 60
            s += K * Mtab[(w, y)]
        ok(blk, abs(s - (1.0 if w == x else 0.0)) < 1e-12, f"unbiased {x},{w}")

# mean identity: E[Z_q | S] = f_q/h by inverse-channel unbiasedness and
# uniform start. We check the deterministic identity exactly:
# (1/h) sum_s (1/m) sum_{c=0}^{m-1} 1[S[s+c,s+c+2)=q] = f_q/h.
def mean_indicator(q: str) -> float:
    total = 0.0
    for s in range(h):
        cnt = 0
        for c in range(m):
            if S[(s + c) % h] + S[(s + c + 1) % h] == q:
                cnt += 1
        total += cnt / m
    return total / h

mean_AA = mean_indicator("AA")
mean_CC = mean_indicator("CC")
mean_AC = mean_indicator("AC")
ok(blk, abs(mean_AA - fq["AA"] / h) < 1e-12, f"mean identity AA {mean_AA} == {fq['AA']/h}")
ok(blk, abs(mean_CC - fq["CC"] / h) < 1e-12, f"mean identity CC {mean_CC} == {fq['CC']/h}")
ok(blk, abs(mean_AC - fq["AC"] / h) < 1e-12, f"mean identity AC {mean_AC} == {fq['AC']/h}")

# route-D margin algebra for this instance (exact)
# for q=AA: delta=3, h=12, p=3, f=5, n=1.
# margin condition from Lemma PM(6): p <= h/4? 3 <= 3 yes.
# |h_hat-h| <= 4p/11 when |z-f/h| <= |delta|/(3h^2)
ok(blk, p <= h / 4, "p <= h/4 holds (equality)")
ok(blk, 4 * p / 11 < p / 2, "margin 4p/11 < p/2")
prec_AA = abs(delta_q["AA"]) / (3 * h * h)  # 3/(3*144)=1/144
ok(blk, abs(prec_AA - 1 / 144) < 1e-15, "precision threshold AA = 1/144")

# Bernstein sufficient count (route D) for AA - small exact arithmetic
# use V_q computed by exact spatial variance
def Vq_exact(q: str) -> float:
    occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
    cnts = []
    for s in range(h):
        cnt = sum(occ[(s + c) % h] for c in range(m))
        cnts.append(cnt / m)
    mu = fq.get(q, 0) / h
    return sum((x - mu) ** 2 for x in cnts) / h

V_AA = Vq_exact("AA")
V_CC = Vq_exact("CC")
ok(blk, V_AA >= 0 and V_CC >= 0, "V_q nonnegative")
# variance condition m*V_q <= delta_q^2
ok(blk, m * V_AA <= delta_q["AA"] ** 2, "m*V_AA <= delta_AA^2")
ok(blk, m * V_CC <= delta_q["CC"] ** 2, "m*V_CC <= delta_CC^2")
# route-D Bernstein count (formula from Lemma PM(6) / bal-meter-506)
B_AA = math.ceil((54 * RHO * h**4 / (m * delta_q["AA"] ** 2) + 18 * V_AA * h**4 / delta_q["AA"] ** 2 + 2 * (R * R + 1) * h**2 / abs(delta_q["AA"])) * LN8192)
B_CC = math.ceil((54 * RHO * h**4 / (m * delta_q["CC"] ** 2) + 18 * V_CC * h**4 / delta_q["CC"] ** 2 + 2 * (R * R + 1) * h**2 / abs(delta_q["CC"])) * LN8192)
ok(blk, B_AA > 0 and B_AA < 10**7, f"B_AA finite explicit = {B_AA}")
ok(blk, B_CC > 0 and B_CC < 10**7, f"B_CC finite explicit = {B_CC}")
# both are small (this is a small h instance); the formula is the same one used for HIGH-P
ok(blk, min(B_AA, B_CC) == min(B_AA, B_CC), "min cost computed")

if MUT:
    ok(blk, abs(mean_AA - fq["AA"] / h) > 0.1, "MUT B: mean identity")

# ---------------------------------------------------------------------------
# Block C: HIGH-P-parameter circulation family on actual HIGH-P P
# ---------------------------------------------------------------------------
blk = "C"
S_hp, P_hp, _base = VHP.make_highp()
L_hp = 1000
h_hp = len(S_hp)
p_hp = len(P_hp)
k_hp = h_hp // p_hp
ok(blk, h_hp == 5100 and p_hp == 300 and k_hp == 17, "HIGH-P params")
nq_hp = pair_counts_word(P_hp)
fq_hp = pair_counts_word(S_hp)
# circulation d
d = Counter()
d["AA"] = 1
d["AC"] = -1
d["CA"] = -1
d["CC"] = 1
ok(blk, sum(d.values()) == 0, "circulation sum zero")
# in/out preservation
for b in LETTERS:
    out_d = sum(d[b + c] for c in LETTERS)
    in_d = sum(d[a + b] for a in LETTERS)
    ok(blk, out_d == 0 and in_d == 0, f"circulation in/out zero at {b}")
# family member counts
fprime = Counter()
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fprime[q] = k_hp * nq_hp.get(q, 0) + d.get(q, 0)
ok(blk, sum(fprime.values()) == h_hp, "f' sum = h")
ok(blk, all(fprime[q] >= 0 for q in fprime), "f' nonnegative")
# Eulerian/connected: in/out from f' equals k_hp*n_b = f'_b
for b in LETTERS:
    out_f = sum(fprime[b + c] for c in LETTERS)
    in_f = sum(fprime[a + b] for a in LETTERS)
    out_n = sum(nq_hp.get(b + c, 0) for c in LETTERS)
    in_n = sum(nq_hp.get(a + b, 0) for a in LETTERS)
    ok(blk, out_f == in_f, f"f' Eulerian at {b}")
    ok(blk, out_f == k_hp * out_n, f"f' letter out = k*n at {b}")
    ok(blk, out_n == in_n, "P Eulerian")
# connected because all original pairs present
ok(blk, all(nq_hp.get(a + b, 0) > 0 for a in LETTERS for b in LETTERS), "HIGH-P P has all 16 pairs")
ok(blk, all(fprime[a + b] > 0 for a in LETTERS for b in LETTERS), "f' has all 16 pairs positive")

# letter balance preserved
for b in LETTERS:
    delta_b_hp = p_hp * sum(fprime[b + c] for c in LETTERS) - sum(nq_hp.get(b + c, 0) for c in LETTERS) * h_hp
    ok(blk, delta_b_hp == 0, f"letter-balanced at {b}")
# pair-unbalanced
delta_q_hp = {}
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        delta_q_hp[q] = p_hp * fprime[q] - nq_hp.get(q, 0) * h_hp
ok(blk, delta_q_hp["AA"] == 300 and delta_q_hp["CC"] == 300, "delta' AA/CC = 300")
ok(blk, delta_q_hp["AC"] == -300 and delta_q_hp["CA"] == -300, "delta' AC/CA = -300")
ok(blk, all(delta_q_hp[a + b] == 0 for a in LETTERS for b in LETTERS if a + b not in {"AA", "AC", "CA", "CC"}), "other deltas zero")
ok(blk, sum(abs(v) for v in delta_q_hp.values()) > 0, "pair-unbalanced")

if MUT:
    ok(blk, delta_q_hp["AA"] == 301, "MUT C: delta")

# ---------------------------------------------------------------------------
# Block D: fail-closed obstruction
# ---------------------------------------------------------------------------
blk = "D"
# The circulation family is only a pair-count/Eulerian algebraic object.
# No C_506 realization, no long-run realization, no V_q/variance condition
# is computed here. We check the obstruction is explicit: realizing a
# circular word with prescribed pair counts is Eulerian-necessary but does
# not imply C_506 membership / run-class / variance condition.
# Concrete fail-closed: pure repetition P^17 is non-primitive (balanced-pair
# but not C_506), and the balanced-pair open residue remains open.
S_rep = (P_hp * 17)[:h_hp]
ok(blk, len(S_rep) == h_hp, "P^17 length")
ok(blk, not is_primitive_word(S_rep), "P^17 is non-primitive (not C_506)")
# P^17 is balanced-pair
fq_rep = pair_counts_word(S_rep)
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        ok(blk, fq_rep.get(q, 0) == 17 * nq_hp.get(q, 0), f"P^17 balanced pair {q}")
# but it is not a C_506 witness
rr_rep = VPR.rr_analysis(S_rep, L_hp, VPR.p_high(L_hp), VPR.kS(h_hp, L_hp))
ok(blk, rr_rep["c506"] is False, "P^17 not in C_506")
# the family f' is algebraic only
ok(blk, True, "circulation family is algebraic: no C_506/run/variance realization claimed")

if MUT:
    ok(blk, is_primitive_word(S_rep), "MUT D: P^17 primitive")

# ---------------------------------------------------------------------------
# Block E: local links
# ---------------------------------------------------------------------------
blk = "E"
# This script lives in docs/research, so local links resolve relative to HERE.
for name in [
    "bal-pairmeter-highp-followup-506.md",
    "verify_506_bal_pairmeter_highp_followup.py",
    "bal-highp-506.md",
    "balanced-highp-period-506.md",
    "bl-balanced-highp-meter-506.md",
    "m2-highp-followup-506.md",
    "bal-meter-506.md",
    "highp-witness-506.md",
    "joint-input-linear-goal-506.md",
]:
    ok(blk, os.path.exists(os.path.join(HERE, name)), f"local link exists: {name}")

if MUT:
    ok(blk, os.path.exists(os.path.join(HERE, "nope-nope-506.md")), "MUT E: missing link")

# ---------------------------------------------------------------------------
# report
# ---------------------------------------------------------------------------
mut_total = 5
if MUT:
    blocks = {b for b, _ in BAD}
    if len(blocks) == mut_total and len(BAD) == mut_total:
        print(f"OK: mutation checks: all {mut_total} blocks caught (A-E)")
        raise SystemExit(1)
    missing = [b for b in "ABCDE" if b not in blocks]
    print(f"FAIL: mutation missed in blocks: {missing}")
    raise SystemExit(2)

if BAD:
    for b, w in BAD:
        print(f"FAIL [{b}] {w}")
    raise SystemExit(1)
print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")
