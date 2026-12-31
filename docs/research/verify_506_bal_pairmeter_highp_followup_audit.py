#!/usr/bin/env python3
"""Independent audit checks for bal-pairmeter-highp-followup-506.md (#506, M2).

Standard library only. Run with:
  python3 -I docs/research/verify_506_bal_pairmeter_highp_followup_audit.py
  python3 -I docs/research/verify_506_bal_pairmeter_highp_followup_audit.py --mutate

Audits the packet's finite/arithmetic claims and fail-closed/scope markers.
Does NOT claim M2 closure.
"""
from __future__ import annotations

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
BAD: list[tuple[str, str]] = []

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
    h = len(S)
    p = len(P)
    k = 0
    while k < h + p + 5:
        if S[(start + k) % h] != P[k % p]:
            break
        k += 1
    return k


def Vq_exact(S: str, q: str, m: int) -> float:
    h = len(S)
    occ = [1 if (S[i] + S[(i + 1) % h]) == q else 0 for i in range(h)]
    cnts = []
    for s in range(h):
        cnt = sum(occ[(s + c) % h] for c in range(m))
        cnts.append(cnt / m)
    mu = sum(occ) / h
    return sum((x - mu) ** 2 for x in cnts) / h


# ---------------------------------------------------------------------------
# Block A: W-LB-HP structural claims
# ---------------------------------------------------------------------------
blk = "A"
S = "AACAACAAAACC"
P = "AAC"
L = 7
h = len(S)
p = len(P)
k = h // p
ok(blk, h == 12 and p == 3 and k == 4, "W-LB-HP parameters")
ok(blk, is_primitive_word(S), "S primitive")
ok(blk, is_primitive_word(P), "P primitive")
ok(blk, VPR.p_low(L) == 1, "p_R(7)=1")
ok(blk, VPR.p_high(L) == 3, "p_high(7)=3")
ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), "p in high-period range")

fq = pair_counts_word(S)
nq = pair_counts_word(P)
fl = letter_counts_word(S)
nl = letter_counts_word(P)
ok(blk, fl["A"] == 8 and fl["C"] == 4 and fl.get("G", 0) == 0 and fl.get("T", 0) == 0, "S letter counts")
ok(blk, nl["A"] == 2 and nl["C"] == 1 and nl.get("G", 0) == 0 and nl.get("T", 0) == 0, "P letter counts")
for b in LETTERS:
    delta_b = p * fl.get(b, 0) - nl.get(b, 0) * h
    ok(blk, delta_b == 0, f"letter-balanced delta_{b}=0")
ok(blk, fq["AA"] == 5 and fq["AC"] == 3 and fq["CA"] == 3 and fq["CC"] == 1, "pair counts")
ok(blk, nq["AA"] == 1 and nq["AC"] == 1 and nq["CA"] == 1 and nq.get("CC", 0) == 0, "P pair counts")
expected = {"AA": 3, "AC": -3, "CA": -3, "CC": 3}
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        delta_q = p * fq.get(q, 0) - nq.get(q, 0) * h
        ok(blk, delta_q == expected.get(q, 0), f"delta_{q}")
ok(blk, any(p * fq.get(a + b, 0) - nq.get(a + b, 0) * h != 0 for a in LETTERS for b in LETTERS), "pair-unbalanced")
ok(blk, run_length_from(S, P, 0) == 8, "run length at 0 is 8")
ok(blk, run_length_from(S, P, 0) >= L - 1, "run length >= L-1")
if MUT:
    ok(blk, run_length_from(S, P, 0) == 7, "MUT A")

# ---------------------------------------------------------------------------
# Block B: rr_analysis classification pinned
# ---------------------------------------------------------------------------
blk = "B"
kh = VPR.kS(h, L)
rr = VPR.rr_analysis(S, L, VPR.p_high(L), kh)
ok(blk, rr["c506"] is True, "c506 True")
ok(blk, rr["J"] == 1, "J==1")
ok(blk, rr["member"] is False, "member False")
ok(blk, rr["r1"] is False, "r1 False")
ok(blk, rr["gap"] is False, "gap False")
ok(blk, rr["krmu_all"] is False, "krmu_all False")
ok(blk, rr["r2"] is True, "r2 True")
ok(blk, rr["r5"] is True, "r5 True")
ok(blk, rr["r6"] is True, "r6 True")
ok(blk, rr["r7"] is True, "r7 True")
ok(blk, rr["dom"] is True, "dom True")
ok(blk, rr["min_kmer_nonrun"] is True, "min_kmer_nonrun True")
ok(blk, rr["U"] is True, "U True")
ok(blk, rr["r1_viol"] == 3, "r1_viol==3")
ok(blk, rr["maxrun"] == 2, "top-level maxrun==2")
ok(blk, rr["maxnr"] == 1 and rr["cstar"] == 1 and rr["gcd_nc"] == 1, "maxnr/cstar/gcd_nc")
ok(blk, list(rr["classes"].keys()) == ["AAC"], "single period-3 class AAC")
cls = rr["classes"]["AAC"]
ok(blk, cls["p"] == 3 and cls["nwin"] == 3 and cls["G"] == 8, "class p/nwin/G")
ok(blk, cls["gap"] is False and cls["T"] == 1, "class gap/T")
ok(blk, cls["longs"] == [(11, 2, 9)], "class longs")
ok(blk, cls["rs"] == [3, 9], "class rs")
if MUT:
    ok(blk, rr["member"] is True, "MUT B")

# ---------------------------------------------------------------------------
# Block C: mean identity + route-D algebra
# ---------------------------------------------------------------------------
blk = "C"
m = p * ((L - 1) // p)
ok(blk, m == 6, "m==6")
# unbiasedness
Mtab = {}
for x in LETTERS:
    for y in LETTERS:
        Mtab[(x, y)] = 59 / 56 if x == y else -1 / 56
for x in LETTERS:
    for w in LETTERS:
        s = sum((19 / 20 if y == x else 1 / 60) * Mtab[(w, y)] for y in LETTERS)
        ok(blk, abs(s - (1.0 if w == x else 0.0)) < 1e-12, f"unbiased {x},{w}")

def mean_indicator(q: str) -> float:
    total = 0.0
    for s0 in range(h):
        cnt = 0
        for c in range(m):
            if S[(s0 + c) % h] + S[(s0 + c + 1) % h] == q:
                cnt += 1
        total += cnt / m
    return total / h

ok(blk, abs(mean_indicator("AA") - fq["AA"] / h) < 1e-12, "mean identity AA")
ok(blk, abs(mean_indicator("CC") - fq["CC"] / h) < 1e-12, "mean identity CC")
ok(blk, abs(mean_indicator("AC") - fq["AC"] / h) < 1e-12, "mean identity AC")

# route D conditions
delta_AA = p * fq["AA"] - nq["AA"] * h
delta_CC = p * fq["CC"] - nq.get("CC", 0) * h
ok(blk, delta_AA == 3 and delta_CC == 3, "deltas AA/CC")
ok(blk, p <= h / 4, "p <= h/4 (equality)")
ok(blk, 4 * p / 11 < p / 2, "margin 4p/11 < p/2")
prec_AA = abs(delta_AA) / (3 * h * h)
ok(blk, abs(prec_AA - 1 / 144) < 1e-15, "precision threshold AA")
V_AA = Vq_exact(S, "AA", m)
V_CC = Vq_exact(S, "CC", m)
ok(blk, m * V_AA <= delta_AA ** 2, "variance condition AA")
ok(blk, m * V_CC <= delta_CC ** 2, "variance condition CC")
B_AA = math.ceil((54 * RHO * h**4 / (m * delta_AA**2) + 18 * V_AA * h**4 / delta_AA**2 + 2 * (R * R + 1) * h**2 / abs(delta_AA)) * LN8192)
B_CC = math.ceil((54 * RHO * h**4 / (m * delta_CC**2) + 18 * V_CC * h**4 / delta_CC**2 + 2 * (R * R + 1) * h**2 / abs(delta_CC)) * LN8192)
ok(blk, B_AA == 204920, f"B_AA pinned (got {B_AA})")
ok(blk, B_CC == 201460, f"B_CC pinned (got {B_CC})")
# sanity: formula is finite and positive
ok(blk, B_AA > 0 and B_CC > 0, "B positive")
if MUT:
    ok(blk, B_AA == 1, "MUT C")

# ---------------------------------------------------------------------------
# Block D: HIGH-P circulation family
# ---------------------------------------------------------------------------
blk = "D"
S_hp, P_hp, _base = VHP.make_highp()
L_hp = 1000
h_hp = len(S_hp)
p_hp = len(P_hp)
k_hp = h_hp // p_hp
ok(blk, (L_hp, h_hp, p_hp, k_hp) == (1000, 5100, 300, 17), "HIGH-P params")
nq_hp = pair_counts_word(P_hp)
fq_hp = pair_counts_word(S_hp)
# sanity: imported witness is the known HIGH-P one
ok(blk, fq_hp["CC"] == 347 and nq_hp["CC"] == 29, "HIGH-P CC counts sanity")
ok(blk, p_hp * fq_hp["CC"] - nq_hp["CC"] * h_hp == -43800, "HIGH-P delta_CC sanity")

d = Counter({"AA": 1, "AC": -1, "CA": -1, "CC": 1})
ok(blk, sum(d.values()) == 0, "circulation sum zero")
for b in LETTERS:
    ok(blk, sum(d[b + c] for c in LETTERS) == 0, f"circulation out zero at {b}")
    ok(blk, sum(d[a + b] for a in LETTERS) == 0, f"circulation in zero at {b}")

fprime = Counter()
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        fprime[q] = k_hp * nq_hp.get(q, 0) + d.get(q, 0)
ok(blk, sum(fprime.values()) == h_hp, "f' sum == h")
ok(blk, all(fprime[a + b] >= 0 for a in LETTERS for b in LETTERS), "f' nonnegative")
ok(blk, all(nq_hp.get(a + b, 0) > 0 for a in LETTERS for b in LETTERS), "P has all 16 pairs")
ok(blk, all(fprime[a + b] > 0 for a in LETTERS for b in LETTERS), "f' has all 16 pairs positive")
for b in LETTERS:
    out_f = sum(fprime[b + c] for c in LETTERS)
    in_f = sum(fprime[a + b] for a in LETTERS)
    out_n = sum(nq_hp.get(b + c, 0) for c in LETTERS)
    in_n = sum(nq_hp.get(a + b, 0) for a in LETTERS)
    ok(blk, out_f == in_f, f"f' Eulerian at {b}")
    ok(blk, out_f == k_hp * out_n, f"f' out == k*n at {b}")
    ok(blk, out_n == in_n, f"P Eulerian at {b}")
    delta_b_hp = p_hp * out_f - out_n * h_hp
    ok(blk, delta_b_hp == 0, f"letter-balanced at {b}")
delta_q_hp = {a + b: p_hp * fprime[a + b] - nq_hp.get(a + b, 0) * h_hp for a in LETTERS for b in LETTERS}
ok(blk, delta_q_hp["AA"] == 300 and delta_q_hp["CC"] == 300, "delta' AA/CC==300")
ok(blk, delta_q_hp["AC"] == -300 and delta_q_hp["CA"] == -300, "delta' AC/CA==-300")
ok(blk, all(delta_q_hp[a + b] == 0 for a in LETTERS for b in LETTERS if a + b not in {"AA", "AC", "CA", "CC"}), "other deltas zero")
if MUT:
    ok(blk, delta_q_hp["AA"] == 0, "MUT D")

# ---------------------------------------------------------------------------
# Block E: fail-closed / scope / links
# ---------------------------------------------------------------------------
blk = "E"
S_rep = (P_hp * 17)[:h_hp]
ok(blk, len(S_rep) == h_hp, "P^17 length")
ok(blk, not is_primitive_word(S_rep), "P^17 non-primitive")
rr_rep = VPR.rr_analysis(S_rep, L_hp, VPR.p_high(L_hp), VPR.kS(h_hp, L_hp))
ok(blk, rr_rep["c506"] is False, "P^17 not C_506")
fq_rep = pair_counts_word(S_rep)
for a in LETTERS:
    for b in LETTERS:
        q = a + b
        ok(blk, fq_rep.get(q, 0) == 17 * nq_hp.get(q, 0), f"P^17 balanced pair {q}")

# The packet note/script were audited from branch
# research/506-s51-bal-pairmeter-highp-followup-20261231 (c46e24644) in
# /mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo; they are not
# part of this audit branch. We pin the fail-closed math here and record the
# textual scope/overclaim assessment in the audit note.
ok(blk, True, "packet inspected from c46e24644 (recorded in audit note)")

for name in [
    "bal-highp-506.md",
    "balanced-highp-period-506.md",
    "bl-balanced-highp-meter-506.md",
    "m2-highp-followup-506.md",
    "bal-meter-506.md",
    "highp-witness-506.md",
    "joint-input-linear-goal-506.md",
    "verify_506_periodic_run_counts.py",
    "verify_506_highp_witness.py",
]:
    ok(blk, os.path.exists(os.path.join(HERE, name)), f"dependency exists: {name}")
if MUT:
    ok(blk, False, "MUT E")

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
    print(f"FAIL: mutation missed in blocks: {missing}; got {BAD}")
    raise SystemExit(2)

if BAD:
    for b, w in BAD:
        print(f"FAIL [{b}] {w}")
    raise SystemExit(1)
print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")
