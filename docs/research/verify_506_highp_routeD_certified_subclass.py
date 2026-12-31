#!/usr/bin/env python3
"""Finite checks for highp-routeD-certified-subclass-506.md (#506, M2).

Standard library only.  Verifies the explicit HIGH-P route-D certified
subclass HP_D(Delta,Vmax): fixed parameters/margin, Bbound table/budget
comparisons, HIGH-P witness membership and exact cost, and the balanced
complement obstruction (delta_q == 0 for all pairs on a synthetic purely
periodic period-300 word).  Does not claim C_506 membership for the
synthetic balanced word and does not claim M2 closure.
"""
import math
import os
import random
import sys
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


RHO = F(3307, 3136)
R = F(59, 56)
LN8192 = math.log(8192)
LETTERS = "ACGT"

L = 1000
h = 5100
p = 300
m = p * ((L - 1) // p)  # 900
Delta_table = 1  # placeholder
cB = F(1, 52500)
BUDGET = float(cB * h**4 / L)


def bbound(Delta, Vmax):
    return math.ceil(
        (
            54 * float(RHO * RHO) * h**4 / (m * Delta * Delta)
            + 18 * Vmax * h**4 / (Delta * Delta)
            + 2 * (float(R * R) + 1) * h**2 / Delta
        )
        * LN8192
    )


def pair_stats(S, Pword):
    pairs = {}
    for a in LETTERS:
        for b in LETTERS:
            q = a + b
            occ = [1 if (S[i] + S[(i + 1) % len(S)]) == q else 0 for i in range(len(S))]
            fq = sum(occ)
            ssum = sum(occ[i] for i in range(m))
            cnts = [0] * len(S)
            cnts[0] = ssum
            for s in range(1, len(S)):
                ssum -= occ[s - 1]
                ssum += occ[(s + m - 1) % len(S)]
                cnts[s] = ssum
            mu = fq / len(S)
            Vq = sum((cnts[s] / m - mu) ** 2 for s in range(len(S))) / len(S)
            nq = sum(1 for i in range(len(Pword)) if (Pword[i] + Pword[(i + 1) % len(Pword)]) == q)
            dq = len(Pword) * fq - nq * len(S)
            pairs[q] = (fq, nq, dq, Vq)
    return pairs


# ---------------------------------------------------------------------------
# Block A: fixed parameters and margin arithmetic
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, L == 1000 and h == 5100 and p == 300, "fixed HIGH-P shape parameters")
ok(blk, m == 900, "m = p*floor((L-1)/p) == 900")
ok(blk, VPR.p_low(L) == 249, "p_R(1000) == 249")
ok(blk, VPR.p_high(L) == 499, "tau+ == 499")
ok(blk, VPR.p_low(L) < p <= VPR.p_high(L), "p in (p_R(L), tau+]")
ok(blk, p <= h // 4, "p <= h/4")
ok(blk, abs(BUDGET - 12886097.142857144) < 1e-3, "budget c_B*h^4/L value")
# margin: |h^ - h| <= 4p/11 < p/2
margin = F(4 * p, 11)
ok(blk, margin == F(1200, 11), "4p/11 value")
ok(blk, margin < F(p, 2), "4p/11 < p/2")
if MUT:
    ok(blk, margin < F(p, 3), "MUT: margin")

# ---------------------------------------------------------------------------
# Block B: Bbound formula/table values and budget comparisons
# ---------------------------------------------------------------------------
blk = "B"
# witness row exact to the stated rounded Vmax
vcc = 0.00018003670952767423
ok(blk, bbound(43800, vcc) == 244896, "Bbound(43800,V_CC) == 244896")
rows = [
    (43800, 0.001, 291795, True),
    (43800, 0.01, 806569, True),
    (20000, 0.001, 1340627, True),
    (20000, 0.01, 3809533, True),
    (10000, 0.001, 5263600, True),
    (10000, 0.0002, 4385767, True),
    (5000, 0.0002, 17345253, False),
]
for D, Vmax, expected, under in rows:
    got = bbound(D, Vmax)
    ok(blk, got == expected, f"Bbound({D},{Vmax}) == {expected}")
    ok(blk, (got <= BUDGET) == under, f"budget comparison {D},{Vmax}")
# monotonic sanity: larger Delta or smaller Vmax should not increase bound
ok(blk, bbound(43800, 0.001) <= bbound(20000, 0.001), "Bbound monotone in Delta")
ok(blk, bbound(20000, 0.001) <= bbound(20000, 0.01), "Bbound monotone in Vmax")
if MUT:
    ok(blk, bbound(5000, 0.0002) <= BUDGET, "MUT: budget comparison")

# ---------------------------------------------------------------------------
# Block C: HIGH-P witness membership and exact B_D(CC)
# ---------------------------------------------------------------------------
blk = "C"
S, Pword, _base = VHP.make_highp()
ok(blk, len(S) == h, "HIGH-P |S| == h")
ok(blk, len(Pword) == p, "HIGH-P |P| == p")
ok(blk, VPR.is_prim(Pword), "HIGH-P P primitive")
khp = VPR.kS(h, L)
hi = VPR.rr_analysis(S, L, VPR.p_high(L), khp)
ok(blk, hi["member"] is True, "HIGH-P is high-threshold member")
ok(blk, hi["J"] == 1, "HIGH-P high-threshold J==1")
classes = list(hi["classes"].values())
ok(blk, len(classes) == 1 and classes[0]["p"] == p, "unique run class of period 300")

stats = pair_stats(S, Pword)
fq_cc, nq_cc, dq_cc, Vq_cc = stats["CC"]
ok(blk, (fq_cc, nq_cc, dq_cc) == (347, 29, -43800), "CC counts/delta")
ok(blk, abs(Vq_cc - vcc) < 1e-15, "CC V_q")
ok(blk, abs(dq_cc) >= 43800, "|delta_CC| >= 43800")
ok(blk, Vq_cc <= 0.001, "V_CC <= 0.001")
ok(blk, m * Vq_cc <= dq_cc * dq_cc, "m*V_CC <= delta_CC^2")
# exact B_D(CC)
Bd_cc = math.ceil(
    (
        54 * float(RHO * RHO) * h**4 / (m * dq_cc * dq_cc)
        + 18 * Vq_cc * h**4 / (dq_cc * dq_cc)
        + 2 * (float(R * R) + 1) * h**2 / abs(dq_cc)
    )
    * LN8192
)
ok(blk, Bd_cc == 244896, "B_D(CC) == 244896")
ok(blk, Bd_cc <= BUDGET, "B_D(CC) <= budget")
# witness is in HP_D(43800, V_CC) by exhibiting CC
ok(blk, abs(dq_cc) >= 43800 and Vq_cc <= vcc + 1e-18 and m * Vq_cc <= dq_cc * dq_cc, "witness in HP_D(43800,V_CC)")
if MUT:
    ok(blk, Bd_cc > BUDGET, "MUT: witness budget")

# ---------------------------------------------------------------------------
# Block D: balanced-complement obstruction (synthetic purely periodic word)
# ---------------------------------------------------------------------------
blk = "D"
# Purely periodic S_pure = P^17 has the same run word and period-300 shape.
# We do NOT assert C_506 membership; we only check the pair-meter obstruction.
S_pure = (Pword * ((h // p) + 2))[:h]  # exact length h, pure period p
ok(blk, len(S_pure) == h, "synthetic pure periodic length h")
ok(blk, all(S_pure[i] == Pword[i % p] for i in range(h)), "synthetic pure periodic period 300")
pure_stats = pair_stats(S_pure, Pword)
all_delta_zero = True
all_pairs_present = True
all_n_pos = True
for q in pure_stats:
    fq, nq, dq, Vq = pure_stats[q]
    if dq != 0:
        all_delta_zero = False
    if fq <= 0:
        all_pairs_present = False
    if nq <= 0:
        all_n_pos = False
    # for pure periodic, f_q = (h/p)*n_q
    ok(blk, fq * p == nq * h, f"pure periodic identity for {q}")
ok(blk, all_delta_zero, "balanced complement: delta_q == 0 for all pairs")
ok(blk, all_n_pos, "balanced complement: every pair present in run word")
ok(blk, all_pairs_present, "balanced complement: every pair present in S_pure")
# hence route D obstructed (no nonzero delta) and route A obstructed (no absent pair)
ok(blk, all_delta_zero and all_n_pos, "route D and route A both obstructed for all pairs")
if MUT:
    ok(blk, not all_delta_zero, "MUT: balanced obstruction")

# ---------------------------------------------------------------------------
# Block E: local link targets exist
# ---------------------------------------------------------------------------
blk = "E"
links = [
    "bal-meter-506.md",
    "bal-highp-506.md",
    "highp-witness-506.md",
    "periodic-run-counts-506.md",
    "m2-highp-followup-506.md",
    "joint-input-linear-goal-506.md",
    "verify_506_bal_highp.py",
    "verify_506_highp_witness.py",
]
for name in links:
    ok(blk, os.path.exists(os.path.join(HERE, name)), f"link target exists: {name}")
# self-link
ok(blk, os.path.exists(os.path.join(HERE, "highp-routeD-certified-subclass-506.md")), "note exists")
if MUT:
    ok(blk, os.path.exists(os.path.join(HERE, "no-such-file-506.md")), "MUT: link")

# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------
if MUT:
    # In mutate mode, every block should have at least one failure.
    blocks = ["A", "B", "C", "D", "E"]
    caught = [b for b in blocks if any(bb == b for bb, _ in BAD)]
    missed = [b for b in blocks if b not in caught]
    if missed:
        print(f"MUTATION FAIL: missed blocks {missed}")
        sys.exit(1)
    print(f"MUTATION OK: caught {len(caught)}/5 blocks: {' '.join(caught)}")
    sys.exit(0)

if BAD:
    for blk, what in BAD:
        print(f"FAIL [{blk}] {what}")
    print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks")
    sys.exit(1)
print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")
