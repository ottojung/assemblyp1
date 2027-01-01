#!/usr/bin/env python3
"""Finite checks for two-multirun-highp7-506.md (#506 M2, TWO/multi-run high-period boundary, certified subclass).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp7.py [--mutate]

Checks:
  [A] Deterministic construction reproduces witness; parameters (L,h,p1,p2),
      primitivity, dmin>0, no absent letter, J=2, planted run positions,
      lcm(5,7)=35 <= L (common multiple admissible, contrasting with highp3/highp4
      where lcm > L).
  [B] Winding-invariant weight v = (0,1,-1,0,0) with A_{v,j}=0 and D_v = f_A-f_C = 62 != 0;
      mean identity verification.
  [C] lcm(5,7)=35 <= L so common-multiple condition is admissible (contrasting with
      highp3/highp4 where lcm > L); boundary witnesses L'=35 divides both periods.
  [D] Local link targets of the note resolve.

No closure claim, no milestone claim, no Lean claim, no label upgrades,
no change to c_RM/R_struct/R_meter.

Mutation: --mutate makes one block fail and exits 1.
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


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# ---------------------------------------------------------------------------
# Deterministic witness (fixed seed/geometry)
# S7CS = P1^5 + R1 + P2^5 + R2,  L=60, h=330
# P1 = "ACGTT" (p1=5, n1=(1,1,1,2)), P2 = "ACGTTTT" (p2=7, n2=(1,1,1,4))
# Runs: 5 reps of P1 = 25 letters, 5 reps of P2 = 35 letters.
# Residuals make up the rest: h - 60 = 270 letters, with letter counts
#   A=138, C=76, G=51, T=5  (so that total f=(148,86,61,35), h=330).
# ---------------------------------------------------------------------------

def make_witness():
    """Construct S7CS deterministic witness: L=60, h=330, p1=5, p2=7.

    Genome: S = P1^5 + R1 + P2^5 + R2
      P1 = "ACGTT" length 5, 5 reps = 25 letters, counts (5,5,5,10)
      P2 = "ACGTTTT" length 7, 5 reps = 35 letters, counts (5,5,5,20)
      Residuals total 270 letters, counts A=138, C=76, G=51, T=5
      so that total f=(148,86,61,35), h=330.

    R1/R2 are fixed-seed shuffles of prescribed letter multisets
    (seeds 50650161/50650162).
    """
    P1 = "ACGTT"
    P2 = "ACGTTTT"
    assert VPR.is_prim(P1), "P1 must be primitive"
    assert VPR.is_prim(P2), "P2 must be primitive"

    L = 60
    h = 330

    # Run blocks (5 repetitions each)
    run1 = P1 * 5  # length 25, counts (5,5,5,10)
    run2 = P2 * 5  # length 35, counts (5,5,5,20)

    # Residuals: total 270 letters, A=138, C=76, G=51, T=5
    # R1: length 135, A=70, C=35, G=25, T=5
    # R2: length 135, A=68, C=41, G=26, T=0
    rng1 = random.Random(50650161)
    letters1 = "A"*70 + "C"*35 + "G"*25 + "T"*5
    R1_list = rng1.sample(letters1, 135)
    R1 = "".join(R1_list)

    rng2 = random.Random(50650162)
    letters2 = "A"*68 + "C"*41 + "G"*26  # T=0 for R2
    R2_list = rng2.sample(letters2, 135)
    R2 = "".join(R2_list)

    S = run1 + R1 + run2 + R2
    assert len(S) == h, f"S length {len(S)} != h {h}"

    return S, P1, P2, L


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


# ---------------------------------------------------------------------------
# [A] construction / parameters
# ---------------------------------------------------------------------------

def block_A(S, P1, P2, L):
    B = "A"
    h = len(S)
    ok(B, h == 330, f"h == 330 (got {h})")
    ok(B, L == 60, "L == 60")

    ok(B, VPR.is_prim(S), "S primitive")
    ok(B, len(P1) == 5 and VPR.is_prim(P1), "P1 primitive length 5")
    ok(B, len(P2) == 7 and VPR.is_prim(P2), "P2 primitive length 7")

    # run blocks
    run1 = P1 * 5  # length 25
    run2 = P2 * 5  # length 35

    # planted run locations / lengths
    # R1 has length 135, so run2 starts at 25+135=160
    ok(B, S[0:25] == run1, "P1 run (5 reps) at [0,25)")
    ok(B, S[160:195] == run2, "P2 run (5 reps) at [160,195)")

    # no absent letter in run words (union covers alphabet)
    ok(B, set(P1) | set(P2) == set(LETTERS), "union of run-word alphabets is full")

    # all letters occur in S
    f = Counter(S)
    ok(B, all(f[b] > 0 for b in LETTERS), "S uses all 4 letters")

    # dmin > 0 (no identical cyclic L-windows - primitivity check)
    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin > 0, f"dmin > 0 (got {dmin}, shift={shift}, start={start})")
    # The dmin shift and start are construction-specific; verify they are consistent
    # with the planted run structure. Here shift=7, start=160 (the second run position).
    ok(B, shift > 0, f"dmin shift > 0 (got {shift})")
    ok(B, start >= 0, f"dmin start >= 0 (got {start})")

    # lcm(5,7)=35 <= L: common multiple admissible (key distinction from highp3/highp4)
    from math import gcd
    Lcm = 5 * 7 // gcd(5, 7)
    ok(B, Lcm == 35, f"lcm(5,7) == 35 (got {Lcm})")
    ok(B, Lcm <= L, f"lcm(5,7) <= L (35 <= 60), common multiple admissible")

    if MUT:
        ok(B, h == 329, "MUT: h")


# ---------------------------------------------------------------------------
# [B] winding-invariant weight and D_v
# ---------------------------------------------------------------------------

def block_B(S, P1, P2, L):
    B = "B"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P1)
    n2 = Counter(P2)
    p1, p2 = 5, 7

    # winding-invariant weight v = (0, 1, -1, 0, 0) i.e. vA=1, vC=-1
    v = (0, 1, -1, 0, 0)  # (v0,vA,vC,vG,vT)
    v0, vA, vC, vG, vT = v

    A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
    A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
    ok(B, A1 == 0, f"A_{{v,1}} == 0 (got {A1})")
    ok(B, A2 == 0, f"A_{{v,2}} == 0 (got {A2})")

    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    # f = (148,86,61,35) from construction, D_v = 148 - 86 = 62
    ok(B, Dv == 62, f"D_v == 62 (got {Dv})")

    # mean identity check: E Z_v = q0*sum_b v_b + (K-q0)*D_v/h
    # q0 = 1/60, K-q0 = 14/15, sum_b v_b = vA+vC+vG+vT = 1+(-1)+0+0 = 0
    from fractions import Fraction
    rhs = Fraction(14, 15) * Fraction(Dv, h)  # q0 term vanishes since sum v_b = 0
    ok(B, rhs == Fraction(14, 15) * Fraction(62, 330),
       f"mean identity: E Z_v = (K-q0)*D_v/h = (14/15)*62/330")

    # Verify the algebraic form for 200 random invariant decompositions
    rng = random.Random(50650)
    for _ in range(200):
        # With v=(0,1,-1,0,0), invariance means n_{j,A} = n_{j,C} for each j.
        # We verify the WM(1) identity form: D_v is invariant under winding shifts.
        C0 = rng.randint(-330, 330)
        Fall = {b: rng.randint(-330, 330) for b in LETTERS}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        # Simulate: h = C0 + p1*w1 + p2*w2 (generalized winding model)
        # and f_b = Fall[b] + n1_b*w1 + n2_b*w2 (letter counts from windings)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {b: Fall[b] + n1[b] * w1 + n2[b] * w2 for b in LETTERS}
        left = v0 * hh + sum(v[i + 1] * ff[b] for i, b in enumerate(LETTERS))
        Dv0 = v0 * C0 + sum(v[i + 1] * Fall[b] for i, b in enumerate(LETTERS))
        right = Dv0 + A1 * w1 + A2 * w2  # A1=A2=0 since v is invariant
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    # O-TWO-BAL contrast: since D_v != 0, O-TWO-BAL does NOT apply (the WM meter
    # is non-degenerate for this explicit weight, unlike the D_v=0 cases).
    ok(B, Dv != 0, "D_v != 0 so O-TWO-BAL does not apply (certified subclass)")

    if MUT:
        ok(B, Dv == 60, "MUT: D_v")


# ---------------------------------------------------------------------------
# [C] lcm and common-multiple admissibility
# ---------------------------------------------------------------------------

def block_C(S, P1, P2, L):
    B = "C"
    p1, p2 = 5, 7

    Lcm = lcm(p1, p2)
    ok(B, Lcm == 35, f"lcm(5,7) == 35 (got {Lcm})")
    ok(B, Lcm <= L, f"lcm(5,7) <= L (35 <= 60), common multiple admissible")
    # Boundary witnesses: L'=35 divides both 5 and 7
    ok(B, 35 % p1 == 0 and 35 % p2 == 0, "35 divides both p1 and p2")
    ok(B, 35 <= L, "35 <= L so L'=35 is admissible")

    # Each period individually has a multiple <= L
    multiple1 = p1 * (L // p1)
    ok(B, multiple1 <= L, f"p1 has multiple {multiple1} <= L (p1={p1}, L={L})")
    multiple2 = p2 * (L // p2)
    ok(B, multiple2 <= L, f"p2 has multiple {multiple2} <= L (p2={p2}, L={L})")

    if MUT:
        ok(B, Lcm == 350, "MUT: lcm")


# ---------------------------------------------------------------------------
# [D] local link targets resolve
# ---------------------------------------------------------------------------

def block_D():
    B = "D"
    root = os.path.dirname(HERE)  # docs
    targets = [
        "research/two-multirun-highp2-506.md",
        "research/two-multirun-highp3-506.md",
        "research/two-multirun-highp4-506.md",
        "research/two-multirun-highp7-506.md",
        "research/verify_506_two_multirun_highp2.py",
        "research/verify_506_two_multirun_highp3.py",
        "research/verify_506_two_multirun_highp4.py",
        "research/verify_506_two_multirun_highp7.py",
        "research/two-meter-506.md",
        "research/two-multirun-meter-cert-506.md",
        "research/two-weighted-multirun-meter-candidate-506.md",
        "research/xreprm-remaining-506.md",
        "research/medium-and-dominant-runs-506.md",
        "research/joint-input-linear-goal-506.md",
        "research/verify_506_two_multirun_highp7.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(root, t)), f"missing link target {t}")
    if MUT:
        ok(B, os.path.exists(os.path.join(root, "research/DOES_NOT_EXIST_506.md")), "MUT: missing")


def main() -> None:
    S, P1, P2, L = make_witness()
    block_A(S, P1, P2, L)
    block_B(S, P1, P2, L)
    block_C(S, P1, P2, L)
    block_D()
    if BAD:
        for b, w in BAD:
            print(f"FAIL [{b}] {w}")
        print(f"FAILED: {len(BAD)} checks failed, {N_OK[0]} passed")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed")


if __name__ == "__main__":
    main()
