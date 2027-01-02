#!/usr/bin/env python3
"""Exact finite checks for two-multirun-highp36-506.md (#506 M2, epsilon=1/20).

Concrete high-period/multi-run TWO boundary case with an admissible common
multiple (lcm(290,435)=870 <= L=1000) where every winding-invariant weight has
D_v = 0: a concrete O-TWO-BAL fail-closed obstruction for the weighted meter.

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp36.py [--mutate]

Checks:
  [A] Deterministic construction reproduces witness; parameters (L,h,p1,p2),
      primitivity, high-period range, letter counts, planted runs, dmin.
  [B] Low/high threshold boundary via rr_analysis: low J=0/member=False;
      high J=2, member/gap/dom/r1/r2/r5/r6/gcd_nc and dominance numbers.
  [C] Admissible lcm (870 <= 1000) so O-TWO-LCM is not triggered; explicit
      row-space identity (h,f) = 1*row1 + 12*row2, integer nullspace basis
      with A_{v,j}=0, and D_v=0 for the basis, random invariant combinations,
      and by the exact row-space identity for every integer weight.
  [D] WM(2) mean degeneracy on invariant weights: E Z_v is independent of h
      and windings, and D_v=0 makes the WM reciprocal estimator degenerate.
  [E] Local link targets of the note resolve.

No closure claim, no milestone claim, no Lean claim, no label upgrades,
no change to c_RM/R_struct/R_meter.

Mutation: --mutate makes a check in every block fail and exits 1.
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402
import verify_506_highp_witness as VHP  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD: list[tuple[str, str]] = []

LETTERS = "ACGT"


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# ---------------------------------------------------------------------------
# Deterministic witness
# ---------------------------------------------------------------------------

L = 1000
H = 5510
P1LEN = 290
P2LEN = 435
RUN_LEN = 1100
FILLEN = (1400, 500, 1410)
SEEDS = (50630, 100000, 12345)
ALPHA = 1
BETA = 12


def rnd_prim(rng: random.Random, p: int) -> str:
    while True:
        w = VPR.rnd_word(rng, p)
        if VPR.is_prim(w):
            return w


def make_witness():
    P290 = rnd_prim(random.Random(SEEDS[0]), P1LEN)
    P435 = rnd_prim(random.Random(SEEDS[1]), P2LEN)
    n1 = Counter(P290)
    n2 = Counter(P435)
    run1 = VPR.periodic(P290, 0, RUN_LEN)
    run2 = VPR.periodic(P435, 0, RUN_LEN)
    target = {b: ALPHA * n1[b] + BETA * n2[b] for b in LETTERS}
    filler_counts = {
        b: target[b] - run1.count(b) - run2.count(b) for b in LETTERS
    }
    arr: list[str] = []
    for b in LETTERS:
        arr.extend([b] * filler_counts[b])
    random.Random(SEEDS[2]).shuffle(arr)
    F = "".join(arr)
    f1 = F[:FILLEN[0]]
    f2 = F[FILLEN[0]:FILLEN[0] + FILLEN[1]]
    f3 = F[FILLEN[0] + FILLEN[1]:]
    S = f1 + run1 + f2 + run2 + f3
    return S, P290, P435, run1, run2, target, filler_counts


# ---------------------------------------------------------------------------
# [A] construction / parameters / primitivity / dmin
# ---------------------------------------------------------------------------

def block_A(S, P290, P435, run1, run2, target, filler_counts, dmin_tuple):
    B = "A"
    ok(B, L == 1000, "L == 1000")
    ok(B, len(S) == H == 5510, f"h == 5510 (got {len(S)})")
    ok(B, len(P290) == P1LEN == 290, "p1 == 290")
    ok(B, len(P435) == P2LEN == 435, "p2 == 435")
    ok(B, VPR.is_prim(P290), "P290 primitive")
    ok(B, VPR.is_prim(P435), "P435 primitive")
    ok(B, VPR.is_prim(S), "S primitive")

    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < P1LEN <= pH, "p1=290 in high-period range")
    ok(B, pR < P2LEN <= pH, "p2=435 in high-period range")

    n1 = Counter(P290)
    n2 = Counter(P435)
    ok(B, (n1["A"], n1["C"], n1["G"], n1["T"]) == (70, 77, 77, 66),
       "P290 counts (70,77,77,66)")
    ok(B, (n2["A"], n2["C"], n2["G"], n2["T"]) == (109, 102, 105, 119),
       "P435 counts (109,102,105,119)")
    ok(B, all(n1[b] > 0 for b in LETTERS), "P290 uses all four letters")
    ok(B, all(n2[b] > 0 for b in LETTERS), "P435 uses all four letters")
    ok(B, set(P290) | set(P435) == set(LETTERS), "union alphabet is full")

    ok(B, S[1400:2500] == run1, "P290 planted run is [1400,2500)")
    ok(B, S[3000:4100] == run2, "P435 planted run is [3000,4100)")
    ok(B, len(run1) == RUN_LEN and len(run2) == RUN_LEN, "run lengths 1100")
    ok(B, FILLEN == (1400, 500, 1410), "filler lengths (1400,500,1410)")

    fS = Counter(S)
    ok(B, (fS["A"], fS["C"], fS["G"], fS["T"]) == (1378, 1301, 1337, 1494),
       "S letter counts (1378,1301,1337,1494)")
    ok(B, tuple(target[b] for b in LETTERS) == (1378, 1301, 1337, 1494),
       "row-combination target letter counts")
    ok(B, tuple(filler_counts[b] for b in LETTERS) == (839, 754, 779, 938),
       "filler multiset counts (839,754,779,938)")
    ok(B, sum(filler_counts.values()) == 3310, "filler total length 3310")

    dmin, shift, start = dmin_tuple
    ok(B, dmin == 130, f"dmin == 130 (got {dmin})")
    ok(B, shift == 290, f"dmin witness shift == 290 (got {shift})")
    ok(B, start == 1275, f"dmin witness start == 1275 (got {start})")

    if MUT:
        ok(B, dmin == 129, "MUT: flipped dmin")


# ---------------------------------------------------------------------------
# [B] low/high threshold boundary
# ---------------------------------------------------------------------------

def block_B(S):
    B = "B"
    h = len(S)
    k = VPR.kS(h, L)
    ok(B, k == 38, f"k_S(5510,1000) == 38 (got {k})")

    low = VPR.rr_analysis(S, L, VPR.p_low(L), k, need_c506=False)
    high = VPR.rr_analysis(S, L, VPR.p_high(L), k, need_c506=False)

    ok(B, low["J"] == 0, f"low-threshold J == 0 (got {low['J']})")
    ok(B, low.get("member") is False,
       f"low-threshold member False (got {low.get('member')})")

    ok(B, high["J"] == 2, f"high-threshold J == 2 (got {high['J']})")
    ok(B, high.get("member") is True, "high-threshold member True")
    ok(B, high.get("gap") is True, "high-threshold gap True")
    ok(B, high.get("dom") is True, "high-threshold dom True")
    ok(B, high.get("r1") is True, "high-threshold r1 True")
    ok(B, high.get("r2") is True, "high-threshold r2 True")
    ok(B, high.get("r5") is True, "high-threshold r5 True")
    ok(B, high.get("r6") is True, "high-threshold r6 True")
    ok(B, high.get("gcd_nc") == 1, "high-threshold gcd_nc == 1")

    periods = sorted(len(P) for P in high.get("classes", {}))
    ok(B, periods == [290, 435], f"class periods == [290,435] (got {periods})")

    Om = Fraction(high.get("Omega")).limit_denominator()
    Dp = high.get("Dp")
    Ptot = high.get("P")
    ok(B, Dp == 3382, f"Dp == 3382 (got {Dp})")
    ok(B, Ptot == 725, f"Ptot == 725 (got {Ptot})")
    ok(B, Om == Fraction(5315, 6764), f"Omega == 5315/6764 (got {Om})")
    ok(B, Om + Fraction(Ptot, 2 * Dp) == Fraction(1510, 1691),
       "dominance sum == 1510/1691")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")

    if MUT:
        ok(B, high["J"] == 1, "MUT: flipped J")


# ---------------------------------------------------------------------------
# [C] admissible lcm, row-space identity, invariant nullspace and D_v = 0
# ---------------------------------------------------------------------------

def rank_q(rows):
    A = [[Fraction(x) for x in row] for row in rows]
    if not A:
        return 0
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        pr = next((i for i in range(r, m) if A[i][c] != 0), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def block_C(S, P290, P435):
    B = "C"
    h = len(S)
    fS = Counter(S)
    n1 = Counter(P290)
    n2 = Counter(P435)
    p1, p2 = P1LEN, P2LEN

    Lcm = math.lcm(p1, p2)
    ok(B, Lcm == 870, f"lcm(290,435) == 870 (got {Lcm})")
    ok(B, Lcm <= L, "lcm(290,435) <= L (admissible, O-TWO-LCM not triggered)")
    ok(B, any(m % p1 == 0 and m % p2 == 0 and m <= L for m in range(1, L + 1)),
       "a common multiple exists in {1,...,L}")
    ok(B, not any(m % p1 == 0 and m % p2 == 0 and m < Lcm for m in range(1, Lcm)),
       "no smaller common multiple below lcm")

    row1 = [p1, n1["A"], n1["C"], n1["G"], n1["T"]]
    row2 = [p2, n2["A"], n2["C"], n2["G"], n2["T"]]
    hf = [h, fS["A"], fS["C"], fS["G"], fS["T"]]
    ok(B, row1 == [290, 70, 77, 77, 66], "row1 exact")
    ok(B, row2 == [435, 109, 102, 105, 119], "row2 exact")
    ok(B, hf == [5510, 1378, 1301, 1337, 1494], "hf exact")
    ok(B, rank_q([row1, row2]) == 2, "rank(M) == 2")
    combo = [ALPHA * row1[i] + BETA * row2[i] for i in range(5)]
    ok(B, combo == hf, "(h,f) == 1*row1 + 12*row2 (O-TWO-BAL row-space)")
    ok(B, hf == [5510, 1378, 1301, 1337, 1494], "row-space combination exact")

    basis = [
        (-1253, 3915, 1160, 0, 0),
        (-1043, 3045, 0, 1160, 0),
        (142, -725, 0, 0, 145),
    ]
    ok(B, rank_q(list(basis)) == 3, "nullspace basis rank 3")
    for v in basis:
        v0, vA, vC, vG, vT = v
        A1 = v0 * p1 + vA * n1["A"] + vC * n1["C"] + vG * n1["G"] + vT * n1["T"]
        A2 = v0 * p2 + vA * n2["A"] + vC * n2["C"] + vG * n2["G"] + vT * n2["T"]
        Dv = v0 * h + vA * fS["A"] + vC * fS["C"] + vG * fS["G"] + vT * fS["T"]
        ok(B, A1 == 0, f"A_{{v,1}} == 0 for {v}")
        ok(B, A2 == 0, f"A_{{v,2}} == 0 for {v}")
        ok(B, Dv == 0, f"D_v == 0 for {v} (O-TWO-BAL)")

    # Exact row-space identity D_v = 1*A_{v,1} + 12*A_{v,2} for all integer v.
    rng = random.Random(50636)
    for _ in range(200):
        v = tuple(rng.randint(-500, 500) for _ in range(5))
        v0, vA, vC, vG, vT = v
        A1 = v0 * p1 + vA * n1["A"] + vC * n1["C"] + vG * n1["G"] + vT * n1["T"]
        A2 = v0 * p2 + vA * n2["A"] + vC * n2["C"] + vG * n2["G"] + vT * n2["T"]
        Dv = v0 * h + vA * fS["A"] + vC * fS["C"] + vG * fS["G"] + vT * fS["T"]
        ok(B, Dv == ALPHA * A1 + BETA * A2,
           "exact row-space identity D_v = A_{v,1} + 12*A_{v,2}")

    for _ in range(200):
        cs = [rng.randint(-20, 20) for _ in range(3)]
        v0 = sum(cs[i] * basis[i][0] for i in range(3))
        vA = sum(cs[i] * basis[i][1] for i in range(3))
        vC = sum(cs[i] * basis[i][2] for i in range(3))
        vG = sum(cs[i] * basis[i][3] for i in range(3))
        vT = sum(cs[i] * basis[i][4] for i in range(3))
        A1 = v0 * p1 + vA * n1["A"] + vC * n1["C"] + vG * n1["G"] + vT * n1["T"]
        A2 = v0 * p2 + vA * n2["A"] + vC * n2["C"] + vG * n2["G"] + vT * n2["T"]
        Dv = v0 * h + vA * fS["A"] + vC * fS["C"] + vG * fS["G"] + vT * fS["T"]
        ok(B, A1 == 0 and A2 == 0 and Dv == 0,
           "random integer invariant combination has A=0 and D=0")

    if MUT:
        ok(B, combo != hf, "MUT: row-space identity")


# ---------------------------------------------------------------------------
# [D] WM mean degeneracy / fail-closed obstruction
# ---------------------------------------------------------------------------

def block_D(S, P290, P435):
    B = "D"
    h = len(S)
    fS = Counter(S)
    n1 = Counter(P290)
    n2 = Counter(P435)
    p1, p2 = P1LEN, P2LEN
    q0 = Fraction(1, 60)
    K = Fraction(19, 20)
    KQ = K - q0
    ok(B, KQ == Fraction(14, 15), "K - q0 == 14/15")

    basis = [
        (-1253, 3915, 1160, 0, 0),
        (-1043, 3045, 0, 1160, 0),
        (142, -725, 0, 0, 145),
    ]
    for v in basis:
        v0, vA, vC, vG, vT = v
        A1 = v0 * p1 + vA * n1["A"] + vC * n1["C"] + vG * n1["G"] + vT * n1["T"]
        A2 = v0 * p2 + vA * n2["A"] + vC * n2["C"] + vG * n2["G"] + vT * n2["T"]
        Dv = v0 * h + vA * fS["A"] + vC * fS["C"] + vG * fS["G"] + vT * fS["T"]
        sumv = vA + vC + vG + vT
        ok(B, A1 == 0 and A2 == 0 and Dv == 0, "invariant basis weight has D_v=0")
        E = q0 * sumv + KQ * Fraction(Dv - v0 * h, h)
        E_simpl = q0 * sumv - KQ * v0
        ok(B, E == E_simpl, "WM(2) mean degenerates to q0*sum v_b - (K-q0)*v0")
        # same formula at a different h with D_v=0 gives the same mean
        h2 = 12345
        E2 = q0 * sumv + KQ * Fraction(0 - v0 * h2, h2)
        ok(B, E == E2, "WM(2) mean is independent of h and windings")

    # The reciprocal estimator requires D_v != 0 (Lemma WM(5)); all invariant
    # basis weights have D_v=0, and these span the rank-3 nullspace of M.
    ok(B, all(
        (v[0] * h + v[1] * fS["A"] + v[2] * fS["C"] + v[3] * fS["G"] +
         v[4] * fS["T"]) == 0
        for v in basis
    ), "all invariant basis weights have D_v == 0 (WM reciprocal undefined)")

    if MUT:
        ok(B, any(
            (v[0] * h + v[1] * fS["A"] + v[2] * fS["C"] + v[3] * fS["G"] +
             v[4] * fS["T"]) != 0
            for v in basis
        ), "MUT: flipped D_v")


# ---------------------------------------------------------------------------
# [E] local link targets
# ---------------------------------------------------------------------------

def block_E():
    B = "E"
    targets = [
        "docs/research/two-multirun-highp36-506.md",
        "docs/research/verify_506_two_multirun_highp36.py",
        "docs/research/two-meter-506.md",
        "docs/research/two-multirun-meter-cert-506.md",
        "docs/research/two-weighted-multirun-meter-506.md",
        "docs/research/two-weighted-multirun-meter-candidate-506.md",
        "docs/research/xreprm-remaining-506.md",
        "docs/research/medium-and-dominant-runs-506.md",
        "docs/research/periodic-run-counts-506.md",
        "docs/research/highp-witness-506.md",
        "docs/research/balanced-highp-period-506.md",
        "docs/research/two-multirun-highp2-506.md",
        "docs/research/two-multirun-highp4-506.md",
        "docs/research/two-multirun-highp6-506.md",
        "docs/research/two-multirun-highp15-506.md",
        "docs/research/two-multirun-highp31-506.md",
        "docs/research/two-multirun-highp34-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/verify_506_periodic_run_counts.py",
        "docs/research/verify_506_highp_witness.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(HERE, "..", "..", t)),
           "missing target: " + t)
    if MUT:
        ok(B, False, "MUT: link block")


def main():
    S, P290, P435, run1, run2, target, filler_counts = make_witness()
    dmin_tuple = VHP.dmin_cyclic_windows(S, L)
    block_A(S, P290, P435, run1, run2, target, filler_counts, dmin_tuple)
    block_B(S)
    block_C(S, P290, P435)
    block_D(S, P290, P435)
    block_E()
    if BAD:
        for b, what in BAD:
            print("[" + b + "] FAIL: " + what)
        print("verify_506_two_multirun_highp36: " +
              str(len(BAD)) + " failures / " + str(N_OK[0]) + " checks")
        return 1
    print("verify_506_two_multirun_highp36: PASS (" +
          str(N_OK[0]) + " checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
