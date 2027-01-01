#!/usr/bin/env python3
"""Finite checks for two-multirun-highp12-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp12.py [--mutate]

Checks:
  [A] Deterministic construction reproduces witness; parameters (h,L,p1,p2),
      high-period range, primitivity, dmin>0, no absent letter.
  [B] Low/high threshold boundary: J=0 at p_R(L), J=2 at p_high(L) with
      rr_analysis membership/clauses (gap,dom,r1,r2,r5,r6,gcd_nc).
  [C] LCM-admissible contrast to O-TWO-LCM: lcm(p1,p2)=750 <= L, so a common
      multiple window L'=750 exists.  Explicit winding-invariant weight v has
      A_{v,1}=A_{v,2}=0 and D_v != 0; WM(1) identity holds on random
      decompositions.  For L'=750 the geometric bad-window count and Vsp
      satisfy the WM(5) margin inequality on this concrete witness.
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
from fractions import Fraction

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
# ---------------------------------------------------------------------------

def make_witness():
    rng2 = random.Random(77777)
    while True:
        P250 = VPR.rnd_word(rng2, 250)
        if VPR.is_prim(P250):
            break
    rng3 = random.Random(88888)
    while True:
        P375 = VPR.rnd_word(rng3, 375)
        if VPR.is_prim(P375):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1400)
    run250 = VPR.periodic(P250, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run375 = VPR.periodic(P375, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run250 + filler2 + run375 + filler3
    return S, P250, P375, L


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


# ---------------------------------------------------------------------------
# [A] construction / parameters
# ---------------------------------------------------------------------------

def block_A(S, P250, P375, L):
    B = "A"
    h = len(S)
    ok(B, h == 5600, f"h == 5600 (got {h})")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P250) == 250 and VPR.is_prim(P250), "P250 primitive length 250")
    ok(B, len(P375) == 375 and VPR.is_prim(P375), "P375 primitive length 375")
    ok(B, VPR.is_prim(S), "S primitive")

    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < 250 <= pH, "p1=250 in high-period range")
    ok(B, pR < 375 <= pH, "p2=375 in high-period range")

    # planted run locations / lengths
    ok(B, S[1400:2500] == VPR.periodic(P250, 0, 1100), "P250 run at [1400,2500)")
    ok(B, S[3000:4100] == VPR.periodic(P375, 0, 1100), "P375 run at [3000,4100)")

    n1 = Counter(P250)
    n2 = Counter(P375)
    ok(B, all(n1[b] > 0 for b in LETTERS), "P250 uses all 4 letters")
    ok(B, all(n2[b] > 0 for b in LETTERS), "P375 uses all 4 letters")
    ok(B, set(P250) | set(P375) == set(LETTERS), "union of run-word alphabets is full")
    fS = Counter(S)
    ok(B, all(fS[b] > 0 for b in LETTERS), "S uses all 4 letters")

    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 108, f"dmin == 108 (got {dmin}, shift={shift}, start={start})")
    ok(B, shift == 250, f"dmin witness shift == 250 (got {shift})")
    ok(B, start == 1299, f"dmin witness start == 1299 (got {start})")

    if MUT:
        ok(B, dmin == 109, "MUT: dmin")


# ---------------------------------------------------------------------------
# [B] low/high threshold boundary
# ---------------------------------------------------------------------------

def block_B(S, L):
    B = "B"
    h = len(S)
    k = VPR.kS(h, L)
    ok(B, k == 38, f"k_S(5600,1000) == 38 (got {k})")

    low = VPR.rr_analysis(S, L, VPR.p_low(L), k, need_c506=False)
    high = VPR.rr_analysis(S, L, VPR.p_high(L), k, need_c506=False)

    ok(B, low["J"] == 0, f"low-threshold J == 0 (got {low['J']})")
    ok(B, low.get("member") is False, f"low-threshold member False (got {low.get('member')})")

    ok(B, high["J"] == 2, f"high-threshold J == 2 (got {high['J']})")
    ok(B, high.get("member") is True, f"high-threshold member True (got {high.get('member')})")
    ok(B, high.get("gap") is True, "high-threshold gap True")
    ok(B, high.get("dom") is True, "high-threshold dom True")
    ok(B, high.get("r1") is True, "high-threshold r1 True")
    ok(B, high.get("r2") is True, "high-threshold r2 True")
    ok(B, high.get("r5") is True, "high-threshold r5 True")
    ok(B, high.get("r6") is True, "high-threshold r6 True")
    ok(B, high.get("gcd_nc") == 1, f"high-threshold gcd_nc == 1 (got {high.get('gcd_nc')})")

    classes = high.get("classes", {})
    periods = sorted(len(P) for P in classes.keys())
    ok(B, periods == [250, 375], f"high-threshold class periods == [250,375] (got {periods})")

    Omega = high.get("Omega")
    Dp = high.get("Dp")
    Ptot = high.get("Ptot", high.get("P"))
    ok(B, Dp == 3474, f"Dp == 3474 (got {Dp})")
    ok(B, Ptot == 625, f"Ptot == 625 (got {Ptot})")
    Om = Fraction(Omega).limit_denominator()
    ok(B, Om == Fraction(5315, 6948), f"Omega == 5315/6948 (got {Omega})")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")

    if MUT:
        ok(B, high["J"] == 1, "MUT: J")


# ---------------------------------------------------------------------------
# [C] lcm-admissible WM certificate (concrete witness)
# ---------------------------------------------------------------------------

def block_C(S, P250, P375, L):
    B = "C"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P250)
    n2 = Counter(P375)
    p1, p2 = 250, 375

    # LCM is admissible (contrast to highp4 O-TWO-LCM fail-closed)
    Lcm = lcm(p1, p2)
    ok(B, Lcm == 750, f"lcm(250,375) == 750 (got {Lcm})")
    ok(B, Lcm <= L, "lcm(250,375) <= L (common multiple window exists)")
    Lp = Lcm
    ok(B, Lp == 750, "use L'=750")

    # explicit winding-invariant weight v with nonzero D_v
    v = (-3, 2, 17, -11, 1)  # (v0,vA,vC,vG,vT)
    v0, vA, vC, vG, vT = v
    A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
    A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
    ok(B, A1 == 0, f"A_{{v,1}} == 0 (got {A1})")
    ok(B, A2 == 0, f"A_{{v,2}} == 0 (got {A2})")

    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    ok(B, Dv == -2472, f"D_v == -2472 (got {Dv})")

    # trivial all-ones invariant exists with D_v == 0 (transparency)
    D_triv = (-1) * h + 1 * f['A'] + 1 * f['C'] + 1 * f['G'] + 1 * f['T']
    ok(B, D_triv == 0, "trivial invariant (-1,1,1,1,1) has D_v==0")

    # WM(1) identity on random decompositions
    rng = random.Random(50612)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {b: rng.randint(-5000, 5000) for b in LETTERS}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {bb: Fall[bb] + n1[bb] * w1 + n2[bb] * w2 for bb in LETTERS}
        left = v0 * hh + sum(v[i + 1] * ff[b] for i, b in enumerate(LETTERS))
        Dv0 = v0 * C0 + sum(v[i + 1] * Fall[b] for i, b in enumerate(LETTERS))
        right = Dv0 + A1 * w1 + A2 * w2
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    # Vsp and Nbad_geom for L'=750
    gv = {'A': vA, 'C': vC, 'G': vG, 'T': vT}
    S2 = S + S
    pref = [0] * (len(S2) + 1)
    for i, c in enumerate(S2):
        pref[i + 1] = pref[i] + gv[c]
    mean_target = (vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']) / h
    Vsp_num = 0.0
    nbad = 0
    for s in range(h):
        ss = s % h
        if ss + Lp <= h:
            val = pref[ss + Lp] - pref[ss]
        else:
            val = (pref[h] - pref[ss]) + (pref[ss + Lp - h] - pref[0])
        Svs = val / Lp
        dev = Svs - mean_target
        Vsp_num += dev * dev
        # geometric good: window contained in [1400,2500) or [3000,4100)
        good = False
        if ss + Lp <= h:
            if 1400 <= ss and ss + Lp <= 2500:
                good = True
            if 3000 <= ss and ss + Lp <= 4100:
                good = True
        if not good:
            nbad += 1
    Vsp = Vsp_num / h
    ok(B, nbad == 4898, f"Nbad_geom == 4898 (got {nbad})")
    # Vsp exact as rational-friendly float check: recompute precisely enough
    ok(B, abs(Vsp - 0.13311590712018256) < 1e-9, f"Vsp value (got {Vsp})")

    # WM(5) margin
    Vsig = (abs(vA) + abs(vC) + abs(vG) + abs(vT)) ** 2
    ok(B, Vsig == 961, f"Vsig == 961 (got {Vsig})")
    lhs = Lp * Vsp
    rhs = Dv * Dv * Vsig
    ok(B, lhs <= rhs, f"WM(5) holds: L'*Vsp={lhs} <= D_v^2*Vsig={rhs}")
    # also geometric upper bound passes
    geom_rhs_bound = Lp * ((Dv * Dv) / (h * h) + 4 * Vsig * nbad / h)
    ok(B, geom_rhs_bound <= rhs, "geometric WM(5) upper bound also passes")

    # sanity: good windows are exactly 702
    ok(B, h - nbad == 702, f"good windows == 702 (got {h-nbad})")

    if MUT:
        ok(B, Dv == -2473, "MUT: Dv")


# ---------------------------------------------------------------------------
# [D] local link targets resolve
# ---------------------------------------------------------------------------

def block_D():
    B = "D"
    root = os.path.dirname(HERE)  # docs
    targets = [
        "research/two-meter-506.md",
        "research/two-multirun-meter-cert-506.md",
        "research/two-weighted-multirun-meter-candidate-506.md",
        "research/two-weighted-multirun-meter-506.md",
        "research/xreprm-remaining-506.md",
        "research/medium-and-dominant-runs-506.md",
        "research/periodic-run-counts-506.md",
        "research/highp-witness-506.md",
        "research/bl-balanced-highp-meter-506.md",
        "research/balanced-highp-period-506.md",
        "research/two-multirun-highp4-506.md",
        "research/joint-input-linear-goal-506.md",
        "research/verify_506_two_multirun_highp12.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(root, t)), f"missing link target {t}")
    if MUT:
        ok(B, os.path.exists(os.path.join(root, "research/DOES_NOT_EXIST_506.md")), "MUT: missing")


def main() -> None:
    S, P250, P375, L = make_witness()
    block_A(S, P250, P375, L)
    block_B(S, L)
    block_C(S, P250, P375, L)
    block_D()
    if BAD:
        for b, w in BAD:
            print(f"FAIL [{b}] {w}")
        print(f"FAILED: {len(BAD)} checks failed, {N_OK[0]} passed")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed")


if __name__ == "__main__":
    main()
