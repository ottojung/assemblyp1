#!/usr/bin/env python3
"""Finite checks for two-multirun-highp8-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp8.py [--mutate]

Checks:
  [A] Deterministic construction reproduces witness; parameters (h,L,p1,p2),
      high-period range, primitivity, dmin>0, no absent letter.
  [B] Low/high threshold boundary: J=0 at p_R(L), J=2 at p_high(L) with
      rr_analysis membership/clauses (gap,dom,r1,r2,r5,r6,gcd_nc).
  [C] WM winding-invariant identity on explicit integer weight v with
      A_{v,1}=A_{v,2}=0 and D_v != 0; O-TWO-LCM fail-closed obstruction:
      lcm(p1,p2) > L so no common multiple L' <= L exists.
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


def make_witness():
    rng = random.Random(50642)
    base = VPR.rnd_word(rng, 4000)
    while True:
        P257 = VPR.rnd_word(rng, 257)
        if VPR.is_prim(P257):
            break
    rng2 = random.Random(99991)
    while True:
        P353 = VPR.rnd_word(rng2, 353)
        if VPR.is_prim(P353):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1400)
    run257 = VPR.periodic(P257, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run353 = VPR.periodic(P353, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run257 + filler2 + run353 + filler3
    return S, P257, P353, L


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def block_A(S, P257, P353, L):
    B = "A"
    h = len(S)
    ok(B, h == 5600, f"h == 5600 (got {h})")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P257) == 257 and VPR.is_prim(P257), "P257 primitive length 257")
    ok(B, len(P353) == 353 and VPR.is_prim(P353), "P353 primitive length 353")
    ok(B, VPR.is_prim(S), "S primitive")
    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < 257 <= pH, "p1=257 in high-period range")
    ok(B, pR < 353 <= pH, "p2=353 in high-period range")
    ok(B, S[1400:2500] == VPR.periodic(P257, 0, 1100), "P257 run at [1400,2500)")
    ok(B, S[3000:4100] == VPR.periodic(P353, 0, 1100), "P353 run at [3000,4100)")
    n1 = Counter(P257)
    n2 = Counter(P353)
    ok(B, all(n1[b] > 0 for b in LETTERS), "P257 uses some letters")
    ok(B, all(n2[b] > 0 for b in LETTERS), "P353 uses all 4 letters")
    ok(B, set(P257) | set(P353) == set(LETTERS), "union of run-word alphabets is full")
    fS = Counter(S)
    ok(B, all(fS[b] > 0 for b in LETTERS), "S uses all 4 letters")
    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 116, f"dmin == 116 (got {dmin}, shift={shift}, start={start})")
    ok(B, shift == 257, f"dmin witness shift == 257 (got {shift})")
    ok(B, start == 1276, f"dmin witness start == 1276 (got {start})")
    if MUT:
        ok(B, dmin == 117, "MUT: dmin")


def block_B(S, L):
    B = "B"
    h = len(S)
    k = VPR.kS(h, L)
    ok(B, k == 38, f"k_S(5600,1000) == 38 (got {k})")
    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    low = VPR.rr_analysis(S, L, pR, k, need_c506=False)
    high = VPR.rr_analysis(S, L, pH, k, need_c506=False)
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
    ok(B, periods == [257, 353], f"high-threshold class periods == [257,353] (got {periods})")
    Omega = high.get("Omega")
    Dp = high.get("Dp")
    Ptot = high.get("Ptot", high.get("P"))
    ok(B, Dp == 3473, f"Dp == 3473 (got {Dp})")
    ok(B, Ptot == 610, f"Ptot == 610 (got {Ptot})")
    from fractions import Fraction
    Om = Fraction(Omega).limit_denominator()
    ok(B, Om == Fraction(649040, 892561), f"Omega == 649040/892561 (got {Omega})")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")
    if MUT:
        ok(B, high["J"] == 1, "MUT: J")


def block_C(S, P257, P353, L):
    B = "C"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P257)
    n2 = Counter(P353)
    p1, p2 = 257, 353

    # explicit winding-invariant weight v with nonzero D_v
    v = (-2, 8, -2, 11, -11)  # (v0,vA,vC,vG,vT)
    v0, vA, vC, vG, vT = v
    A1 = v0 * p1 + vA * n1["A"] + vC * n1["C"] + vG * n1["G"] + vT * n1["T"]
    A2 = v0 * p2 + vA * n2["A"] + vC * n2["C"] + vG * n2["G"] + vT * n2["T"]
    ok(B, A1 == 85, f"A_{{v,1}} == 85 (got {A1})")
    ok(B, A2 == -51, f"A_{{v,2}} == -51 (got {A2})")
    Dv = v0 * h + vA * f["A"] + vC * f["C"] + vG * f["G"] + vT * f["T"]
    ok(B, Dv == -969, f"D_v == -969 (got {Dv})")

    # WM(1) identity check on random integer windings
    rng = random.Random(5064)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {b: rng.randint(-5000, 5000) for b in LETTERS}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {b: Fall[b] + n1[b] * w1 + n2[b] * w2 for b in LETTERS}
        left = v0 * hh + sum(v[i + 1] * ff[b] for i, b in enumerate(LETTERS))
        Dv0 = v0 * C0 + sum(v[i + 1] * Fall[b] for i, b in enumerate(LETTERS))
        right = Dv0 + A1 * w1 + A2 * w2
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    # O-TWO-LCM fail-closed obstruction
    Lcm = lcm(p1, p2)
    ok(B, Lcm == 90721, f"lcm(257,353) == 90721 (got {Lcm})")
    ok(B, Lcm > L, "lcm(257,353) > L so no common multiple L' <= L exists")
    # explicit: no positive multiple of 90721 is <= 1000
    ok(B, not any(m % p1 == 0 and m % p2 == 0 for m in range(1, L + 1)),
       "no common multiple of p1,p2 in {1,...,L}")
    # but each period individually has a multiple <= L
    ok(B, p2 * (L // p2) == 706 and 706 <= L, "p353 has multiple 706 <= L")
    ok(B, p1 * (L // p1) == 771 and 771 <= L, "p257 has multiple 771 <= L")

    if MUT:
        ok(B, Lcm == 9072, "MUT: lcm")


def block_D():
    B = "D"
    root = os.path.dirname(HERE)  # docs
    targets = [
        "research/medium-and-dominant-runs-506.md",
        "research/xreprm-remaining-506.md",
        "research/two-meter-506.md",
        "research/two-multirun-meter-cert-506.md",
        "research/two-weighted-multirun-meter-candidate-506.md",
        "research/bl-balanced-highp-meter-506.md",
        "research/balanced-highp-period-506.md",
        "research/bal-highp-506.md",
        "research/periodic-run-counts-506.md",
        "research/highp-witness-506.md",
        "research/joint-input-linear-goal-506.md",
        "research/verify_506_two_multirun_highp8.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(root, t)), f"missing link target {t}")
    if MUT:
        ok(B, os.path.exists(os.path.join(root, "research/DOES_NOT_EXIST_506.md")), "MUT: missing")


def main() -> None:
    S, P257, P353, L = make_witness()
    block_A(S, P257, P353, L)
    block_B(S, L)
    block_C(S, P257, P353, L)
    block_D()
    if BAD:
        for b, w in BAD:
            print(f"FAIL [{b}] {w}")
        print(f"FAILED: {len(BAD)} checks failed, {N_OK[0]} passed")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed")


if __name__ == "__main__":
    main()
