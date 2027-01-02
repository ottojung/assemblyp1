#!/usr/bin/env python3
"""Finite checks for two-multirun-highp13-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp13.py [--mutate]

Checks:
  [A] Deterministic construction reproduces witness; parameters (h,L,p1,p2),
      high-period range, primitivity, dmin>0, no absent letter.
  [B] Low/high threshold boundary: J=0 at p_R(L), J=2 at p_high(L) with
      rr_analysis membership/clauses (gap,dom,r1,r2,r5,r6,gcd_nc).
  [C] WM lcm is admissible (lcm(p1,p2)=756 <= L), O-TWO-LCM not triggered;
      (h,f) not in row(M) (O-TWO-BAL not triggered); explicit winding-invariant
      weight v has D_v != 0.
  [D] WM(5) margin passes on this witness for explicit (v, L'=756): direct
      Vsp computation and conservative geometric Nbad bound both satisfy
      L' * Vsp <= D_v^2 * Vsig.
  [E] Local link targets of the note resolve.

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
BAD: list[tuple[str, str]] = []

LETTERS = "ACGT"


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# ---------------------------------------------------------------------------
# Deterministic witness (fixed seed/geometry)
# ---------------------------------------------------------------------------

def make_witness():
    # Distinct from highp4 (251,300), highp8 (257,353), highp9/11/12 (250,375):
    # admissible-lcm high-period pair (252,378), lcm=756 <= L=1000.
    rng1 = random.Random(50642)
    while True:
        P252 = VPR.rnd_word(rng1, 252)
        if VPR.is_prim(P252):
            break
    rng2 = random.Random(99991)
    while True:
        P378 = VPR.rnd_word(rng2, 378)
        if VPR.is_prim(P378):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1300)
    run252 = VPR.periodic(P252, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run378 = VPR.periodic(P378, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run252 + filler2 + run378 + filler3
    return S, P252, P378, L


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


# explicit winding-invariant weight v=(v0,vA,vC,vG,vT)
V_WEIGHT = (2, 3, -12, -15, 18)
LPRIME = 756  # lcm(252,378)


# ---------------------------------------------------------------------------
# [A] construction / parameters
# ---------------------------------------------------------------------------

def block_A(S, P252, P378, L):
    B = "A"
    h = len(S)
    ok(B, h == 5500, f"h == 5500 (got {h})")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P252) == 252 and VPR.is_prim(P252), "P252 primitive length 252")
    ok(B, len(P378) == 378 and VPR.is_prim(P378), "P378 primitive length 378")
    ok(B, VPR.is_prim(S), "S primitive")

    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < 252 <= pH, "p1=252 in high-period range")
    ok(B, pR < 378 <= pH, "p2=378 in high-period range")

    # planted run locations / lengths
    ok(B, S[1300:2400] == VPR.periodic(P252, 0, 1100), "P252 run at [1300,2400)")
    ok(B, S[2900:4000] == VPR.periodic(P378, 0, 1100), "P378 run at [2900,4000)")

    # no absent letter in run words / union covers alphabet
    n1 = Counter(P252)
    n2 = Counter(P378)
    ok(B, all(n1[b] > 0 for b in LETTERS), "P252 uses all 4 letters")
    ok(B, all(n2[b] > 0 for b in LETTERS), "P378 uses all 4 letters")
    ok(B, set(P252) | set(P378) == set(LETTERS), "union of run-word alphabets is full")
    fS = Counter(S)
    ok(B, all(fS[b] > 0 for b in LETTERS), "S uses all 4 letters")

    # exact letter counts (deterministic)
    ok(B, (n1['A'], n1['C'], n1['G'], n1['T']) == (77, 69, 55, 51), f"P252 counts {tuple(n1[b] for b in LETTERS)}")
    ok(B, (n2['A'], n2['C'], n2['G'], n2['T']) == (84, 89, 110, 95), f"P378 counts {tuple(n2[b] for b in LETTERS)}")
    ok(B, (fS['A'], fS['C'], fS['G'], fS['T']) == (1441, 1382, 1379, 1298), f"S counts {tuple(fS[b] for b in LETTERS)}")

    # dmin
    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 105, f"dmin == 105 (got {dmin}, shift={shift}, start={start})")
    ok(B, shift == 252, f"dmin witness shift == 252 (got {shift})")
    ok(B, start == 1240, f"dmin witness start == 1240 (got {start})")

    if MUT:
        ok(B, dmin == 106, "MUT: dmin")


# ---------------------------------------------------------------------------
# [B] low/high threshold boundary
# ---------------------------------------------------------------------------

def block_B(S, L):
    B = "B"
    h = len(S)
    k = VPR.kS(h, L)
    ok(B, k == 38, f"k_S(5500,1000) == 38 (got {k})")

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
    ok(B, periods == [252, 378], f"high-threshold class periods == [252,378] (got {periods})")

    Om = Fraction(high.get("Omega")).limit_denominator()
    Dp = high.get("Dp")
    Ptot = high.get("Ptot", high.get("P"))
    ok(B, Dp == 3372, f"Dp == 3372 (got {Dp})")
    ok(B, Ptot == 630, f"Ptot == 630 (got {Ptot})")
    ok(B, Om == Fraction(5315, 6744), f"Omega == 5315/6744 (got {high.get('Omega')})")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")

    if MUT:
        ok(B, high["J"] == 1, "MUT: J")


# ---------------------------------------------------------------------------
# [C] lcm admissible, not O-TWO-BAL, explicit D_v != 0
# ---------------------------------------------------------------------------

def block_C(S, P252, P378, L):
    B = "C"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P252)
    n2 = Counter(P378)
    p1, p2 = 252, 378

    # lcm is admissible (O-TWO-LCM does NOT apply)
    Lcm = lcm(p1, p2)
    ok(B, Lcm == 756, f"lcm(252,378) == 756 (got {Lcm})")
    ok(B, Lcm <= L, "lcm(252,378) <= L (admissible)")
    ok(B, LPRIME == Lcm, "chosen L'=lcm")
    ok(B, any(m % p1 == 0 and m % p2 == 0 and m <= L for m in range(1, L + 1)),
       "a common multiple exists in {1,..,L}")

    # row-space / O-TWO-BAL check: (h,f) not in row(M)
    row1 = [Fraction(p1), Fraction(n1['A']), Fraction(n1['C']), Fraction(n1['G']), Fraction(n1['T'])]
    row2 = [Fraction(p2), Fraction(n2['A']), Fraction(n2['C']), Fraction(n2['G']), Fraction(n2['T'])]
    hf = [Fraction(h), Fraction(f['A']), Fraction(f['C']), Fraction(f['G']), Fraction(f['T'])]
    det2 = row1[0] * row2[1] - row2[0] * row1[1]
    ok(B, det2 != 0, "2x2 minor nonzero")
    a = (hf[0] * row2[1] - row2[0] * hf[1]) / det2
    bcoef = (row1[0] * hf[1] - hf[0] * row1[1]) / det2
    combo = [a * row1[i] + bcoef * row2[i] for i in range(5)]
    ok(B, combo != hf, "(h,f) not in row(M) => not O-TWO-BAL")
    ok(B, combo[2] != hf[2], "row-space mismatch at C coordinate")

    # explicit winding-invariant weight with nonzero D_v
    v0, vA, vC, vG, vT = V_WEIGHT
    A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
    A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    ok(B, A1 == 0, f"A_{{v,1}} == 0 (got {A1})")
    ok(B, A2 == 0, f"A_{{v,2}} == 0 (got {A2})")
    ok(B, Dv == 1418, f"D_v == 1418 (got {Dv})")
    Vsig = (abs(vA) + abs(vC) + abs(vG) + abs(vT)) ** 2
    ok(B, Vsig == 2304, f"Vsig == 2304 (got {Vsig})")

    # WM(1) winding identity on random decompositions
    rng = random.Random(50613)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {bb: rng.randint(-5000, 5000) for bb in LETTERS}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {bb: Fall[bb] + n1[bb] * w1 + n2[bb] * w2 for bb in LETTERS}
        left = v0 * hh + vA * ff['A'] + vC * ff['C'] + vG * ff['G'] + vT * ff['T']
        Dv0 = v0 * C0 + vA * Fall['A'] + vC * Fall['C'] + vG * Fall['G'] + vT * Fall['T']
        right = Dv0 + A1 * w1 + A2 * w2
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    if MUT:
        ok(B, Dv == 0, "MUT: Dv")


# ---------------------------------------------------------------------------
# [D] WM(5) margin passes (certified subclass on this witness)
# ---------------------------------------------------------------------------

def block_D(S, P252, P378, L):
    B = "D"
    h = len(S)
    f = Counter(S)
    p1, p2 = 252, 378
    v0, vA, vC, vG, vT = V_WEIGHT
    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    Vsig = (abs(vA) + abs(vC) + abs(vG) + abs(vT)) ** 2
    Lprime = LPRIME
    ok(B, Lprime % p1 == 0 and Lprime % p2 == 0, "L' is common multiple")

    # direct Vsp computation (exact rational)
    wb = {'A': vA, 'C': vC, 'G': vG, 'T': vT}
    S2 = S + S
    warr = [wb[ch] for ch in S2]
    ps = [0] * (len(warr) + 1)
    for i, x in enumerate(warr):
        ps[i + 1] = ps[i] + x
    mean_Svs = Fraction(sum(wb[b] * f[b] for b in LETTERS), h)
    sum_sq = Fraction(0)
    for s in range(h):
        window_sum = ps[s + Lprime] - ps[s]
        dev = Fraction(window_sum, Lprime) - mean_Svs
        sum_sq += dev * dev
    Vsp = sum_sq / h
    ok(B, Vsp == Fraction(6241678921, 80041500000), f"Vsp exact value (got {Vsp})")

    lhs = Fraction(Lprime) * Vsp
    rhs = Fraction(Dv * Dv) * Fraction(Vsig)
    ok(B, lhs == Fraction(6241678921, 105875000), f"L'*Vsp exact (got {lhs})")
    ok(B, rhs == 4632708096, f"Dv^2*Vsig exact (got {rhs})")
    ok(B, lhs <= rhs, "WM(5) passes (direct Vsp)")

    # conservative geometric Nbad bound (planted maximal-block lower bound)
    good_per = 1100 - Lprime + 1
    ok(B, good_per == 345, f"good starts per planted block == 345 (got {good_per})")
    Nbad_geom_cons = h - good_per - good_per
    ok(B, Nbad_geom_cons == 4810, f"conservative Nbad_geom == 4810 (got {Nbad_geom_cons})")
    bound = Fraction(Dv * Dv, h * h) + Fraction(4 * Vsig * Nbad_geom_cons, h)
    lhs_bound = Fraction(Lprime) * bound
    ok(B, lhs_bound <= rhs, "WM(5) passes (conservative geometric Nbad bound)")

    # sanity: direct Vsp is much tighter than conservative bound
    ok(B, Vsp < bound, "direct Vsp tighter than conservative bound")

    if MUT:
        ok(B, lhs > rhs, "MUT: WM5")


# ---------------------------------------------------------------------------
# [E] local link targets resolve
# ---------------------------------------------------------------------------

def block_E():
    B = "E"
    root = os.path.dirname(HERE)  # docs
    targets = [
        "research/two-meter-506.md",
        "research/two-multirun-meter-cert-506.md",
        "research/two-weighted-multirun-meter-506.md",
        "research/two-weighted-multirun-meter-candidate-506.md",
        "research/xreprm-remaining-506.md",
        "research/medium-and-dominant-runs-506.md",
        "research/periodic-run-counts-506.md",
        "research/highp-witness-506.md",
        "research/balanced-highp-period-506.md",
        "research/two-multirun-highp2-506.md",
        "research/two-multirun-highp3-506.md",
        "research/two-multirun-highp4-506.md",
        "research/two-multirun-highp11-506.md",
        "research/two-multirun-highp12-506.md",
        "research/joint-input-linear-goal-506.md",
        "research/verify_506_two_multirun_highp13.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(root, t)), f"missing link target {t}")
    if MUT:
        ok(B, os.path.exists(os.path.join(root, "research/DOES_NOT_EXIST_506.md")), "MUT: missing")


def main() -> None:
    S, P252, P378, L = make_witness()
    block_A(S, P252, P378, L)
    block_B(S, L)
    block_C(S, P252, P378, L)
    block_D(S, P252, P378, L)
    block_E()
    if BAD:
        for b, msg in BAD:
            print(f"FAIL [{b}] {msg}")
        print(f"TOTAL {N_OK[0]} checks, {len(BAD)} failures")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed")


if __name__ == "__main__":
    main()
