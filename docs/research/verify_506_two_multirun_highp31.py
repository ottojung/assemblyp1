#!/usr/bin/env python3
"""Finite checks for two-multirun-highp31-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp31.py [--mutate]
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
import verify_506_periodic_run_counts as VPR
import verify_506_highp_witness as VHP

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

LETTERS = "ACGT"


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def make_witness():
    rng1 = random.Random(50630)
    while True:
        P286 = VPR.rnd_word(rng1, 286)
        if VPR.is_prim(P286):
            break
    rng2 = random.Random(100000)
    while True:
        P429 = VPR.rnd_word(rng2, 429)
        if VPR.is_prim(P429):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1300)
    run286 = VPR.periodic(P286, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run429 = VPR.periodic(P429, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run286 + filler2 + run429 + filler3
    return S, P286, P429, L


def lcm(a, b):
    return a * b // math.gcd(a, b)


BASIS = [
    (-212, 715, 143, 0, 0),
    (-461, 1573, 0, 286, 0),
    (599, -2717, 0, 0, 286),
]
V_WEIGHT = (0, -5, 5, -2, 2)
LPRIME = 858


def block_A(S, P286, P429, L):
    B = "A"
    h = len(S)
    ok(B, h == 5500, "h == 5500")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P286) == 286 and VPR.is_prim(P286), "P286 primitive length 286")
    ok(B, len(P429) == 429 and VPR.is_prim(P429), "P429 primitive length 429")
    ok(B, VPR.is_prim(S), "S primitive")
    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, "p_R(1000) == 249")
    ok(B, pH == 499, "p_high(1000) == 499")
    ok(B, pR < 286 <= pH, "p1=286 in high-period range")
    ok(B, pR < 429 <= pH, "p2=429 in high-period range")
    ok(B, S[1300:2400] == VPR.periodic(P286, 0, 1100), "P286 run at [1300,2400)")
    ok(B, S[2900:4000] == VPR.periodic(P429, 0, 1100), "P429 run at [2900,4000)")
    n1 = Counter(P286)
    n2 = Counter(P429)
    ok(B, all(n1[b] > 0 for b in LETTERS), "P286 uses all 4 letters")
    ok(B, all(n2[b] > 0 for b in LETTERS), "P429 uses all 4 letters")
    ok(B, set(P286) | set(P429) == set(LETTERS), "union alphabets full")
    fS = Counter(S)
    ok(B, all(fS[b] > 0 for b in LETTERS), "S uses all 4 letters")
    ok(B, (n1['A'], n1['C'], n1['G'], n1['T']) == (70, 74, 76, 66), "P286 counts")
    ok(B, (n2['A'], n2['C'], n2['G'], n2['T']) == (107, 101, 103, 118), "P429 counts")
    ok(B, (fS['A'], fS['C'], fS['G'], fS['T']) == (1399, 1370, 1375, 1356), "S counts")
    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 124, "dmin == 124")
    ok(B, shift == 286, "dmin shift == 286")
    ok(B, start == 1275, "dmin start == 1275")
    if MUT:
        ok(B, dmin == 121, "MUT: dmin")


def block_B(S, L):
    B = "B"
    h = len(S)
    k = VPR.kS(h, L)
    ok(B, k == 38, "k_S(5500,1000) == 38")
    low = VPR.rr_analysis(S, L, VPR.p_low(L), k, need_c506=False)
    high = VPR.rr_analysis(S, L, VPR.p_high(L), k, need_c506=False)
    ok(B, low["J"] == 0, "low-threshold J == 0")
    ok(B, low.get("member") is False, "low-threshold member False")
    ok(B, high["J"] == 2, "high-threshold J == 2")
    ok(B, high.get("member") is True, "high-threshold member True")
    ok(B, high.get("gap") is True, "high-threshold gap True")
    ok(B, high.get("dom") is True, "high-threshold dom True")
    ok(B, high.get("r1") is True, "high-threshold r1 True")
    ok(B, high.get("r2") is True, "high-threshold r2 True")
    ok(B, high.get("r5") is True, "high-threshold r5 True")
    ok(B, high.get("r6") is True, "high-threshold r6 True")
    ok(B, high.get("gcd_nc") == 1, "high-threshold gcd_nc == 1")
    classes = high.get("classes", {})
    periods = sorted(len(P) for P in classes.keys())
    ok(B, periods == [286, 429], "high-threshold class periods == [286,429]")
    Om = Fraction(high.get("Omega")).limit_denominator()
    Dp = high.get("Dp")
    Ptot = high.get("P")
    ok(B, Dp == 3373, "Dp == 3373")
    ok(B, Ptot == 715, "Ptot == 715")
    ok(B, Om == Fraction(2660, 3373), "Omega == 2660/3373")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")
    if MUT:
        ok(B, high["J"] == 1, "MUT: J")


def block_C(S, P286, P429, L):
    B = "C"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P286)
    n2 = Counter(P429)
    p1, p2 = 286, 429
    Lcm = lcm(p1, p2)
    ok(B, Lcm == 858, "lcm(286,429) == 858")
    ok(B, Lcm <= L, "lcm(286,429) <= L (admissible)")
    ok(B, LPRIME == Lcm, "chosen L'=lcm")
    ok(B, any(m % p1 == 0 and m % p2 == 0 and m <= L for m in range(1, L + 1)), "common multiple exists")
    ok(B, not any(m % p1 == 0 and m % p2 == 0 and m < Lcm for m in range(1, Lcm)), "no smaller common multiple")
    row1 = [Fraction(p1), Fraction(n1['A']), Fraction(n1['C']), Fraction(n1['G']), Fraction(n1['T'])]
    row2 = [Fraction(p2), Fraction(n2['A']), Fraction(n2['C']), Fraction(n2['G']), Fraction(n2['T'])]
    hf = [Fraction(h), Fraction(f['A']), Fraction(f['C']), Fraction(f['G']), Fraction(f['T'])]
    det2 = row1[0] * row2[1] - row2[0] * row1[1]
    ok(B, det2 == 572, "2x2 minor == 572")
    a = (hf[0] * row2[1] - row2[0] * hf[1]) / det2
    bcoef = (row1[0] * hf[1] - hf[0] * row1[1]) / det2
    combo = [a * row1[i] + bcoef * row2[i] for i in range(5)]
    ok(B, combo != hf, "(h,f) not in row(M) => not O-TWO-BAL")
    ok(B, combo[2] != hf[2], "row-space mismatch at C")
    ok(B, combo[3] != hf[3], "row-space mismatch at G")
    ok(B, combo[4] != hf[4], "row-space mismatch at T")
    for v in BASIS:
        v0, vA, vC, vG, vT = v
        A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
        A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
        Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
        ok(B, A1 == 0, "A_{v,1} == 0")
        ok(B, A2 == 0, "A_{v,2} == 0")
        ok(B, Dv != 0, "D_v != 0")
    v0, vA, vC, vG, vT = V_WEIGHT
    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    ok(B, Dv == -183, "D_v == -183")
    Vsig = (abs(vA) + abs(vC) + abs(vG) + abs(vT)) ** 2
    ok(B, Vsig == 196, "Vsig == 196")
    rng = random.Random(50630)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {bb: rng.randint(-5000, 5000) for bb in LETTERS}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {bb: Fall[bb] + n1[bb] * w1 + n2[bb] * w2 for bb in LETTERS}
        left = v0 * hh + vA * ff['A'] + vC * ff['C'] + vG * ff['G'] + vT * ff['T']
        Dv0 = v0 * C0 + vA * Fall['A'] + vC * Fall['C'] + vG * Fall['G'] + vT * Fall['T']
        A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
        A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
        right = Dv0 + A1 * w1 + A2 * w2
        ok(B, left == right, "WM(1) winding identity")
    if MUT:
        ok(B, Dv == 0, "MUT: Dv")


def wm5_metrics(S, p1, p2, P1, P2, Lprime, v):
    h = len(S)
    f = Counter(S)
    n1 = Counter(P1)
    n2 = Counter(P2)
    v0, vA, vC, vG, vT = v
    A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
    A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    Vsig = (abs(vA) + abs(vC) + abs(vG) + abs(vT)) ** 2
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
    lhs = Fraction(Lprime) * Vsp
    rhs = Fraction(Dv * Dv) * Fraction(Vsig)
    return dict(A1=A1, A2=A2, Dv=Dv, Vsig=Vsig, Vsp=Vsp, lhs=lhs, rhs=rhs)


def block_D(S, P286, P429, L):
    B = "D"
    h = len(S)
    p1, p2 = 286, 429
    Lprime = LPRIME
    ok(B, Lprime % p1 == 0 and Lprime % p2 == 0, "L' is common multiple")
    m = wm5_metrics(S, p1, p2, P286, P429, Lprime, V_WEIGHT)
    ok(B, m['A1'] == 0 and m['A2'] == 0, "named weight invariant")
    ok(B, m['Dv'] == -183, "Dv == -183")
    ok(B, m['Vsig'] == 196, "Vsig == 196")
    ok(B, m['Vsp'] == Fraction(795862097, 168704250000), "Vsp exact")
    ok(B, m['lhs'] == Fraction(795862097, 196625000), "L'*Vsp exact")
    ok(B, m['rhs'] == 6563844, "Dv^2*Vsig exact")
    ok(B, m['lhs'] <= m['rhs'], "WM(5) passes (direct Vsp)")
    good_per = 1100 - Lprime + 1
    ok(B, good_per == 243, "good starts per planted block == 243")
    Nbad_geom_cons = h - good_per - good_per
    ok(B, Nbad_geom_cons == 5014, "conservative Nbad_geom == 5014")
    bound = Fraction(m['Dv'] * m['Dv'], h * h) + Fraction(4 * m['Vsig'] * Nbad_geom_cons, h)
    lhs_bound = Fraction(Lprime) * bound
    ok(B, lhs_bound == Fraction(843195658071, 1375000), "geometric lhs exact")
    ok(B, lhs_bound <= m['rhs'], "WM(5) passes (conservative geometric Nbad bound)")
    ok(B, m['Vsp'] < bound, "direct Vsp tighter than conservative bound")
    for v in BASIS:
        mv = wm5_metrics(S, p1, p2, P286, P429, Lprime, v)
        ok(B, mv['A1'] == 0 and mv['A2'] == 0, "nullspace vector invariant")
        ok(B, mv['Dv'] != 0, "nullspace vector Dv!=0")
        ok(B, Fraction(Lprime) * mv['Vsp'] <= Fraction(mv['Dv'] * mv['Dv']) * Fraction(mv['Vsig']), "WM(5) passes for nullspace vector")
    if MUT:
        ok(B, m['lhs'] > m['rhs'], "MUT: WM5")


def block_E():
    B = "E"
    targets = [
        "docs/research/two-multirun-highp31-506.md",
        "docs/research/verify_506_two_multirun_highp31.py",
        "docs/research/two-multirun-highp30-506.md",
        "docs/research/verify_506_two_multirun_highp30.py",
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
        "docs/research/two-multirun-highp3-506.md",
        "docs/research/two-multirun-highp4-506.md",
        "docs/research/two-multirun-highp9-506.md",
        "docs/research/two-multirun-highp29-506.md",
        "docs/research/two-multirun-highp30-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/verify_506_periodic_run_counts.py",
        "docs/research/verify_506_highp_witness.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(HERE, "..", "..", t)), "missing target: " + t)


def main():
    S, P286, P429, L = make_witness()
    block_A(S, P286, P429, L)
    block_B(S, L)
    block_C(S, P286, P429, L)
    block_D(S, P286, P429, L)
    block_E()
    if BAD:
        for b, what in BAD:
            print("[" + b + "] FAIL: " + what)
        print("verify_506_two_multirun_highp31: " + str(len(BAD)) + " failures / " + str(N_OK[0]) + " checks")
        return 1
    print("verify_506_two_multirun_highp31: PASS (" + str(N_OK[0]) + " checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
