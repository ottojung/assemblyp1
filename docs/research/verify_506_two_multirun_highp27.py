#!/usr/bin/env python3
"""Finite checks for two-multirun-highp27-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp27.py [--mutate]

Checks:
  [A] Deterministic construction reproduces witness; parameters (h,L,p1,p2),
      high-period range, primitivity, dmin>0, no absent letter.
  [B] Low/high threshold boundary: J=0 at p_R(L), J=2 at p_high(L) with
      rr_analysis membership/clauses (gap,dom,r1,r2,r5,r6,gcd_nc).
  [C] WM lcm is admissible (lcm(p1,p2)=834 <= L=1000), O-TWO-LCM not
      triggered; (h,f) not in row(M) (O-TWO-BAL not triggered); explicit
      winding-invariant basis weights have D_v != 0 and WM(1) identity holds.
  [D] WM(5) margin passes on this witness for explicit (v, L'=834): direct
      Vsp computation and conservative geometric Nbad bound both satisfy
      L' * Vsp <= D_v^2 * Vsig. All three integer nullspace-basis weights pass.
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
    # Distinct from highp11-25: admissible-lcm high-period pair (278,417),
    # lcm=834 <= L=1000 (2:3 ratio, k=138, not previously certified).
    rng1 = random.Random(50626)
    while True:
        P278 = VPR.rnd_word(rng1, 278)
        if VPR.is_prim(P278):
            break
    rng2 = random.Random(99998)
    while True:
        P417 = VPR.rnd_word(rng2, 417)
        if VPR.is_prim(P417):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1300)
    run278 = VPR.periodic(P278, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run417 = VPR.periodic(P417, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run278 + filler2 + run417 + filler3
    return S, P278, P417, L


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


# explicit integer nullspace basis for A_{v,1}=A_{v,2}=0 (rows (p,nA,nC,nG,nT))
# computed from the deterministic witness (see block_C)
BASIS = [
    (-96, 139, 278, 0, 0),
    (-1662, 5699, 0, 278, 0),
    (740, -2780, 0, 0, 139),
]
# named explicit weight used in note text
V_WEIGHT = (740, -2780, 0, 0, 139)
LPRIME = 834  # lcm(278,417)


# ---------------------------------------------------------------------------
# [A] construction / parameters
# ---------------------------------------------------------------------------

def block_A(S, P278, P417, L):
    B = "A"
    h = len(S)
    ok(B, h == 5500, f"h == 5500 (got {h})")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P278) == 278 and VPR.is_prim(P278), "P278 primitive length 278")
    ok(B, len(P417) == 417 and VPR.is_prim(P417), "P417 primitive length 417")
    ok(B, VPR.is_prim(S), "S primitive")

    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < 278 <= pH, "p1=278 in high-period range")
    ok(B, pR < 417 <= pH, "p2=417 in high-period range")

    # planted run locations / lengths
    ok(B, S[1300:2400] == VPR.periodic(P278, 0, 1100), "P278 run at [1300,2400)")
    ok(B, S[2900:4000] == VPR.periodic(P417, 0, 1100), "P417 run at [2900,4000)")

    # no absent letter in run words / union covers alphabet
    n1 = Counter(P278)
    n2 = Counter(P417)
    ok(B, all(n1[b] > 0 for b in LETTERS), "P278 uses all 4 letters")
    ok(B, all(n2[b] > 0 for b in LETTERS), "P417 uses all 4 letters")
    ok(B, set(P278) | set(P417) == set(LETTERS), "union of run-word alphabets is full")
    fS = Counter(S)
    ok(B, all(fS[b] > 0 for b in LETTERS), "S uses all 4 letters")

    # exact letter counts (deterministic)
    ok(B, (n1['A'], n1['C'], n1['G'], n1['T']) == (78, 57, 63, 80), f"P278 counts {tuple(n1[b] for b in LETTERS)}")
    ok(B, (n2['A'], n2['C'], n2['G'], n2['T']) == (116, 86, 115, 100), f"P417 counts {tuple(n2[b] for b in LETTERS)}")
    ok(B, (fS['A'], fS['C'], fS['G'], fS['T']) == (1476, 1285, 1369, 1370), f"S counts {tuple(fS[b] for b in LETTERS)}")

    # dmin
    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 130, f"dmin == 130 (got {dmin}, shift={shift}, start={start})")
    ok(B, shift == 278, f"dmin witness shift == 278 (got {shift})")
    ok(B, start == 1161, f"dmin witness start == 1161 (got {start})")

    if MUT:
        ok(B, dmin == 121, "MUT: dmin")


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
    ok(B, periods == [278, 417], f"high-threshold class periods == [278,417] (got {periods})")

    Om = Fraction(high.get("Omega")).limit_denominator()
    Dp = high.get("Dp")
    Ptot = high.get("Ptot", high.get("P"))
    ok(B, Dp == 3374, f"Dp == 3374 (got {Dp})")
    ok(B, Ptot == 695, f"Ptot == 695 (got {Ptot})")
    ok(B, Om == Fraction(5315, 6748), f"Omega == 5315/6748 (got {high.get('Omega')})")
    ok(B, Om + Fraction(Ptot, 2 * Dp) <= 23, "dominance condition holds")

    if MUT:
        ok(B, high["J"] == 1, "MUT: J")


# ---------------------------------------------------------------------------
# [C] lcm admissible, not O-TWO-BAL, explicit D_v != 0
# ---------------------------------------------------------------------------

def block_C(S, P278, P417, L):
    B = "C"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P278)
    n2 = Counter(P417)
    p1, p2 = 278, 417

    # lcm is admissible (O-TWO-LCM does NOT apply)
    Lcm = lcm(p1, p2)
    ok(B, Lcm == 834, f"lcm(278,417) == 834 (got {Lcm})")
    ok(B, Lcm <= L, "lcm(278,417) <= L (admissible)")
    ok(B, LPRIME == Lcm, "chosen L'=lcm")
    ok(B, any(m % p1 == 0 and m % p2 == 0 and m <= L for m in range(1, L + 1)),
       "a common multiple exists in {1,..,L}")
    ok(B, not any(m % p1 == 0 and m % p2 == 0 and m < Lcm for m in range(1, Lcm)),
       "no smaller common multiple below lcm")

    # row-space / O-TWO-BAL check: (h,f) not in row(M)
    row1 = [Fraction(p1), Fraction(n1['A']), Fraction(n1['C']), Fraction(n1['G']), Fraction(n1['T'])]
    row2 = [Fraction(p2), Fraction(n2['A']), Fraction(n2['C']), Fraction(n2['G']), Fraction(n2['T'])]
    hf = [Fraction(h), Fraction(f['A']), Fraction(f['C']), Fraction(f['G']), Fraction(f['T'])]
    det2 = row1[0] * row2[1] - row2[0] * row1[1]
    ok(B, det2 == -278, f"2x2 minor == -278 (got {det2})")
    a = (hf[0] * row2[1] - row2[0] * hf[1]) / det2
    bcoef = (row1[0] * hf[1] - hf[0] * row1[1]) / det2
    combo = [a * row1[i] + bcoef * row2[i] for i in range(5)]
    ok(B, combo != hf, "(h,f) not in row(M) => not O-TWO-BAL")
    ok(B, combo[2] != hf[2], "row-space mismatch at C coordinate")
    ok(B, combo[3] != hf[3], "row-space mismatch at G coordinate")
    ok(B, combo[4] != hf[4], "row-space mismatch at T coordinate")

    # explicit winding-invariant basis weights all nonzero D_v
    for v in BASIS:
        v0, vA, vC, vG, vT = v
        A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
        A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
        Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
        ok(B, A1 == 0, f"A_{{v,1}} == 0 for {v} (got {A1})")
        ok(B, A2 == 0, f"A_{{v,2}} == 0 for {v} (got {A2})")
        ok(B, Dv != 0, f"D_v != 0 for {v}")

    # named weight values
    v0, vA, vC, vG, vT = V_WEIGHT
    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    ok(B, Dv == 157150, f"D_v == 157150 (got {Dv})")
    Vsig = (abs(vA) + abs(vC) + abs(vG) + abs(vT)) ** 2
    ok(B, Vsig == 8520561, f"Vsig == 8520561 (got {Vsig})")

    # WM(1) winding identity on random decompositions
    rng = random.Random(50626)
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
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    if MUT:
        ok(B, Dv == 0, "MUT: Dv")


# ---------------------------------------------------------------------------
# [D] WM(5) margin passes (certified subclass on this witness)
# ---------------------------------------------------------------------------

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


def block_D(S, P278, P417, L):
    B = "D"
    h = len(S)
    p1, p2 = 278, 417
    Lprime = LPRIME
    ok(B, Lprime % p1 == 0 and Lprime % p2 == 0, "L' is common multiple")

    # named weight: direct Vsp and geometric bound
    m = wm5_metrics(S, p1, p2, P278, P417, Lprime, V_WEIGHT)
    ok(B, m['A1'] == 0 and m['A2'] == 0, "named weight invariant")
    ok(B, m['Dv'] == 157150, f"Dv == 157150 (got {m['Dv']})")
    ok(B, m['Vsig'] == 8520561, f"Vsig == 8520561 (got {m['Vsig']})")
    ok(B, m['Vsp'] == Fraction(37824957, 30250), f"Vsp exact (got {m['Vsp']})")
    ok(B, m['lhs'] == Fraction(15773007069, 15125), f"L'*Vsp exact (got {m['lhs']})")
    ok(B, m['rhs'] == 210424818224722500, f"Dv^2*Vsig exact (got {m['rhs']})")
    ok(B, m['lhs'] <= m['rhs'], "WM(5) passes (direct Vsp) for named weight")

    good_per = 1100 - Lprime + 1
    ok(B, good_per == 267, f"good starts per planted block == 267 (got {good_per})")
    Nbad_geom_cons = h - good_per - good_per
    ok(B, Nbad_geom_cons == 4966, f"conservative Nbad_geom == 4966 (got {Nbad_geom_cons})")
    bound = Fraction(m['Dv'] * m['Dv'], h * h) + Fraction(4 * m['Vsig'] * Nbad_geom_cons, h)
    lhs_bound = Fraction(Lprime) * bound
    ok(B, lhs_bound == Fraction(776381464096413, 30250), f"geometric lhs exact (got {lhs_bound})")
    ok(B, lhs_bound <= m['rhs'], "WM(5) passes (conservative geometric Nbad bound)")
    ok(B, m['Vsp'] < bound, "direct Vsp tighter than conservative bound")

    # all three basis weights pass WM(5)
    for v in BASIS:
        mv = wm5_metrics(S, p1, p2, P278, P417, Lprime, v)
        ok(B, mv['A1'] == 0 and mv['A2'] == 0, f"basis weight invariant {v}")
        ok(B, mv['Dv'] != 0, f"basis weight Dv!=0 {v}")
        ok(B, Fraction(Lprime) * mv['Vsp'] <= Fraction(mv['Dv'] * mv['Dv']) * Fraction(mv['Vsig']),
           f"WM(5) passes for basis weight {v}")

    if MUT:
        ok(B, m['lhs'] > m['rhs'], "MUT: WM5")


# ---------------------------------------------------------------------------
# [E] link targets
# ---------------------------------------------------------------------------

def block_E():
    B = "E"
    targets = [
        "docs/research/two-multirun-highp27-506.md",
        "docs/research/verify_506_two_multirun_highp27.py",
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
        "docs/research/two-multirun-highp25-506.md",
        "docs/research/two-multirun-highp26-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/verify_506_periodic_run_counts.py",
        "docs/research/verify_506_highp_witness.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(HERE, "..", "..", t)), f"missing target: {t}")


def main() -> int:
    S, P278, P417, L = make_witness()
    block_A(S, P278, P417, L)
    block_B(S, L)
    block_C(S, P278, P417, L)
    block_D(S, P278, P417, L)
    block_E()
    if BAD:
        for b, what in BAD:
            print(f"[{b}] FAIL: {what}")
        print(f"verify_506_two_multirun_highp27: {len(BAD)} failures / {N_OK[0]} checks")
        return 1
    print(f"verify_506_two_multirun_highp27: PASS ({N_OK[0]} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
