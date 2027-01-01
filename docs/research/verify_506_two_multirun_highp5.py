#!/usr/bin/env python3
"""Finite checks for two-multirun-highp5-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp5.py [--mutate]

Checks:
  [A] Deterministic construction: parameters, primitivity, high-period range,
      dmin>0, no absent letter, planted runs, maximal blocks, rr_analysis
      low (J=0) / high (J=2) boundary.
  [B] WM: explicit winding-invariant weight v with A_{v,j}=0, D_v != 0,
      WM(1) identity on random decompositions, lcm admissibility (L'<=L),
      WM(5) margin on the realized layout (Nbad/Vsp).
  [C] Fragmentation obstruction: same letter counts, larger Nbad, determination
      failure for letter-count data.
  [D] Local link targets resolve.

No closure claim, no milestone claim, no Lean claim.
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


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


# ---------------------------------------------------------------------------
# Deterministic witness
# ---------------------------------------------------------------------------

def make_witness():
    rng = random.Random(50642)
    while True:
        P1 = VPR.rnd_word(rng, 300)
        if VPR.is_prim(P1):
            break
    rng2 = random.Random(99991)
    while True:
        P2 = VPR.rnd_word(rng2, 450)
        if VPR.is_prim(P2):
            break
    L = 1000
    filler1 = VPR.rnd_word(random.Random(12345), 1400)
    run1 = VPR.periodic(P1, 0, 1100)
    filler2 = VPR.rnd_word(random.Random(23456), 500)
    run2 = VPR.periodic(P2, 0, 1100)
    filler3 = VPR.rnd_word(random.Random(34567), 1500)
    S = filler1 + run1 + filler2 + run2 + filler3
    blocks = []
    for (a0, b0, P) in [(1400, 2500, P1), (3000, 4100, P2)]:
        left = a0
        while left - 1 >= 0 and S[left - 1] == P[(left - 1 - a0) % len(P)]:
            left -= 1
        right = b0
        while right < len(S) and S[right] == P[(right - a0) % len(P)]:
            right += 1
        blocks.append((left, right))
    return S, P1, P2, L, blocks


def maximal_blocks_for_fragment(Sf, P1, P2):
    blocks = []
    # left segment of run1
    a, b = 1400, 1900
    left = a
    while left - 1 >= 0 and Sf[left - 1] == P1[(left - 1 - 1400) % len(P1)]:
        left -= 1
    right = b
    while right < len(Sf) and Sf[right] == P1[(right - 1400) % len(P1)]:
        right += 1
    if right - left >= 1:
        blocks.append((left, right))
    # right segment of run1
    a, b = 1901, 2500
    left = a
    while left - 1 >= 0 and Sf[left - 1] == P1[(left - 1 - 1400) % len(P1)]:
        left -= 1
    right = b
    while right < len(Sf) and Sf[right] == P1[(right - 1400) % len(P1)]:
        right += 1
    if right - left >= 1:
        blocks.append((left, right))
    # run2 block
    a0, b0 = 3000, 4100
    left = a0
    while left - 1 >= 0 and Sf[left - 1] == P2[(left - 1 - a0) % len(P2)]:
        left -= 1
    right = b0
    while right < len(Sf) and Sf[right] == P2[(right - a0) % len(P2)]:
        right += 1
    blocks.append((left, right))
    return blocks


def nbad_of(S, blocks, Lp):
    h = len(S)
    bid = [-1] * h
    for i, (a, b) in enumerate(blocks, start=1):
        for pos in range(a, b):
            if 0 <= pos < h:
                bid[pos] = i
    good = 0
    for s in range(h):
        first = None
        okw = True
        for c in range(Lp):
            pos = (s + c) % h
            bb = bid[pos]
            if bb < 0:
                okw = False
                break
            if first is None:
                first = bb
            elif bb != first:
                okw = False
                break
        if okw:
            good += 1
    return h - good


def vsp_of(S, v, Lp):
    h = len(S)
    LETTERS = "ACGT"
    f = Counter(S)
    mean = sum(v[i + 1] * f[LETTERS[i]] for i in range(4)) / h
    sq = 0.0
    for s in range(h):
        tot = 0
        for c in range(Lp):
            pos = (s + c) % h
            tot += v[LETTERS.index(S[pos]) + 1]
        ss = tot / Lp
        sq += (ss - mean) ** 2
    return sq / h


# ---------------------------------------------------------------------------
# [A] construction
# ---------------------------------------------------------------------------
def block_A(S, P1, P2, L, blocks):
    B = "A"
    h = len(S)
    ok(B, h == 5600, f"h == 5600 (got {h})")
    ok(B, L == 1000, "L == 1000")
    ok(B, len(P1) == 300 and VPR.is_prim(P1), "P1 primitive length 300")
    ok(B, len(P2) == 450 and VPR.is_prim(P2), "P2 primitive length 450")
    ok(B, VPR.is_prim(S), "S primitive")

    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 249, f"p_R(1000) == 249 (got {pR})")
    ok(B, pH == 499, f"p_high(1000) == 499 (got {pH})")
    ok(B, pR < len(P1) <= pH, "p1=300 in high-period range")
    ok(B, pR < len(P2) <= pH, "p2=450 in high-period range")

    ok(B, S[1400:2500] == VPR.periodic(P1, 0, 1100), "P1 run at [1400,2500)")
    ok(B, S[3000:4100] == VPR.periodic(P2, 0, 1100), "P2 run at [3000,4100)")

    n1 = Counter(P1)
    n2 = Counter(P2)
    fS = Counter(S)
    ok(B, set(P1) | set(P2) == set(LETTERS), "union of run-word alphabets is full")
    ok(B, all(fS[b] > 0 for b in LETTERS), "S uses all 4 letters")

    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin == 153, f"dmin == 153 (got {dmin}, shift={shift}, start={start})")
    ok(B, shift == 300, f"dmin witness shift == 300 (got {shift})")

    ok(B, blocks == [(1400, 2500), (3000, 4103)],
        f"maximal blocks == [(1400,2500),(3000,4103)] (got {blocks})")

    k = VPR.kS(h, L)
    ok(B, k == 38, f"k_S(5600,1000) == 38 (got {k})")
    low = VPR.rr_analysis(S, L, VPR.p_low(L), k, need_c506=False)
    high = VPR.rr_analysis(S, L, VPR.p_high(L), k, need_c506=False)
    ok(B, low.get("J") == 0, f"low-threshold J == 0 (got {low.get('J')})")
    ok(B, low.get("member") is False, "low-threshold member False")
    ok(B, high.get("J") == 2, f"high-threshold J == 2 (got {high.get('J')})")
    ok(B, high.get("member") is True, "high-threshold member True")
    ok(B, high.get("gap") is True, "high-threshold gap True")
    ok(B, high.get("dom") is True, "high-threshold dom True")
    ok(B, high.get("r1") is True and high.get("r2") is True, "high-threshold r1/r2 True")
    ok(B, high.get("r5") is True and high.get("r6") is True, "high-threshold r5/r6 True")
    ok(B, high.get("gcd_nc") == 1, "high-threshold gcd_nc == 1")
    classes = high.get("classes", {})
    periods = sorted(len(P) for P in classes.keys()) if classes else []
    ok(B, periods == [300, 450], f"high-threshold class periods == [300,450] (got {periods})")

    if MUT:
        ok(B, dmin == 154, "MUT: dmin")


# ---------------------------------------------------------------------------
# [B] WM identity + lcm admissibility + margin
# ---------------------------------------------------------------------------
def block_B(S, P1, P2, L, blocks):
    B = "B"
    h = len(S)
    f = Counter(S)
    n1 = Counter(P1)
    n2 = Counter(P2)
    p1, p2 = len(P1), len(P2)

    v = (0, -51, 75, -49, 29)
    v0, vA, vC, vG, vT = v
    A1 = v0 * p1 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
    A2 = v0 * p2 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
    ok(B, A1 == 0, f"A_{{v,1}} == 0 (got {A1})")
    ok(B, A2 == 0, f"A_{{v,2}} == 0 (got {A2})")

    Dv = v0 * h + vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']
    ok(B, Dv == 332, f"D_v == 332 (got {Dv})")

    rng = random.Random(5064)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {b: rng.randint(-5000, 5000) for b in LETTERS}
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        hh = C0 + p1 * w1 + p2 * w2
        ff = {b: Fall[b] + n1[b] * w1 + n2[b] * w2 for b in LETTERS}
        left = v0 * hh + sum(v[i + 1] * ff[LETTERS[i]] for i in range(4))
        Dv0 = v0 * C0 + sum(v[i + 1] * Fall[LETTERS[i]] for i in range(4))
        right = Dv0 + A1 * w1 + A2 * w2
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    Lcm = lcm(p1, p2)
    ok(B, Lcm == 900, f"lcm(300,450) == 900 (got {Lcm})")
    ok(B, Lcm <= L, "lcm(300,450) <= L so common multiple L' admissible")
    Lp = Lcm
    ok(B, any(m % p1 == 0 and m % p2 == 0 for m in range(1, L + 1)),
       "common multiple exists in {1,..,L}")

    Nbad = nbad_of(S, blocks, Lp)
    ok(B, Nbad == 5195, f"Nbad(realized) == 5195 (got {Nbad})")
    Vsp = vsp_of(S, v, Lp)
    Vsig = (sum(abs(v[i + 1]) for i in range(4))) ** 2
    ok(B, Vsig == 41616, f"Vsig == 41616 (got {Vsig})")
    margin_lhs = Lp * Vsp
    margin_rhs = Dv * Dv * Vsig
    ok(B, margin_lhs <= margin_rhs + 1e-6,
       f"WM(5) margin holds (lhs={margin_lhs:.3f} <= rhs={margin_rhs})")

    if MUT:
        ok(B, Nbad == 5196, "MUT: Nbad")


# ---------------------------------------------------------------------------
# [C] fragmentation obstruction
# ---------------------------------------------------------------------------
def block_C(S, P1, P2, L, blocks):
    B = "C"
    h = len(S)
    Lp = 900
    v = (0, -51, 75, -49, 29)
    f_orig = Counter(S)

    Ls = list(S)
    Ls[1900], Ls[0] = Ls[0], Ls[1900]
    Sf = "".join(Ls)
    ok(B, Counter(Sf) == f_orig, "fragmentation preserves letter counts")

    frag_blocks = maximal_blocks_for_fragment(Sf, P1, P2)
    Nbad_frag = nbad_of(Sf, frag_blocks, Lp)
    Nbad_orig = nbad_of(S, blocks, Lp)
    ok(B, Nbad_frag > Nbad_orig,
       f"fragmentation increases Nbad ({Nbad_orig} -> {Nbad_frag})")
    ok(B, Nbad_frag == 5396, f"Nbad(fragmented) == 5396 (got {Nbad_frag})")

    Vsp_frag = vsp_of(Sf, v, Lp)
    Dv = 332
    Vsig = 41616
    ok(B, Lp * Vsp_frag <= Dv * Dv * Vsig + 1e-6,
       "margin still holds on fragmented layout")

    ok(B, Nbad_frag != Nbad_orig, "same counts but different Nbad (determination failure)")

    if MUT:
        ok(B, Nbad_frag == Nbad_orig, "MUT: Nbad frag")


# ---------------------------------------------------------------------------
# [D] local links
# ---------------------------------------------------------------------------
def block_D():
    B = "D"
    root = os.path.dirname(HERE)  # docs
    targets = [
        "research/two-meter-506.md",
        "research/two-multirun-meter-cert-506.md",
        "research/two-weighted-multirun-meter-candidate-506.md",
        "research/xreprm-remaining-506.md",
        "research/medium-and-dominant-runs-506.md",
        "research/periodic-run-counts-506.md",
        "research/highp-witness-506.md",
        "research/joint-input-linear-goal-506.md",
        "research/verify_506_two_multirun_highp5.py",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(root, t)), f"missing link target {t}")
    if MUT:
        ok(B, os.path.exists(os.path.join(root, "research/DOES_NOT_EXIST_506.md")), "MUT: missing")


def main() -> None:
    S, P1, P2, L, blocks = make_witness()
    block_A(S, P1, P2, L, blocks)
    block_B(S, P1, P2, L, blocks)
    block_C(S, P1, P2, L, blocks)
    block_D()

    if BAD:
        for blk, what in BAD:
            print(f"FAIL [{blk}] {what}", file=sys.stderr)
        print(f"{len(BAD)} failure(s); {N_OK[0]} checks passed", file=sys.stderr)
        raise SystemExit(1)
    print(f"OK: {N_OK[0]} checks passed")


if __name__ == "__main__":
    raise SystemExit(main())
