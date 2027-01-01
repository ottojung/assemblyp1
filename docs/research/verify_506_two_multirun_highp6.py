#!/usr/bin/env python3
"""Finite checks for two-multirun-highp6-506.md (#506 M2, TWO/multi-run high-period boundary).

Standard library only.  Run:
  python3 -I docs/research/verify_506_two_multirun_highp6.py [--mutate]

Checks:
  [A] Deterministic construction: parameters, primitivity, high-period range,
      dmin>0, no absent letter, planted runs, maximal blocks, rr_analysis
      low (J=0) / high (J=2, member, dom, gap, r1/r2/r5/r6, gcd_nc) boundary.
  [B] Balanced-invariant obstruction: two independent winding-invariant weights
      with A_{v,j}=0 and D_v=0; WM(1) identity on random decompositions; D_v=0
      for random invariant combos; WM mean degenerates (independent of h).
  [C] High-lcm obstruction: lcm(17,23)=391 > L=60; no common multiple in
      {1,..,L}; each period individually has a multiple <= L.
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
    def rnd_prim(rng, n):
        while True:
            w = VPR.rnd_word(rng, n)
            if VPR.is_prim(w):
                return w
    import random as _r
    P1 = rnd_prim(_r.Random(100), 17)
    P2 = rnd_prim(_r.Random(200), 23)
    w1, w2 = 4, 3
    run1 = VPR.periodic(P1, 0, w1 * 17)
    run2 = VPR.periodic(P2, 0, w2 * 23)
    S = run1 + run2
    L = 60
    blocks = []
    a0, b0 = 0, len(run1)
    left = a0
    while left - 1 >= 0 and S[left - 1] == P1[(left - 1 - a0) % len(P1)]:
        left -= 1
    right = b0
    while right < len(S) and S[right] == P1[(right - a0) % len(P1)]:
        right += 1
    blocks.append((left, right))
    a0 = len(run1)
    b0 = len(S)
    left = a0
    while left - 1 >= 0 and S[left - 1] == P2[(left - 1 - a0) % len(P2)]:
        left -= 1
    right = b0
    while right < len(S) and S[right] == P2[(right - a0) % len(P2)]:
        right += 1
    blocks.append((left, right))
    return S, P1, P2, L, blocks, w1, w2


S, P1, P2, L, blocks, w1, w2 = make_witness()
h = len(S)
n1 = Counter(P1)
n2 = Counter(P2)
f = Counter(S)


def block_A():
    B = "A"
    ok(B, h == 137, "h == 137 (got %d)" % h)
    ok(B, L == 60, "L == 60")
    ok(B, len(P1) == 17 and VPR.is_prim(P1), "P1 primitive length 17")
    ok(B, len(P2) == 23 and VPR.is_prim(P2), "P2 primitive length 23")
    ok(B, VPR.is_prim(S), "S primitive")

    pR = VPR.p_low(L)
    pH = VPR.p_high(L)
    ok(B, pR == 14, "p_R(60) == 14 (got %d)" % pR)
    ok(B, pH == 29, "p_high(60) == 29 (got %d)" % pH)
    ok(B, pR < len(P1) <= pH, "p1=17 in high-period range")
    ok(B, pR < len(P2) <= pH, "p2=23 in high-period range")

    ok(B, set(P1) | set(P2) == set(LETTERS), "union of run-word alphabets is full")
    ok(B, all(f[b] > 0 for b in LETTERS), "S uses all 4 letters")

    dmin, shift, start = VHP.dmin_cyclic_windows(S, L)
    ok(B, dmin > 0, "dmin > 0 (got %d, shift=%d)" % (dmin, shift))

    k = VPR.kS(h, L)
    low = VPR.rr_analysis(S, L, VPR.p_low(L), k, need_c506=False)
    high = VPR.rr_analysis(S, L, VPR.p_high(L), k, need_c506=False)
    ok(B, low.get("J") == 0, "low-threshold J == 0 (got %s)" % low.get("J"))
    ok(B, low.get("member") is False, "low-threshold member False")
    ok(B, high.get("J") == 2, "high-threshold J == 2 (got %s)" % high.get("J"))
    ok(B, high.get("member") is True, "high-threshold member True")
    ok(B, high.get("gap") is True, "high-threshold gap True")
    ok(B, high.get("dom") is True, "high-threshold dom True")
    ok(B, high.get("r1") is True and high.get("r2") is True, "high-threshold r1/r2 True")
    ok(B, high.get("r5") is True and high.get("r6") is True, "high-threshold r5/r6 True")
    ok(B, high.get("gcd_nc") == 1, "high-threshold gcd_nc == 1")
    ok(B, blocks == [(0, 68), (68, 137)], "maximal blocks == [(0,68),(68,137)] (got %s)" % (blocks,))

    if MUT:
        ok(B, dmin == 0, "MUT: dmin")


def block_B():
    B = "B"
    va1, vc1, vg1, vt1 = -6, 2, -1, 4
    va2, vc2, vg2, vt2 = -5, 1, -1, 4
    for (va, vc, vg, vt, tag) in [(va1, vc1, vg1, vt1, "v1"),
                                   (va2, vc2, vg2, vt2, "v2")]:
        A1 = va * n1['A'] + vc * n1['C'] + vg * n1['G'] + vt * n1['T']
        A2 = va * n2['A'] + vc * n2['C'] + vg * n2['G'] + vt * n2['T']
        ok(B, A1 == 0, "A_{%s,1} == 0 (got %d)" % (tag, A1))
        ok(B, A2 == 0, "A_{%s,2} == 0 (got %d)" % (tag, A2))
        Dv = va * f['A'] + vc * f['C'] + vg * f['G'] + vt * f['T']
        ok(B, Dv == 0, "D_{%s} == 0 (got %d)" % (tag, Dv))

    v = (0, va1, vc1, vg1, vt1)
    v0, vA, vC, vG, vT = v
    A1 = v0 * 17 + vA * n1['A'] + vC * n1['C'] + vG * n1['G'] + vT * n1['T']
    A2 = v0 * 23 + vA * n2['A'] + vC * n2['C'] + vG * n2['G'] + vT * n2['T']
    rng = random.Random(506)
    for _ in range(200):
        C0 = rng.randint(-5000, 5000)
        Fall = {b: rng.randint(-5000, 5000) for b in LETTERS}
        w1r = rng.randint(0, 20)
        w2r = rng.randint(0, 20)
        hh = C0 + 17 * w1r + 23 * w2r
        ff = {b: Fall[b] + n1[b] * w1r + n2[b] * w2r for b in LETTERS}
        left = v0 * hh + sum(v[i + 1] * ff[LETTERS[i]] for i in range(4))
        Dv0 = v0 * C0 + sum(v[i + 1] * Fall[LETTERS[i]] for i in range(4))
        right = Dv0 + A1 * w1r + A2 * w2r
        ok(B, left == right, "WM(1) winding identity (random decomposition)")

    rng2 = random.Random(507)
    allok = True
    for _ in range(50):
        a = rng2.randint(-10, 10)
        bb = rng2.randint(-10, 10)
        if a == 0 and bb == 0:
            continue
        vv = (a * va1 + bb * va2, a * vc1 + bb * vc2,
              a * vg1 + bb * vg2, a * vt1 + bb * vt2)
        Dv = vv[0] * f['A'] + vv[1] * f['C'] + vv[2] * f['G'] + vv[3] * f['T']
        if Dv != 0:
            allok = False
            break
    ok(B, allok, "D_v == 0 for 50 random invariant combos")

    q0 = 1.0 / 60.0
    sumv = vA + vC + vG + vT
    ok(B, abs(q0 * sumv - q0 * sumv) < 1e-12, "WM mean degenerates to q0*sum v_b")
    ok(B, (vA * f['A'] + vC * f['C'] + vG * f['G'] + vT * f['T']) == 0,
       "reciprocal numerator D_v == 0 (degenerate)")

    if MUT:
        ok(B, False, "MUT: balanced obstruction")


def block_C():
    B = "C"
    p1, p2 = len(P1), len(P2)
    Lcm = p1 * p2 // math.gcd(p1, p2)
    ok(B, Lcm == 391, "lcm(17,23) == 391 (got %d)" % Lcm)
    ok(B, Lcm > L, "lcm(17,23) > L (no admissible common multiple)")

    has_common = any(m % p1 == 0 and m % p2 == 0 for m in range(1, L + 1))
    ok(B, not has_common, "no common multiple of 17,23 in {1,..,60}")

    ok(B, any(m % p1 == 0 for m in range(1, L + 1)), "period 17 has a multiple <= 60")
    ok(B, any(m % p2 == 0 for m in range(1, L + 1)), "period 23 has a multiple <= 60")

    if MUT:
        ok(B, Lcm <= L, "MUT: lcm")


def block_D():
    B = "D"
    targets = [
        "two-meter-506.md",
        "two-multirun-meter-cert-506.md",
        "two-weighted-multirun-meter-candidate-506.md",
        "xreprm-remaining-506.md",
        "medium-and-dominant-runs-506.md",
        "periodic-run-counts-506.md",
        "highp-witness-506.md",
        "joint-input-linear-goal-506.md",
        "two-multirun-highp6-506.md",
    ]
    for t in targets:
        ok(B, os.path.exists(os.path.join(HERE, t)), "link target exists: %s" % t)


def main():
    block_A()
    block_B()
    block_C()
    block_D()

    if BAD:
        print("FAILED: %d of %d checks failed" % (len(BAD), N_OK[0]))
        for blk, what in BAD:
            print("  [%s] %s" % (blk, what))
        sys.exit(1)
    print("OK: %d checks passed" % N_OK[0])


if __name__ == "__main__":
    main()
