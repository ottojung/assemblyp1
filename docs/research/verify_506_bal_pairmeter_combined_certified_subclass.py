#!/usr/bin/env python3
"""Verify bal-pairmeter-combined-certified-subclass-506.md.

Blocks:
  A. Channel constants and V2({AA,CC}) finite computation.
  B. BAL-AC realization / count identities.
  C. Combined Bpair formula reproduction for BAL witness.
  D. Leading-term necessary threshold and small-h obstruction.
  E. Sufficient-threshold scan (H_SPAT boundary, h=9M, h=10M).
  F. Concrete certified witness pass with margin.
  L. Local link targets exist.

Run: python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py
     python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py --mutate
"""
from __future__ import annotations

import math
import os
import random
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NOTE = os.path.join(REPO, "docs/research/bal-pairmeter-combined-certified-subclass-506.md")

K = 59 / 56
Q0 = -1 / 56
RHO = 3307 / 3136
RABS = 59 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"
LN8192 = math.log(8192)
C_B = 1 / 52500
V2_COMBINED = 1.1130441254945858
H_SPAT = 18 * math.log(8192) * 1000 / (998 * C_B)


def M(out: str, x: str) -> float:
    return K if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs):
    worst = -1.0
    worst_r = None
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for q in Qpairs:
                        g += M(q[0], y1) * M(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
                worst_r = (r1, r2)
    return worst, worst_r


def bernstein_combined(fq: int, h: int, m: int) -> int:
    # Q={AA,CC}: |Q|=2, V2=V2_COMBINED
    term = (54 * V2_COMBINED * (h ** 4) / (m * (fq ** 2))
            + 18 * (h ** 3) / m
            + 2 * (2 * RABS * RABS + 1) * (h ** 2) / fq)
    return math.ceil(term * LN8192)


def budget(h: int, L: int) -> float:
    return C_B * (h ** 4) / L


def t_nec_combined() -> float:
    return math.sqrt(54 * V2_COMBINED * LN8192 / C_B)


def bal_ac_counts(w: int, t: int):
    # S_{w,t}: A^{t+1} C^{t+1} (AC)^{w-t-1}, h=2w
    h = 2 * w
    assert 1 <= t <= w - 1
    assert h == 2 * w
    fAA = t
    fCC = t
    fAC = w - t
    fCA = w - t
    assert fAA + fAC == w
    assert fCC + fCA == w
    assert fAA + fCC + fAC + fCA == h
    # deltas p=2
    assert 2 * fAA == 2 * t
    assert 2 * fCC == 2 * t
    assert 2 * fAC - h == 2 * (w - t) - 2 * w == -2 * t
    assert 2 * fCA - h == -2 * t
    return h, fAA, fCC, fAC, fCA


def t_suff_combined(h: int, L: int) -> int | None:
    m = 2 * ((L - 1) // 2)
    B = budget(h, L)
    w = h // 2
    for t in range(1, w):
        fq = 2 * t
        if fq > h - 2:
            break
        if bernstein_combined(fq, h, m) <= B:
            return t
    return None


def check_A():
    assert abs(RHO - 3307 / 3136) < 1e-15
    assert abs(RABS - 59 / 56) < 1e-15
    v2_both, r = v2_for_set(["AA", "CC"])
    assert abs(v2_both - V2_COMBINED) < 5e-7, (v2_both, r)
    assert 1.11 < v2_both < 1.12
    # singleton lower
    v2_aa, _ = v2_for_set(["AA"])
    assert v2_both > v2_aa
    return {"v2_aacc": v2_both, "worst_r": r}


def check_B():
    # BAL-AC realization identities for several (w,t)
    for w, t in [(5, 1), (5, 4), (2500, 13), (100, 50), (100000, 6967)]:
        h, fAA, fCC, fAC, fCA = bal_ac_counts(w, t)
        assert h == 2 * w
        assert fAA == t and fCC == t
        assert fAC == w - t and fCA == w - t
    # primitive: non-pure (t < w)
    w, t = 5, 4
    h, *_ = bal_ac_counts(w, t)
    assert t <= w - 1
    return True


def check_C():
    # BAL witness h=5000, L=1000, t=13 -> f_Q=26 -> Bpair=522,109,840,041
    h, L, t = 5000, 1000, 13
    m = 2 * ((L - 1) // 2)
    assert m == 998
    fq = 2 * t
    b = bernstein_combined(fq, h, m)
    assert b == 522_109_840_041, b
    B = budget(h, L)
    assert abs(B - 11_904_761.904761905) < 1e-3, B
    ratio = b / B
    assert 43857.0 < ratio < 43858.0, ratio
    return {"b": b, "budget": B, "ratio": ratio}


def check_D():
    tn = t_nec_combined()
    assert 5332.1 < tn < 5332.5, tn
    assert math.ceil(tn) == 5333
    # integer necessary on t: t >= ceil(tn/2) = 2667
    assert math.ceil(tn / 2) == 2667
    # small-h obstruction: h <= 5332 impossible
    for h in [100, 1000, 5000, 5054, 5332]:
        max_fq = h - 2
        assert max_fq < tn or h > 5332
        if h <= 5332:
            assert max_fq < 5333
    h, L = 5000, 1000
    assert h - 2 < math.ceil(tn)
    # no sufficient t at h=5000
    s = t_suff_combined(h, L)
    assert s is None
    return {"tn": tn, "ceil_t": math.ceil(tn / 2)}


def check_E():
    # H_SPAT
    assert abs(H_SPAT - 8532377.87) < 1.0
    # h below spatial threshold: None
    for h in [8000000, 8500000]:
        s = t_suff_combined(h, 1000)
        assert s is None, (h, s)
    # h=9M: defined
    s9 = t_suff_combined(9000000, 1000)
    assert s9 is not None
    m = 2 * ((1000 - 1) // 2)
    assert bernstein_combined(2 * s9, 9000000, m) <= budget(9000000, 1000)
    if s9 > 1:
        assert bernstein_combined(2 * (s9 - 1), 9000000, m) > budget(9000000, 1000)
    # h=10M: T_comb = 6967
    s10 = t_suff_combined(10000000, 1000)
    assert s10 == 6967, s10
    m = 998
    assert bernstein_combined(2 * s10, 10000000, m) <= budget(10000000, 1000)
    assert bernstein_combined(2 * (s10 - 1), 10000000, m) > budget(10000000, 1000)
    assert 2 * s10 <= 10000000 - 2
    return {"H_SPAT": H_SPAT, "h9M_Tcomb": s9, "h10M_Tcomb": s10}


def check_F():
    h, L, t = 10000000, 1000, 6967
    m = 998
    fq = 2 * t
    b = bernstein_combined(fq, h, m)
    B = budget(h, L)
    assert b <= B, (b, B)
    margin = B - b
    assert margin > 0
    # rich witness t=13927 also passes
    b2 = bernstein_combined(2 * 13927, h, m)
    assert b2 <= B, (b2, B)
    # BAL-AC realization for witness
    w = h // 2
    hh, fAA, fCC, fAC, fCA = bal_ac_counts(w, t)
    assert hh == h
    assert fAA == t
    return {"witness_b": b, "witness_margin": margin, "rich_b": b2, "budget": B}


def check_L():
    text = open(NOTE).read()
    import re
    links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
    missing = []
    for link in links:
        if link.startswith('http') or link.startswith('#'):
            continue
        path = link.split('#')[0]
        if not path:
            continue
        full = os.path.join(os.path.dirname(NOTE), path)
        if not os.path.exists(full):
            missing.append(link)
    assert not missing, missing
    return {"links": len(links)}


def mutate():
    caught = 0
    total = 0
    # A
    total += 1
    try:
        v2, _ = v2_for_set(["AA", "CC"])
        assert abs(v2 - 1.0) < 1e-12
    except AssertionError:
        caught += 1
    # B
    total += 1
    try:
        h, *_ = bal_ac_counts(5, 5)  # t=w invalid
    except AssertionError:
        caught += 1
    # C
    total += 1
    try:
        b = bernstein_combined(26, 5000, 998)
        assert b == 1
    except AssertionError:
        caught += 1
    # D
    total += 1
    try:
        tn = t_nec_combined()
        assert tn < 100
    except AssertionError:
        caught += 1
    # E
    total += 1
    try:
        s = t_suff_combined(5000, 1000)
        assert s is not None
    except AssertionError:
        caught += 1
    # F
    total += 1
    try:
        b = bernstein_combined(2 * 6967, 10000000, 998)
        assert b > budget(10000000, 1000) * 10  # false-ish
    except AssertionError:
        caught += 1
    # L
    total += 1
    try:
        assert os.path.exists(os.path.join(os.path.dirname(NOTE), "nope-506.md"))
    except AssertionError:
        caught += 1
    return caught, total


def run_all():
    out = {}
    out["A"] = check_A()
    out["B"] = check_B()
    out["C"] = check_C()
    out["D"] = check_D()
    out["E"] = check_E()
    out["F"] = check_F()
    out["L"] = check_L()
    return out


if __name__ == "__main__":
    if "--mutate" in sys.argv:
        caught, total = mutate()
        print(f"MUTATION: {caught}/{total} blocks caught")
        sys.exit(1 if caught == total else 2)
    out = run_all()
    c = out["C"]
    d = out["D"]
    e = out["E"]
    f = out["F"]
    print("OK: bal-pairmeter-combined-certified-subclass-506 checks passed")
    print(f"  v2(AA+CC)={out['A']['v2_aacc']:.12f}")
    print(f"  BAL: Bpair(AA+CC)={c['b']}, budget={c['budget']:.3f}, ratio={c['ratio']:.2f}")
    print(f"  T_nec(AA+CC)={d['tn']:.4f} (t>={d['ceil_t']})")
    print(f"  H_SPAT={e['H_SPAT']:.0f}, h=9M T_comb={e['h9M_Tcomb']}, h=10M T_comb={e['h10M_Tcomb']}")
    print(f"  witness: Bpair={f['witness_b']}, budget={f['budget']:.3f}, margin={f['witness_margin']:.3f}")
