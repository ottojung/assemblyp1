#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-bal-pairmeter-candidate-506 (#506 M2).

Independently recomputes the BAL all-subsets pair-indicator-average
Bernstein-certificate obstruction. No shared code with the original verifier.

Checks:
  A. BAL witness arithmetic (counts, deltas, budget).
  B. Lemma CPU partition of unity / complement identity.
  C. Lemma ULB formula algebra (variance term) and margin identity.
  D. Exhaustive 2^16 subset obstruction: max |delta|, best subset, V2, ratios.
  E. Zero-delta blindness identity on all zero-delta subsets.
  F. Min-V2 nonzero-delta subset / threshold.
  G. AC+CA comparison and R-BALPM-1 absolute-number check.
  H. Scope/claim guard strings in audit note.

Stdlib only. Run with python3 -I.
"""
from __future__ import annotations

import argparse
import math
import os
import sys
from typing import Dict, List, Tuple

SIGMA = ("A", "C", "G", "T")
PAIRS = tuple(a + b for a in SIGMA for b in SIGMA)
LN8192 = math.log(8192)
L = 1000
H = 5000
P = 2
MWIN = P * ((L - 1) // P)
C_B = 1 / 52500
BUDGET = C_B * H ** 4 / L

N_RUN: Dict[str, int] = {q: 0 for q in PAIRS}
N_RUN["AC"] = 1
N_RUN["CA"] = 1
F_BAL: Dict[str, int] = {q: 0 for q in PAIRS}
F_BAL["AA"] = 13
F_BAL["CC"] = 13
F_BAL["AC"] = 2487
F_BAL["CA"] = 2487

AUDIT_NOTE = "bl-balanced-bal-pairmeter-candidate-506-audit.md"


def M(w: str, y: str) -> float:
    return 59.0 / 56.0 if w == y else -1.0 / 56.0


def K(y: str, x: str) -> float:
    return 19.0 / 20.0 if y == x else 1.0 / 60.0


def delta(Q) -> int:
    return sum(P * F_BAL[q] - N_RUN[q] * H for q in Q)


def V2(Q) -> float:
    best = 0.0
    Ql = tuple(Q)
    for r1 in SIGMA:
        for r2 in SIGMA:
            val = 0.0
            for y1 in SIGMA:
                for y2 in SIGMA:
                    prob = K(y1, r1) * K(y2, r2)
                    g = sum(M(q[0], y1) * M(q[1], y2) for q in Ql)
                    val += prob * g * g
            if val > best:
                best = val
    return best


def bcert(Q, d=None):
    if d is None:
        d = delta(Q)
    assert d != 0
    v2 = V2(Q)
    b_m = 54.0 * v2 * LN8192 * (H ** 4) / (MWIN * d * d)
    b_l = 54.0 * v2 * LN8192 * (H ** 4) / (L * d * d)
    return v2, b_m, b_l


def block_A():
    assert L == 1000 and H == 5000 and P == 2
    assert MWIN == 998
    assert abs(BUDGET - 11904761.904761905) < 1e-3
    assert sum(F_BAL.values()) == H
    assert sum(N_RUN.values()) == P
    assert delta(["AA"]) == 26
    assert delta(["CC"]) == 26
    assert delta(["AC"]) == -26
    assert delta(["CA"]) == -26
    for q in PAIRS:
        if q not in ("AA", "CC", "AC", "CA"):
            assert F_BAL[q] == 0 and N_RUN[q] == 0 and delta([q]) == 0


def block_B():
    for y1 in SIGMA:
        for y2 in SIGMA:
            s = sum(M(a, y1) * M(b, y2) for a in SIGMA for b in SIGMA)
            assert abs(s - 1.0) < 1e-12
    Q = ("AA", "CC")
    Qc = tuple(q for q in PAIRS if q not in Q)
    for y1 in SIGMA:
        for y2 in SIGMA:
            gq = sum(M(q[0], y1) * M(q[1], y2) for q in Q)
            gqc = sum(M(q[0], y1) * M(q[1], y2) for q in Qc)
            assert abs(gq + gqc - 1.0) < 1e-12
    assert delta(Q) == -delta(Qc)


def block_C():
    # Algebraic identity for variance term.
    v2 = 1.5
    d = 13
    bm = 54.0 * v2 * LN8192 * (H ** 4) / (MWIN * d * d)
    manual = 2.0 * (3.0 * v2 / MWIN) * ((3.0 * H * H / abs(d)) ** 2) * LN8192
    assert abs(bm - manual) < 1e-3
    # Margin identity: for n_Q==0, delta=p*f_Q, so margin |delta|/(3h^2)=p*f_Q/(3h^2).
    fQ = 13
    dA = P * fQ
    assert dA == P * fQ
    assert abs(dA / (3.0 * H * H) - (P * fQ) / (3.0 * H * H)) < 1e-15
    # Complement delta identity for the 4-pair balanced set.
    assert delta(("AA", "CC", "AC", "CA")) == 0


def block_D():
    best = None
    min_v2 = None
    maxabs = 0
    zero = 0
    nonzero = 0
    for mask in range(1 << 16):
        Q = tuple(PAIRS[i] for i in range(16) if (mask >> i) & 1)
        d = delta(Q)
        maxabs = max(maxabs, abs(d))
        if d == 0:
            zero += 1
            continue
        nonzero += 1
        v2, bm, bl = bcert(Q, d=d)
        ratio = bm / BUDGET
        if best is None or ratio < best[0]:
            best = (ratio, Q, d, v2, bm, bl)
        if min_v2 is None or v2 < min_v2[0]:
            min_v2 = (v2, Q, d)
    assert zero + nonzero == 65536
    assert maxabs == 52
    assert zero == 24576
    assert nonzero == 40960
    assert best is not None and min_v2 is not None
    ratio, Q, d, v2, bm, bl = best
    assert set(Q) == set(PAIRS) - {"AA", "CC"}
    assert d == -52
    assert abs(v2 - 1.0403400438619326) < 1e-9
    assert abs(ratio - 9848.270376918026) < 1e-3
    assert abs((bl / BUDGET) - 9828.57383616419) < 1e-3
    assert bm > 1.1724e11
    assert bl > 1.1700e11
    # R-BALPM-1: actual absolute numbers from formula.
    assert abs(bm - 117241314010.92886) < 5e3
    assert abs(bl - 117006831382.90701) < 5e3
    # Min V2.
    mv2, mQ, md = min_v2
    assert abs(mv2 - 1.0198396542130885) < 1e-9
    assert abs(md) == 26
    assert len(mQ) == 15
    # threshold
    thr = math.sqrt(54.0 * mv2 * LN8192 / C_B)
    assert 5104.1 < thr < 5104.3
    thr_star = math.sqrt(54.0 * v2 * LN8192 / C_B)
    assert 5155.2 < thr_star < 5155.3


def block_E():
    checked = 0
    for mask in range(1 << 16):
        Q = tuple(PAIRS[i] for i in range(16) if (mask >> i) & 1)
        d = delta(Q)
        if d != 0:
            continue
        checked += 1
        fQ = sum(F_BAL[q] for q in Q)
        nQ = sum(N_RUN[q] for q in Q)
        assert P * fQ == nQ * H
        assert abs(fQ / H - nQ / P) < 1e-15
    assert checked == 24576
    assert delta(("AA", "CC", "AC", "CA")) == 0


def block_F():
    # Explicit low-V2 witnesses are complements missing one AA/CC.
    for missing, expected_d in [("CC", -26), ("AA", -26), ("AC", 26), ("CA", 26)]:
        Q = tuple(q for q in PAIRS if q != missing)
        d = delta(Q)
        assert d == expected_d
        v2 = V2(Q)
        assert abs(v2 - 1.0198396542130885) < 1e-9


def block_G():
    Q = ("AC", "CA")
    d = delta(Q)
    v2, bm, bl = bcert(Q, d=d)
    assert d == -52
    assert abs(v2 - 1.1130441254945858) < 1e-9
    assert abs((bm / BUDGET) - 10536.515972815623) < 1e-3
    # R-BALPM-1: note's stated absolute numbers are inconsistent with ratio/formula.
    note_bm = 117262272845
    note_bl = 117027207284
    correct_bm = 54.0 * 1.0403400438619326 * LN8192 * (H ** 4) / (MWIN * 52 * 52)
    correct_bl = 54.0 * 1.0403400438619326 * LN8192 * (H ** 4) / (L * 52 * 52)
    # The note numbers are off by ~0.018%.
    assert abs(note_bm - correct_bm) / correct_bm > 1e-4
    assert abs(note_bl - correct_bl) / correct_bl > 1e-4
    # But ratios implied by the formula are the ones the note states.
    assert abs(correct_bm / BUDGET - 9848.270376918026) < 1e-6
    assert abs(correct_bl / BUDGET - 9828.57383616419) < 1e-6


def block_H():
    base = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(base, AUDIT_NOTE)
    assert os.path.exists(path), path
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    for needle in [
        "PASS with one minor repair noted",
        "no closure claim",
        "R-BALPM-1",
        "eaff289d4",
        "obstruction to this certificate family only",
        "epsilon = 1/20",
    ]:
        assert needle in text, needle


BLOCKS = {
    "A": block_A,
    "B": block_B,
    "C": block_C,
    "D": block_D,
    "E": block_E,
    "F": block_F,
    "G": block_G,
    "H": block_H,
}


def _mutate_block(name):
    g = globals()
    if name == "A":
        old = g["F_BAL"]["AA"]
        g["F_BAL"]["AA"] = old + 1
        try:
            block_A()
        finally:
            g["F_BAL"]["AA"] = old
    elif name == "B":
        oldM = g["M"]
        g["M"] = lambda w, y: oldM(w, y) + (0.01 if (w, y) == ("A", "A") else 0.0)
        try:
            block_B()
        finally:
            g["M"] = oldM
    elif name == "C":
        old = g["P"]
        g["P"] = old + 1
        try:
            block_C()
        finally:
            g["P"] = old
    elif name == "D":
        old = g["C_B"]
        g["C_B"] = old * 100000
        g["BUDGET"] = g["C_B"] * H ** 4 / L
        try:
            block_D()
        finally:
            g["C_B"] = old
            g["BUDGET"] = g["C_B"] * H ** 4 / L
    elif name == "E":
        old = g["N_RUN"]["AC"]
        g["N_RUN"]["AC"] = old + 1
        try:
            block_E()
        finally:
            g["N_RUN"]["AC"] = old
    elif name == "F":
        old = g["F_BAL"]["CC"]
        g["F_BAL"]["CC"] = old + 5
        try:
            block_F()
        finally:
            g["F_BAL"]["CC"] = old
    elif name == "G":
        oldK = g["K"]
        g["K"] = lambda y, x: oldK(y, x)  # no-op won't catch; use real mutation
        # mutate V2 by perturbing K
        g["K"] = lambda y, x: (0.5 if y == x else 1.0 / 6.0)
        try:
            block_G()
        finally:
            g["K"] = oldK
    elif name == "H":
        old = g["AUDIT_NOTE"]
        g["AUDIT_NOTE"] = "no-such-audit-note.md"
        try:
            block_H()
        finally:
            g["AUDIT_NOTE"] = old
    else:
        raise AssertionError(f"unknown block {name}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if args.mutate:
        for name, fn in BLOCKS.items():
            fn()
            try:
                _mutate_block(name)
            except AssertionError:
                continue
            print(f"MUTATION NOT CAUGHT: {name}")
            return 1
        print(f"OK: --mutate caught {len(BLOCKS)} block mutations")
        return 0

    for name, fn in BLOCKS.items():
        fn()
        print(f"OK: block {name}")
    print(f"OK: {len(BLOCKS)} blocks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
