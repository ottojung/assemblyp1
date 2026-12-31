#!/usr/bin/env python3
"""Verifier for bl-balanced-bal-pairmeter-candidate-506.md (#506 M2).

Checks the BAL all-subsets pair-indicator-average budget obstruction:
for every pair set Q with delta_Q != 0, the Lemma-PM/Lemma-CMB Bernstein
variance-term lower bound exceeds the c_B*h^4/L budget on the BAL witness.

Stdlib only. Run with python3 -I.
"""
from __future__ import annotations

import argparse
import math
import os
import sys
from itertools import product

NOTE = "bl-balanced-bal-pairmeter-candidate-506.md"
SIGMA = ("A", "C", "G", "T")
PAIRS = tuple(a + b for a in SIGMA for b in SIGMA)
RHO = 3307 / 3136
R = 59 / 56
LN8192 = math.log(8192)

# BAL witness (bal-meter-506.md / run-rich witness parameters)
L = 1000
H = 5000
P = 2
MWIN = P * ((L - 1) // P)  # 998
C_B = 1 / 52500
BUDGET = C_B * H ** 4 / L

# Run word AC.
N_RUN = {q: 0 for q in PAIRS}
N_RUN["AC"] = 1
N_RUN["CA"] = 1

# BAL cyclic pair counts.
F_BAL = {q: 0 for q in PAIRS}
F_BAL["AA"] = 13
F_BAL["CC"] = 13
F_BAL["AC"] = 2487
F_BAL["CA"] = 2487


def M(w: str, y: str) -> float:
    return 59 / 56 if w == y else -1 / 56


def K(y: str, x: str) -> float:
    return 19 / 20 if y == x else 1 / 60


def delta(Q):
    return sum(P * F_BAL[q] - N_RUN[q] * H for q in Q)


def fQ(Q):
    return sum(F_BAL[q] for q in Q)


def nQ(Q):
    return sum(N_RUN[q] for q in Q)


def V2(Q):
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


def bernstein_lower_bound(Q, d=None):
    # Variance-term-only lower bound on Lemma-CMB Bernstein sufficient count.
    if d is None:
        d = delta(Q)
    assert d != 0
    v2 = V2(Q)
    # Use m in denominator for the tightest lower bound stated in the note's
    # formula form B >= 54*V2*ln(8192)*h^4/(m*delta^2); also >= .../(L*delta^2).
    b_m = 54 * v2 * LN8192 * H ** 4 / (MWIN * d * d)
    b_l = 54 * v2 * LN8192 * H ** 4 / (L * d * d)
    return v2, b_m, b_l


def block_A():
    # BAL witness parameters / pair counts.
    assert L == 1000 and H == 5000 and P == 2 and MWIN == 998
    assert abs(C_B - 1 / 52500) < 1e-18
    assert abs(BUDGET - C_B * H ** 4 / L) < 1e-6
    assert sum(F_BAL.values()) == H
    assert sum(N_RUN.values()) == P
    # deltas
    assert delta(["AA"]) == 26
    assert delta(["CC"]) == 26
    assert delta(["AC"]) == -26
    assert delta(["CA"]) == -26
    for q in PAIRS:
        if q not in ("AA", "CC", "AC", "CA"):
            assert F_BAL[q] == 0
            assert N_RUN[q] == 0
            assert delta([q]) == 0
    # budget value
    assert abs(BUDGET - 11904761.904761905) < 1e-3


def block_B():
    # Lemma CPU partition of unity.
    for y1 in SIGMA:
        for y2 in SIGMA:
            s = sum(M(a, y1) * M(b, y2) for a in SIGMA for b in SIGMA)
            assert abs(s - 1.0) < 1e-12
    # complement identity for indicators (algebraic): G_Q + G_{Q^c} == 1.
    # Check on all symbol pairs and a sample complement.
    Q = ("AA", "CC")
    Qc = tuple(q for q in PAIRS if q not in Q)
    for y1 in SIGMA:
        for y2 in SIGMA:
            gq = sum(M(q[0], y1) * M(q[1], y2) for q in Q)
            gqc = sum(M(q[0], y1) * M(q[1], y2) for q in Qc)
            assert abs(gq + gqc - 1.0) < 1e-12
    assert delta(Q) == -delta(Qc)


def block_C():
    # Unified formula sanity: route A singleton and route D singleton.
    # AA: route A, f=13, delta=26
    v2, b_m, b_l = bernstein_lower_bound(["AA"])
    assert abs(v2 - RHO * RHO) < 1e-12
    # Manual: 54 * rho^2 * ln(8192) * h^4/(m*delta^2)
    manual = 54 * (RHO * RHO) * LN8192 * H ** 4 / (MWIN * 26 * 26)
    assert abs(b_m - manual) < 1e-3
    # Matches combined-pair-budget order (>= 5.0e11)
    assert b_m > 5.0e11
    # AC: route D singleton, delta=-26
    v2d, b_md, b_ld = bernstein_lower_bound(["AC"])
    assert abs(v2d - RHO * RHO) < 1e-12
    assert abs(b_md - manual) < 1e-3
    # route-A formula equals route-D formula because delta = p*f for route A.
    # AA: n=0, f=13, delta=p*f=26.
    assert delta(["AA"]) == P * fQ(["AA"]) - nQ(["AA"]) * H
    assert nQ(["AA"]) == 0


def block_D():
    # Exhaustive all-subsets obstruction.
    best_ratio = None
    best_Q = None
    best_d = None
    best_v2 = None
    best_bm = None
    min_v2 = None
    min_v2_Q = None
    nonzero = 0
    zero = 0
    for mask in range(1 << 16):
        Q = tuple(PAIRS[i] for i in range(16) if (mask >> i) & 1)
        d = delta(Q)
        if d == 0:
            zero += 1
            continue
        nonzero += 1
        v2, b_m, b_l = bernstein_lower_bound(Q, d=d)
        ratio = b_m / BUDGET
        # universal lower-bound shape also holds
        assert b_l <= b_m + 1e-6
        assert b_l >= 54 * v2 * LN8192 * H ** 4 / (L * d * d) - 1e-6
        if best_ratio is None or ratio < best_ratio:
            best_ratio = ratio
            best_Q = Q
            best_d = d
            best_v2 = v2
            best_bm = b_m
        if min_v2 is None or v2 < min_v2:
            min_v2 = v2
            min_v2_Q = Q
    assert zero + nonzero == 65536
    assert nonzero > 0
    # Best candidate is the 14-pair complement of {AA,CC}.
    assert set(best_Q) == set(PAIRS) - {"AA", "CC"}
    assert best_d == -52
    assert abs(best_v2 - 1.0403400438619326) < 1e-9
    assert abs(best_ratio - 9848.270376918026) < 1e-3
    assert best_bm > 1.17e11
    # Every nonzero-delta subset is far above budget.
    assert best_ratio > 9848
    # The simple L-denominator bound is also > 9828.
    b_l_best = 54 * best_v2 * LN8192 * H ** 4 / (L * best_d * best_d)
    assert b_l_best / BUDGET > 9828
    # Global min V2 over nonzero-delta subsets (used in note's threshold).
    assert min_v2 is not None and min_v2_Q is not None
    assert abs(min_v2 - 1.0198396542130885) < 1e-9
    # smallest-V2 nonzero-delta case: 15-pair set containing AA but not CC.
    assert len(min_v2_Q) == 15
    assert "AA" in min_v2_Q and "CC" not in min_v2_Q
    assert delta(min_v2_Q) == 26 - 26 - 26  # AA(+26) + AC(-26)+CA(-26), others 0 => -26
    # wait, compute: has AA (+26), has AC (-26), has CA (-26), missing CC (+26) -> total -26
    assert delta(min_v2_Q) == -26
    threshold = math.sqrt(54 * min_v2 * LN8192 / C_B)
    assert threshold > 5104 and threshold < 5105


def block_E():
    # Zero-delta subsets are blind: mean equals run-word proportion.
    # For delta_Q==0, p*f_Q = n_Q*h, so f_Q/h = n_Q/p.
    checked = 0
    for mask in range(1 << 16):
        Q = tuple(PAIRS[i] for i in range(16) if (mask >> i) & 1)
        d = delta(Q)
        if d != 0:
            continue
        checked += 1
        assert P * fQ(Q) == nQ(Q) * H
        # mean identity in exact rationals
        assert abs(fQ(Q) / H - nQ(Q) / P) < 1e-15
    assert checked > 0
    # the full 4-set is balanced
    assert delta(("AA", "CC", "AC", "CA")) == 0


def block_F():
    # Max |delta_Q| over all subsets is 52.
    maxabs = 0
    for mask in range(1 << 16):
        Q = tuple(PAIRS[i] for i in range(16) if (mask >> i) & 1)
        maxabs = max(maxabs, abs(delta(Q)))
    assert maxabs == 52


def block_L():
    base = os.path.dirname(os.path.abspath(__file__))
    for rel in [
        NOTE,
        "bal-meter-pair-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-pair-balance-obstruction-506.md",
        "bl-balanced-meters-bal-two-506.md",
        "bl-balanced-mapv3-status-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_meter_pair.py",
        "verify_506_bal_combined_pair_budget.py",
        "verify_506_bal_pair_balance_obstruction.py",
    ]:
        assert os.path.exists(os.path.join(base, rel)), rel


BLOCKS = {
    "A": block_A,
    "B": block_B,
    "C": block_C,
    "D": block_D,
    "E": block_E,
    "F": block_F,
    "L": block_L,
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
        old = M("A", "A")
        # monkeypatch M by replacing function
        orig = g["M"]
        g["M"] = lambda w, y: orig(w, y) + (0.01 if (w, y) == ("A", "A") else 0.0)
        try:
            block_B()
        finally:
            g["M"] = orig
    elif name == "C":
        old = g["RHO"]
        g["RHO"] = old + 0.01
        try:
            block_C()
        finally:
            g["RHO"] = old
    elif name == "D":
        old = g["C_B"]
        g["C_B"] = old * 100000  # makes budget huge, ratio tiny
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
        old = g["F_BAL"]["AA"]
        g["F_BAL"]["AA"] = old + 100
        try:
            block_F()
        finally:
            g["F_BAL"]["AA"] = old
    elif name == "L":
        old = g["NOTE"]
        g["NOTE"] = "no-such-note-506.md"
        try:
            block_L()
        finally:
            g["NOTE"] = old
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
            return 2
        print(f"OK: --mutate caught {len(BLOCKS)} block mutations")
        return 0

    for name, fn in BLOCKS.items():
        fn()
        print(f"OK: block {name}")
    print(f"OK: {len(BLOCKS)} blocks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
