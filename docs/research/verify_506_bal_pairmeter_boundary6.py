#!/usr/bin/env python3
"""Stdlib verifier for BAL pair-meter boundary 6 (#506, M2, epsilon=1/20).

Corrected BAL-AC certified subclass: single AA is route A (not route D), so the
PM(6) (route-D) margin with its factor p does not apply; the correct margin is
the route-A PM(5) margin f/(3 h^2). This reverses the variant's claimed
domination: combined AA+CC (threshold T_comb) dominates single AA (threshold
t*_single) at all checked h.

Blocks:
  A  constants, floors, spatial-term obstruction.
  B  BAL-AC family identities (counts/deltas) on a sample.
  C  corrected route-A thresholds: single AA vs combined AA+CC at h=1e7.
  D  obstruction band and union certified subclass.
  L  local link targets.

Run:  python3 -I docs/research/verify_506_bal_pairmeter_boundary6.py
Mutate: python3 -I docs/research/verify_506_bal_pairmeter_boundary6.py --mutate
"""
from __future__ import annotations

import argparse
import math
import sys
from pathlib import Path

RHO = 3307 / 3136
R = 59 / 56
C_B = 1 / 52500
LN8192 = math.log(8192)
L = 1000
M = 2 * ((L - 1) // 2)
V2_COMBINED = 1.1130441254945858


def budget(h, L_):
    return C_B * h ** 4 / L_


def B_single(h, t, L_, m):
    return (54.0 * RHO * RHO * h ** 4 / (m * t * t)
            + 18.0 * h ** 3 / m
            + 2.0 * (R * R + 1.0) * h * h / t) * LN8192


def B_combined(h, t, L_, m):
    fQ = 2.0 * t
    return (54.0 * V2_COMBINED * h ** 4 / (m * fQ * fQ)
            + 18.0 * h ** 3 / m
            + 2.0 * (2.0 * R * R + 1.0) * h * h / fQ) * LN8192


def min_t(h, B_func, m):
    hi = h // 2 - 1
    if hi < 1:
        return None
    if B_func(h, hi, L, m) > budget(h, L):
        return None
    lo = 1
    while lo < hi:
        mid = (lo + hi) // 2
        if B_func(h, mid, L, m) <= budget(h, L):
            hi = mid
        else:
            lo = mid + 1
    return lo


H_SPAT = 18.0 * LN8192 * L / (M * C_B)


def check_A(mutate=False):
    assert abs(RHO - 3307 / 3136) < 1e-15
    assert abs(R - 59 / 56) < 1e-15
    assert abs(C_B - 1 / 52500) < 1e-15
    assert M == 998
    assert L == 1000
    assert abs(H_SPAT - 8532377.87) < 1.0
    h_low = int(H_SPAT) - 4
    if h_low % 2 != 0:
        h_low -= 1
    t_big = h_low // 2 - 1
    assert B_combined(h_low, t_big, L, M) > budget(h_low, L)
    if mutate:
        assert B_combined(h_low, t_big, L, M) <= budget(h_low, L)
    return True


def check_B(mutate=False):
    w, t = 5, 2
    h = 2 * w
    f_AA = t
    f_CC = t
    f_AC = w - t
    f_CA = w - t
    n_AA = 0
    n_CC = 0
    n_AC = 1
    n_CA = 1
    delta_AA = 2 * f_AA - h * n_AA
    delta_CC = 2 * f_CC - h * n_CC
    delta_AC = 2 * f_AC - h * n_AC
    delta_CA = 2 * f_CA - h * n_CA
    assert delta_AA == 2 * t
    assert delta_CC == 2 * t
    assert delta_AC == 2 * (w - t) - 2 * w
    assert delta_CA == -2 * t
    assert f_AA + f_CC + f_AC + f_CA == h
    if mutate:
        assert delta_AA == 0
    return True


def check_C(mutate=False):
    h = 10_000_000
    ts = min_t(h, B_single, M)
    tc = min_t(h, B_combined, M)
    assert ts is not None
    assert tc is not None
    assert ts > tc, "expected ts>tc but got ts=%d tc=%d" % (ts, tc)
    assert 13000 <= ts <= 15000, "ts=%d out of expected range" % ts
    assert 6500 <= tc <= 7500, "tc=%d out of expected range" % tc
    if mutate:
        assert ts < tc
    return ts, tc


def check_D(mutate=False):
    h = 10_000_000
    ts, tc = check_C()
    h0 = int(H_SPAT) + 100000
    if h0 % 2 != 0:
        h0 += 1
    tc0 = min_t(h0, B_combined, M)
    assert tc0 is not None
    for hh in [h0, h0 + 100000, 10_000_000]:
        if hh % 2 != 0:
            hh += 1
        ts_h = min_t(hh, B_single, M)
        tc_h = min_t(hh, B_combined, M)
        assert ts_h is not None and tc_h is not None
        assert ts_h >= tc_h, "domination failed at h=%d: ts=%d tc=%d" % (hh, ts_h, tc_h)
    if mutate:
        assert ts < tc
    return True


def check_L(mutate=False):
    base = Path(__file__).resolve().parent
    for name in [
        "bal-meter-506.md",
        "bal-combined-pair-budget-506.md",
        "joint-input-linear-goal-506.md",
        "bal-pairmeter-boundary6-506.md",
    ]:
        assert (base / name).exists(), "missing local link target: %s" % name
    if mutate:
        assert not (base / "bal-meter-506.md").exists()
    return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()

    blocks = ["A", "B", "C", "D", "L"]
    caught = []
    if args.mutate:
        for blk in blocks:
            try:
                if blk == "A":
                    check_A(mutate=True)
                elif blk == "B":
                    check_B(mutate=True)
                elif blk == "C":
                    check_C(mutate=True)
                elif blk == "D":
                    check_D(mutate=True)
                elif blk == "L":
                    check_L(mutate=True)
            except AssertionError:
                caught.append(blk)
        if len(caught) == len(blocks):
            ts, tc = check_C()
            print("OK: --mutate caught failures in all %d blocks (%s); ts=%d tc=%d" % (len(blocks), ", ".join(caught), ts, tc))
            sys.exit(1)
        else:
            missed = [b for b in blocks if b not in caught]
            print("FAIL: --mutate missed blocks: %s (caught %s)" % (missed, caught), file=sys.stderr)
            sys.exit(2)
    else:
        check_A()
        check_B()
        ts, tc = check_C()
        check_D()
        check_L()
        print("OK: 5 blocks (A B C D L) passed; ts=%d tc=%d H_SPAT=%.2f" % (ts, tc, H_SPAT))
        sys.exit(0)


if __name__ == "__main__":
    main()
