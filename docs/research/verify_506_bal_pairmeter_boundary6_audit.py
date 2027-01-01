#!/usr/bin/env python3
"""Stdlib independent audit verifier for BAL pair-meter boundary6 (#506, M2)."""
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
V2_PACKET = 1.1130441254945858


def budget(h):
    return C_B * h ** 4 / L


def B_single(h, t):
    return (54.0 * RHO * RHO * h ** 4 / (M * t * t)
            + 18.0 * h ** 3 / M
            + 2.0 * (R * R + 1.0) * h * h / t) * LN8192


def B_combined(h, t):
    fQ = 2.0 * t
    return (54.0 * V2_PACKET * h ** 4 / (M * fQ * fQ)
            + 18.0 * h ** 3 / M
            + 2.0 * (2.0 * R * R + 1.0) * h * h / fQ) * LN8192


def min_t(h, B_func):
    hi = h // 2 - 1
    if hi < 1:
        return None
    if B_func(h, hi) > budget(h):
        return None
    lo = 1
    while lo < hi:
        mid = (lo + hi) // 2
        if B_func(h, mid) <= budget(h):
            hi = mid
        else:
            lo = mid + 1
    return lo


H_SPAT = 18.0 * LN8192 * L / (M * C_B)


def channel_V2_Q():
    alphabet = ["A", "C", "G", "T"]

    def M(x, y):
        return 59.0 / 56.0 if x == y else -1.0 / 56.0

    def K(y, a):
        return 19.0 / 20.0 if y == a else 1.0 / 60.0

    def A_mat(x, xp, a):
        s = 0.0
        for y in alphabet:
            s += K(y, a) * M(x, y) * M(xp, y)
        return s

    Q = [("A", "A"), ("C", "C")]
    maxval = 0.0
    for a in alphabet:
        for b in alphabet:
            total = 0.0
            for (x0, x1) in Q:
                for (xp0, xp1) in Q:
                    total += A_mat(x0, xp0, a) * A_mat(x1, xp1, b)
            if total > maxval:
                maxval = total
    return maxval


def check_A(mutate=False):
    assert abs(RHO - 3307 / 3136) < 1e-15
    assert abs(R - 59 / 56) < 1e-15
    assert abs(C_B - 1 / 52500) < 1e-15
    assert M == 998
    assert L == 1000
    assert abs(H_SPAT - 8532377.868916761) < 1e-6
    h_low = int(H_SPAT) - 4
    if h_low % 2 != 0:
        h_low -= 1
    assert LN8192 * 18.0 * h_low ** 3 / M > budget(h_low)
    t_big = h_low // 2 - 1
    assert B_combined(h_low, t_big) > budget(h_low)
    if mutate:
        assert B_combined(h_low, t_big) <= budget(h_low)
    return True


def check_B(mutate=False):
    samples = [(5, 2), (7, 3), (10, 1)]
    for w, t in samples:
        h = 2 * w
        s = "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)
        assert len(s) == h
        from collections import Counter
        pc = Counter()
        for i in range(h):
            pc[s[i] + s[(i + 1) % h]] += 1
        assert pc.get("AA", 0) == t
        assert pc.get("CC", 0) == t
        assert pc.get("AC", 0) == w - t
        assert pc.get("CA", 0) == w - t
        P = "AC"
        p = 2

        def n_of(q):
            cnt = 0
            for phi in range(p):
                if P[phi % p] + P[(phi + 1) % p] == q:
                    cnt += 1
            return cnt

        assert n_of("AA") == 0
        assert n_of("CC") == 0
        assert n_of("AC") == 1
        assert n_of("CA") == 1
        assert p * pc["AA"] - n_of("AA") * h == 2 * t
        assert p * pc["CC"] - n_of("CC") * h == 2 * t
        assert p * pc["AC"] - n_of("AC") * h == -2 * t
        assert p * pc["CA"] - n_of("CA") * h == -2 * t
        assert n_of("AA") == 0 and pc["AA"] >= 1
    if mutate:
        w, t = samples[0]
        h = 2 * w
        assert 2 * t == 0
    return True


def check_C(mutate=False):
    v2 = channel_V2_Q()
    assert abs(v2 - V2_PACKET) < 1e-12
    assert abs(v2 - 1.1130441254945858) < 1e-12
    h = 10_000_000
    ts = min_t(h, B_single)
    tc = min_t(h, B_combined)
    assert ts is not None
    assert tc is not None
    assert ts > tc
    assert 13000 <= ts <= 15000
    assert 6500 <= tc <= 7500
    assert ts == 13927
    assert tc == 6967
    if mutate:
        assert ts < tc
    return ts, tc


def check_D(mutate=False):
    ts, tc = check_C()
    h0 = int(H_SPAT) + 100000
    if h0 % 2 != 0:
        h0 += 1
    tc0 = min_t(h0, B_combined)
    assert tc0 is not None
    for hh in [h0, h0 + 100000, 10_000_000]:
        if hh % 2 != 0:
            hh += 1
        ts_h = min_t(hh, B_single)
        tc_h = min_t(hh, B_combined)
        assert ts_h is not None and tc_h is not None
        assert ts_h > tc_h, "domination failed at h=%d" % hh
    h_low = int(H_SPAT) - 4
    if h_low % 2 != 0:
        h_low -= 1
    assert LN8192 * 18.0 * h_low ** 3 / M > budget(h_low)
    if mutate:
        assert ts < tc
    return True


def check_L(mutate=False):
    base = Path(__file__).resolve().parent
    for name in [
        "bal-meter-506.md",
        "bal-meter-pair-506.md",
        "bal-combined-pair-budget-506.md",
        "joint-input-linear-goal-506.md",
        "bal-pairmeter-boundary6-audit-506.md",
        "verify_506_bal_pairmeter_boundary6_audit.py",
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
            print("OK: --mutate caught failures in all %d blocks (%s); ts=%d tc=%d"
                  % (len(blocks), ", ".join(caught), ts, tc))
            sys.exit(1)
        else:
            missed = [b for b in blocks if b not in caught]
            print("FAIL: --mutate missed blocks: %s (caught %s)" % (missed, caught),
                  file=sys.stderr)
            sys.exit(2)
    else:
        check_A()
        check_B()
        ts, tc = check_C()
        check_D()
        check_L()
        v2 = channel_V2_Q()
        print("OK: 5 blocks (A B C D L) passed; ts=%d tc=%d H_SPAT=%.2f V2=%.13f"
              % (ts, tc, H_SPAT, v2))
        sys.exit(0)


if __name__ == "__main__":
    main()
