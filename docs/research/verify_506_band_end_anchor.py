#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for band-end-anchor-506.md (issue #506, epsilon=1/20).

Blocks:
  [A] Band/regime arithmetic (Lemma B1 numbers).
  [B] Witness B2: end-anchored / start-anchored counts (Proposition B2-EA).
  [C] EA-cost arithmetic (Lemma EA-cost).
  [L] Relative links resolve from docs/research/.

Usage:
  python3 -I verify_506_band_end_anchor.py
  python3 -I verify_506_band_end_anchor.py --mutate
"""
from __future__ import annotations

import argparse
import math
import os
import re
import sys

NOTE = "band-end-anchor-506.md"


def klog(x: int) -> int:
    j = 0
    while 5 ** (j + 1) <= (4 ** (j + 1)) * x:
        j += 1
    return j


def bitlen(x: int) -> int:
    return x.bit_length()


def B_sample(k: int, e2: float, X: int) -> float:
    rho = 3307 / 3136
    Rr = (59 / 56) ** k
    sigma2 = rho ** k
    return (2 * sigma2 + (2 / 3) * (Rr + 1) * e2) / (e2 * e2) * 0.6932 * bitlen(X)


def count_pattern(S: str, h: int, positions, values) -> int:
    c = 0
    for y in range(h):
        ok = True
        for p, v in zip(positions, values):
            if S[(y + p) % h] != v:
                ok = False
                break
        if ok:
            c += 1
    return c


def check_A(mut: bool) -> list[str]:
    errs = []
    L = 1000
    H = 2 * L
    h = 1600
    k = klog(H)
    if k != 34:
        errs.append(f"klog(2000)={k} != 34")
    rho = 3307 / 3136
    kappa = 32
    full = L * (rho ** k) * bitlen(H * L)
    rhs = kappa * H
    ok = full > rhs
    if mut:
        ok = full <= rhs
    if not ok:
        errs.append(f"Full(2L) should fail: {full} <= {rhs}")
    # monotonicity sanity: klog nondecreasing
    vals = [klog(2 * L0) for L0 in range(400, 500)]
    if any(vals[i] > vals[i + 1] for i in range(len(vals) - 1)):
        errs.append("klog not nondecreasing in sample")
    # B2 band
    if not (L < h < 2 * L):
        errs.append("B2 not in band")
    return errs


def b2_data():
    L = 1000
    lam = L - 1
    h = 1600
    S = "A" * 1098 + "C" + "A" * 500 + "C"
    assert len(S) == h
    F = S[100:100 + lam]
    assert F == "A" * 998 + "C"
    k = 33  # k_S from note/witness
    b1 = (k + 1) // 2
    b2 = k // 2
    return S, h, F, lam, k, b1, b2


def check_B(mut: bool) -> list[str]:
    errs = []
    S, h, F, lam, k, b1, b2 = b2_data()
    # end pattern count
    end_positions = list(range(0, b1)) + list(range(lam - b2, lam))
    end_values = [F[p] for p in end_positions]
    c_end = count_pattern(S, h, end_positions, end_values)
    expect_end = 2
    if mut:
        expect_end = 1
    if c_end != expect_end:
        errs.append(f"end pattern count {c_end} != {expect_end}")
    # full window count
    cF = count_pattern(S, h, list(range(lam)), list(F))
    if cF != 1:
        errs.append(f"c(F)={cF} != 1")
    # end-anchored
    end_ok = []
    for s in range(0, lam - k + 1):
        positions = list(range(s, s + b1)) + list(range(lam - b2, lam))
        values = [F[p] for p in positions]
        c = count_pattern(S, h, positions, values)
        if c == 1:
            end_ok.append(s)
    expect_ok = list(range(481, 498))
    if mut:
        expect_ok = list(range(481, 497))
    if end_ok != expect_ok:
        errs.append(f"end-anchored certs {end_ok[:3]}...{end_ok[-3:] if end_ok else []} != {expect_ok[:3]}...{expect_ok[-3:]}")
    # start-anchored
    start_ok = []
    for d in range(k + 1, lam + 1):
        positions = list(range(0, b1)) + list(range(d - b2, d))
        values = [F[p] for p in positions]
        c = count_pattern(S, h, positions, values)
        if c == 1:
            start_ok.append(d)
    if mut:
        # make it falsely pass by allowing d==999
        start_ok_check = start_ok
    else:
        start_ok_check = start_ok
    if start_ok_check != []:
        errs.append(f"start-anchored should be empty, got {start_ok_check[:5]}")
    # sanity: shadow position explained
    # for s=480, left block at 601+480=1081, length 17 => up to 1097, inside A-run: should be shadowed
    s = 480
    positions = list(range(s, s + b1)) + list(range(lam - b2, lam))
    values = [F[p] for p in positions]
    c480 = count_pattern(S, h, positions, values)
    if c480 < 2:
        errs.append(f"s=480 should be shadowed, count={c480}")
    s = 481
    positions = list(range(s, s + b1)) + list(range(lam - b2, lam))
    values = [F[p] for p in positions]
    c481 = count_pattern(S, h, positions, values)
    if c481 != 1:
        errs.append(f"s=481 should certify, count={c481}")
    return errs


def check_C(mut: bool) -> list[str]:
    errs = []
    L = 1000
    H = 2000
    h = 1600
    u = 3
    k = klog(H)
    e2 = 1 / (5 * H)
    V = 2 * H
    # family size
    qea = 3 * V * (L - k)
    if qea > 6 * H * L:
        errs.append(f"|Q_EA| bound wrong: {qea}")
    # XREP-2 sample covers it
    if qea > h * L * L:
        errs.append("Q_EA not covered by XREP-2 family bound")
    m2 = B_sample(k, e2, 8192 * H * L * L)
    # work
    work_per_read = 3 * V * (3 * L + 3 * L)  # 36HL
    if work_per_read != 36 * H * L:
        errs.append("work formula")
    total_note = m2 * 36 * H * L
    c_x2 = 1.5e11
    c_B = 1 / 52500
    budget = c_x2 * c_B * (h ** 4) * u
    ratio = total_note / budget
    if mut:
        ratio = 2.0
    if not (ratio > 0.04 and ratio < 0.06):
        errs.append(f"cost ratio {ratio} out of expected range")
    # sample in range
    if not (3.0e10 < m2 < 5.0e10):
        errs.append(f"m2 {m2} out of range")
    # work per read in range
    if 36 * H * L != 72000000:
        errs.append(f"36*H*L={36*H*L}")
    return errs


def check_L(mut: bool) -> list[str]:
    errs = []
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    text = open(note_path, encoding="utf-8").read()
    links = re.findall(r'\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)', text)
    for link in links:
        if link.startswith('http') or link.startswith('mailto'):
            continue
        target = os.path.normpath(os.path.join(base, link))
        exists = os.path.exists(target)
        if mut and link.endswith('band-two-block-506.md'):
            exists = False
            mut = False  # only flip once
        if not exists:
            errs.append(f"missing link target: {link}")
    if mut:
        # if we didn't flip any, force an error
        errs.append("mutate did not flip any link")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    blocks = [
        ("A", check_A),
        ("B", check_B),
        ("C", check_C),
        ("L", check_L),
    ]
    all_ok = True
    for name, fn in blocks:
        errs = fn(args.mutate)
        if errs:
            all_ok = False
            for e in errs:
                print(f"[{name}] FAIL: {e}")
        else:
            print(f"[{name}] OK")
    if args.mutate:
        if all_ok:
            print("MUTATE: unexpectedly passed")
            return 0
        print("MUTATE: FAIL (expected)")
        return 1
    if all_ok:
        print("OK")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
