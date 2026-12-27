#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for band-end-anchor-next-506.md (issue #506, epsilon=1/20).

Blocks:
  [A] Band/regime arithmetic and witness parameters.
  [B] Witness BEA-OBS: primitive band word, c(U)=1, c(R)=3, no EA certificate.
  [C] Shadow cover: every EA offset has at least two occurrences.
  [L] Relative links resolve from docs/research/.

Usage:
  python3 -I verify_506_band_end_anchor_next.py
  python3 -I verify_506_band_end_anchor_next.py --mutate
"""
from __future__ import annotations

import argparse
import os
import re
import sys

NOTE = "band-end-anchor-next-506.md"


def klog(x: int) -> int:
    j = 0
    while 5 ** (j + 1) <= (4 ** (j + 1)) * x:
        j += 1
    return j


def primitive(S: str) -> bool:
    h = len(S)
    for d in range(1, h // 2 + 1):
        if h % d == 0 and S == S[:d] * (h // d):
            return False
    return True


def occ_count(S: str, h: int, pattern: str) -> int:
    lp = len(pattern)
    c = 0
    for y in range(h):
        if all(S[(y + t) % h] == pattern[t] for t in range(lp)):
            c += 1
    return c


def make_witness():
    L = 1000
    a, b, c = 1000, 300, 200
    S = "A" * a + "C" + "A" * b + "C" + "A" * c + "C"
    h = len(S)
    lam = L - 1
    k = klog(2 * L)
    b1 = (k + 1) // 2
    b2 = k // 2
    U = "A" * (lam - 1) + "C"
    R = "A" * (b2 - 1) + "C"
    return L, S, h, lam, k, b1, b2, U, R


def check_A(mut: bool) -> list[str]:
    errs = []
    L, S, h, lam, k, b1, b2, U, R = make_witness()
    in_band = (L < h < 2 * L)
    expected_band = False if mut else True
    if in_band != expected_band:
        errs.append(f"band={in_band} != {expected_band}")
    if (klog(2 * L) == 34) != (False if mut else True):
        errs.append("klog(2L)=34 claim")
    if (k == 34) != (False if mut else True):
        errs.append("k=34 claim")
    if (b1 == 17 and b2 == 17) != (False if mut else True):
        errs.append("b1,b2 claim")
    if (lam == 999) != (False if mut else True):
        errs.append("lambda claim")
    if (len(U) == lam and len(R) == b2) != (False if mut else True):
        errs.append("U/R length claim")
    return errs


def check_B(mut: bool) -> list[str]:
    errs = []
    L, S, h, lam, k, b1, b2, U, R = make_witness()
    prim = primitive(S)
    expected_prim = False if mut else True
    if prim != expected_prim:
        errs.append(f"primitive={prim} != {expected_prim}")

    cU = occ_count(S, h, U)
    expected_cU = 2 if mut else 1
    if cU != expected_cU:
        errs.append(f"c(U)={cU} != {expected_cU}")

    cR = occ_count(S, h, R)
    expected_cR = 4 if mut else 3
    if cR != expected_cR:
        errs.append(f"c(R)={cR} != {expected_cR}")

    rpos_list = [y for y in range(h) if all(S[(y + t) % h] == R[t] for t in range(b2))]
    windows = [rp - (lam - b2) for rp in rpos_list]
    cert_count = 0
    for s in range(0, lam - k + 1):
        c = sum(1 for yw in windows if all(S[(yw + s + t) % h] == "A" for t in range(b1)))
        if c == 1:
            cert_count += 1
    expected_cert = 1 if mut else 0
    if cert_count != expected_cert:
        errs.append(f"EA cert count={cert_count} != {expected_cert}")

    if (len(windows) == 3) != (False if mut else True):
        errs.append("num R-windows claim")
    return errs


def check_C(mut: bool) -> list[str]:
    errs = []
    L, S, h, lam, k, b1, b2, U, R = make_witness()
    rpos_list = [y for y in range(h) if all(S[(y + t) % h] == R[t] for t in range(b2))]
    windows = [rp - (lam - b2) for rp in rpos_list]
    bad = []
    for s in range(0, lam - k + 1):
        c = sum(1 for yw in windows if all(S[(yw + s + t) % h] == "A" for t in range(b1)))
        if c < 2:
            bad.append((s, c))
    has_bad = len(bad) > 0
    expected_has_bad = True if mut else False
    if has_bad != expected_has_bad:
        errs.append(f"shadow cover bad={has_bad} != {expected_has_bad} (examples={bad[:3]})")
    if (len(windows) == 3) != (False if mut else True):
        errs.append("num R-windows claim")
    return errs


def check_L(mut: bool) -> list[str]:
    errs = []
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    text = open(note_path, encoding="utf-8").read()
    links = re.findall(r'\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)', text)
    flipped = False
    for link in links:
        if link.startswith('http') or link.startswith('mailto'):
            continue
        target = os.path.normpath(os.path.join(base, link))
        exists = os.path.exists(target)
        if mut and not flipped and link.endswith('band-end-anchor-506.md'):
            exists = False
            flipped = True
        if not exists:
            errs.append(f"missing link target: {link}")
    if mut:
        if not flipped:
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
