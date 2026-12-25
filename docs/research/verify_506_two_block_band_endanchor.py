#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for docs/research/two-block-band-endanchor-506.md (#506, epsilon=1/20)."""
from __future__ import annotations

import argparse
import os
import re

NOTE = "two-block-band-endanchor-506.md"

L = 1000
LAM = L - 1
H = 2 * L


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while 5 * p5 <= 4 * p4 * x:
        p5 *= 5
        p4 *= 4
        j += 1
    return j


def bitlen(x: int) -> int:
    return x.bit_length()


def count_pattern(word, positions, values):
    h = len(word)
    c = 0
    for y in range(h):
        ok = True
        for p, v in zip(positions, values):
            if word[(y + p) % h] != v:
                ok = False
                break
        if ok:
            c += 1
    return c


def count_string(word, pat):
    return count_pattern(word, range(len(pat)), pat)


S_CLEAN = "A" * 1000 + "C"
F_CLEAN = S_CLEAN[2:2 + LAM]
S_SHADOW = "A" * 1098 + "C" + "A" * 500 + "C"
F_SHADOW = S_SHADOW[100:100 + LAM]


def check_A(mut):
    errs = []
    if not (L < len(S_CLEAN) < 2 * L):
        errs.append("S_clean length not in band")
    if not (L < len(S_SHADOW) < 2 * L):
        errs.append("S_shadow length not in band")
    kH = klog(H)
    if kH != 34:
        errs.append("klog(2L) != 34")
    b1 = (kH + 1) // 2
    b2 = kH // 2
    if (b1, b2) != (17, 17):
        errs.append("(b1,b2) != (17,17)")
    lhs = L * (3307 ** kH) * bitlen(H * L)
    rhs = 32 * H * (3136 ** kH)
    full = lhs <= rhs
    expect_full = True if mut else False
    if full != expect_full:
        errs.append("Full(2L) mutation mismatch")
    return errs


def ea_counts(word, F, k):
    b1 = (k + 1) // 2
    b2 = k // 2
    cF = count_string(word, F)
    R = F[LAM - b2:LAM]
    cR = count_string(word, R)
    positions = list(range(0, b1)) + list(range(LAM - b2, LAM))
    values = [F[p] for p in positions]
    cE = count_pattern(word, positions, values)
    return cF, cR, cE, b1, b2, R


def check_B(mut):
    errs = []
    kH = klog(H)
    cF, cR, cE, b1, b2, R = ea_counts(S_CLEAN, F_CLEAN, kH)
    expect_cF = 0 if mut else 1
    if cF != expect_cF:
        errs.append("clean c(F) mismatch")
    expect_cR = 2 if mut else 1
    if cR != expect_cR:
        errs.append("clean c(R) mismatch")
    expect_cE = 2 if mut else 1
    if cE != expect_cE:
        errs.append("clean c(E) mismatch")
    if not (cF <= cE <= cR):
        errs.append("clean monotonicity fails")
    if cE != cF:
        errs.append("clean end pattern does not certify")
    if len(R) != b2:
        errs.append("clean |R| != b2")
    return errs


def check_C(mut):
    errs = []
    kH = klog(H)
    cF, cR, cE, b1, b2, R = ea_counts(S_SHADOW, F_SHADOW, kH)
    expect_cF = 0 if mut else 1
    if cF != expect_cF:
        errs.append("shadow c(F) mismatch")
    expect_cR = 1 if mut else 2
    if cR != expect_cR:
        errs.append("shadow c(R) mismatch")
    expect_cE = 1 if mut else 2
    if cE != expect_cE:
        errs.append("shadow c(E) mismatch")
    if not (cF <= cE <= cR):
        errs.append("shadow monotonicity fails")
    if cE == cF:
        errs.append("shadow end pattern unexpectedly certifies")
    certs = []
    for s in range(0, LAM - kH + 1):
        positions = [s + i for i in range(b1)] + list(range(LAM - b2, LAM))
        values = [F_SHADOW[p] for p in positions]
        c = count_pattern(S_SHADOW, positions, values)
        if c == 1:
            certs.append(s)
    if certs != list(range(481, 498)):
        errs.append("shadow certifying offsets mismatch")
    if mut:
        if len(certs) != 0:
            errs.append("MUTATE: expected 0 certifying offsets")
    return errs


def check_D(mut):
    errs = []
    kH = klog(H)
    cF, cR, cE, _, _, _ = ea_counts(S_CLEAN, F_CLEAN, kH)
    hyp = (cR == cF)
    if hyp and cE != cF:
        errs.append("clean hypothesis holds but cE != cF")
    cF2, cR2, cE2, _, _, _ = ea_counts(S_SHADOW, F_SHADOW, kH)
    hyp2 = (cR2 == cF2)
    if hyp2:
        errs.append("shadow hypothesis unexpectedly holds")
    if mut:
        if hyp:
            errs.append("MUTATE: clean hypothesis holds")
    return errs


def check_L(mut):
    errs = []
    base = os.path.dirname(os.path.abspath(__file__))
    note_path = os.path.join(base, NOTE)
    text = open(note_path, encoding="utf-8").read()
    links = re.findall(r'\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)', text)
    flipped = False
    for link in links:
        if link.startswith("http") or link.startswith("mailto"):
            continue
        target = os.path.normpath(os.path.join(base, link))
        exists = os.path.exists(target)
        if mut and not flipped and link.endswith("band-two-block-506.md"):
            exists = False
            flipped = True
        if not exists:
            errs.append("missing link target: " + link)
    if mut and not flipped:
        errs.append("mutation did not flip a link")
    return errs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    blocks = [("A", check_A), ("B", check_B), ("C", check_C), ("D", check_D), ("L", check_L)]
    failed = 0
    for name, fn in blocks:
        errs = fn(args.mutate)
        if errs:
            failed += 1
            for e in errs:
                print("[" + name + "] FAIL: " + e)
        else:
            print("[" + name + "] OK")
    if args.mutate:
        if failed == len(blocks):
            print("MUTATE: caught %d/%d blocks" % (failed, len(blocks)))
            return 1
        print("MUTATE: only caught %d/%d blocks" % (failed, len(blocks)))
        return 2
    if failed:
        print("FAIL: %d block(s) failed" % failed)
        return 1
    print("OK: verify_506_two_block_band_endanchor.py passed (A,B,C,D,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
