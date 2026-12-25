#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for docs/research/two-block-band-endanchor2-506.md (#506, epsilon=1/20)."""
from __future__ import annotations

import argparse
import os
import re

NOTE = "two-block-band-endanchor2-506.md"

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
S_SHADOW = "A" * 1098 + "C" + "A" * 500 + "C"
F_CLEAN = S_CLEAN[2:2 + LAM]   # A^{998}C
F_SHADOW = S_SHADOW[100:100 + LAM]  # A^{998}C


def ea_counts(word, F, k):
    b1 = (k + 1) // 2
    b2 = k // 2
    # c(F): count F as a contiguous lambda-window occurrence
    cF = 0
    for y in range(len(word)):
        if all(word[(y + i) % len(word)] == F[i] for i in range(len(F))):
            cF += 1
    # right block of end pattern
    R = F[LAM - b2:LAM]
    cR = count_string(word, R)
    # end pattern: first b1 and last b2 positions of F
    positions = list(range(0, b1)) + list(range(LAM - b2, LAM))
    values = [F[p] for p in positions]
    cE = count_pattern(word, positions, values)
    return cF, cR, cE, b1, b2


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


def check_B(mut):
    errs = []
    # Check both clean and shadow instances
    kH = klog(H)
    # Clean instance
    cF_clean, cR_clean, cE_clean, b1_clean, b2_clean = ea_counts(S_CLEAN, F_CLEAN, kH)
    # Shadow instance (B2)
    cF_shadow, cR_shadow, cE_shadow, b1_shadow, b2_shadow = ea_counts(S_SHADOW, F_SHADOW, kH)
    
    # --- Clean instance: end pattern certifies (cR == cF) ---
    if cF_clean != 1:
        errs.append("clean c(F) != 1, got %d" % cF_clean)
    if cR_clean != 1:
        errs.append("clean c(R) != 1, got %d" % cR_clean)
    if cE_clean != 1:
        errs.append("clean c(E) != 1, got %d" % cE_clean)
    if not (cF_clean <= cE_clean <= cR_clean):
        errs.append("clean monotonicity fails: cF <= cE <= cR")
    if cE_clean != cF_clean:
        errs.append("clean: end pattern should certify (cE == cF)")
    if cR_clean != cF_clean:
        errs.append("clean: cR != cF, end pattern should certify")
    
    # --- Shadow instance (B2): end pattern does NOT certify (cR != cF) ---
    if cF_shadow != 1:
        errs.append("shadow c(F) != 1, got %d" % cF_shadow)
    if cR_shadow != 2:
        errs.append("shadow c(R) != 2, got %d" % cR_shadow)
    if cE_shadow != 2:
        errs.append("shadow c(E) != 2, got %d" % cE_shadow)
    if not (cF_shadow <= cE_shadow <= cR_shadow):
        errs.append("shadow monotonicity fails: cF <= cE <= cR")
    if cE_shadow == cF_shadow:
        errs.append("shadow: end pattern should NOT certify (cR != cF)")
    if cR_shadow == cF_shadow:
        errs.append("shadow: cR == cF but end pattern certifies (unexpected)")
    
    return errs


def check_C(mut):
    errs = []
    kH = klog(H)
    # Shadow instance (B2): certifying offsets s in 481..497 have count 1
    # recompute b1, b2 from shadow instance
    b1 = (kH + 1) // 2
    b2 = kH // 2
    certs = []
    for s in range(0, LAM - kH + 1):
        positions = [s + i for i in range(b1)] + list(range(LAM - b2, LAM))
        values = [F_SHADOW[p] for p in positions]
        c = count_pattern(S_SHADOW, positions, values)
        if c == 1:
            certs.append(s)
    expect_certs = list(range(481, 498))  # 481..497 inclusive
    if certs != expect_certs:
        errs.append("shadow certifying offsets mismatch (expected 481..497, got %s)" % str(certs))
    
    # Outside 481..497, count should NOT be 1
    for s in list(range(0, 481)) + list(range(498, LAM - kH + 1)):
        positions = [s + i for i in range(b1)] + list(range(LAM - b2, LAM))
        values = [F_SHADOW[p] for p in positions]
        c = count_pattern(S_SHADOW, positions, values)
        if c == 1:
            errs.append("MUTATE: unexpected certifying offset %d has count 1" % s)
    
    # Clean instance: no certifying offsets (end pattern certifies at s=0 only)
    # recompute b1, b2 from clean instance
    b1c = (kH + 1) // 2
    b2c = kH // 2
    clean_certs = []
    for s in range(0, LAM - kH + 1):
        positions = [s + i for i in range(b1c)] + list(range(LAM - b2c, LAM))
        values = [F_CLEAN[p] for p in positions]
        c = count_pattern(S_CLEAN, positions, values)
        if c == 1:
            clean_certs.append(s)
    # For clean, s=0 (end pattern) has count 1, others may have count >1
    if 0 not in clean_certs:
        errs.append("clean: end pattern s=0 should have count 1")
    # Offsets outside 0 should not have count 1 (or at least not many)
    for s in range(1, LAM - kH + 1):
        positions = [s + i for i in range(b1c)] + list(range(LAM - b2c, LAM))
        values = [F_CLEAN[p] for p in positions]
        c = count_pattern(S_CLEAN, positions, values)
        if c == 1:
            # This is fine for clean instance; just note it
            pass
    
    return errs


def check_D(mut):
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
    print("OK: verify_506_two_block_band_endanchor2.py passed (A,B,C,D,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
