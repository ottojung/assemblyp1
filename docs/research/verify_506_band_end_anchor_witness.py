#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for docs/research/band-end-anchor-witness-506.md (#506, epsilon=1/20).

Blocks:
  [A] Band/regime arithmetic: L=1000, h=1053, k(2L)=34, k_S=31, Full(2L) false.
  [B] Witness word S = A^999 C A^17 G A^34 G: primitive, C_506 singleton spectrum
      data, run window, false existence pass for G, false candidate head U=A^998 G,
      true C-head contrast, k-mer counts.
  [C] End-anchored EA_k(U) obstruction: no count-0 pattern; exact count histogram;
      suffix anchors and explicit coverage; fixed end pattern; k_S variant.
  [L] Relative links in the note resolve from docs/research/.

Usage:
  python3 -I verify_506_band_end_anchor_witness.py
  python3 -I verify_506_band_end_anchor_witness.py --mutate
"""
from __future__ import annotations

import argparse
import os
import re
from collections import Counter

NOTE = "band-end-anchor-witness-506.md"

L = 1000
LAM = L - 1
H = 2 * L
H_WORD = 1053
S = "A" * 999 + "C" + "A" * 17 + "G" + "A" * 34 + "G"
U_FALSE = "A" * 998 + "G"
U_TRUE = "A" * 998 + "C"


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


def count_pattern(word: str, positions, values) -> int:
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


def count_string(word: str, pat: str) -> int:
    return count_pattern(word, range(len(pat)), pat)


def check_A(mut: bool) -> list[str]:
    errs = []
    if len(S) != H_WORD:
        errs.append(f"|S|={len(S)} != {H_WORD}")
    if not (L < H_WORD < 2 * L):
        errs.append("witness not in the band L < h < 2L")
    kS = klog(H_WORD)
    kH = klog(H)
    if kS != 31:
        errs.append(f"klog(h)={kS} != 31")
    if kH != 34:
        errs.append(f"klog(2L)={kH} != 34")
    b1 = (kH + 1) // 2
    b2 = kH // 2
    if (b1, b2) != (17, 17):
        errs.append(f"(b1,b2)=({b1},{b2}) != (17,17)")
    # Exact Full(2L) test from two-block-certificates-506.md (kappa=32).
    lhs = L * (3307 ** kH) * bitlen(H * L)
    rhs = 32 * H * (3136 ** kH)
    full = lhs <= rhs
    expect_full = False
    if mut:
        expect_full = True
    if full != expect_full:
        errs.append(f"Full(2L)={full}, expected {expect_full}")
    return errs


def check_B(mut: bool) -> list[str]:
    errs = []
    h = len(S)
    # Primitivity.
    primitive = all((S + S)[i:i + h] != S for i in range(1, h))
    if not primitive:
        errs.append("S is not primitive")
    # Singleton own-length L-spectrum: all L-windows and all (L-1)-windows
    # distinct (then the order-(L-1) de Bruijn multigraph is a single directed
    # cycle, giving one Euler circuit up to rotation).
    W = ["".join(S[(x + i) % h] for i in range(L)) for x in range(h)]
    V = ["".join(S[(x + i) % h] for i in range(LAM)) for x in range(h)]
    distinct_W = len(set(W))
    distinct_V = len(set(V))
    if distinct_W != h:
        errs.append(f"distinct L-windows {distinct_W} != {h}")
    if distinct_V != h:
        errs.append(f"distinct (L-1)-windows {distinct_V} != {h}")
    out_deg = Counter(w[:-1] for w in W)
    in_deg = Counter(w[1:] for w in W)
    if set(out_deg.values()) != {1} or set(in_deg.values()) != {1}:
        errs.append("de Bruijn (L-1) vertices do not all have in/out degree 1")
    # Run window A^999 and exits.
    if count_string(S, "A" * 999) != 1:
        errs.append("c(A^999) != 1")
    if count_string(S, "A" * 999 + "C") != 1:
        errs.append("c(A^999 C) != 1")
    if count_string(S, "A" * 998 + "C") != 1:
        errs.append("c(A^998 C) != 1")
    c_false_arrow = count_string(S, "A" * 999 + "G")
    if c_false_arrow != 0:
        errs.append(f"c(A^999 G)={c_false_arrow} != 0")
    cU = count_string(S, U_FALSE)
    expect_cU = 1 if mut else 0
    if cU != expect_cU:
        errs.append(f"c(U)={cU} != {expect_cU}")
    # Candidate-head identity and existence patterns at k=34 and k_S=31.
    F = "A" * 999
    if F[1:] + "G" != U_FALSE:
        errs.append("U != F[1,lambda) G")
    for k, expected_anchor in [(klog(H), 53), (klog(h), 53)]:
        b1 = (k + 1) // 2
        b2 = k // 2
        positions = list(range(k)) + list(range(LAM - k, LAM)) + [LAM]
        values = ["A"] * k + ["A"] * k + ["G"]
        cB = count_pattern(S, positions, values)
        if cB != 1:
            errs.append(f"c(B_G at k={k})={cB} != 1")
        # Find its unique anchor directly.
        anchors = []
        for y in range(h):
            if all(S[(y + p) % h] == v for p, v in zip(positions, values)):
                anchors.append(y)
        if anchors != [expected_anchor]:
            errs.append(f"B_G anchors at k={k}: {anchors} != [{expected_anchor}]")
        if b1 != 17 and k == klog(H):
            errs.append("k=34 b1 changed")
        if b2 != 17 and k == klog(H):
            errs.append("k=34 b2 changed")
    # k_S-mers of U (and k=34-mers) all occur.
    for k, expected in [
        (klog(H), {"A" * 34: 967, "A" * 33 + "G": 1}),
        (klog(h), {"A" * 31: 973, "A" * 30 + "G": 1}),
    ]:
        kmers = {U_FALSE[i:i + k] for i in range(len(U_FALSE) - k + 1)}
        got = {w: count_string(S, w) for w in sorted(kmers)}
        if got != expected:
            errs.append(f"k-mers at k={k}: {got} != {expected}")
        if any(c == 0 for c in got.values()):
            errs.append(f"some k-mer at k={k} has count 0")
    return errs


def ea_counts(S_word: str, U_word: str, k: int):
    h = len(S_word)
    b1 = (k + 1) // 2
    b2 = k // 2
    # Anchors of the fixed right block U[lambda-b2, lambda).
    right_positions = [LAM - b2 + i for i in range(b2)]
    right_values = [U_word[p] for p in right_positions]
    anchors = []
    for y in range(h):
        if all(S_word[(y + p) % h] == v for p, v in zip(right_positions, right_values)):
            anchors.append(y)
    counts = []
    for s in range(0, LAM - k + 1):
        left_positions = [s + i for i in range(b1)]
        left_values = [U_word[p] for p in left_positions]
        c = 0
        for y in anchors:
            if all(S_word[(y + p) % h] == v for p, v in zip(left_positions, left_values)):
                c += 1
        counts.append(c)
    return anchors, counts


def check_C(mut: bool) -> list[str]:
    errs = []
    kH = klog(H)
    anchors, counts = ea_counts(S, U_FALSE, kH)
    if anchors != [19, 54]:
        errs.append(f"right-block anchors {anchors} != [19, 54]")
    zeros = sum(1 for c in counts if c == 0)
    expect_zeros = 1 if mut else 0
    if zeros != expect_zeros:
        errs.append(f"EA_k zero-count patterns={zeros}, expected {expect_zeros}")
    hist = Counter(counts)
    if hist != Counter({2: 930, 1: 36}):
        errs.append(f"EA_k count histogram {dict(hist)} != {{2: 930, 1: 36}}")
    if min(counts) < 1:
        errs.append(f"min EA_k count {min(counts)} < 1")
    # Explicit coverage proof: anchor 19 covers s=0..963; anchor 54 covers 964,965.
    for s in range(0, 964):
        if counts[s] < 1:
            errs.append(f"s={s} has no occurrence")
            break
    for s in (964, 965):
        if counts[s] < 1:
            errs.append(f"s={s} has no occurrence")
    # Fixed end pattern (s=0) count 2 at k=34 and k=31.
    for k in (kH, klog(H_WORD)):
        _, cc = ea_counts(S, U_FALSE, k)
        if cc[0] != 2:
            errs.append(f"end pattern count at k={k} is {cc[0]} != 2")
        if sum(1 for c in cc if c == 0) != 0:
            errs.append(f"EA at k={k} has a zero-count pattern")
    # Also verify k_S=31 histogram as stated in the note/ledger.
    _, cc31 = ea_counts(S, U_FALSE, klog(H_WORD))
    hist31 = Counter(cc31)
    if hist31 != Counter({2: 933, 1: 36}):
        errs.append(f"EA at k_S=31 histogram {dict(hist31)} != {{2: 933, 1: 36}}")
    # Cross-check one representative count by full brute scanning all h anchors.
    for s in (0, 500, 965):
        b1 = (kH + 1) // 2
        b2 = kH // 2
        positions = list(range(s, s + b1)) + list(range(LAM - b2, LAM))
        values = [U_FALSE[p] for p in positions]
        brute = count_pattern(S, positions, values)
        if brute != counts[s]:
            errs.append(f"brute count mismatch at s={s}: {brute} != {counts[s]}")
    return errs


def check_L(mut: bool) -> list[str]:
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
        if mut and not flipped and link.endswith("band-end-anchor-506.md"):
            exists = False
            flipped = True
        if not exists:
            errs.append(f"missing link target: {link}")
    if mut and not flipped:
        errs.append("mutation did not flip a link")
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
    failed = 0
    for name, fn in blocks:
        errs = fn(args.mutate)
        if errs:
            failed += 1
            for e in errs:
                print(f"[{name}] FAIL: {e}")
        else:
            print(f"[{name}] OK")
    if args.mutate:
        if failed == len(blocks):
            print(f"MUTATE: caught {failed}/{len(blocks)} blocks")
            return 1
        print(f"MUTATE: only caught {failed}/{len(blocks)} blocks")
        return 2
    if failed:
        print(f"FAIL: {failed} block(s) failed")
        return 1
    print("OK: verify_506_band_end_anchor_witness.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
