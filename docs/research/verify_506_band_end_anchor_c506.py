#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for docs/research/band-end-anchor-c506-506.md (#506, epsilon=1/20).

Blocks:
  [A] Band/regime arithmetic and witness parameters.
  [B] C_506(1000) membership: primitivity and unique cyclic Euler tour of G_S.
  [C] Two-block obstruction: EA counts at k=34 and k_S=32, existence pass.
  [D] Explicit 34-point three-block certificate P* for U = A^998 C.
  [L] Relative links resolve from docs/research/.

Usage:
  python3 -I verify_506_band_end_anchor_c506.py
  python3 -I verify_506_band_end_anchor_c506.py --mutate
"""
from __future__ import annotations

import argparse
import os
import re
from collections import Counter, defaultdict

NOTE = "band-end-anchor-c506-506.md"

L = 1000
LAM = L - 1
H_WORD = 1503
S = "A" * 1000 + "C" + "A" * 300 + "C" + "A" * 200 + "C"
U = "A" * 998 + "C"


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


def primitive(word: str) -> bool:
    h = len(word)
    for d in range(1, h // 2 + 1):
        if h % d == 0 and word == word[:d] * (h // d):
            return False
    return True


def count_string(word: str, pat: str) -> int:
    h = len(word)
    lp = len(pat)
    c = 0
    for y in range(h):
        ok = True
        for t in range(lp):
            if word[(y + t) % h] != pat[t]:
                ok = False
                break
        if ok:
            c += 1
    return c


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


def euler_forced_tour(edges: list[str], start_edge: int):
    """Trace the unique continuation after taking start_edge.

    Returns (uses_all_edges, ends_at_start_vertex, order, edges_seen).
    """
    h = len(edges)
    adj = defaultdict(list)
    for i, w in enumerate(edges):
        adj[w[:-1]].append(i)
    used = {start_edge}
    order = [start_edge]
    start_v = edges[start_edge][:-1]
    cur = edges[start_edge][1:]
    while True:
        choices = [e for e in adj[cur] if e not in used]
        if not choices:
            break
        # The witness graph has at most one unused choice along this forced walk.
        if len(choices) > 1:
            return False, False, order, used
        e = choices[0]
        used.add(e)
        order.append(e)
        cur = edges[e][1:]
    return (len(order) == h and len(used) == h), (cur == start_v), order, used


def check_A(mut: bool) -> list[str]:
    errs = []
    if len(S) != H_WORD:
        errs.append(f"|S|={len(S)} != {H_WORD}")
    if not (L < H_WORD < 2 * L):
        errs.append("witness not in band L < h < 2L")
    kH = klog(2 * L)
    kS = klog(H_WORD)
    if kH != 34:
        errs.append(f"klog(2L)={kH} != 34")
    if kS != 32:
        errs.append(f"klog(h)={kS} != 32")
    if ((kH + 1) // 2, kH // 2) != (17, 17):
        errs.append("k=34 split != (17,17)")
    if ((kS + 1) // 2, kS // 2) != (16, 16):
        errs.append("k_S=32 split != (16,16)")
    if LAM != 999:
        errs.append("lambda != 999")
    # Exact Full(2L) test (imported convention, kappa = 32).
    lhs = L * (3307 ** kH) * bitlen(2 * L * L)
    rhs = 32 * (2 * L) * (3136 ** kH)
    full = lhs <= rhs
    expected_full = True if mut else False
    if full != expected_full:
        errs.append(f"Full(2L)={full} != {expected_full}")
    expect_prim = False if mut else True
    if primitive(S) != expect_prim:
        errs.append(f"primitive={primitive(S)} != {expect_prim}")
    return errs


def check_B(mut: bool) -> list[str]:
    errs = []
    h = len(S)
    prim = primitive(S)
    expect_prim = False if mut else True
    if prim != expect_prim:
        errs.append(f"primitive={prim} != {expect_prim}")

    W = ["".join(S[(i + j) % h] for j in range(L)) for i in range(h)]
    V = ["".join(S[(i + j) % h] for j in range(LAM)) for i in range(h)]
    distinct_W = len(set(W))
    distinct_V = len(set(V))
    expect_W = h - 1 if mut else h
    if distinct_W != expect_W:
        errs.append(f"distinct L-windows={distinct_W} != {expect_W}")
    if distinct_V != h - 1:
        errs.append(f"distinct (L-1)-windows={distinct_V} != {h - 1}")

    out_adj = defaultdict(list)
    in_adj = defaultdict(list)
    for i, w in enumerate(W):
        out_adj[w[:-1]].append(i)
        in_adj[w[1:]].append(i)
    bad_out = {v: len(es) for v, es in out_adj.items() if len(es) != 1}
    bad_in = {v: len(es) for v, es in in_adj.items() if len(es) != 1}
    vname = "A" * LAM
    if bad_out != {vname: 2}:
        errs.append(f"out-degree>1 vertices {list(bad_out.items())[:3]} != A^999:2")
    if bad_in != {vname: 2}:
        errs.append(f"in-degree>1 vertices {list(bad_in.items())[:3]} != A^999:2")

    # Edge 0 is the loop A^L at v = A^{L-1}; edge 1 is A^{L-1} C.
    if W[0] != "A" * L:
        errs.append("edge 0 is not A^L")
    if W[1] != "A" * LAM + "C":
        errs.append("edge 1 is not A^{L-1} C")
    # Any cyclic Euler tour can be rotated to start with the loop edge 0, which
    # occurs once. The remaining traversal must then be forced and cover all edges.
    ok_all, ret, order, _ = euler_forced_tour(W, 0)
    expect_ok = False if mut else True
    if ok_all != expect_ok:
        errs.append(f"forced tour from e0 covers all edges={ok_all} != {expect_ok}")
    if not ret:
        errs.append("forced tour from e0 did not return to start vertex")
    # Starting with the other out-edge e1 must give the same cyclic edge order.
    ok1, ret1, order1, _ = euler_forced_tour(W, 1)
    if not (ok1 and ret1):
        errs.append("forced tour from e1 failed to cover all edges/return")
    if ok_all and len(order) == h and len(order1) == h:
        rotated = order[1:] + order[:1]
        if order1 != rotated:
            errs.append("tours from e0 and e1 differ beyond rotation")
    return errs


def ea_counts(word: str, head: str, k: int):
    h = len(word)
    b1 = (k + 1) // 2
    b2 = k // 2
    right_positions = list(range(LAM - b2, LAM))
    right_values = [head[p] for p in right_positions]
    anchors = [
        y for y in range(h)
        if all(word[(y + p) % h] == v for p, v in zip(right_positions, right_values))
    ]
    counts = []
    for s in range(0, LAM - k + 1):
        left_positions = [s + i for i in range(b1)]
        left_values = [head[p] for p in left_positions]
        c = sum(
            1 for y in anchors
            if all(word[(y + p) % h] == v for p, v in zip(left_positions, left_values))
        )
        counts.append(c)
    return anchors, counts


def check_C(mut: bool) -> list[str]:
    errs = []
    h = len(S)
    kH = klog(2 * L)
    kS = klog(H_WORD)
    cU = count_string(S, U)
    expect_cU = 2 if mut else 1
    if cU != expect_cU:
        errs.append(f"c(U)={cU} != {expect_cU}")
    if count_string(S, "A" * 999 + "C") != 1:
        errs.append("c(A^999 C) != 1")

    # Existence pattern B_{0,C}: columns [0,k) U [lam-k,lam) U {lam}.
    for k in (kH, kS):
        positions = list(range(k)) + list(range(LAM - k, LAM)) + [LAM]
        values = ["A"] * (2 * k) + ["C"]
        cB = count_pattern(S, positions, values)
        expect_B = 4 if mut else 3
        if cB != expect_B:
            errs.append(f"c(B existence at k={k})={cB} != {expect_B}")

    expected_hist = {
        kH: Counter({3: 915, 2: 51}),
        kS: Counter({3: 920, 2: 48}),
    }
    for k in (kH, kS):
        anchors, counts = ea_counts(S, U, k)
        if anchors != [2, 303, 504]:
            errs.append(f"right-anchor windows at k={k}: {anchors} != [2,303,504]")
        hist = Counter(counts)
        exp = expected_hist[k]
        if mut:
            exp = Counter({1: 1, **{c: n for c, n in exp.items()}})
            # remove one count to keep total size; mutation is detected regardless
            exp[3] -= 1
        if hist != exp:
            errs.append(f"EA histogram at k={k}: {dict(hist)} != {dict(exp)}")
        if 1 in hist or 0 in hist:
            errs.append(f"EA at k={k} has count 1 or 0")
        if min(counts) < 2:
            errs.append(f"EA at k={k} minimum {min(counts)} < 2")

    # Contiguous boundary k-mers and all-A counts.
    for k, expected_all_a, expected_c_end in [
        (kH, 1401, 3),
        (kS, 1407, 3),
    ]:
        ca = count_string(S, "A" * k)
        ce = count_string(S, "A" * (k - 1) + "C")
        if ca != expected_all_a:
            errs.append(f"c(A^{k})={ca} != {expected_all_a}")
        if ce != expected_c_end:
            errs.append(f"c(A^{k-1}C)={ce} != {expected_c_end}")
    # All-A two-block patterns omitting C have largest column <= 997 and are
    # matched by anchors y = 0,1,2 inside S[0..999] = A^1000.
    if S[:1000] != "A" * 1000:
        errs.append("S[0..999] is not A^1000")
    return errs


def check_D(mut: bool) -> list[str]:
    errs = []
    blocks = [(487, 500), (688, 701), (991, 999)]
    cols = [c for a, b in blocks for c in range(a, b)]
    if len(blocks) != 3:
        errs.append("P* does not have 3 blocks")
    if cols != sorted(set(cols)):
        errs.append("P* columns not distinct/increasing")
    if len(cols) != 34:
        errs.append(f"|P*|={len(cols)} != 34")
    if not all(0 <= c < LAM for c in cols):
        errs.append("P* column out of range")
    if 998 not in cols or 697 not in cols or 496 not in cols:
        errs.append("P* misses a required column")
    values = [U[c] for c in cols]
    anchors = [
        y for y in range(len(S))
        if all(S[(y + p) % len(S)] == v for p, v in zip(cols, values))
    ]
    expected_anchors = [2, 303] if mut else [2]
    if anchors != expected_anchors:
        errs.append(f"P* anchors {anchors} != {expected_anchors}")
    cP = count_pattern(S, cols, values)
    expect_cP = 2 if mut else 1
    if cP != expect_cP:
        errs.append(f"c(P*)={cP} != {expect_cP}")
    # Explicit shadow-failure witnesses at anchors 303 and 504.
    if S[(303 + 697) % len(S)] != "C" or U[697] != "A":
        errs.append("shadow 303 does not fail at column 697")
    if S[(504 + 496) % len(S)] != "C" or U[496] != "A":
        errs.append("shadow 504 does not fail at column 496")
    # True anchor 2 matches every selected column.
    if any(S[(2 + c) % len(S)] != U[c] for c in cols):
        errs.append("true anchor 2 does not match P*")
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
        if mut and not flipped and link.endswith("band-end-anchor-next-506.md"):
            exists = False
            flipped = True
        if not exists:
            errs.append(f"missing link target: {link}")
    if mut and not flipped:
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
        ("D", check_D),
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
