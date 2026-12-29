#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verifier for docs/research/bl-twoblock-bandL-eanext-506.md (#506, epsilon=1/20).

Blocks:
  [A] Band/regime arithmetic and witness parameters.
  [B] BEA-OBS / C_506 data: primitivity, unique de Bruijn Euler tour, c(U), c(R).
  [C] Extension obstruction: EA_k, SA_k, contiguous k-mers union has no certificate.
  [D] Explicit 34-point three-block certificate P*.
  [L] Relative links resolve from docs/research/.

Usage:
  python3 -I verify_506_bl_twoblock_bandL_eanext.py
  python3 -I verify_506_bl_twoblock_bandL_eanext.py --mutate
"""
from __future__ import annotations

import argparse
import os
import re
from collections import Counter, defaultdict

NOTE = "bl-twoblock-bandL-eanext-506.md"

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


def sa_counts(word: str, head: str, k: int):
    """Start-anchored family: left block fixed at 0, right block slides by span d."""
    h = len(word)
    b1 = (k + 1) // 2
    b2 = k // 2
    left_positions = list(range(0, b1))
    left_values = [head[p] for p in left_positions]
    counts = []
    for d in range(k + 1, LAM + 1):
        right_positions = [d - b2 + i for i in range(b2)]
        right_values = [head[p] for p in right_positions]
        positions = left_positions + right_positions
        values = left_values + right_values
        counts.append(count_pattern(word, positions, values))
    return counts


def contiguous_kmer_counts(word: str, head: str, k: int):
    counts = []
    for i in range(0, len(head) - k + 1):
        counts.append(count_string(word, head[i:i + k]))
    return counts


def euler_forced_tour(edges: list[str], start_edge: int):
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
    in_band = L < H_WORD < 2 * L
    expect_in_band = False if mut else True
    if in_band != expect_in_band:
        errs.append(f"band={in_band} != {expect_in_band}")
    kH = klog(2 * L)
    kS = klog(H_WORD)
    expect_kH = 35 if mut else 34
    if kH != expect_kH:
        errs.append(f"klog(2L)={kH} != {expect_kH}")
    if kS != 32:
        errs.append(f"klog(h)={kS} != 32")
    if ((kH + 1) // 2, kH // 2) != ((expect_kH + 1) // 2, expect_kH // 2):
        errs.append("k=34 split wrong")
    if ((kS + 1) // 2, kS // 2) != (16, 16):
        errs.append("k_S=32 split != (16,16)")
    lhs = L * (3307 ** klog(2 * L)) * bitlen(2 * L * L)
    rhs = 32 * (2 * L) * (3136 ** klog(2 * L))
    full = lhs <= rhs
    expect_full = True if mut else False
    if full != expect_full:
        errs.append(f"Full(2L)={full} != {expect_full}")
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
    vname = "A" * LAM
    bad_out = {v: len(es) for v, es in out_adj.items() if len(es) != 1}
    bad_in = {v: len(es) for v, es in in_adj.items() if len(es) != 1}
    if bad_out != {vname: 2}:
        errs.append(f"out-degree anomaly: {list(bad_out.items())[:2]}")
    if bad_in != {vname: 2}:
        errs.append(f"in-degree anomaly: {list(bad_in.items())[:2]}")

    ok_all, ret, order, _ = euler_forced_tour(W, 0)
    expect_ok = False if mut else True
    if ok_all != expect_ok:
        errs.append(f"forced tour from e0 covers all={ok_all} != {expect_ok}")
    if not ret:
        errs.append("forced tour from e0 did not return to start vertex")
    ok1, ret1, order1, _ = euler_forced_tour(W, 1)
    if not (ok1 and ret1):
        errs.append("forced tour from e1 failed")
    if ok_all and len(order) == h and len(order1) == h and order1 != order[1:] + order[:1]:
        errs.append("tours from e0/e1 not rotations")

    cU = count_string(S, U)
    expect_cU = 2 if mut else 1
    if cU != expect_cU:
        errs.append(f"c(U)={cU} != {expect_cU}")
    kH = klog(2 * L)
    b2 = kH // 2
    R = U[LAM - b2:LAM]
    cR = count_string(S, R)
    expect_cR = 4 if mut else 3
    if cR != expect_cR:
        errs.append(f"c(R)={cR} != {expect_cR}")
    anchors, _ = ea_counts(S, U, kH)
    expect_anchors = [2, 303, 505] if mut else [2, 303, 504]
    if anchors != expect_anchors:
        errs.append(f"R anchors={anchors} != {expect_anchors}")
    return errs


def check_C(mut: bool) -> list[str]:
    errs = []
    for k, exp_hist in [
        (klog(2 * L), Counter({3: 915, 2: 51})),
        (klog(H_WORD), Counter({3: 920, 2: 48})),
    ]:
        anchors, eac = ea_counts(S, U, k)
        if anchors != [2, 303, 504]:
            errs.append(f"k={k}: R anchors {anchors}")
        ea_hist = Counter(eac)
        if ea_hist != exp_hist:
            errs.append(f"k={k}: EA hist {dict(ea_hist)} != {dict(exp_hist)}")
        if 1 in ea_hist or 0 in ea_hist:
            errs.append(f"k={k}: EA has cert/refutation count")
        sac = sa_counts(S, U, k)
        sa_hist = Counter(sac)
        # SA: d==lam is the end pattern (same as EA s=0); other members are all-A.
        # No certificate (count 1) occurs.
        expected_sa = Counter({1401: 865, 1402: 6, 1403: 6, 1404: 6, 1405: 6, 1406: 6,
                               1407: 6, 1408: 6, 1409: 6, 1410: 6, 1411: 6, 1412: 6,
                               1413: 6, 1414: 6, 1415: 6, 1416: 6, 1417: 6, 1418: 3, 3: 1}) if k == 34 else Counter({
                               1407: 873, 1408: 6, 1409: 6, 1410: 6, 1411: 6, 1412: 6,
                               1413: 6, 1414: 6, 1415: 6, 1416: 6, 1417: 6, 1418: 6,
                               1419: 6, 1420: 6, 1421: 6, 1422: 6, 1423: 3, 3: 1})
        if sa_hist != expected_sa:
            errs.append(f"k={k}: SA unexpected hist {dict(sa_hist)}")
        if min(sac) < 2:
            errs.append(f"k={k}: SA min {min(sac)} < 2")

        km = contiguous_kmer_counts(S, U, k)
        km_hist = Counter(km)
        # contiguous k-mers of A^{998}C are A^k ... A^k, A^{k-1}C
        expected_a = 1401 if k == 34 else 1407
        expected_ac = 3
        got_a = km_hist.get(expected_a, 0)
        got_ac = km_hist.get(expected_ac, 0)
        if got_a != (len(km) - 1) or got_ac != 1:
            errs.append(f"k={k}: contiguous hist {dict(km_hist)} (expected {expected_a}x{len(km)-1},{expected_ac}x1)")
        if min(km) < 2:
            errs.append(f"k={k}: contiguous min {min(km)} < 2")

        # union: no count-1 member
        union_min = min(min(eac), min(sac), min(km))
        expect_union_min = 1 if mut and k == 34 else 2
        if k == 34 and union_min != expect_union_min:
            errs.append(f"k={k}: union min {union_min} != {expect_union_min}")
        if k == 32 and union_min < 2:
            errs.append(f"k={k}: union min {union_min} < 2")
    return errs


def check_D(mut: bool) -> list[str]:
    errs = []
    blocks = [(487, 500), (688, 701), (991, 999)]
    cols = [c for a, b in blocks for c in range(a, b)]
    if len(cols) != 34 or cols != sorted(set(cols)):
        errs.append("P* columns malformed")
    if len(blocks) != 3:
        errs.append("P* not 3 blocks")
    values = [U[c] for c in cols]
    anchors = [
        y for y in range(len(S))
        if all(S[(y + p) % len(S)] == v for p, v in zip(cols, values))
    ]
    expect_anchors = [2, 303] if mut else [2]
    if anchors != expect_anchors:
        errs.append(f"P* anchors {anchors} != {expect_anchors}")
    cP = count_pattern(S, cols, values)
    expect_cP = 2 if mut else 1
    if cP != expect_cP:
        errs.append(f"c(P*)={cP} != {expect_cP}")
    if S[(303 + 697) % len(S)] != "C" or U[697] != "A":
        errs.append("shadow 303 failure witness broken")
    if S[(504 + 496) % len(S)] != "C" or U[496] != "A":
        errs.append("shadow 504 failure witness broken")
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
        if link.startswith('http') or link.startswith('mailto'):
            continue
        target = os.path.normpath(os.path.join(base, link))
        exists = os.path.exists(target)
        if mut and not flipped and link.endswith('band-end-anchor-next-506.md'):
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
        print("OK: verify_506_bl_twoblock_bandL_eanext.py passed (A,B,C,D,L)")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
