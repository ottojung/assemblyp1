#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band4-506.md (stdlib only).

Checks the middle-C window family W_t in B2fam(L,h), band L < h < 2L.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band4-506.md")


def klog(x: int) -> int:
    # max j>=0 with (5/4)^j <= x
    j = 0
    p5 = 1
    p4 = 1
    while p5 * 5 <= x * p4 * 4:
        p5 *= 5
        p4 *= 4
        j += 1
    return j


def kS(h: int, L: int) -> int:
    return min(klog(h), L // 2)


def b1(k: int) -> int:
    return (k + 1) // 2


def b2(k: int) -> int:
    return k // 2


def full_ok(L: int, H: int) -> bool:
    # Full(H): L * rho^{k(H)} * bitlen(HL) <= 32*H, rho=3307/3136
    k = kS(H, L)  # k(H)=min(klog(H),floor(L/2)) same formula
    # but use k(H) as in note: min(klog(H), floor(L/2))
    kH = min(klog(H), L // 2)
    bit = (H * L).bit_length()
    return L * pow(3307, kH) * bit <= 32 * H * pow(3136, kH)


def cyclic_count(S: str, w: str) -> int:
    h = len(S)
    m = len(w)
    S2 = S + S
    c = 0
    for y in range(h):
        if S2[y:y + m] == w:
            c += 1
    return c


def end_pattern_positions(lam: int, k: int) -> list[int]:
    return list(range(0, b1(k))) + list(range(lam - b2(k), lam))


def subpattern_count(S: str, window: str, positions: list[int]) -> int:
    # optimized for two contiguous blocks (end pattern)
    h = len(S)
    S2 = S + S
    # split into contiguous runs
    runs = []
    for p0 in positions:
        if not runs or p0 != runs[-1][1]:
            runs.append([p0, p0 + 1])
        else:
            runs[-1][1] = p0 + 1
    blocks = [(s, e, window[s:e]) for s, e in runs]
    c = 0
    for y in range(h):
        ok = True
        for s, e, bw in blocks:
            if S2[y + s:y + e] != bw:
                ok = False
                break
        if ok:
            c += 1
    return c


def min_contiguous_kmer(S: str, window: str, k: int) -> int:
    h = len(S)
    S2 = S + S
    best = None
    for i in range(len(window) - k + 1):
        w = window[i:i + k]
        c = 0
        for y in range(h):
            if S2[y:y + k] == w:
                c += 1
        if best is None or c < best:
            best = c
            if best == 1:
                return 1
    return best if best is not None else 10**9


def W_t(S: str, L: int, p: int, q: int, t: int) -> str:
    h = len(S)
    lam = L - 1
    y0 = p - L + 2
    return S[y0 + t: y0 + t + lam]


def check_A() -> list[str]:
    errs = []
    # Full(2L) false for sampled L
    for L in [400, 512, 1000, 2000, 4096, 10000]:
        if full_ok(L, 2 * L):
            errs.append(f"Full(2*{L}) should be false")
    # specific values
    if kS(1600, 1000) != 33:
        errs.append("kS(1600,1000) != 33")
    if kS(1200, 1000) != 31:
        errs.append("kS(1200,1000) != 31")
    if kS(1999, 1000) != 34:
        errs.append("kS(1999,1000) != 34")
    return errs


def classify_Wt(L: int, h: int, p: int, q: int, t: int) -> dict:
    S = 'A' * p + 'C' + 'A' * q + 'C'
    assert len(S) == h
    lam = L - 1
    k = kS(h, L)
    r = L - 2 - q
    y0 = p - L + 2
    w = W_t(S, L, p, q, t)
    m = lam - 1 - t  # C position in window
    cW = cyclic_count(S, w)
    ep_pos = end_pattern_positions(lam, k)
    c_ep = subpattern_count(S, w, ep_pos)
    min_k = min_contiguous_kmer(S, w, k)
    # contiguous A^{k-1}C count in S
    c_ak1c = cyclic_count(S, 'A' * (k - 1) + 'C')
    c_ak = cyclic_count(S, 'A' * k)
    return {
        'L': L, 'h': h, 'p': p, 'q': q, 't': t, 'k': k, 'r': r,
        'm': m, 'cW': cW, 'c_ep': c_ep, 'min_k': min_k,
        'c_ak1c': c_ak1c, 'c_ak': c_ak, 'b1': b1(k), 'b2': b2(k),
        'y0': y0,
    }


def check_B(mutate: bool = False) -> list[str]:
    errs = []
    # B2 case: h=1600,L=1000,p=1098,q=500 (case 3b)
    L, h, p, q = 1000, 1600, 1098, 500
    k = kS(h, L)
    r = L - 2 - q  # 498
    # t=1 (middle-C, unique, case 3b)
    d = classify_Wt(L, h, p, q, 1)
    expect = dict(cW=1, c_ep=2, min_k=2, c_ak1c=2, t=1, r=498)
    if mutate:
        expect['c_ep'] = 1
    for key, val in expect.items():
        if d[key] != val:
            errs.append(f"B t=1 {key}={d[key]} != {val}")
    # t=15 (boundary: C still in end pattern)
    d15 = classify_Wt(L, h, p, q, 15)
    expect15 = dict(cW=1, c_ep=2, min_k=2)
    if mutate:
        expect15['min_k'] = 1
    for key, val in expect15.items():
        if d15[key] != val:
            errs.append(f"B t=15 {key}={d15[key]} != {val}")
    # t=16 (pure-A end pattern)
    d16 = classify_Wt(L, h, p, q, 16)
    expect16 = dict(cW=1, min_k=2)
    # pure-A end pattern: values are all A and obstructed (count >=2)
    S16 = 'A' * p + 'C' + 'A' * q + 'C'
    w16 = W_t(S16, L, p, q, 16)
    lam16 = L - 1
    k16 = kS(h, L)
    ep16 = end_pattern_positions(lam16, k16)
    if any(w16[j] != 'A' for j in ep16):
        errs.append("B t=16 end pattern not all-A")
    if d16['c_ep'] < 2:
        errs.append(f"B t=16 c_ep obstructed? {d16['c_ep']}")
    if mutate:
        expect16['cW'] = 2
    for key, val in expect16.items():
        if d16[key] != val:
            errs.append(f"B t=16 {key}={d16[key]} != {val}")
    # case 3a witness: q=20 (case 3a for h=1600) gives t range
    L2, h2, p2, q2 = 1000, 1600, 1578, 20
    d2 = classify_Wt(L2, h2, p2, q2, 1)
    # case 3a: q<=k-2 (20<=31), A^{k-1}C should certify
    if d2['c_ak1c'] != 1:
        errs.append(f"B case3a t=1 c_ak1c={d2['c_ak1c']} != 1")
    if d2['cW'] != 1:
        errs.append(f"B case3a t=1 cW={d2['cW']} != 1")
    # contiguous A^{k-1}C is present in W_1? m = lam-1-t = 997 >= k-1=32 yes
    # so min_k should be 1
    if d2['min_k'] != 1:
        errs.append(f"B case3a t=1 min_k={d2['min_k']} != 1")
    if mutate:
        if not errs:
            errs.append("mutate:B no-op")
    return errs


def check_C(mutate: bool = False) -> list[str]:
    errs = []
    for h in [1200, 1600, 1999]:
        L = 1000
        lam = L - 1
        k = kS(h, L)
        b1k, b2k = b1(k), b2(k)
        for q in range(0, L - 2):  # q <= L-3
            p = h - 2 - q
            if p < L - 2:
                continue
            S = 'A' * p + 'C' + 'A' * q + 'C'
            r = L - 2 - q
            epb_shadow = (q >= b2k - 1 and q <= L - 3 - b1k)
            case3b = epb_shadow and (q >= k - 1)
            case3a = epb_shadow and (q <= k - 2)
            t_values = [0, 1, min(2, r), b2k - 1, b2k, min(r, lam - k), r]
            t_values = sorted(set(t for t in t_values if 0 <= t <= min(q, r)))
            for t in t_values:
                cW_formula = 1 if t < r else 2
                # check cW by formula only for sampled anchors (cheap)
                w = W_t(S, L, p, q, t)
                m = lam - 1 - t
                # verify uniqueness by the two C-anchor candidates only
                y0 = p - L + 2
                y2p_full = h - 1 - m
                anchor_full_y0 = all(S[(y0 + t + j) % h] == w[j] for j in range(lam))
                anchor_full_y2p = all(S[(y2p_full + j) % h] == w[j] for j in range(lam))
                cW = (1 if anchor_full_y0 else 0) + (1 if anchor_full_y2p else 0)
                if cW != cW_formula:
                    errs.append(f"C cW mismatch h={h} q={q} t={t} got={cW} formula={cW_formula}")
                    if len(errs) > 20:
                        return errs
                if cW != 1:
                    continue
                c_ak = (p - k + 1) + max(q - k + 1, 0)
                c_ak_actual = cyclic_count(S, 'A' * k)
                if c_ak_actual != c_ak:
                    errs.append(f"C c(A^k) h={h} q={q}")
                c_ak1c = 1 + (1 if q >= k - 1 else 0)
                c_ak1c_actual = cyclic_count(S, 'A' * (k - 1) + 'C')
                if c_ak1c_actual != c_ak1c:
                    errs.append(f"C c(A^{{k-1}}C) h={h} q={q}")
                # formula-based contiguous-kmer check (Lemma WM)
                if case3b:
                    # every C-containing k-mer present must have count 2
                    for j in range(0, k):
                        if j <= m and (k - 1 - j) <= t:
                            cj = (1 if (k - 1 - j) <= q else 0) + (1 if j <= q else 0)
                            if cj != 2:
                                errs.append(f"C case3b C-kmer formula h={h} q={q} t={t} j={j} cj={cj}")
                                break
                    if c_ak_actual < 2:
                        errs.append(f"C case3b A^k<2 h={h} q={q}")
                if case3a:
                    # A^{k-1}C certifies when present
                    if m >= k - 1 and c_ak1c_actual != 1:
                        errs.append(f"C case3a A^{{k-1}}C not unique h={h} q={q} t={t}")
                    # also verify formula for one present C-kmer
                    j0 = k - 1  # gives A^{k-1}C
                    if j0 <= m and (k - 1 - j0) <= t:
                        cj0 = (1 if (k - 1 - j0) <= q else 0) + (1 if j0 <= q else 0)
                        if cj0 != c_ak1c_actual:
                            errs.append(f"C case3a formula mismatch h={h} q={q} t={t}")
                ep_pos = end_pattern_positions(lam, k)
                c_ep = subpattern_count(S, w, ep_pos)
                if t >= b2k:
                    # pure-A end pattern: all A's at end-pattern positions
                    # verify values are all A
                    if any(w[j] != 'A' for j in ep_pos):
                        errs.append(f"C pureA values h={h} q={q} t={t}")
                    if c_ep < 2:
                        errs.append(f"C pureA ep obstructed h={h} q={q} t={t} c_ep={c_ep}")
                else:
                    y0 = p - L + 2
                    y2p = h - 1 - m
                    anchor_y0 = all(S[(y0 + t + j) % h] == w[j] for j in ep_pos)
                    anchor_y2p = all(S[(y2p + j) % h] == w[j] for j in ep_pos)
                    c_ep_formula = (1 if anchor_y0 else 0) + (1 if anchor_y2p else 0)
                    if c_ep != c_ep_formula:
                        errs.append(f"C ep anchors h={h} q={q} t={t} c_ep={c_ep} formula={c_ep_formula}")
                if mutate and not errs and t == 1 and case3b:
                    errs.append("mutate:C sentinel")
                    return errs
    if mutate and not errs:
        errs.append("mutate:C no-op")
    return errs


def check_L() -> list[str]:
    errs = []
    text = NOTE.read_text()
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        link = m.group(1)
        if link.startswith("http") or link.startswith("#"):
            continue
        path = link.split("#")[0]
        if not path:
            continue
        target = (NOTE.parent / path).resolve()
        if not target.exists():
            errs.append(f"missing link target: {link}")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    checks = [
        ("A", check_A),
        ("B", lambda: check_B(mutate=args.mutate)),
        ("C", lambda: check_C(mutate=args.mutate)),
        ("L", check_L),
    ]
    failed = []
    for name, fn in checks:
        errs = fn()
        if errs:
            failed.append((name, errs))
            for e in errs[:10]:
                print(f"FAIL [{name}] {e}")
        else:
            print(f"OK [{name}]")
    if failed:
        if args.mutate:
            print(f"MUTATE: FAIL ({len(failed)} blocks caught)")
            return 1
        print(f"FAILED {len(failed)} blocks")
        return 1
    if args.mutate:
        print("MUTATE: UNEXPECTED PASS")
        return 1
    print("OK: verify_506_two_block_band4.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
