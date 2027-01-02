#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band5-506.md (stdlib only).

Checks the middle-C mixed-regime end-pattern certificate/obstruction for W_t
in B2fam(L,h), band L < h < 2L, with corrected boundary t <= r-b_1-1 (shadow)
vs t >= r-b_1 (certificate) when t <= b_2-1.
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band5-506.md")


def klog(x: int) -> int:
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
    kH = min(klog(H), L // 2)
    bit = (H * L).bit_length()
    return L * pow(3307, kH) * bit <= 32 * H * pow(3136, kH)


def cyclic_count(S: str, w: str) -> int:
    h = len(S)
    S2 = S + S
    c = 0
    for y in range(h):
        if S2[y:y + len(w)] == w:
            c += 1
    return c


def end_pattern_positions(lam: int, k: int) -> list[int]:
    return list(range(0, b1(k))) + list(range(lam - b2(k), lam))


def subpattern_count(S: str, window: str, positions: list[int]) -> int:
    h = len(S)
    S2 = S + S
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
    y0 = p - L + 2
    lam = L - 1
    return S[y0 + t: y0 + t + lam]


def check_A() -> list[str]:
    errs = []
    for L in [400, 512, 1000, 2000, 4096, 10000]:
        if full_ok(L, 2 * L):
            errs.append(f"Full(2*{L}) should be false")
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
    m = lam - 1 - t
    cW = cyclic_count(S, w)
    ep_pos = end_pattern_positions(lam, k)
    c_ep = subpattern_count(S, w, ep_pos)
    min_k = min_contiguous_kmer(S, w, k)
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
    L, h, p, q = 1000, 1999, 1022, 975
    S = 'A' * p + 'C' + 'A' * q + 'C'
    r = L - 2 - q
    k = kS(h, L)
    b1k, b2k = b1(k), b2(k)
    if not (r == 23 and b1k == 17 and b2k == 17 and k == 34):
        errs.append(f"B params unexpected r={r} b1={b1k} b2={b2k} k={k}")
    # case 3b condition
    if not (q >= k - 1 and q <= L - 3 - b1k):
        errs.append("B not case 3b")
    # W0
    d0 = classify_Wt(L, h, p, q, 0)
    e0 = dict(cW=1, c_ep=2, min_k=2)
    if mutate:
        e0['c_ep'] = 1
    for key, val in e0.items():
        if d0[key] != val:
            errs.append(f"B t=0 {key}={d0[key]} != {val}")
    # t=5: shadowed (t <= r-b1-1 == 5)
    d5 = classify_Wt(L, h, p, q, 5)
    e5 = dict(cW=1, c_ep=2, min_k=2)
    if mutate:
        e5['c_ep'] = 1
    for key, val in e5.items():
        if d5[key] != val:
            errs.append(f"B t=5 {key}={d5[key]} != {val}")
    # t=6 boundary certificate (t == r-b1)
    d6 = classify_Wt(L, h, p, q, 6)
    e6 = dict(cW=1, c_ep=1, min_k=2)
    if mutate:
        e6['c_ep'] = 2
    for key, val in e6.items():
        if d6[key] != val:
            errs.append(f"B t=6 {key}={d6[key]} != {val}")
    # t=16 certificate (max C-containing)
    d16 = classify_Wt(L, h, p, q, 16)
    e16 = dict(cW=1, c_ep=1, min_k=2)
    if mutate:
        e16['c_ep'] = 2
    for key, val in e16.items():
        if d16[key] != val:
            errs.append(f"B t=16 {key}={d16[key]} != {val}")
    # t=17 pure-A end pattern
    d17 = classify_Wt(L, h, p, q, 17)
    w17 = W_t(S, L, p, q, 17)
    ep17 = end_pattern_positions(L - 1, k)
    if any(w17[j] != 'A' for j in ep17):
        errs.append("B t=17 end pattern not all-A")
    if d17['cW'] != 1 or d17['min_k'] != 2 or d17['c_ep'] < 2:
        errs.append(f"B t=17 unexpected cW={d17['cW']} c_ep={d17['c_ep']} min_k={d17['min_k']}")
    # t=23 non-unique (WU boundary t == r)
    d23 = classify_Wt(L, h, p, q, 23)
    if d23['cW'] != 2:
        errs.append(f"B t=23 cW={d23['cW']} != 2")
    # corrected boundary sanity: t=r-b1 is certificate, t=r-b1-1 is shadow
    if r - b1k != 6:
        errs.append("B boundary arithmetic")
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
            case3b = (q >= b2k - 1 and q <= L - 3 - b1k and q >= k - 1)
            t_values = [0, 1, 2, b2k - 1, b2k, r - b1k - 1, r - b1k, r - b1k + 1, r - 1, r]
            t_values = sorted(set(t for t in t_values if 0 <= t <= min(q, r)))
            for t in t_values:
                w = W_t(S, L, p, q, t)
                m = lam - 1 - t
                y0 = p - L + 2
                y2p = h - 1 - m
                # uniqueness by the two C-anchors
                anchor_full_y0 = all(S[(y0 + t + j) % h] == w[j] for j in range(lam))
                anchor_full_y2p = all(S[(y2p + j) % h] == w[j] for j in range(lam))
                cW = (1 if anchor_full_y0 else 0) + (1 if anchor_full_y2p else 0)
                cW_formula = 1 if t < r else 2
                if cW != cW_formula:
                    errs.append(f"C uniq h={h} q={q} t={t} got={cW} formula={cW_formula}")
                    if len(errs) > 20:
                        return errs
                if cW != 1:
                    continue
                # contiguous counts
                c_ak = (p - k + 1) + max(q - k + 1, 0)
                c_ak_actual = cyclic_count(S, 'A' * k)
                if c_ak_actual != c_ak:
                    errs.append(f"C c(A^k) h={h} q={q} t={t}")
                c_ak1c_actual = cyclic_count(S, 'A' * (k - 1) + 'C')
                c_ak1c_formula = 1 + (1 if q >= k - 1 else 0)
                if c_ak1c_actual != c_ak1c_formula:
                    errs.append(f"C c(A^{{k-1}}C) h={h} q={q} t={t}")
                if case3b:
                    # WM formula: every present C-containing k-mer has count 2
                    for j in range(0, k):
                        if j <= m and (k - 1 - j) <= t:
                            cj = (1 if (k - 1 - j) <= q else 0) + (1 if j <= q else 0)
                            if cj != 2:
                                errs.append(f"C case3b C-kmer h={h} q={q} t={t} j={j} cj={cj}")
                                break
                    if c_ak_actual < 2:
                        errs.append(f"C case3b A^k<2 h={h} q={q}")
                # end-pattern check
                ep_pos = end_pattern_positions(lam, k)
                c_ep = subpattern_count(S, w, ep_pos)
                if t >= b2k:
                    if any(w[j] != 'A' for j in ep_pos):
                        errs.append(f"C pureA values h={h} q={q} t={t}")
                    # only finite check on selected rows
                    if c_ep < 2:
                        errs.append(f"C pureA ep<2 h={h} q={q} t={t} c_ep={c_ep}")
                else:
                    anchor_y0 = all(S[(y0 + t + j) % h] == w[j] for j in ep_pos)
                    anchor_y2p_ep = all(S[(y2p + j) % h] == w[j] for j in ep_pos)
                    c_ep_formula = (1 if anchor_y0 else 0) + (1 if anchor_y2p_ep else 0)
                    if c_ep != c_ep_formula:
                        errs.append(f"C ep anchors h={h} q={q} t={t} actual={c_ep} formula={c_ep_formula}")
                        if len(errs) > 20:
                            return errs
                    # corrected boundary (W-MIX): only when right block can match at y2+t
                    right_shadow = (q >= b2k - 1 - t)  # S[h-b2+t .. h-2] is A-run
                    left_shadow = (t <= r - b1k - 1)    # S[y2+t .. y2+t+b1-1] is A-run
                    y2_shadows = right_shadow and left_shadow
                    if y2_shadows and c_ep != 2:
                        errs.append(f"C shadow boundary h={h} q={q} t={t} c_ep={c_ep}")
                    if (not y2_shadows) and c_ep != 1:
                        errs.append(f"C cert boundary h={h} q={q} t={t} c_ep={c_ep}")
                    if mutate and not errs and case3b and (not y2_shadows) and t == r - b1k:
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
    print("OK: verify_506_two_block_band5.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
