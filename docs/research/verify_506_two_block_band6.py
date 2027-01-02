#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band6-506.md (stdlib only).

Checks the general pure-A end-pattern obstruction for middle-C windows W_t
in B2fam(L,h), band L < h < 2L, case (3), t >= b_2.
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band6-506.md")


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


def is_case3(L: int, k: int, q: int) -> bool:
    b1k, b2k = b1(k), b2(k)
    return (q >= b2k - 1) and (q <= L - 3 - b1k)


def is_case3b(L: int, k: int, q: int) -> bool:
    b1k, b2k = b1(k), b2(k)
    return (q >= b2k - 1) and (q <= L - 3 - b1k) and (q >= k - 1)


def check_B(mutate: bool = False) -> list[str]:
    errs = []
    # Named witnesses: pure-A end pattern shape.
    cases = [
        # (L,h,p,q,t)
        (1000, 1600, 1098, 500, 16),
        (1000, 1600, 1098, 500, 497),
        (1000, 1999, 1022, 975, 17),
        (1000, 1999, 1022, 975, 23),
    ]
    for L, h, p, q, t in cases:
        S = 'A' * p + 'C' + 'A' * q + 'C'
        lam = L - 1
        k = kS(h, L)
        b1k, b2k = b1(k), b2(k)
        if not (b2k <= t <= q):
            errs.append(f"B range bad {h,q,t}")
        if not is_case3(L, k, q):
            errs.append(f"B not case3 {h,q}")
        w = W_t(S, L, p, q, t)
        ep = end_pattern_positions(lam, k)
        all_a = all(w[j] == 'A' for j in ep)
        expect = True
        if mutate and (h, t) == (1600, 16):
            expect = False
        if all_a != expect:
            errs.append(f"B PA-shape {h,q,t} got={all_a} expect={expect}")
        # also check m bounds used in proof
        m = lam - 1 - t
        if not (m <= lam - 1 - b2k):
            errs.append(f"B right-block bound {h,q,t}")
        if not (m >= b1k + 1):
            errs.append(f"B left-block bound {h,q,t}")
    return errs


def check_C(mutate: bool = False) -> list[str]:
    errs = []
    cases = [
        (1000, 1600, 1098, 500, 16, 1534),
        (1000, 1600, 1098, 500, 497, 1534),
        (1000, 1999, 1022, 975, 17, 1942),
        (1000, 1999, 1022, 975, 23, 1942),
    ]
    for L, h, p, q, t, expected_c_ep in cases:
        S = 'A' * p + 'C' + 'A' * q + 'C'
        lam = L - 1
        k = kS(h, L)
        b1k, b2k = b1(k), b2(k)
        y0 = p - L + 2
        w = W_t(S, L, p, q, t)
        ep = end_pattern_positions(lam, k)
        c_ep = subpattern_count(S, w, ep)
        lb = q - b2k + 1
        expect_lb = True
        expect_anchor = True
        expect_count = (c_ep == expected_c_ep)
        if mutate and (h, t) == (1999, 17):
            expect_count = False
        if c_ep < lb and expect_lb:
            errs.append(f"C lb fail {h,q,t} c_ep={c_ep} lb={lb}")
        # check explicit anchor family y0+s
        for s in [b2k, b2k + 1, q - 1, q]:
            y = y0 + s
            ok = True
            for j in ep:
                if S[(y + j) % h] != 'A':
                    ok = False
                    break
            if not ok and expect_anchor:
                errs.append(f"C anchor fail {h,q,t} s={s}")
                break
        if not expect_count:
            errs.append(f"C mutated count check {h,q,t}")
        # case (3b) lower bound
        if is_case3b(L, k, q):
            if c_ep < b1k:
                errs.append(f"C case3b lb {h,q,t} c_ep={c_ep} b1={b1k}")
    return errs


def check_D(mutate: bool = False) -> list[str]:
    errs = []
    cases = [
        (1000, 1600, 1098, 500, 16),
        (1000, 1600, 1098, 500, 497),
        (1000, 1999, 1022, 975, 17),
    ]
    for L, h, p, q, t in cases:
        S = 'A' * p + 'C' + 'A' * q + 'C'
        lam = L - 1
        k = kS(h, L)
        b1k, b2k = b1(k), b2(k)
        r = L - 2 - q
        if not is_case3b(L, k, q):
            errs.append(f"D not case3b {h,q,t}")
        if not (b2k <= t <= min(q, r - 1)):
            errs.append(f"D range {h,q,t}")
        w = W_t(S, L, p, q, t)
        cW = cyclic_count(S, w)
        ep = end_pattern_positions(lam, k)
        c_ep = subpattern_count(S, w, ep)
        min_k = min_contiguous_kmer(S, w, k)
        expect_cW = 1
        expect_min = True
        expect_ep = True
        if mutate and (h, t) == (1600, 497):
            expect_cW = 2
        if cW != expect_cW:
            errs.append(f"D cW {h,q,t} got={cW} expect={expect_cW}")
        if (min_k >= 2) != expect_min:
            errs.append(f"D min_k {h,q,t} got={min_k}")
        if (c_ep >= b1k >= 2) != expect_ep:
            errs.append(f"D c_ep {h,q,t} got={c_ep} b1={b1k}")
    # non-unique boundary case
    L, h, p, q, t = 1000, 1999, 1022, 975, 23
    S = 'A' * p + 'C' + 'A' * q + 'C'
    w = W_t(S, L, p, q, t)
    cW = cyclic_count(S, w)
    if not mutate:
        if cW != 2:
            errs.append(f"D boundary non-unique cW={cW}")
    return errs


def check_E(mutate: bool = False) -> list[str]:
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
            if not is_case3(L, k, q):
                continue
            S = 'A' * p + 'C' + 'A' * q + 'C'
            y0 = p - L + 2
            ep_pos = end_pattern_positions(lam, k)
            # Use a representative pure-A t.
            t0 = b2k
            w0 = W_t(S, L, p, q, t0)
            # Shape: all A at end-pattern positions for any t in [b2k,q]
            # Check representative and boundary t=q.
            for t in [b2k, q]:
                if t < b2k or t > q:
                    continue
                w = W_t(S, L, p, q, t)
                for j in ep_pos:
                    if w[j] != 'A':
                        errs.append(f"E shape h={h} q={q} t={t} j={j}")
                        if len(errs) > 20:
                            return errs
                # also verify bounds from proof
                m = lam - 1 - t
                if m < b1k:
                    errs.append(f"E left bound h={h} q={q} t={t} m={m} b1={b1k}")
                if m > lam - 1 - b2k:
                    errs.append(f"E right bound h={h} q={q} t={t}")
            # PA-OBS anchor family: every y0+s, s=b2k..q anchors the all-A end pattern.
            # Check all s in range (cheap).
            for s in range(b2k, q + 1):
                y = y0 + s
                ok = True
                # left block
                # y+b1k-1 must be <= p-1 and >=0
                if y < 0 or y + b1k - 1 >= p:
                    ok = False
                # right block
                rb_start = y + lam - b2k
                rb_end = y + lam - 1
                if rb_start < p + 1 or rb_end > h - 2:
                    ok = False
                if ok:
                    # verify actual characters
                    for j in ep_pos:
                        if S[(y + j) % h] != 'A':
                            ok = False
                            break
                if not ok:
                    errs.append(f"E anchor family h={h} q={q} s={s}")
                    if len(errs) > 20:
                        return errs
            # Count lower bound (compute once per (h,q); end pattern is t-independent)
            c_ep = subpattern_count(S, w0, ep_pos)
            lb = q - b2k + 1
            expect_lb = (c_ep >= lb)
            if mutate and h == 1600 and q == 500:
                expect_lb = (c_ep < lb)
            if not expect_lb:
                errs.append(f"E c_ep lb h={h} q={q} c_ep={c_ep} lb={lb}")
                if len(errs) > 20:
                    return errs
            if is_case3b(L, k, q):
                if c_ep < b1k:
                    errs.append(f"E case3b b1 lb h={h} q={q} c_ep={c_ep} b1={b1k}")
                    if len(errs) > 20:
                        return errs
    return errs


def check_L() -> list[str]:
    errs = []
    text = NOTE.read_text(encoding="utf-8")
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        ref = m.group(1)
        if ref.startswith("http") or ref.startswith("#") or ref.startswith("mailto:"):
            continue
        path = ref.split("#", 1)[0]
        if not path:
            continue
        p = (NOTE.parent / path).resolve()
        if not p.exists():
            errs.append(f"L missing link target: {ref}")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    checks = [
        ("A", check_A),
        ("B", lambda: check_B(args.mutate)),
        ("C", lambda: check_C(args.mutate)),
        ("D", lambda: check_D(args.mutate)),
        ("E", lambda: check_E(args.mutate)),
        ("L", check_L),
    ]
    failed = []
    for name, fn in checks:
        errs = fn()
        if errs:
            failed.append((name, errs))
            print(f"FAIL {name}")
            for e in errs[:10]:
                print(" -", e)
        else:
            print(f"OK {name}")
    if failed:
        if args.mutate:
            # in mutate mode we expect failures
            print(f"OK mutate: {len(failed)} blocks caught mutations")
            return 1
        return 1
    if args.mutate:
        print("MUTATION NOT CAUGHT")
        return 2
    print("OK: verify_506_two_block_band6.py passed (A,B,C,D,E,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
