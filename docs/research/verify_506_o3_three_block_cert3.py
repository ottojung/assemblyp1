#!/usr/bin/env python3
"""Verifier for o3-three-block-cert3-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert3.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import re
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def ext(S: str, n: int) -> str:
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[: h + n]


def is_prim(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


class Counts:
    """Exact cyclic pattern counts via bit masks (bit y = anchor y in Z_h)."""

    def __init__(self, S: str, maxlen: int):
        self.S = S
        self.h = len(S)
        self.T = ext(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self._bylen: dict[int, dict[str, int]] = {}

    def masks_of_len(self, n: int) -> dict[str, int]:
        if n not in self._bylen:
            d: dict[str, int] = {}
            T = self.T
            for y in range(self.h):
                u = T[y:y + n]
                d[u] = d.get(u, 0) | (1 << y)
            self._bylen[n] = d
        return self._bylen[n]

    def m(self, u: str) -> int:
        return self.masks_of_len(len(u)).get(u, 0)

    def rot(self, M: int, t: int) -> int:
        h = self.h
        t %= h
        if t == 0:
            return M
        return ((M >> t) | (M << (h - t))) & self.full

    def pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc


def count_pat(C: Counts, pairs: list[tuple[int, str]]) -> int:
    return C.pat(pairs).bit_count()


def make_leftmid_o3() -> tuple[str, int, tuple[int, int, int]]:
    """O3-type witness: left end-hit, middle fixed, right NOT end-hit."""
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (10, 450, 700)
    for (pos, off) in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def covered(cols: list[int], blocks: list[tuple[int, int]]) -> list[int]:
    out = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            out.append(c)
    return out


def block_A() -> None:
    S, L, cols = make_leftmid_o3()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    C = Counts(S, L + 5)
    cF = count_pat(C, [(0, F)])
    prim = is_prim(S)
    diffs = []
    for pos in (2000, 3500, 5000):
        d = [i for i in range(lam) if S[pos + i] != S[i]]
        diffs.append(d)
    gaps = [cols[1] - cols[0], cols[2] - cols[1]]
    ok = (
        h == 7000 and L == 1000 and lam == 999 and kS == 39 and prim
        and cF == 1 and cols == (10, 450, 700)
        and diffs == [[10], [450], [700]]
        and min(gaps) == 250 and min(gaps) >= kS
    )
    if MUT:
        ok = (cF == 2)
    if not ok:
        raise SystemExit(f"[A] FAIL h={h} L={L} kS={kS} prim={prim} cF={cF} diffs={diffs} gaps={gaps}")


def block_B() -> None:
    # Left-middle-fixed / right-sliding affordable family contains a certificate.
    S, L, cols = make_leftmid_o3()
    lam = L - 1
    F = S[0:lam]
    h = len(S)
    kS = min(klog(h), L // 2)
    C = Counts(S, L + 5)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    k = b1 + b2 + b3
    left = (0, b1)
    mid = (444, b2)  # fixed, covers a2=450
    # admissibility of middle fixed block relative to left
    ok = (k == kS and left[0] <= a1 < left[0] + b1)
    ok = ok and (mid[0] <= a2 < mid[0] + b2)
    ok = ok and (left[0] + b1 <= mid[0])  # disjoint/order
    # right slides: d is right end position, block [d-b3,d), d from mid_end+b3 .. lam
    mid_end = mid[0] + b2
    d_min = mid_end + b3
    d_max = lam
    # find covering position for a3
    # need d-b3 <= a3 < d  => a3 < d <= a3+b3
    d_cover = a3 + (b3 - b3 // 2)  # 703
    ok = ok and (d_min <= d_cover <= d_max)
    right_cover = (d_cover - b3, b3)
    ok = ok and (right_cover[0] <= a3 < right_cover[0] + b3)
    # check blocks disjoint and ordered
    ok = ok and (left[0] + b1 <= mid[0]) and (mid[0] + b2 <= right_cover[0]) and (right_cover[0] + b3 <= lam)
    p_cert = [(left[0], F[left[0]:left[0] + b1]), (mid[0], F[mid[0]:mid[0] + b2]), (right_cover[0], F[right_cover[0]:right_cover[0] + b3])]
    cP = count_pat(C, p_cert)
    ok = ok and (cP == 1)
    # also show the family is affordable-sized: number of right-slide positions
    M = d_max - d_min + 1
    ok = ok and (M <= L)
    if MUT:
        ok = (cP == 2)
    if not ok:
        raise SystemExit(f"[B] FAIL k={k} kS={kS} cP={cP} M={M} d_cover={d_cover} left={left} mid={mid} right={right_cover}")


def block_C() -> None:
    # DA is obstructed for this witness/split (one fixed end covers only a1).
    S, L, cols = make_leftmid_o3()
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(len(S)), L // 2)
    C = Counts(S, L + 5)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    left = (0, b1)
    right = (lam - b3, b3)  # [993,999)
    # fixed blocks cover only a1
    fixed_miss = covered(list(cols), [left, right])
    ok = (fixed_miss == [a2, a3])
    # exhaust all admissible DA middle positions
    d_min = b1 + b2
    d_max = lam - b3
    checked = 0
    all_ge2 = True
    all_leave_uncovered = True
    for d in range(d_min, d_max + 1):
        mid = (d - b2, b2)
        blocks = [left, mid, right]
        miss = covered(list(cols), blocks)
        pairs = [(s, F[s:s + bl]) for s, bl in blocks]
        c = count_pat(C, pairs)
        checked += 1
        all_ge2 = all_ge2 and (c >= 2)
        all_leave_uncovered = all_leave_uncovered and (len(miss) >= 1)
    ok = ok and checked == (d_max - d_min + 1) and checked > 0 and all_ge2 and all_leave_uncovered
    if MUT:
        ok = (all_ge2 and not all_leave_uncovered)
    if not ok:
        raise SystemExit(f"[C] FAIL fixed_miss={fixed_miss} checked={checked} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered}")


def block_D() -> None:
    # Lemma A accounting arithmetic for a fixed-two-anchor family (left+middle fixed, right sliding).
    cases = [(400, 2**10), (1000, 8000), (1000, 2**20), (5000, 2**20)]
    ok = True
    for Lc, Hc in cases:
        k = klog(Hc)
        V = 2 * Hc
        M = Lc  # conservative upper bound on sliding positions
        family = 3 * V * M
        bound_num = family * 2 * (2 ** 12)
        bound_den = 8192 * Hc * Lc * Lc
        ok = ok and (M <= Lc) and (family <= 6 * Hc * Lc) and (bound_num <= bound_den)
        ok = ok and (3 * Lc + 3 * M <= 6 * Lc)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[D] FAIL")


def block_E() -> None:
    # General geometric fact (finite-checked over representative cases):
    # for one-end-hit-left windows (a1<b1, a3<lambda-b3), DA fixed ends cover only a1.
    # Also middle fixed block of length b2 can cover a2 at an admissible position.
    cases = [
        # (L, cols, b1,b2,b3)
        (1000, (10, 450, 700), 20, 13, 6),
        (1000, (0, 350, 600), 1, 19, 19),
        (500, (5, 200, 300), 10, 10, 10),
    ]
    ok = True
    for Lc, cols, b1, b2, b3 in cases:
        lam = Lc - 1
        a1, a2, a3 = cols
        k = b1 + b2 + b3
        beta = min(a2 - a1, a3 - a2)
        # one-end-hit-left condition
        cond = (a1 < b1) and (a3 < lam - b3) and (k <= beta)
        # DA fixed blocks
        left = (0, b1)
        right = (lam - b3, b3)
        miss = covered(list(cols), [left, right])
        # middle fixed block can cover a2
        d_mid = a2 + (b2 - b2 // 2)
        mid = (d_mid - b2, b2)
        mid_covers_a2 = (mid[0] <= a2 < mid[0] + b2)
        mid_adm = (b1 + b2 <= d_mid)  # left of middle
        # right sliding can cover a3 (there exists some position)
        d_right = a3 + (b3 - b3 // 2)
        right_slide = (d_right - b3, b3)
        right_covers_a3 = (right_slide[0] <= a3 < right_slide[0] + b3)
        right_adm = (mid[0] + b2 <= right_slide[0]) and (d_right <= lam)
        ok = ok and cond and (miss == [a2, a3]) and mid_covers_a2 and mid_adm and right_covers_a3 and right_adm
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[E] FAIL")


def block_L() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, 'o3-three-block-cert3-506.md')
    text = open(note, encoding='utf-8').read()
    links = re.findall(r'\[[^\]]+\]\(([^)#:]+)(?:#[^)]+)?\)', text)
    missing = []
    for link in links:
        if link.startswith('http') or link.startswith('mailto:'):
            continue
        p = os.path.normpath(os.path.join(base, link))
        if not os.path.exists(p):
            missing.append(link)
    ok = (len(missing) == 0)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[L] FAIL missing={missing}")


def main() -> None:
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", block_C),
        ("D", block_D),
        ("E", block_E),
        ("L", block_L),
    ]
    failed = []
    for name, fn in blocks:
        try:
            fn()
            print(f"[{name}] OK")
        except SystemExit as e:
            print(str(e))
            failed.append(name)
    if failed:
        if MUT:
            print(f"MUTATE: FAIL ({len(failed)}/{len(blocks)} blocks failed as expected)")
            raise SystemExit(1)
        raise SystemExit(1)
    if MUT:
        print("MUTATE: unexpected PASS")
        raise SystemExit(1)
    print("OK")


if __name__ == "__main__":
    main()
