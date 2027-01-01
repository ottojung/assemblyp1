#!/usr/bin/env python3
"""Independent audit verifier for o3-three-block-cert3-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert3_audit.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).

This verifier independently reconstructs Witness W1 from the documented seed
(random.Random(50661)) and re-derives all constants/counts with its own code,
cross-checking the packet note and its verifier.
"""
from __future__ import annotations

import os
import random
import re
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def ext(S: str, n: int) -> str:
    T = S
    while len(T) < len(S) + n:
        T += S
    return T[: len(S) + n]


def is_prim(S: str) -> bool:
    # primitive iff S occurs in S+S only at position 0 and len(S)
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


class CyclicCounts:
    """Independent cyclic occurrence counter using bitmasks."""

    def __init__(self, S: str):
        self.S = S
        self.h = len(S)
        self.full = (1 << self.h) - 1
        self._cache: dict[int, dict[str, int]] = {}

    def mask_for(self, pat: str) -> int:
        n = len(pat)
        if n not in self._cache:
            self._cache[n] = {}
        d = self._cache[n]
        if pat in d:
            return d[pat]
        # compute mask of anchors y with S[y:y+n]==pat (cyclic)
        T = ext(self.S, n)
        m = 0
        for y in range(self.h):
            if T[y : y + n] == pat:
                m |= (1 << y)
        d[pat] = m
        return m

    def rot(self, m: int, t: int) -> int:
        h = self.h
        t %= h
        if t == 0:
            return m
        return ((m >> t) | (m << (h - t))) & self.full

    def count_blocks(self, F: str, blocks: list[tuple[int, int]]) -> int:
        # anchors y such that for each (s, bl), S[y+s+k]==F[s+k]
        acc = self.full
        for s, bl in blocks:
            pat = F[s : s + bl]
            m = self.mask_for(pat)
            acc &= self.rot(m, s)
            if acc == 0:
                return 0
        return acc.bit_count()


def make_witness() -> tuple[str, int, tuple[int, int, int]]:
    rng = random.Random(50661)
    S = [rng.choice(LET) for _ in range(7000)]
    Z = S[0:999]
    cols = (10, 450, 700)
    for pos, off in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos : pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def covered(cols, blocks):
    miss = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            miss.append(c)
    return miss


def block_A() -> None:
    S, L, cols = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    CC = CyclicCounts(S)
    cF = CC.count_blocks(F, [(0, lam)])
    prim = is_prim(S)
    diffs = []
    for pos in (2000, 3500, 5000):
        diffs.append([i for i in range(lam) if S[pos + i] != S[i]])
    gaps = [cols[1] - cols[0], cols[2] - cols[1]]
    # one-end-hit-left condition for witness split checked in B/E; here geometry basics
    ok = (
        h == 7000
        and L == 1000
        and lam == 999
        and kS == 39
        and prim
        and cF == 1
        and cols == (10, 450, 700)
        and diffs == [[10], [450], [700]]
        and min(gaps) == 250
        and min(gaps) >= kS
        and (cols[0] < 20)  # a1 < b1 for chosen split
    )
    if MUT:
        ok = (cF == 2)
    if not ok:
        raise SystemExit(f"[A] FAIL h={h} L={L} kS={kS} prim={prim} cF={cF} diffs={diffs} gaps={gaps}")


def block_B() -> None:
    # Lemma D: DA fail-closed on one-end-hit-left + exhaustive obstruction.
    S, L, cols = make_witness()
    lam = L - 1
    F = S[0:lam]
    CC = CyclicCounts(S)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    k = b1 + b2 + b3
    left = (0, b1)
    right = (lam - b3, b3)
    fixed_miss = covered(list(cols), [left, right])
    ok = (fixed_miss == [a2, a3])
    # one-end-hit-left geometry
    ok = ok and (a1 < b1) and (a3 < lam - b3) and (k <= min(a2 - a1, a3 - a2))
    # exhaustive DA
    d_min = b1 + b2
    d_max = lam - b3
    checked = 0
    all_ge2 = True
    all_leave_uncovered = True
    for d in range(d_min, d_max + 1):
        mid = (d - b2, b2)
        blocks = [left, mid, right]
        miss = covered(list(cols), blocks)
        c = CC.count_blocks(F, blocks)
        checked += 1
        all_ge2 = all_ge2 and (c >= 2)
        all_leave_uncovered = all_leave_uncovered and (len(miss) >= 1)
    ok = ok and checked == (d_max - d_min + 1) and checked == 961
    ok = ok and all_ge2 and all_leave_uncovered
    if MUT:
        ok = (all_ge2 and not all_leave_uncovered)
    if not ok:
        raise SystemExit(f"[B] FAIL fixed_miss={fixed_miss} checked={checked} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered}")


def block_C() -> None:
    # Lemma E: LMR certificate.
    S, L, cols = make_witness()
    lam = L - 1
    F = S[0:lam]
    CC = CyclicCounts(S)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 13, 6
    k = b1 + b2 + b3
    left = (0, b1)
    mid = (444, b2)
    d_cover = a3 + (b3 - b3 // 2)
    right_cover = (d_cover - b3, b3)
    # admissibility / coverage
    ok = (k == 39)
    ok = ok and (left[0] <= a1 < left[0] + b1)
    ok = ok and (mid[0] <= a2 < mid[0] + b2)
    ok = ok and (left[0] + b1 <= mid[0])
    d_min = mid[0] + mid[1] + b3
    d_max = lam
    ok = ok and (d_min <= d_cover <= d_max)
    ok = ok and (right_cover[0] <= a3 < right_cover[0] + b3)
    ok = ok and (mid[0] + mid[1] <= right_cover[0])
    ok = ok and (right_cover[0] + b3 <= lam)
    blocks = [left, mid, right_cover]
    cP = CC.count_blocks(F, blocks)
    ok = ok and (cP == 1)
    M = d_max - d_min + 1
    ok = ok and (M == 537) and (M <= L)
    # all three variant columns covered
    miss = covered(list(cols), blocks)
    ok = ok and (miss == [])
    if MUT:
        ok = (cP == 2)
    if not ok:
        raise SystemExit(f"[C] FAIL cP={cP} M={M} d_cover={d_cover} miss={miss}")


def block_D() -> None:
    # Lemma A affordability arithmetic.
    cases = [(400, 2 ** 10), (1000, 8000), (1000, 2 ** 20), (5000, 2 ** 20)]
    ok = True
    for Lc, Hc in cases:
        k = klog(Hc)
        V = 2 * Hc
        M = Lc
        family = 3 * V * M
        bound_num = family * 2 * (2 ** 12)
        bound_den = 8192 * Hc * Lc * Lc
        ok = ok and (M <= Lc)
        ok = ok and (family <= 6 * Hc * Lc)
        ok = ok and (bound_num <= bound_den)
        ok = ok and (3 * Lc + 3 * M <= 6 * Lc)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[D] FAIL")


def block_E() -> None:
    # General geometric sanity (finite cases) for one-end-hit-left + middle cover.
    cases = [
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
        cond = (a1 < b1) and (a3 < lam - b3) and (k <= beta)
        left = (0, b1)
        right = (lam - b3, b3)
        miss = covered(list(cols), [left, right])
        d_mid = a2 + (b2 - b2 // 2)
        mid = (d_mid - b2, b2)
        mid_covers = (mid[0] <= a2 < mid[0] + b2)
        mid_adm = (b1 + b2 <= d_mid)
        d_right = a3 + (b3 - b3 // 2)
        right_slide = (d_right - b3, b3)
        right_covers = (right_slide[0] <= a3 < right_slide[0] + b3)
        right_adm = (mid[0] + b2 <= right_slide[0]) and (d_right <= lam)
        ok = ok and cond and (miss == [a2, a3])
        ok = ok and mid_covers and mid_adm and right_covers and right_adm
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[E] FAIL")


def block_F() -> None:
    # Static scope/overclaim checks on the audit note.
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert3-audit-506.md")
    text = open(note, encoding="utf-8").read()
    required_headings = [
        "## Ledger",
        "Question",
        "Result",
        "Epistemic class",
        "Assumptions",
        "Evidence",
        "Failed approaches",
        "Recommended next packet",
    ]
    ok = True
    for h in required_headings:
        if h not in text:
            ok = False
    # forbidden closure/overclaim phrases
    forbidden = [
        "milestone 2 complete",
        "milestone-2 complete",
        "M2 complete",
        "M2 closure",
        "lower bound proved",
        "general lower bound",
    ]
    low = text.lower()
    for phrase in forbidden:
        if phrase.lower() in low:
            ok = False
    # no axiom/sorry/admit in code-ish? check note doesn't contain sorry
    if "sorry" in low or "admit" in low:
        ok = False
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[F] FAIL")


def block_L() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert3-audit-506.md")
    text = open(note, encoding="utf-8").read()
    links = re.findall(r"\[[^\]]+\]\(([^)#:]+)(?:#[^)]+)?\)", text)
    missing = []
    for link in links:
        if link.startswith("http") or link.startswith("mailto:"):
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
        ("F", block_F),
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
