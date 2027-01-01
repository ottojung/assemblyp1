#!/usr/bin/env python3
"""Independent audit verifier for o3-three-block-cert6-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert6_audit.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).

This verifier independently reconstructs Witness W from seed random.Random(50661)
and re-derives all constants/counts, the neither-end-hit condition, the DA
fixed-end coverage, the exhaustive DA obstruction, the ITL certificate member,
the family size, and the Lemma A accounting. It also statically checks
scope/overclaim markers in this audit note and resolves relative links.
"""
from __future__ import annotations

import os
import random
import re
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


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


def make_witness() -> tuple[str, int, tuple[int, int, int]]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (300, 650, 900)
    for pos, off in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos : pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def cyclic_count(S: str, F: str) -> int:
    h = len(S)
    lam = len(F)
    c = 0
    for y in range(h):
        ok = True
        for i in range(lam):
            if S[(y + i) % h] != F[i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def count_selected(S: str, F: str, blocks: list[tuple[int, int]]) -> int:
    """Count anchors y where every selected block matches F at its offsets."""
    h = len(S)
    cnt = 0
    for y in range(h):
        ok = True
        for s, bl in blocks:
            for i in range(bl):
                if S[(y + s + i) % h] != F[s + i]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def covered(cols: list[int], blocks: list[tuple[int, int]]) -> list[int]:
    out = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            out.append(c)
    return out


def block_A() -> None:
    S, L, cols = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    prim = is_prim(S)
    cF = cyclic_count(S, F)
    diffs = []
    for pos in (2000, 3500, 5000):
        diffs.append([i for i in range(lam) if S[(pos + i) % h] != F[i]])
    gaps = [cols[1] - cols[0], cols[2] - cols[1]]
    beta = min(gaps)
    ok = (
        h == 7000
        and L == 1000
        and lam == 999
        and kS == 39
        and prim
        and cF == 1
        and cols == (300, 650, 900)
        and diffs == [[300], [650], [900]]
        and gaps == [350, 250]
        and beta == 250
        and beta >= kS
    )
    if MUT:
        ok = (cF == 2)
    if not ok:
        raise SystemExit(
            f"[A] FAIL h={h} L={L} kS={kS} prim={prim} cF={cF} diffs={diffs} gaps={gaps}"
        )


def block_B() -> None:
    # Neither-end-hit condition + DA fixed-end coverage (witness + general cases).
    cases = [
        (1000, (300, 650, 900), 20, 6, 13),
        (1000, (400, 650, 900), 10, 10, 5),
        (500, (200, 350, 480), 10, 10, 10),
    ]
    ok = True
    for Lc, cols, b1, b2, b3 in cases:
        lam = Lc - 1
        a1, a2, a3 = cols
        k = b1 + b2 + b3
        beta = min(a2 - a1, a3 - a2)
        cond = (a1 >= b1) and (a3 < lam - b3) and (k <= beta)
        left = (0, b1)
        right = (lam - b3, b3)
        miss = covered(list(cols), [left, right])
        ok = ok and cond and (miss == list(cols))
    # witness-specific stronger check
    S, L, cols = make_witness()
    lam = L - 1
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 6, 13
    left = (0, b1)
    right = (lam - b3, b3)
    ok = ok and (covered(list(cols), [left, right]) == list(cols))
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[B] FAIL neither-end-hit / DA fixed-end coverage")


def block_C() -> None:
    # ITL certificate: fixed middle/right cover a2,a3; explicit left block covers a1;
    # c(P*)=1; M<=L.
    S, L, cols = make_witness()
    lam = L - 1
    F = S[0:lam]
    h = len(S)
    kS = min(klog(h), L // 2)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 6, 13
    k = b1 + b2 + b3
    p2 = 647
    mid = (p2, b2)
    p3 = 894
    right = (p3, b3)
    d_min = 0
    d_max = p2 - b1
    d_cover = a1 - (b1 - b1 // 2)
    left_cover = (d_cover, b1)
    ok = (k == kS)
    ok = ok and (mid[0] <= a2 < mid[0] + b2)
    ok = ok and (right[0] <= a3 < right[0] + b3)
    ok = ok and (d_min <= d_cover <= d_max)
    ok = ok and (left_cover[0] <= a1 < left_cover[0] + b1)
    ok = ok and (left_cover[0] + b1 <= mid[0])
    ok = ok and (mid[0] + b2 <= right[0])
    ok = ok and (right[0] + b3 <= lam)
    p_cert = [(left_cover[0], left_cover[1]), (mid[0], mid[1]), (right[0], right[1])]
    cP = count_selected(S, F, p_cert)
    ok = ok and (cP == 1)
    M = d_max - d_min + 1
    ok = ok and (M <= L) and (M == 628)
    if MUT:
        ok = (cP == 2)
    if not ok:
        raise SystemExit(
            f"[C] FAIL k={k} kS={kS} cP={cP} M={M} d_cover={d_cover} left={left_cover} mid={mid} right={right}"
        )


def block_D() -> None:
    # DA exhaustive obstruction for Witness W.
    S, L, cols = make_witness()
    lam = L - 1
    F = S[0:lam]
    h = len(S)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 6, 13
    left = (0, b1)
    right = (lam - b3, b3)
    fixed_miss = covered(list(cols), [left, right])
    ok = (fixed_miss == list(cols))
    d_min = b1 + b2
    d_max = lam - b3
    checked = 0
    all_ge2 = True
    all_leave_uncovered = True
    min_count = 10 ** 9
    for d in range(d_min, d_max + 1):
        mid = (d - b2, b2)
        blocks = [left, mid, right]
        miss = covered(list(cols), blocks)
        c = count_selected(S, F, blocks)
        checked += 1
        all_ge2 = all_ge2 and (c >= 2)
        all_leave_uncovered = all_leave_uncovered and (len(miss) >= 1)
        min_count = min(min_count, c)
    ok = ok and checked == (d_max - d_min + 1) and checked == 961
    ok = ok and checked > 0 and all_ge2 and all_leave_uncovered
    ok = ok and (min_count >= 2)
    if MUT:
        ok = (all_ge2 and not all_leave_uncovered)
    if not ok:
        raise SystemExit(
            f"[D] FAIL fixed_miss={fixed_miss} checked={checked} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered} min_count={min_count}"
        )


def block_E() -> None:
    # Lemma A accounting arithmetic.
    cases = [(400, 2 ** 10), (1000, 8000), (1000, 2 ** 20), (5000, 2 ** 20)]
    ok = True
    for Lc, Hc in cases:
        k = klog(Hc)
        V = 2 * Hc
        M = Lc
        family = 3 * V * M
        bound_num = family * 2 * (2 ** 12)
        bound_den = 8192 * Hc * Lc * Lc
        ok = ok and (M <= Lc) and (family <= 6 * Hc * Lc)
        ok = ok and (bound_num <= bound_den)
        ok = ok and (3 * Lc + 3 * M <= 6 * Lc)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[E] FAIL")


def block_F() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert6-audit-506.md")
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
    for heading in required_headings:
        if heading not in text:
            ok = False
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
    if "sorry" in low or "admit" in low:
        ok = False
    if "**PASS**" not in text:
        ok = False
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[F] FAIL")


def block_G() -> None:
    # General geometric admissibility: neither-end-hit; middle/right cover a2,a3; left sliding covers a1.
    cases = [
        (1000, (300, 650, 900), 20, 6, 13),
        (1000, (400, 650, 900), 10, 10, 5),
        (500, (200, 350, 480), 10, 10, 10),
    ]
    ok = True
    for Lc, cols, b1, b2, b3 in cases:
        lam = Lc - 1
        a1, a2, a3 = cols
        k = b1 + b2 + b3
        beta = min(a2 - a1, a3 - a2)
        cond = (a1 >= b1) and (a3 < lam - b3) and (k <= beta)
        left = (0, b1)
        right = (lam - b3, b3)
        miss = covered(list(cols), [left, right])
        p2 = a2 - (b2 // 2)
        mid = (p2, b2)
        mid_covers_a2 = (mid[0] <= a2 < mid[0] + b2)
        p3 = a3 - (b3 // 2)
        rightblk = (p3, b3)
        right_covers_a3 = (rightblk[0] <= a3 < rightblk[0] + b3)
        ordered = (mid[0] + b2 <= rightblk[0]) and (rightblk[0] + b3 <= lam)
        d_left = a1 - (b1 - b1 // 2)
        left_slide = (d_left, b1)
        left_covers_a1 = (left_slide[0] <= a1 < left_slide[0] + b1)
        left_adm = (0 <= d_left) and (d_left + b1 <= p2)
        ok = ok and cond
        ok = ok and (miss == list(cols))
        ok = ok and mid_covers_a2 and right_covers_a3 and ordered
        ok = ok and left_covers_a1 and left_adm
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[G] FAIL")


def block_L() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert6-audit-506.md")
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


def main() -> int:
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", block_C),
        ("D", block_D),
        ("E", block_E),
        ("F", block_F),
        ("G", block_G),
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
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
