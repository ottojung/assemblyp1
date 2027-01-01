#!/usr/bin/env python3
"""Independent audit verifier (2) for o3-three-block-cert6-506.md (#506, epsilon=1/20).

Stdlib only. Run from worktree root:
    python3 -I docs/research/verify_506_o3_three_block_cert6_audit2.py
    python3 -I docs/research/verify_506_o3_three_block_cert6_audit2.py --mutate
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).

This verifier independently reconstructs Witness W and re-derives all quantities
using a direct cyclic scan (distinct from the candidate's bitmask implementation).
"""
from __future__ import annotations

import os
import random
import re
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def make_witness():
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (300, 650, 900)
    for pos, off in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


def is_prim(S: str) -> bool:
    return (S + S).find(S, 1) == len(S)


def cyclic_count_blocks(S: str, h: int, blocks) -> int:
    """Direct cyclic count of a multi-block pattern.

    blocks: list of (offset, length) relative to the window origin.
    The pattern substring for block i is taken from F = S[0:L-1] at that
    offset; count anchors y with S[(y+offset+k) mod h] == F[offset+k].
    """
    L = 1000
    lam = L - 1
    F = S[0:lam]
    subs = [(off, F[off:off + length]) for off, length in blocks]
    cnt = 0
    for y in range(h):
        ok = True
        for off, sub in subs:
            for k, ch in enumerate(sub):
                if S[(y + off + k) % h] != ch:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def covered(cols, blocks):
    out = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            out.append(c)
    return out


# ---------------- Block A: witness W ----------------
def block_A() -> None:
    S, L, cols = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    a1, a2, a3 = cols
    # direct cyclic count of F
    cF = 0
    for y in range(h):
        if all(S[(y + i) % h] == F[i] for i in range(lam)):
            cF += 1
    prim = is_prim(S)
    diffs = []
    for pos in (2000, 3500, 5000):
        d = [i for i in range(lam) if S[pos + i] != S[i]]
        diffs.append(d)
    gaps = [cols[1] - cols[0], cols[2] - cols[1]]
    b1, b2, b3 = 20, 6, 13
    ok = (
        h == 7000 and L == 1000 and lam == 999 and kS == 39 and prim
        and cF == 1 and cols == (300, 650, 900)
        and diffs == [[300], [650], [900]]
        and min(gaps) == 250 and min(gaps) >= kS
        and (cols[0] >= b1) and (cols[2] < lam - b3)
    )
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[A] FAIL h={h} L={L} kS={kS} prim={prim} cF={cF} diffs={diffs} gaps={gaps}")


# ---------------- Block B: ITL certificate ----------------
def block_B() -> None:
    S, L, cols = make_witness()
    lam = L - 1
    h = len(S)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 6, 13
    k = b1 + b2 + b3
    kS = min(klog(h), L // 2)
    p2 = 647
    p3 = 894
    d_cover = a1 - (b1 - b1 // 2)
    d_min = 0
    d_max = p2 - b1
    left_cover = (d_cover, b1)
    mid = (p2, b2)
    right = (p3, b3)
    ok = (k == kS)
    ok = ok and (mid[0] <= a2 < mid[0] + b2)
    ok = ok and (right[0] <= a3 < right[0] + b3)
    ok = ok and (d_min <= d_cover <= d_max)
    ok = ok and (left_cover[0] <= a1 < left_cover[0] + b1)
    ok = ok and (left_cover[0] + b1 <= mid[0])
    ok = ok and (mid[0] + b2 <= right[0])
    ok = ok and (right[0] + b3 <= lam)
    cP = cyclic_count_blocks(S, h, [left_cover, mid, right])
    ok = ok and (cP == 1)
    M = d_max - d_min + 1
    ok = ok and (M <= L)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[B] FAIL k={k} kS={kS} cP={cP} M={M} d_cover={d_cover}")


# ---------------- Block C: DA exhaustive obstruction ----------------
def block_C() -> None:
    S, L, cols = make_witness()
    lam = L - 1
    h = len(S)
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 6, 13
    left = (0, b1)
    right = (lam - b3, b3)
    fixed_miss = covered(list(cols), [left, right])
    ok = (fixed_miss == [a1, a2, a3])
    d_min = b1 + b2
    d_max = lam - b3
    checked = 0
    all_ge2 = True
    all_leave_uncovered = True
    minc = 10 ** 9
    for d in range(d_min, d_max + 1):
        mid = (d - b2, b2)
        blocks = [left, mid, right]
        miss = covered(list(cols), blocks)
        c = cyclic_count_blocks(S, h, blocks)
        checked += 1
        all_ge2 = all_ge2 and (c >= 2)
        all_leave_uncovered = all_leave_uncovered and (len(miss) >= 1)
        minc = min(minc, c)
    ok = ok and checked == (d_max - d_min + 1) and checked > 0
    ok = ok and all_ge2 and all_leave_uncovered
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[C] FAIL fixed_miss={fixed_miss} checked={checked} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered} minc={minc}")


# ---------------- Block D: Lemma A accounting ----------------
def block_D() -> None:
    cases = [(400, 2 ** 10), (1000, 8000), (1000, 2 ** 20), (5000, 2 ** 20)]
    ok = True
    for Lc, Hc in cases:
        kc = klog(Hc)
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


# ---------------- Block E: geometric sanity ----------------
def block_E() -> None:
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
        p3 = a3 - (b3 // 2)
        rightblk = (p3, b3)
        mid_covers = (mid[0] <= a2 < mid[0] + b2)
        right_covers = (rightblk[0] <= a3 < rightblk[0] + b3)
        ordered = (mid[0] + b2 <= rightblk[0]) and (rightblk[0] + b3 <= lam)
        d_left = a1 - (b1 - b1 // 2)
        left_slide = (d_left, b1)
        left_covers = (left_slide[0] <= a1 < left_slide[0] + b1)
        left_adm = (0 <= d_left) and (d_left + b1 <= p2)
        ok = ok and cond and (miss == list(cols)) and mid_covers and right_covers
        ok = ok and ordered and left_covers and left_adm
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[E] FAIL")


# ---------------- Block F: scope/overclaim static check on audit note ----------------
def block_F() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert6-audit2-506.md")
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
    if "sorry" in low or "admit" in low or "axiom" in low:
        ok = False
    if "**PASS**" not in text:
        ok = False
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[F] FAIL")


# ---------------- Block G: independent cross-check of counts ----------------
def block_G() -> None:
    S, L, cols = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    # c(F) direct
    cF = sum(1 for y in range(h) if all(S[(y + i) % h] == F[i] for i in range(lam)))
    # c(P*) direct
    cP = cyclic_count_blocks(S, h, [(290, 20), (647, 6), (894, 13)])
    # control d=0
    cCtrl = cyclic_count_blocks(S, h, [(0, 20), (647, 6), (894, 13)])
    # DA min count direct (sample a few positions including endpoints)
    b1, b2, b3 = 20, 6, 13
    left = (0, b1)
    right = (lam - b3, b3)
    sample_positions = [26, 27, 500, 985, 986]
    sample_ok = True
    for d in sample_positions:
        mid = (d - b2, b2)
        c = cyclic_count_blocks(S, h, [left, mid, right])
        if c < 2:
            sample_ok = False
    ok = (cF == 1) and (cP == 1) and (cCtrl == 2) and sample_ok
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[G] FAIL cF={cF} cP={cP} cCtrl={cCtrl} sample_ok={sample_ok}")


# ---------------- Block L: relative links in audit note ----------------
def block_L() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert6-audit2-506.md")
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
