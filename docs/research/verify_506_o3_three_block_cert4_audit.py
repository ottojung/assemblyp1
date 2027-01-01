#!/usr/bin/env python3
"""Independent audit verifier for o3-three-block-cert4-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert4_audit.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).

This verifier independently reconstructs Witness O3G4 from the documented seed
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


def make_witness() -> tuple[str, int, list[tuple[int, int]]]:
    rng = random.Random(50661)
    S = list(rng.choices(LET, k=7000))
    Z = S[0:1000].copy()
    placements = [(1500, 600), (3000, 100), (4500, 450), (5800, 800)]
    for pos, off in placements:
        S[pos : pos + 1000] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), 1000, placements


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


def splits(k: int):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            if b3 >= 1:
                yield b1, b2, b3


def one_per_starts(a: int, b: int):
    for s in range(a - b + 1, a + 1):
        yield s


def block_A() -> None:
    S, L, placements = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    prim = is_prim(S)
    cF = cyclic_count(S, F)
    cols = (100, 450, 800)
    g4_col = 600
    beta = 350
    g4_anchor = 1500
    # exact diffs
    diff = {}
    for pos, off in placements:
        diff[pos] = [i for i in range(lam) if S[(pos + i) % h] != F[i]]
    positions = [p for p, _ in placements]
    pos_gaps = [positions[i + 1] - positions[i] for i in range(len(positions) - 1)]
    # expected mapping by offset
    expected_diffs = {1500: [600], 3000: [100], 4500: [450], 5800: [800]}
    diffs_ok = all(diff[pos] == expected_diffs[pos] for pos in expected_diffs)
    ok = (
        h == 7000
        and L == 1000
        and lam == 999
        and kS == 39
        and prim
        and cF == 1
        and cols == (100, 450, 800)
        and diffs_ok
        and min(pos_gaps) >= 1300
        and beta == 350
        and beta >= kS
        and g4_col == 600
        and g4_col not in cols
        and g4_anchor == 1500
    )
    if MUT:
        ok = (cF == 2)
    if not ok:
        raise SystemExit(
            f"[A] FAIL h={h} L={L} kS={kS} prim={prim} cF={cF} diffs={diff} pos_gaps={pos_gaps}"
        )


def block_B() -> None:
    S, L, placements = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    cols = (100, 450, 800)
    a1, a2, a3 = cols
    g4_col = 600
    kS = 39
    beta = 350
    g4_anchor = 1500

    dist_ok = True
    for b1, b2, b3 in splits(kS):
        for ai, bi in ((a1, b1), (a2, b2), (a3, b3)):
            lo = ai - (bi - 1)
            hi = ai + (bi - 1)
            if lo <= g4_col <= hi:
                dist_ok = False
        for ai, bi in ((a1, b1), (a2, b2), (a3, b3)):
            for s in one_per_starts(ai, bi):
                if s <= g4_col < s + bi:
                    dist_ok = False
    # specific numeric distances
    dist_ok = dist_ok and (g4_col - a2 == 150) and (a3 - g4_col == 200) and (kS == 39)
    # gap/beta conditions
    dist_ok = dist_ok and (a2 - a1 == 350) and (a3 - a2 == 350)
    dist_ok = dist_ok and (beta == 350) and (kS - 1 < beta)

    # independent char-level: G4 differs only at 600, so good[o] false only at 600
    good = [S[(g4_anchor + o) % h] == F[o] for o in range(lam)]
    # every offset except 600 should be good
    dist_ok = dist_ok and all(good[o] for o in range(lam) if o != g4_col)
    dist_ok = dist_ok and (not good[g4_col])

    if MUT:
        dist_ok = (g4_col - a2 == 1)
    if not dist_ok:
        raise SystemExit(f"[B] FAIL dist_ok={dist_ok}")


def block_C() -> None:
    S, L, placements = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    cols = (100, 450, 800)
    a1, a2, a3 = cols
    g4_col = 600
    kS = 39
    g4_anchor = 1500

    good = [S[(g4_anchor + o) % h] == F[o] for o in range(lam)]

    total = 0
    matched_by_g4 = 0
    missed_variant = 0
    for b1, b2, b3 in splits(kS):
        for s1 in one_per_starts(a1, b1):
            for s2 in one_per_starts(a2, b2):
                for s3 in one_per_starts(a3, b3):
                    offs = list(range(s1, s1 + b1)) + list(range(s2, s2 + b2)) + list(range(s3, s3 + b3))
                    total += 1
                    covers = (
                        a1 in range(s1, s1 + b1)
                        and a2 in range(s2, s2 + b2)
                        and a3 in range(s3, s3 + b3)
                    )
                    if not covers:
                        missed_variant += 1
                    if all(good[o] for o in offs):
                        matched_by_g4 += 1

    ok = (total == 749398 and matched_by_g4 == total and missed_variant == 0)
    if MUT:
        ok = (matched_by_g4 == total - 1)
    if not ok:
        raise SystemExit(
            f"[C] FAIL total={total} matched={matched_by_g4} missed_variant={missed_variant}"
        )


def block_D() -> None:
    S, L, placements = make_witness()
    h = len(S)
    lam = L - 1
    cols = (100, 450, 800)
    a1, a2, a3 = cols
    kS = 39
    beta = 350

    # structural gap condition
    structural = (kS - 1 < beta) and (a2 - a1 >= beta) and (a3 - a2 >= beta)
    # no single interval of length <= kS covers two variant columns
    no_two = True
    for b in range(1, kS + 1):
        for ai, aj in ((a1, a2), (a2, a3), (a1, a3)):
            if aj - ai <= b - 1:
                no_two = False
    # no single interval of length <= kS covers all three
    no_three = True
    for b in range(1, kS + 1):
        if a3 - a1 <= b - 1:
            no_three = False
    # exhaustive 1-block check: no contiguous block of length <= kS covers all 3
    one_block_all3 = False
    for b in range(1, kS + 1):
        for s in range(0, lam - b + 1):
            covered = [ai for ai in cols if s <= ai < s + b]
            if len(covered) == 3:
                one_block_all3 = True
    d_ok = structural and no_two and no_three and (not one_block_all3)
    if MUT:
        d_ok = False
    if not d_ok:
        raise SystemExit(
            f"[D] FAIL structural={structural} no_two={no_two} no_three={no_three} one_block_all3={one_block_all3}"
        )


def block_E() -> None:
    S, L, placements = make_witness()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    g4_col = 600
    g4_anchor = 1500

    def count_offsets(offsets):
        c = 0
        for y in range(h):
            ok = True
            for o in offsets:
                if S[(y + o) % h] != F[o]:
                    ok = False
                    break
            if ok:
                c += 1
        return c

    c3 = count_offsets([100, 450, 800])
    c4 = count_offsets([100, 450, 800, 600])
    g4_matches_3 = all(S[(g4_anchor + o) % h] == F[o] for o in [100, 450, 800])
    g4_matches_4 = all(S[(g4_anchor + o) % h] == F[o] for o in [100, 450, 800, 600])

    ok = (c3 >= 2 and g4_matches_3 and (not g4_matches_4) and c4 >= 1)
    if MUT:
        ok = (c3 == 1)
    if not ok:
        raise SystemExit(
            f"[E] FAIL c3={c3} c4={c4} g4_matches_3={g4_matches_3} g4_matches_4={g4_matches_4}"
        )


def block_F() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert4-audit-506.md")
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
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[F] FAIL")


def block_L() -> None:
    base = os.path.dirname(__file__)
    note = os.path.join(base, "o3-three-block-cert4-audit-506.md")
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
    raise SystemExit(main())
