#!/usr/bin/env python3
"""Verifier for o3-three-block-cert9-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert9.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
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


def make_no_end_hit_o3() -> tuple[str, int, tuple[int, int, int]]:
    """O3-type witness: neither extreme end-hit for split (20,6,13), cols (200,500,800)."""
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (200, 500, 800)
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
    S, L, cols = make_no_end_hit_o3()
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
        and cF == 1 and cols == (200, 500, 800)
        and diffs == [[200], [500], [800]]
        and gaps == [300, 300] and min(gaps) >= kS
    )
    if MUT:
        ok = (cF == 2)
    print("[A]", "OK" if ok else "FAIL", f"h={h} L={L} kS={kS} cF={cF} prim={prim} cols={cols} gaps={gaps}")
    if not ok:
        raise SystemExit(1)


def block_B() -> None:
    # Interior-left/right-fixed, middle-sliding (ILRM) certificate.
    S, L, cols = make_no_end_hit_o3()
    lam = L - 1
    F = S[0:lam]
    C = Counts(S, L + 5)
    b1, b2, b3 = 20, 6, 13
    a1, a2, a3 = cols
    # Fixed interior left covers a1; fixed interior right covers a3.
    p1 = a1 - (b1 - b1 // 2)  # 190
    A1 = (p1, b1)
    p3 = a3 - (b3 - b3 // 2)  # 793
    A3 = (p3, b3)
    # Slide middle block; explicit choice covers a2.
    d_cover = a2 - (b2 - b2 // 2)  # 497
    A2 = (d_cover, b2)
    inA1 = A1[0] <= a1 < A1[0] + A1[1]
    inA2 = A2[0] <= a2 < A2[0] + A2[1]
    inA3 = A3[0] <= a3 < A3[0] + A3[1]
    ordered = (A1[0] >= 0 and A1[0] + A1[1] <= A2[0]
               and A2[0] + A2[1] <= A3[0] and A3[0] + A3[1] <= lam)
    # Middle slides: d from p1+b1 .. p3-b2.
    d_min = p1 + b1
    d_max = p3 - b2
    M = d_max - d_min + 1
    admissible = (d_min <= d_cover <= d_max)
    pat = []
    for s, bl in (A1, A2, A3):
        for i in range(s, s + bl):
            pat.append((i, F[i]))
    cP = count_pat(C, pat)
    # Control: middle placed at left end of range misses a2.
    A2_bad = (d_min, b2)
    pat_bad = []
    for s, bl in (A1, A2_bad, A3):
        for i in range(s, s + bl):
            pat_bad.append((i, F[i]))
    c_bad = count_pat(C, pat_bad)
    misses_a2 = not (A2_bad[0] <= a2 < A2_bad[0] + A2_bad[1])
    ok = (
        inA1 and inA2 and inA3 and ordered and admissible
        and A1 == (190, 20) and A2 == (497, 6) and A3 == (793, 13)
        and d_cover == 497 and cP == 1 and M == 578 and M <= L
        and misses_a2 and c_bad >= 2
    )
    if MUT:
        ok = (cP == 2)
    print("[B]", "OK" if ok else "FAIL",
          f"A1={A1} A2={A2} A3={A3} cP={cP} c_bad={c_bad} M={M} misses_a2={misses_a2}")
    if not ok:
        raise SystemExit(1)


def block_C() -> None:
    # DA fail-closed: neither extreme end-hit => fixed end blocks cover no variant column.
    S, L, cols = make_no_end_hit_o3()
    lam = L - 1
    F = S[0:lam]
    C = Counts(S, L + 5)
    b1, b2, b3 = 20, 6, 13
    a1, a2, a3 = cols
    no_end_hit = (a1 >= b1 and a3 < lam - b3)
    left_end = (0, b1)
    right_end = (lam - b3, b3)  # [986, 999)
    uncovered_fixed = covered(list(cols), [left_end, right_end])
    total = 0
    all_ge2 = True
    all_leave_uncovered = True
    for d in range(b1 + b2, lam - b3 + 1):
        A2d = (d - b2, b2)
        pat = []
        for s, bl in (left_end, A2d, right_end):
            for i in range(s, s + bl):
                pat.append((i, F[i]))
        c = count_pat(C, pat)
        total += 1
        if c < 2:
            all_ge2 = False
        if not covered(list(cols), [left_end, A2d, right_end]):
            all_leave_uncovered = False
    ok = (
        no_end_hit and left_end == (0, 20) and right_end == (986, 13)
        and uncovered_fixed == [200, 500, 800]
        and total == 961 and all_ge2 and all_leave_uncovered
    )
    if MUT:
        ok = (all_ge2 is False)
    print("[C]", "OK" if ok else "FAIL",
          f"no_end_hit={no_end_hit} uncovered_fixed={uncovered_fixed} total={total} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered}")
    if not ok:
        raise SystemExit(1)


def block_D() -> None:
    # Lemma-A accounting arithmetic (same shape).
    L = 1000
    H = 10**6
    m2_denom = 8192 * H * L * L
    # union over <= 6HL fixed patterns
    patterns = 6 * H * L
    union_bound_num = patterns * 2
    # 2*6HL / (8192*H*L^2) = 12 / 8192 / L = 3 / 2048 / 1000
    ok = (
        m2_denom == 8_192_000_000_000_000
        and patterns == 6_000_000_000
        and union_bound_num / m2_denom <= 2**-12
        and 3 * L + 3 * L <= 6 * L
    )
    if MUT:
        ok = (union_bound_num / m2_denom > 1)
    print("[D]", "OK" if ok else "FAIL",
          f"patterns={patterns} union_bound={union_bound_num}/{m2_denom}={union_bound_num/m2_denom:.3e}")
    if not ok:
        raise SystemExit(1)


def block_E() -> None:
    # Geometric sanity: no-end-hit and ILRM admissibility.
    L = 1000
    lam = L - 1
    b1, b2, b3 = 20, 6, 13
    a1, a2, a3 = 200, 500, 800
    no_end_hit = (a1 >= b1) and (a3 < lam - b3)
    p1 = a1 - (b1 - b1 // 2)
    p3 = a3 - (b3 - b3 // 2)
    d = a2 - (b2 - b2 // 2)
    A1 = (p1, b1)
    A2 = (d, b2)
    A3 = (p3, b3)
    covers = (A1[0] <= a1 < A1[0] + A1[1] and A2[0] <= a2 < A2[0] + A2[1] and A3[0] <= a3 < A3[0] + A3[1])
    ordered = (A1[0] + A1[1] <= A2[0] and A2[0] + A2[1] <= A3[0])
    in_window = (A1[0] >= 0 and A3[0] + A3[1] <= lam)
    M = (p3 - b2) - (p1 + b1) + 1
    ok = no_end_hit and covers and ordered and in_window and M <= L and M == 578
    if MUT:
        ok = (not no_end_hit)
    print("[E]", "OK" if ok else "FAIL",
          f"no_end_hit={no_end_hit} covers={covers} ordered={ordered} M={M}")
    if not ok:
        raise SystemExit(1)


def block_L() -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.normpath(os.path.join(here, "..", ".."))
    note = os.path.join(here, "o3-three-block-cert9-506.md")
    links = [
        "three-block-o3-506.md",
        "three-block-next-506.md",
        "o3-three-block-affordable-obstruction-506.md",
        "o3-three-block-cert2-506.md",
        "o3-three-block-cert5-506.md",
        "o3-three-block-cert6-506.md",
        "o3-three-block-cert8-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_o3_three_block_cert9.py",
    ]
    missing = [p for p in links if not os.path.exists(os.path.join(here, p))]
    # note may not exist yet during first local run? but we will create it; check if exists
    note_ok = os.path.exists(note)
    ok = (not missing) and note_ok
    if MUT:
        ok = False
    print("[L]", "OK" if ok else "FAIL", f"missing={missing} note_exists={note_ok}")
    if not ok:
        raise SystemExit(1)


def main() -> None:
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_L()
    print("OK")


if __name__ == "__main__":
    main()
