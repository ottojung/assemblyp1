#!/usr/bin/env python3
"""Verifier for o3-three-block-cert8-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert8.py [--mutate]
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
    """O3-type witness: neither extreme end-hit for split (20,6,13)."""
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (200, 550, 800)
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
        and cF == 1 and cols == (200, 550, 800)
        and diffs == [[200], [550], [800]]
        and gaps == [350, 250] and min(gaps) >= kS
    )
    if MUT:
        ok = (cF == 2)
    print("[A]", "OK" if ok else "FAIL", f"h={h} L={L} kS={kS} cF={cF} prim={prim} cols={cols} gaps={gaps}")
    if not ok:
        raise SystemExit(1)


def block_B() -> None:
    # Interior-left-middle-fixed / right-sliding (ILMR) certificate.
    S, L, cols = make_no_end_hit_o3()
    lam = L - 1
    F = S[0:lam]
    C = Counts(S, L + 5)
    b1, b2, b3 = 20, 6, 13
    a1, a2, a3 = cols
    # Fixed interior left block covers a1; fixed middle covers a2.
    p1 = a1 - (b1 - b1 // 2)  # 190
    A1 = (p1, b1)
    p2 = a2 - (b2 - b2 // 2)  # 547
    A2 = (p2, b2)
    # Slide right block; explicit choice covers a3.
    d_cover = a3 + (b3 - b3 // 2)  # 807
    A3 = (d_cover - b3, b3)
    # Admissibility / ordering / coverage.
    inA1 = A1[0] <= a1 < A1[0] + A1[1]
    inA2 = A2[0] <= a2 < A2[0] + A2[1]
    inA3 = A3[0] <= a3 < A3[0] + A3[1]
    ordered = (A1[0] >= 0 and A1[0] + A1[1] <= A2[0]
               and A2[0] + A2[1] <= A3[0] and A3[0] + A3[1] <= lam + 1)
    # Explicit admissibility as an ILMR right-sliding family member:
    # left/middle fixed; right slides with d from p2+b2+b3 .. lam+1.
    d_min = p2 + b2 + b3
    d_max = lam + 1
    M = d_max - d_min + 1
    admissible = (d_min <= d_cover <= d_max)
    pat = []
    for s, bl in (A1, A2, A3):
        for i in range(s, s + bl):
            pat.append((i, F[i]))
    cP = count_pat(C, pat)
    # Control: DA-style left end [0,b1) misses a1 even with same middle/right.
    pat0 = []
    for s, bl in ((0, b1), A2, A3):
        for i in range(s, s + bl):
            pat0.append((i, F[i]))
    c0 = count_pat(C, pat0)
    ok = (
        inA1 and inA2 and inA3 and ordered and admissible
        and A1 == (190, 20) and A2 == (547, 6) and A3 == (794, 13)
        and d_cover == 807 and cP == 1 and M <= L and c0 >= 2
    )
    if MUT:
        ok = (cP == 2)
    print("[B]", "OK" if ok else "FAIL",
          f"A1={A1} A2={A2} A3={A3} cP={cP} c0={c0} M={M} admissible={admissible}")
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
        and uncovered_fixed == [200, 550, 800]
        and total == 961 and all_ge2 and all_leave_uncovered
    )
    if MUT:
        ok = (all_ge2 is False)
    print("[C]", "OK" if ok else "FAIL",
          f"no_end_hit={no_end_hit} uncovered_fixed={uncovered_fixed} total={total} all_ge2={all_ge2} all_leave_uncovered={all_leave_uncovered}")
    if not ok:
        raise SystemExit(1)


def block_D() -> None:
    # Lemma A accounting arithmetic: fixed-two-anchor family with M<=L.
    cases = [(8000, 1000, 1000), (256000, 1000, 1000), (32000, 2000, 2000)]
    ok = True
    for H, L, M in cases:
        k = min(klog(H), L // 2)
        family = 6 * H * L  # <= 3V*M <= 6HL
        # union bound: family * 2 / (8192 * H * L^2) <= 2^-12
        bound_num = family * 2 * (2 ** 12)
        bound_den = 8192 * H * L * L
        ok = ok and (bound_num <= bound_den)
        # per-read per-head: 3L prefix sums + 3M pattern evals <= 6L
        ok = ok and (3 * L + 3 * M <= 6 * L)
        ok = ok and (k >= 1)
    if MUT:
        ok = False
    print("[D]", "OK" if ok else "FAIL", "Lemma A arithmetic")
    if not ok:
        raise SystemExit(1)


def block_E() -> None:
    # Geometric sanity: no-end-hit means DA misses both extremes; interior anchors can cover.
    S, L, cols = make_no_end_hit_o3()
    lam = L - 1
    a1, a2, a3 = cols
    b1, b2, b3 = 20, 6, 13
    beta = min(a2 - a1, a3 - a2)
    k = b1 + b2 + b3
    # no-end-hit
    ok = (a1 >= b1) and (a3 < lam - b3)
    # ends miss all
    ok = ok and not (0 <= a1 < b1)
    ok = ok and not (lam - b3 <= a3 < lam)
    ok = ok and not (0 <= a2 < b1)
    ok = ok and not (lam - b3 <= a2 < lam)
    # interior placement exists
    p1 = a1 - (b1 - b1 // 2)
    p2 = a2 - (b2 - b2 // 2)
    ok = ok and (0 <= p1) and (p1 + b1 <= p2)
    ok = ok and (p2 + b2 <= a3)  # room for right slider to reach a3
    ok = ok and (beta >= k)
    # a right slider covering a3 is admissible
    d_cover = a3 + (b3 - b3 // 2)
    ok = ok and (p2 + b2 + b3 <= d_cover <= lam + 1)
    if MUT:
        ok = False
    print("[E]", "OK" if ok else "FAIL",
          f"no_end_hit a1>=b1={a1>=b1} a3<lam-b3={a3 < lam-b3} beta={beta} k={k}")
    if not ok:
        raise SystemExit(1)


def block_L() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    links = [
        "three-block-o3-506.md",
        "three-block-next-506.md",
        "o3-three-block-affordable-obstruction-506.md",
        "o3-three-block-cert2-506.md",
        "o3-three-block-cert4-506.md",
        "o3-three-block-cert5-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_o3_three_block_cert8.py",
    ]
    missing = [x for x in links if not os.path.exists(os.path.join(base, x))]
    ok = (missing == [])
    if MUT:
        ok = False
    print("[L]", "OK" if ok else "FAIL", f"missing={missing}")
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
