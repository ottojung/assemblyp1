#!/usr/bin/env python3
"""Verifier for o3-three-block-cert12-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert12.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def cyc(S: str, x: int, j: int) -> str:
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    return S[x:] + S[: j - (h - x)]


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


def kS_of(h: int, L: int) -> int:
    return min(klog(h), L // 2)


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
        return acc.bit_count()


def window_count(S: str, F: str) -> int:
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


def make_witness() -> tuple[str, int, int, list[tuple[str, int, int]]]:
    L = 1000
    lam = L - 1
    h = 7000
    random.seed(50661)
    S = list(random.choices(LET, k=h))
    Z = S[0:L].copy()
    placements = [
        ("G4", 1500, 600),
        ("F1", 3000, 100),
        ("F2", 4500, 450),
        ("F3", 5800, 800),
    ]
    for _, pos, off in placements:
        assert pos + L <= h
        S[pos:pos + L] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), L, h, placements


def splits4(k: int):
    for b1 in range(1, k - 2):
        for b2 in range(1, k - b1 - 1):
            for b3 in range(1, k - b1 - b2):
                b4 = k - b1 - b2 - b3
                if b4 >= 1:
                    yield b1, b2, b3, b4


def ok(label: str, cond: bool) -> bool:
    status = "OK" if cond else "FAIL"
    print(f"[{label}] {status}")
    return bool(cond)


def main() -> int:
    S, L, h, placements = make_witness()
    lam = L - 1
    F = S[0:lam]
    a1, a2, g4_col, a3 = 100, 450, 600, 800
    kS = kS_of(h, L)
    beta = 350
    g4_anchor = 1500
    all_ok = True

    # [A] witness structure (imported from cert4 shape)
    cF = window_count(S, F)
    prim = is_prim(S)
    diffs = {}
    for name, pos, off in placements:
        d = [i for i in range(lam) if S[(pos + i) % h] != F[i]]
        diffs[name] = d
    a_ok = (prim and cF == 1 and kS == 39 and L == 1000 and h == 7000
            and diffs["F1"] == [100] and diffs["F2"] == [450]
            and diffs["F3"] == [800] and diffs["G4"] == [600])
    if MUT:
        a_ok = cF == 2  # force fail
    all_ok &= ok("A witness O3G4: prim, c(F)=1, k_S=39, diffs 100/450/800/600", a_ok)

    # [B] 4-block certificate (total length 8): one block per variant/extra column.
    # Blocks [99,101), [449,451), [599,601), [799,801) cover 100,450,600,800.
    blocks = [(99, 101), (449, 451), (599, 601), (799, 801)]
    cols = [100, 450, 600, 800]
    disjoint = all(blocks[i][1] <= blocks[i + 1][0] for i in range(len(blocks) - 1))
    in_range = all(0 <= s < e <= lam for s, e in blocks)
    covers = all(s <= c < e for (s, e), c in zip(blocks, cols))
    total = sum(e - s for s, e in blocks)
    # count by direct scan
    matches = []
    for y in range(h):
        good = True
        for s, e in blocks:
            for i in range(s, e):
                if S[(y + i) % h] != F[i]:
                    good = False
                    break
            if not good:
                break
        if good:
            matches.append(y)
    # also via Counts
    C = Counts(S, lam + 2)
    pairs = [(s, F[s:e]) for s, e in blocks]
    c_pat = C.pat(pairs)
    b_ok = (disjoint and in_range and covers and total == 8 and matches == [0]
            and c_pat == 1)
    if MUT:
        b_ok = len(matches) != 1
    all_ok &= ok("B 4-block cert total 8: covers 100/450/600/800, c(P*)=1", b_ok)

    # [C] controls: 4 points insufficient; 3-point missing g4 matched by G4.
    four_points = [100, 450, 600, 800]
    m4 = [y for y in range(h) if all(S[(y + o) % h] == F[o] for o in four_points)]
    three_points = [100, 450, 800]
    m3 = [y for y in range(h) if all(S[(y + o) % h] == F[o] for o in three_points)]
    g4_matches_3 = all(S[(g4_anchor + o) % h] == F[o] for o in three_points)
    g4_diff_4 = S[(g4_anchor + g4_col) % h] != F[g4_col]
    c_ok = (len(m4) == 34 and 0 in m4 and g4_anchor not in m4
            and len(m3) == 94 and 0 in m3 and g4_anchor in m3
            and g4_matches_3 and g4_diff_4)
    if MUT:
        c_ok = len(m4) == 1
    all_ok &= ok("C controls: 4-point count=34 (G4 excluded), 3-point count=94 (G4 matches)", c_ok)

    # [D] named near-copies excluded by the 4-block certificate columns.
    excluded = []
    for name, pos, off in placements:
        excluded.append(any(S[(pos + c) % h] != F[c] for c in cols))
    # also G4 is the one differing at 600; others differ at their own columns.
    d_ok = (all(excluded)
            and S[(g4_anchor + g4_col) % h] != F[g4_col]
            and S[(3000 + 100) % h] != F[100]
            and S[(4500 + 450) % h] != F[450]
            and S[(5800 + 800) % h] != F[800])
    if MUT:
        d_ok = not all(excluded)
    all_ok &= ok("D named near-copies F1/F2/F3/G4 each excluded by a certificate column", d_ok)

    # [E] gap/geometry sanity: 4 columns separated, 4-block covers all.
    gaps = [a2 - a1, g4_col - a2, a3 - g4_col]
    e_ok = (gaps == [350, 150, 200] and min(gaps) == 150
            and all(e - s == 2 for s, e in blocks)
            and total < kS  # 8 < 39
            and beta == 350)
    if MUT:
        e_ok = min(gaps) == 1
    all_ok &= ok("E geometry: gaps 350/150/200, total 8 < k_S=39", e_ok)

    # [F] exhaustive: every 4-block one-per-column certificate of total length 8
    # (all splits into 4 positive blocks, all placements covering the 4 columns) excludes G4.
    # Also count how many of these give c(P)==1.
    total_placements = 0
    g4_matched = 0
    unique = 0
    for b1, b2, b3, b4 in splits4(8):
        for s1 in range(a1 - b1 + 1, a1 + 1):
            if s1 < 0 or s1 + b1 > lam:
                continue
            for s2 in range(a2 - b2 + 1, a2 + 1):
                if s2 < s1 + b1 or s2 + b2 > lam:
                    continue
                for s3 in range(g4_col - b3 + 1, g4_col + 1):
                    if s3 < s2 + b2 or s3 + b3 > lam:
                        continue
                    for s4 in range(a3 - b4 + 1, a3 + 1):
                        if s4 < s3 + b3 or s4 + b4 > lam:
                            continue
                        total_placements += 1
                        # G4 differs only at g4_col; block 3 covers g4_col => G4 cannot match
                        covers_g4 = (s3 <= g4_col < s3 + b3)
                        if not covers_g4:
                            # would be bad
                            g4_matched += 1
                        pairs_loc = [(s1, F[s1:s1 + b1]), (s2, F[s2:s2 + b2]),
                                     (s3, F[s3:s3 + b3]), (s4, F[s4:s4 + b4])]
                        c_loc = C.pat(pairs_loc)
                        if c_loc == 1:
                            unique += 1
    f_ok = (total_placements > 0 and g4_matched == 0 and unique >= 1)
    # The explicit centered certificate is among these (b1=b2=b3=b4=2).
    if MUT:
        f_ok = g4_matched > 0
    all_ok &= ok(
        f"F exhaustive total-len-8 4-block one-per-column: placements={total_placements} g4_matched={g4_matched} unique={unique}",
        f_ok,
    )

    # [L] relative links resolve
    base = os.path.dirname(__file__)
    docs = [
        "o3-three-block-cert12-506.md",
        "o3-three-block-cert4-506.md",
        "o3-three-block-cert11-506.md",
        "three-block-o3-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "joint-input-linear-goal-506.md",
    ]
    missing = [d for d in docs if not os.path.exists(os.path.join(base, d))]
    l_ok = len(missing) == 0
    if MUT:
        l_ok = False
    if not l_ok:
        print("  missing:", missing)
    all_ok &= ok("L relative links resolve", l_ok)

    print("OK" if all_ok else "FAIL")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
