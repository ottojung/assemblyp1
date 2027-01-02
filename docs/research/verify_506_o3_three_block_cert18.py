#!/usr/bin/env python3
"""Verifier for o3-three-block-cert18-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert18.py [--mutate]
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


def make_witness(seed: int, g_col: int, g_pos: int, h_col: int, h_pos: int,
                 j_col: int, j_pos: int, k_col: int, k_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus FOUR extra one-column near-copies G,H2,J3,K4."""
    L = 1000
    hlen = 8000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col),
        ("H2", h_pos, h_col),
        ("J3", j_pos, j_col),
        ("K4", k_pos, k_col),
        ("F1", 5000, 100),
        ("F2", 6000, 450),
        ("F3", 7000, 800),
    ]
    for _, pos, off in placements:
        assert pos + L <= hlen
        S[pos:pos + L] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), L, hlen, placements


def ok(label: str, cond: bool) -> bool:
    status = "OK" if cond else "FAIL"
    print(f"[{label}] {status}")
    return bool(cond)


def disjoint(blocks: list[tuple[int, int]]) -> bool:
    for i, (s1, e1) in enumerate(blocks):
        for s2, e2 in blocks[i + 1:]:
            if not (e1 <= s2 or e2 <= s1):
                return False
    return True


def anchor_matches_fixed(S: str, F: str, anchor_pos: int, blocks: list[tuple[int, int]]) -> bool:
    hlen = len(S)
    for s, e in blocks:
        for o in range(s, e):
            if S[(anchor_pos + o) % hlen] != F[o]:
                return False
    return True


def anchor_matches_block(S: str, F: str, anchor_pos: int, s: int, e: int) -> bool:
    hlen = len(S)
    for o in range(s, e):
        if S[(anchor_pos + o) % hlen] != F[o]:
            return False
    return True


def check_6block_obstruction(name: str, seed: int,
                             g_col: int, g_pos: int, h_col: int, h_pos: int,
                             j_col: int, j_pos: int, k_col: int, k_pos: int,
                             A1: tuple[int, int], A2: tuple[int, int],
                             Ag: tuple[int, int], Ah: tuple[int, int], A4: tuple[int, int],
                             b6: int, d2_lo: int, d2_hi: int,
                             expect_g_fixed: bool, expect_h_fixed: bool,
                             expect_cover_j: int, expect_cover_k: int,
                             expect_cover_both_jk: int, expect_unique: int) -> bool:
    """6-block 5-fixed-1-sliding family with 4 extra near-copies (G,H2,J3,K4).
    G,H2 handled by fixed Ag,Ah; slider A6 must cover both jcol and kcol to exclude J3,K4."""
    S, L, hlen, placements = make_witness(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos, k_col, k_pos)
    lam = L - 1
    F = S[0:lam]
    a1, a2, a3 = 100, 450, 800
    kS = kS_of(hlen, L)
    C = Counts(S, lam + 2)
    all_ok = True

    cF = window_count(S, F)
    prim = is_prim(S)
    diffs: dict[str, list[int]] = {}
    for nm, pos, off in placements:
        diffs[nm] = [i for i in range(lam) if S[(pos + i) % hlen] != F[i]]
    a_ok = (prim and cF == 1 and kS == 40 and L == 1000 and hlen == 8000
            and diffs["F1"] == [100] and diffs["F2"] == [450] and diffs["F3"] == [800]
            and diffs["G"] == [g_col] and diffs["H2"] == [h_col]
            and diffs["J3"] == [j_col] and diffs["K4"] == [k_col])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok(f"A {name} witness: prim, c(F)=1, k_S=40, diffs a1/a2/a3/g/h/j/k", a_ok)

    fixed = [A1, A2, Ag, Ah, A4]
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    covers_g = Ag[0] <= g_col < Ag[1]
    covers_h = Ah[0] <= h_col < Ah[1]
    fixed_covers_j = any(s <= j_col < e for s, e in fixed)
    fixed_covers_k = any(s <= k_col < e for s, e in fixed)
    M6 = d2_hi - d2_lo + 1
    sdis = True
    for d2 in (d2_lo, d2_hi):
        blk = (d2, d2 + b6)
        for fb in fixed:
            if not (blk[1] <= fb[0] or fb[1] <= blk[0]):
                sdis = False
    b_ok = (covers_a1 and covers_a2 and covers_a3 and (covers_g == expect_g_fixed)
            and (covers_h == expect_h_fixed) and (not fixed_covers_j) and (not fixed_covers_k)
            and disjoint(fixed) and sdis and M6 >= 0 and M6 <= L)
    if MUT:
        b_ok = fixed_covers_j
    all_ok &= ok(f"B {name} family geometry: fixed cover a1,a2,a3,g,h? miss j,k; disjoint; M6={M6}<=L", b_ok)

    total = 0
    cover_j_count = 0
    cover_k_count = 0
    cover_both_jk = 0
    g_matched_count = 0
    h_matched_count = 0
    j_or_k_matched_when_not_both = 0
    unique = 0
    unique_cover_both = 0
    g_anchor = g_pos
    h_anchor = h_pos
    j_anchor = j_pos
    k_anchor = k_pos
    for d2 in range(d2_lo, d2_hi + 1):
        total += 1
        blk6 = (d2, d2 + b6)
        for fb in fixed:
            assert blk6[1] <= fb[0] or fb[1] <= blk6[0], (name, d2, fb)
        cov_j = (d2 <= j_col < d2 + b6)
        cov_k = (d2 <= k_col < d2 + b6)
        if cov_j:
            cover_j_count += 1
        if cov_k:
            cover_k_count += 1
        if cov_j and cov_k:
            cover_both_jk += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (Ag[0], F[Ag[0]:Ag[1]]), (Ah[0], F[Ah[0]:Ah[1]]),
                 (A4[0], F[A4[0]:A4[1]]), (d2, F[d2:d2 + b6])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov_j and cov_k:
                unique_cover_both += 1

        g_matches = anchor_matches_fixed(S, F, g_anchor, fixed) and anchor_matches_block(S, F, g_anchor, d2, d2 + b6)
        h_matches = anchor_matches_fixed(S, F, h_anchor, fixed) and anchor_matches_block(S, F, h_anchor, d2, d2 + b6)
        j_matches = anchor_matches_fixed(S, F, j_anchor, fixed) and anchor_matches_block(S, F, j_anchor, d2, d2 + b6)
        k_matches = anchor_matches_fixed(S, F, k_anchor, fixed) and anchor_matches_block(S, F, k_anchor, d2, d2 + b6)
        # structural equivalences
        assert g_matches == (not covers_g), (name, d2, covers_g, g_matches)
        assert h_matches == (not covers_h), (name, d2, covers_h, h_matches)
        assert j_matches == (not cov_j), (name, d2, cov_j, j_matches)
        assert k_matches == (not cov_k), (name, d2, cov_k, k_matches)
        if g_matches:
            g_matched_count += 1
        if h_matches:
            h_matched_count += 1
        if not (cov_j and cov_k):
            assert j_matches or k_matches
            j_or_k_matched_when_not_both += 1
        else:
            assert not j_matches and not k_matches
    e_ok = (total == M6 and cover_j_count == expect_cover_j and cover_k_count == expect_cover_k
            and cover_both_jk == expect_cover_both_jk and unique == expect_unique
            and unique_cover_both == expect_unique
            and j_or_k_matched_when_not_both == (M6 - cover_both_jk)
            and ((g_matched_count == M6) if not expect_g_fixed else (g_matched_count == 0))
            and ((h_matched_count == M6) if not expect_h_fixed else (h_matched_count == 0)))
    if MUT:
        e_ok = unique != expect_unique
    all_ok &= ok(
        f"E {name} exhaustive: total={M6} cover_j={cover_j_count} cover_k={cover_k_count} "
        f"cover_both_jk={cover_both_jk} unique={unique} J3|K4-matched_when_not_both={j_or_k_matched_when_not_both} "
        f"G-matched={g_matched_count} H2-matched={h_matched_count}",
        e_ok,
    )

    # F: accounting
    ops_per_read = 6 * L + 6 * M6
    candidates = 6 * M6  # <= 6*H*L with H>=1
    f_ok = (M6 <= L and ops_per_read <= 12 * L and candidates <= 6 * L)
    if MUT:
        f_ok = M6 > L
    all_ok &= ok(f"F {name} accounting: M6={M6}<=L ops/read<={ops_per_read}<=12L candidates<={candidates}<=6L", f_ok)
    return all_ok


def check_7block(name: str, seed: int,
                 g_col: int, g_pos: int, h_col: int, h_pos: int,
                 j_col: int, j_pos: int, k_col: int, k_pos: int,
                 A1: tuple[int, int], A2: tuple[int, int],
                 Ag: tuple[int, int], Ah: tuple[int, int],
                 Aj: tuple[int, int], A4: tuple[int, int],
                 b7: int, d3_lo: int, d3_hi: int,
                 expect_g_fixed: bool, expect_h_fixed: bool, expect_j_fixed: bool,
                 expect_cover_k: int, expect_unique: int) -> bool:
    """7-block 6-fixed-1-sliding family with 4 extra near-copies (G,H2,J3,K4).
    G,H2,J3 handled by fixed Ag,Ah,Aj; slider A7 excludes K4 iff it covers kcol."""
    S, L, hlen, placements = make_witness(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos, k_col, k_pos)
    lam = L - 1
    F = S[0:lam]
    a1, a2, a3 = 100, 450, 800
    kS = kS_of(hlen, L)
    C = Counts(S, lam + 2)
    all_ok = True

    cF = window_count(S, F)
    prim = is_prim(S)
    diffs: dict[str, list[int]] = {}
    for nm, pos, off in placements:
        diffs[nm] = [i for i in range(lam) if S[(pos + i) % hlen] != F[i]]
    a_ok = (prim and cF == 1 and kS == 40 and L == 1000 and hlen == 8000
            and diffs["F1"] == [100] and diffs["F2"] == [450] and diffs["F3"] == [800]
            and diffs["G"] == [g_col] and diffs["H2"] == [h_col]
            and diffs["J3"] == [j_col] and diffs["K4"] == [k_col])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok(f"A {name} witness: prim, c(F)=1, k_S=40, diffs a1/a2/a3/g/h/j/k", a_ok)

    fixed = [A1, A2, Ag, Ah, Aj, A4]
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    covers_g = Ag[0] <= g_col < Ag[1]
    covers_h = Ah[0] <= h_col < Ah[1]
    covers_j = Aj[0] <= j_col < Aj[1]
    fixed_covers_k = any(s <= k_col < e for s, e in fixed)
    M7 = d3_hi - d3_lo + 1
    sdis = True
    for d3 in (d3_lo, d3_hi):
        blk = (d3, d3 + b7)
        for fb in fixed:
            if not (blk[1] <= fb[0] or fb[1] <= blk[0]):
                sdis = False
    b_ok = (covers_a1 and covers_a2 and covers_a3 and (covers_g == expect_g_fixed)
            and (covers_h == expect_h_fixed) and (covers_j == expect_j_fixed)
            and (not fixed_covers_k) and disjoint(fixed) and sdis and M7 >= 0 and M7 <= L)
    if MUT:
        b_ok = fixed_covers_k
    all_ok &= ok(f"B {name} family geometry: fixed cover a1,a2,a3,g,h,j? miss k; disjoint; M7={M7}<=L", b_ok)

    total = 0
    cover_k_count = 0
    g_matched_count = 0
    h_matched_count = 0
    j_matched_count = 0
    k_matched_when_not_covered = 0
    unique = 0
    unique_cover_k = 0
    g_anchor = g_pos
    h_anchor = h_pos
    j_anchor = j_pos
    k_anchor = k_pos
    for d3 in range(d3_lo, d3_hi + 1):
        total += 1
        blk7 = (d3, d3 + b7)
        for fb in fixed:
            assert blk7[1] <= fb[0] or fb[1] <= blk7[0], (name, d3, fb)
        cov_k = (d3 <= k_col < d3 + b7)
        if cov_k:
            cover_k_count += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (Ag[0], F[Ag[0]:Ag[1]]), (Ah[0], F[Ah[0]:Ah[1]]),
                 (Aj[0], F[Aj[0]:Aj[1]]), (A4[0], F[A4[0]:A4[1]]),
                 (d3, F[d3:d3 + b7])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov_k:
                unique_cover_k += 1

        g_matches = anchor_matches_fixed(S, F, g_anchor, fixed) and anchor_matches_block(S, F, g_anchor, d3, d3 + b7)
        h_matches = anchor_matches_fixed(S, F, h_anchor, fixed) and anchor_matches_block(S, F, h_anchor, d3, d3 + b7)
        j_matches = anchor_matches_fixed(S, F, j_anchor, fixed) and anchor_matches_block(S, F, j_anchor, d3, d3 + b7)
        k_matches = anchor_matches_fixed(S, F, k_anchor, fixed) and anchor_matches_block(S, F, k_anchor, d3, d3 + b7)
        # structural equivalences
        assert g_matches == (not covers_g), (name, d3, covers_g, g_matches)
        assert h_matches == (not covers_h), (name, d3, covers_h, h_matches)
        assert j_matches == (not covers_j), (name, d3, covers_j, j_matches)
        assert k_matches == (not cov_k), (name, d3, cov_k, k_matches)
        if g_matches:
            g_matched_count += 1
        if h_matches:
            h_matched_count += 1
        if j_matches:
            j_matched_count += 1
        if not cov_k:
            assert k_matches
            k_matched_when_not_covered += 1
        else:
            assert not k_matches
    e_ok = (total == M7 and cover_k_count == expect_cover_k and unique == expect_unique
            and unique_cover_k == expect_unique
            and k_matched_when_not_covered == (M7 - cover_k_count)
            and ((g_matched_count == M7) if not expect_g_fixed else (g_matched_count == 0))
            and ((h_matched_count == M7) if not expect_h_fixed else (h_matched_count == 0))
            and ((j_matched_count == M7) if not expect_j_fixed else (j_matched_count == 0)))
    if MUT:
        e_ok = unique != expect_unique
    all_ok &= ok(
        f"E {name} exhaustive: total={M7} cover_k={cover_k_count} unique={unique} "
        f"K4-matched_when_not_covered={k_matched_when_not_covered} "
        f"G-matched={g_matched_count} H2-matched={h_matched_count} J3-matched={j_matched_count}",
        e_ok,
    )

    # F: accounting
    ops_per_read = 7 * L + 7 * M7
    candidates = 7 * M7  # <= 7*H*L with H>=1
    f_ok = (M7 <= L and ops_per_read <= 14 * L and candidates <= 7 * L)
    if MUT:
        f_ok = M7 > L
    all_ok &= ok(f"F {name} accounting: M7={M7}<=L ops/read<={ops_per_read}<=14L candidates<={candidates}<=7L", f_ok)
    return all_ok


def symbolic_grid_check() -> bool:
    """[G] Symbolic equivalence and distance-obstruction grid."""
    all_ok = True
    # Equivalence: J3/K4 excluded iff slider covers jcol/kcol
    # We model a slider [d,d+b) over a small grid and verify equivalence.
    rng = range(0, 30)
    b6 = 3
    jcol = 10
    kcol = 20  # distance 10 >= 3
    cover_both = 0
    for d in rng:
        cov_j = (d <= jcol < d + b6)
        cov_k = (d <= kcol < d + b6)
        # J3 matches iff not cov_j; K4 matches iff not cov_k
        j_matches = not cov_j
        k_matches = not cov_k
        both_excluded = cov_j and cov_k
        assert (not j_matches and not k_matches) == both_excluded
        if both_excluded:
            cover_both += 1
    g1 = (cover_both == 0)  # distance obstruction
    if MUT:
        g1 = (cover_both != 0)
    all_ok &= ok("G symbolic: distance obstruction (|j-k|>=b6 => no cover both)", g1)

    # Also verify that when close enough, cover-both is possible
    jcol2 = 10
    kcol2 = 11
    cover_both2 = 0
    for d in rng:
        cov_j = (d <= jcol2 < d + b6)
        cov_k = (d <= kcol2 < d + b6)
        if cov_j and cov_k:
            cover_both2 += 1
    g2 = (cover_both2 > 0)
    if MUT:
        g2 = (cover_both2 == 0)
    all_ok &= ok("G symbolic: close columns admit cover-both positions", g2)

    # Verify the diameter argument generally
    ok_diam = True
    for b in range(1, 8):
        for jj in range(0, 20):
            for kk in range(0, 20):
                if abs(jj - kk) >= b:
                    # no interval of length b can contain both
                    for d in range(-5, 25):
                        cov_j = (d <= jj < d + b)
                        cov_k = (d <= kk < d + b)
                        if cov_j and cov_k:
                            ok_diam = False
    if MUT:
        ok_diam = False
    all_ok &= ok("G symbolic: diameter argument |j-k|>=b => no contiguous length-b cover of both", ok_diam)
    return all_ok


def link_check() -> bool:
    """[L] Relative links resolve from docs/research/."""
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, "o3-three-block-cert18-506.md")
    text = open(note, encoding="utf-8").read()
    # extract markdown links [text](file.md)
    import re
    links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
    missing = []
    for link in links:
        if link.startswith("http") or link.startswith("#"):
            continue
        target = os.path.normpath(os.path.join(base, link))
        if not os.path.exists(target):
            missing.append(link)
    cond = (len(missing) == 0)
    if MUT:
        cond = False
    print(f"[L] links: {'OK' if cond else 'FAIL'} (checked {len([l for l in links if not l.startswith('http') and not l.startswith('#')])}, missing={missing})")
    return cond


def main() -> int:
    all_ok = True

    # Common geometry
    A1 = (99, 101)
    A2 = (449, 451)
    A4 = (799, 801)
    Ag = (499, 501)
    Ah = (699, 701)
    Aj = (549, 551)
    Aj_bad = (620, 622)

    # O3GHJK1: 6-block 1-slider obstruction
    all_ok &= check_6block_obstruction(
        name="O3GHJK1",
        seed=50702,
        g_col=500, g_pos=1000,
        h_col=700, h_pos=2000,
        j_col=550, j_pos=3000,
        k_col=650, k_pos=4000,
        A1=A1, A2=A2, Ag=Ag, Ah=Ah, A4=A4,
        b6=2, d2_lo=501, d2_hi=697,
        expect_g_fixed=True, expect_h_fixed=True,
        expect_cover_j=2, expect_cover_k=2,
        expect_cover_both_jk=0, expect_unique=0,
    )

    # O3GHJK1R: 7-block resolution
    all_ok &= check_7block(
        name="O3GHJK1R",
        seed=50702,
        g_col=500, g_pos=1000,
        h_col=700, h_pos=2000,
        j_col=550, j_pos=3000,
        k_col=650, k_pos=4000,
        A1=A1, A2=A2, Ag=Ag, Ah=Ah, Aj=Aj, A4=A4,
        b7=2, d3_lo=551, d3_hi=697,
        expect_g_fixed=True, expect_h_fixed=True, expect_j_fixed=True,
        expect_cover_k=2, expect_unique=2,
    )

    # O3GHJK1B: bad third fixed block control
    all_ok &= check_7block(
        name="O3GHJK1B",
        seed=50702,
        g_col=500, g_pos=1000,
        h_col=700, h_pos=2000,
        j_col=550, j_pos=3000,
        k_col=650, k_pos=4000,
        A1=A1, A2=A2, Ag=Ag, Ah=Ah, Aj=Aj_bad, A4=A4,
        b7=2, d3_lo=622, d3_hi=697,
        expect_g_fixed=True, expect_h_fixed=True, expect_j_fixed=False,
        expect_cover_k=2, expect_unique=0,
    )

    all_ok &= symbolic_grid_check()
    all_ok &= link_check()

    if all_ok:
        print("OK")
        return 0
    print("FAIL")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
