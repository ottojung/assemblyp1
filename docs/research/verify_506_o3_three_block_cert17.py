#!/usr/bin/env python3
"""Verifier for o3-three-block-cert17-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert17.py [--mutate]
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
                 j_col: int, j_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus THREE extra one-column near-copies G,H2,J3."""
    L = 1000
    hlen = 7000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col),
        ("H2", h_pos, h_col),
        ("J3", j_pos, j_col),
        ("F1", 4000, 100),
        ("F2", 5000, 450),
        ("F3", 6000, 800),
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


def check_5block_obstruction(name: str, seed: int, g_col: int, g_pos: int,
                             h_col: int, h_pos: int, j_col: int, j_pos: int,
                             A1: tuple[int, int], A2: tuple[int, int], Ag: tuple[int, int], A4: tuple[int, int],
                             b5: int, d2_lo: int, d2_hi: int,
                             expect_g_fixed: bool, expect_cover_h: int, expect_cover_j: int,
                             expect_cover_both_hj: int, expect_unique: int) -> bool:
    """5-block 4-fixed-1-sliding family with 3 extra near-copies (G,H2,J3).
    G is handled by fixed Ag; slider A5 must cover both hcol and jcol to exclude H2,J3."""
    S, L, hlen, placements = make_witness(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos)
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
    a_ok = (prim and cF == 1 and kS == 39 and L == 1000 and hlen == 7000
            and diffs["F1"] == [100] and diffs["F2"] == [450] and diffs["F3"] == [800]
            and diffs["G"] == [g_col] and diffs["H2"] == [h_col] and diffs["J3"] == [j_col])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok(f"A {name} witness: prim, c(F)=1, k_S=39, diffs a1/a2/a3/g/h/j", a_ok)

    fixed = [A1, A2, Ag, A4]
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    covers_g = Ag[0] <= g_col < Ag[1]
    fixed_covers_h = any(s <= h_col < e for s, e in fixed)
    fixed_covers_j = any(s <= j_col < e for s, e in fixed)
    M5 = d2_hi - d2_lo + 1
    sdis = True
    for d2 in (d2_lo, d2_hi):
        blk = (d2, d2 + b5)
        for fb in fixed:
            if not (blk[1] <= fb[0] or fb[1] <= blk[0]):
                sdis = False
    b_ok = (covers_a1 and covers_a2 and covers_a3 and (covers_g == expect_g_fixed)
            and (not fixed_covers_h) and (not fixed_covers_j) and disjoint(fixed)
            and sdis and M5 >= 0 and M5 <= L)
    if MUT:
        b_ok = fixed_covers_h
    all_ok &= ok(f"B {name} family geometry: fixed cover a1,a2,a3,g? miss h,j; disjoint; M5={M5}<=L", b_ok)

    total = 0
    cover_h_count = 0
    cover_j_count = 0
    cover_both_hj = 0
    g_matched_count = 0
    h_or_j_matched_when_not_both = 0
    unique = 0
    unique_cover_both = 0
    g_anchor = g_pos
    h_anchor = h_pos
    j_anchor = j_pos
    for d2 in range(d2_lo, d2_hi + 1):
        total += 1
        blk5 = (d2, d2 + b5)
        for fb in fixed:
            assert blk5[1] <= fb[0] or fb[1] <= blk5[0], (name, d2, fb)
        cov_h = (d2 <= h_col < d2 + b5)
        cov_j = (d2 <= j_col < d2 + b5)
        if cov_h:
            cover_h_count += 1
        if cov_j:
            cover_j_count += 1
        if cov_h and cov_j:
            cover_both_hj += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (Ag[0], F[Ag[0]:Ag[1]]), (A4[0], F[A4[0]:A4[1]]),
                 (d2, F[d2:d2 + b5])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov_h and cov_j:
                unique_cover_both += 1

        g_matches = anchor_matches_fixed(S, F, g_anchor, fixed) and anchor_matches_block(S, F, g_anchor, d2, d2 + b5)
        h_matches = anchor_matches_fixed(S, F, h_anchor, fixed) and anchor_matches_block(S, F, h_anchor, d2, d2 + b5)
        j_matches = anchor_matches_fixed(S, F, j_anchor, fixed) and anchor_matches_block(S, F, j_anchor, d2, d2 + b5)
        # structural equivalences
        assert g_matches == (not covers_g), (name, d2, covers_g, g_matches)
        assert h_matches == (not cov_h), (name, d2, cov_h, h_matches)
        assert j_matches == (not cov_j), (name, d2, cov_j, j_matches)
        if g_matches:
            g_matched_count += 1
        if not (cov_h and cov_j):
            assert h_matches or j_matches
            h_or_j_matched_when_not_both += 1
        else:
            assert not h_matches and not j_matches
    e_ok = (total == M5 and cover_h_count == expect_cover_h and cover_j_count == expect_cover_j
            and cover_both_hj == expect_cover_both_hj and unique == expect_unique
            and unique_cover_both == expect_unique
            and h_or_j_matched_when_not_both == (M5 - cover_both_hj)
            and ((g_matched_count == M5) if not expect_g_fixed else (g_matched_count == 0)))
    if MUT:
        e_ok = unique != expect_unique
    all_ok &= ok(
        f"E {name} exhaustive: total={M5} cover_h={cover_h_count} cover_j={cover_j_count} "
        f"cover_both_hj={cover_both_hj} unique={unique} H2|J3-matched_when_not_both={h_or_j_matched_when_not_both} G-matched={g_matched_count}",
        e_ok,
    )

    Hcount = hlen
    patterns_total = 6 * Hcount * L
    ops_per_read = 5 * L + 5 * M5
    f_ok = (M5 <= L and ops_per_read <= 10 * L and patterns_total == 42_000_000)
    if MUT:
        f_ok = M5 > 2 * L
    all_ok &= ok(f"F {name} Lemma-A-shape accounting: M5<=L, 5L+5M5<=10L, <=6HL patterns", f_ok)
    return all_ok


def check_6block_resolution(name: str, seed: int, g_col: int, g_pos: int,
                            h_col: int, h_pos: int, j_col: int, j_pos: int,
                            A1: tuple[int, int], A2: tuple[int, int], Ag: tuple[int, int],
                            Ah: tuple[int, int], A4: tuple[int, int],
                            b6: int, d3_lo: int, d3_hi: int,
                            expect_g_fixed: bool, expect_h_fixed: bool,
                            expect_cover_j: int, expect_unique: int,
                            expect_g_matched_all: bool, expect_h_matched_all: bool) -> bool:
    """6-block 5-fixed-1-sliding family with 3 extra near-copies (G,H2,J3).
    G,H2 handled by fixed Ag,Ah; slider A6 covers/excludes J3."""
    S, L, hlen, placements = make_witness(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos)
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
    a_ok = (prim and cF == 1 and kS == 39 and L == 1000 and hlen == 7000
            and diffs["F1"] == [100] and diffs["F2"] == [450] and diffs["F3"] == [800]
            and diffs["G"] == [g_col] and diffs["H2"] == [h_col] and diffs["J3"] == [j_col])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok(f"A {name} witness: prim, c(F)=1, k_S=39, diffs a1/a2/a3/g/h/j", a_ok)

    fixed = [A1, A2, Ag, Ah, A4]
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    covers_g = Ag[0] <= g_col < Ag[1]
    covers_h = Ah[0] <= h_col < Ah[1]
    fixed_covers_j = any(s <= j_col < e for s, e in fixed)
    M6 = d3_hi - d3_lo + 1
    sdis = True
    for d3 in (d3_lo, d3_hi):
        blk = (d3, d3 + b6)
        for fb in fixed:
            if not (blk[1] <= fb[0] or fb[1] <= blk[0]):
                sdis = False
    b_ok = (covers_a1 and covers_a2 and covers_a3 and (covers_g == expect_g_fixed)
            and (covers_h == expect_h_fixed) and (not fixed_covers_j) and disjoint(fixed)
            and sdis and M6 >= 0 and M6 <= L)
    if MUT:
        b_ok = fixed_covers_j
    all_ok &= ok(f"B {name} family geometry: fixed cover a1,a2,a3,g?,h? miss j; disjoint; M6={M6}<=L", b_ok)

    total = 0
    cover_j_count = 0
    g_matched_count = 0
    h_matched_count = 0
    j_matched_when_missing = 0
    unique = 0
    unique_cover_j = 0
    g_anchor = g_pos
    h_anchor = h_pos
    j_anchor = j_pos
    for d3 in range(d3_lo, d3_hi + 1):
        total += 1
        blk6 = (d3, d3 + b6)
        for fb in fixed:
            assert blk6[1] <= fb[0] or fb[1] <= blk6[0], (name, d3, fb)
        cov_j = (d3 <= j_col < d3 + b6)
        if cov_j:
            cover_j_count += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (Ag[0], F[Ag[0]:Ag[1]]), (Ah[0], F[Ah[0]:Ah[1]]),
                 (A4[0], F[A4[0]:A4[1]]), (d3, F[d3:d3 + b6])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov_j:
                unique_cover_j += 1

        g_matches = anchor_matches_fixed(S, F, g_anchor, fixed) and anchor_matches_block(S, F, g_anchor, d3, d3 + b6)
        h_matches = anchor_matches_fixed(S, F, h_anchor, fixed) and anchor_matches_block(S, F, h_anchor, d3, d3 + b6)
        j_matches = anchor_matches_fixed(S, F, j_anchor, fixed) and anchor_matches_block(S, F, j_anchor, d3, d3 + b6)
        assert g_matches == (not covers_g), (name, d3, covers_g, g_matches)
        assert h_matches == (not covers_h), (name, d3, covers_h, h_matches)
        assert j_matches == (not cov_j), (name, d3, cov_j, j_matches)
        if g_matches:
            g_matched_count += 1
        if h_matches:
            h_matched_count += 1
        if not cov_j:
            if j_matches:
                j_matched_when_missing += 1
        else:
            assert not j_matches
    e_ok = (total == M6 and cover_j_count == expect_cover_j and unique == expect_unique
            and unique_cover_j == expect_unique
            and j_matched_when_missing == (M6 - cover_j_count)
            and ((g_matched_count == M6) if expect_g_matched_all else (g_matched_count == 0))
            and ((h_matched_count == M6) if expect_h_matched_all else (h_matched_count == 0)))
    if MUT:
        e_ok = unique != expect_unique
    all_ok &= ok(
        f"E {name} exhaustive: total={M6} cover_j={cover_j_count} unique={unique} "
        f"J3-matched_when_missing={j_matched_when_missing} G-matched={g_matched_count} H2-matched={h_matched_count}",
        e_ok,
    )

    Hcount = hlen
    patterns_total = 6 * Hcount * L
    ops_per_read = 6 * L + 6 * M6
    f_ok = (M6 <= L and ops_per_read <= 12 * L and patterns_total == 42_000_000)
    if MUT:
        f_ok = M6 > 2 * L
    all_ok &= ok(f"F {name} Lemma-A-shape accounting: M6<=L, 6L+6M6<=12L, <=6HL patterns", f_ok)
    return all_ok


def main() -> int:
    all_ok = True

    A1 = (99, 101)
    A2 = (449, 451)
    A4 = (799, 801)
    b = 2

    # O3GHJ1: 5-block 4-fixed-1-sliding family, 3 extra near-copies.
    # g=500 fixed-covered by Ag; hcol=700 and jcol=600 are both inside slider range
    # but |hcol-jcol|=100 >= b5=2, so no single slider covers both (distance obstruction).
    # Every member is matched by H2 or J3.
    all_ok &= check_5block_obstruction(
        name="O3GHJ1(g=500,h=700,j=600,5-block 1-slider)",
        seed=50702, g_col=500, g_pos=1000, h_col=700, h_pos=2000, j_col=600, j_pos=3000,
        A1=A1, A2=A2, Ag=(499, 501), A4=A4,
        b5=b, d2_lo=501, d2_hi=797,
        expect_g_fixed=True, expect_cover_h=2, expect_cover_j=2,
        expect_cover_both_hj=0, expect_unique=0,
    )

    # O3GHJ1R: 6-block 5-fixed-1-sliding resolution.
    # Ag covers g=500, Ah covers hcol=700, slider A6 covers jcol=600 at d3=599,600.
    all_ok &= check_6block_resolution(
        name="O3GHJ1R(g=500,h=700,j=600,6-block: Ag,Ah fixed)",
        seed=50702, g_col=500, g_pos=1000, h_col=700, h_pos=2000, j_col=600, j_pos=3000,
        A1=A1, A2=A2, Ag=(499, 501), Ah=(699, 701), A4=A4,
        b6=b, d3_lo=501, d3_hi=697,
        expect_g_fixed=True, expect_h_fixed=True,
        expect_cover_j=2, expect_unique=2,
        expect_g_matched_all=False, expect_h_matched_all=False,
    )

    # O3GHJ1B: bad 6-block control, Ah misses hcol (H2 never excluded).
    all_ok &= check_6block_resolution(
        name="O3GHJ1B(g=500,h=700,j=600,Ah_bad=[620,622) misses h)",
        seed=50702, g_col=500, g_pos=1000, h_col=700, h_pos=2000, j_col=600, j_pos=3000,
        A1=A1, A2=A2, Ag=(499, 501), Ah=(620, 622), A4=A4,
        b6=b, d3_lo=501, d3_hi=617,
        expect_g_fixed=True, expect_h_fixed=False,
        expect_cover_j=2, expect_unique=0,
        expect_g_matched_all=False, expect_h_matched_all=True,
    )

    # [G] symbolic grid: with g fixed-covered, H2/J3 exclusion by 1 slider
    # requires covering both hcol and jcol; impossible when distance >= b.
    geom_ok = True
    b5 = 2
    for hcol in range(0, 30):
        for jcol in range(0, 30):
            if hcol == jcol:
                continue
            for d2 in range(-1, 30):
                cov_h = (d2 <= hcol < d2 + b5)
                cov_j = (d2 <= jcol < d2 + b5)
                h_matches = not cov_h
                j_matches = not cov_j
                both_excluded = cov_h and cov_j
                if both_excluded != ((not h_matches) and (not j_matches)):
                    geom_ok = False
                if both_excluded and (h_matches or j_matches):
                    geom_ok = False
                if (not both_excluded) and not (h_matches or j_matches):
                    geom_ok = False
    # distance obstruction
    dist_ok = True
    for hcol in range(0, 40):
        for jcol in range(0, 40):
            if abs(hcol - jcol) >= b5:
                # no contiguous block of length b5 covers both
                for d2 in range(-5, 45):
                    cov_h = (d2 <= hcol < d2 + b5)
                    cov_j = (d2 <= jcol < d2 + b5)
                    if cov_h and cov_j:
                        dist_ok = False
    geom_ok = geom_ok and dist_ok
    if MUT:
        geom_ok = False
    all_ok &= ok("G structural: H2/J3 both excluded iff slider covers both; distance>=b5 => impossible (1-slider obstruction)", geom_ok)

    # [L] relative links resolve
    base = os.path.dirname(__file__)
    docs = [
        "o3-three-block-cert16-506.md",
        "o3-three-block-cert15-506.md",
        "o3-three-block-cert14-506.md",
        "o3-three-block-cert13-506.md",
        "o3-three-block-cert12-506.md",
        "o3-three-block-cert4-506.md",
        "o3-three-block-affordable-obstruction-506.md",
        "three-block-o3-506.md",
        "joint-input-linear-goal-506.md",
    ]
    missing_existing = [d for d in docs if not os.path.exists(os.path.join(base, d))]
    l_ok = len(missing_existing) == 0
    if MUT:
        l_ok = False
    if not l_ok:
        print("  missing:", missing_existing)
    all_ok &= ok("L relative links resolve (existing deps)", l_ok)

    print("OK" if all_ok else "FAIL")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
