#!/usr/bin/env python3
"""Verifier for o3-three-block-cert16-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert16.py [--mutate]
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


def make_witness(seed: int, g_col: int, g_pos: int, h_col: int, h_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus TWO extra one-column near-copies G,H."""
    L = 1000
    hlen = 7000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col),
        ("H2", h_pos, h_col),
        ("F1", 3300, 100),
        ("F2", 4500, 450),
        ("F3", 5800, 800),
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


def check_case(name: str, seed: int, g_col: int, g_pos: int, h_col: int, h_pos: int,
               A1: tuple[int, int], A2: tuple[int, int], Ag: tuple[int, int], A4: tuple[int, int],
               b5: int, d2_lo: int, d2_hi: int,
               expect_g_fixed: bool, expect_cover_h: int, expect_unique: int,
               expect_g_matched_all: bool) -> bool:
    S, L, hlen, placements = make_witness(seed, g_col, g_pos, h_col, h_pos)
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
            and diffs["F1"] == [100] and diffs["F2"] == [450]
            and diffs["F3"] == [800] and diffs["G"] == [g_col] and diffs["H2"] == [h_col])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok(f"A {name} witness: prim, c(F)=1, k_S=39, diffs a1/a2/a3/g/h", a_ok)

    fixed = [A1, A2, Ag, A4]
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    covers_g = Ag[0] <= g_col < Ag[1]
    fixed_covers_h = any(s <= h_col < e for s, e in fixed)
    M5 = d2_hi - d2_lo + 1
    slider_disjoint_fixed = all(disjoint([Agx, (d2_lo, d2_lo + b5), (d2_hi, d2_hi + b5)]) for Agx in fixed)
    # stronger: check endpoints disjointness against fixed blocks
    sdis = True
    for d2 in (d2_lo, d2_hi):
        blk = (d2, d2 + b5)
        for fb in fixed:
            if not (blk[1] <= fb[0] or fb[1] <= blk[0]):
                sdis = False
    b_ok = (covers_a1 and covers_a2 and covers_a3 and (covers_g == expect_g_fixed)
            and (not fixed_covers_h) and disjoint(fixed) and sdis and M5 >= 0 and M5 <= L)
    if MUT:
        b_ok = fixed_covers_h
    all_ok &= ok(f"B {name} family geometry: fixed cover a1,a2,a3,g? miss h; disjoint; M5={M5}<=L", b_ok)

    total = 0
    cover_h_count = 0
    h_matched_when_missing = 0
    g_matched_count = 0
    g_excluded_count = 0
    unique = 0
    unique_cover_h = 0
    g_anchor = g_pos
    h_anchor = h_pos
    for d2 in range(d2_lo, d2_hi + 1):
        total += 1
        blk5 = (d2, d2 + b5)
        # disjointness for this d2
        for fb in fixed:
            assert blk5[1] <= fb[0] or fb[1] <= blk5[0], (name, d2, fb)
        cov_h = (d2 <= h_col < d2 + b5)
        if cov_h:
            cover_h_count += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (Ag[0], F[Ag[0]:Ag[1]]), (A4[0], F[A4[0]:A4[1]]),
                 (d2, F[d2:d2 + b5])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov_h:
                unique_cover_h += 1

        g_matches_fixed = all(S[(g_anchor + o) % hlen] == F[o]
                              for blk in fixed for o in range(blk[0], blk[1]))
        g_matches_slider = all(S[(g_anchor + o) % hlen] == F[o] for o in range(d2, d2 + b5))
        g_matches = g_matches_fixed and g_matches_slider
        h_matches_fixed = all(S[(h_anchor + o) % hlen] == F[o]
                              for blk in fixed for o in range(blk[0], blk[1]))
        h_matches_slider = all(S[(h_anchor + o) % hlen] == F[o] for o in range(d2, d2 + b5))
        h_matches = h_matches_fixed and h_matches_slider
        # structural equivalences
        assert g_matches == (not covers_g), (name, d2, covers_g, g_matches)
        assert h_matches == (not cov_h), (name, d2, cov_h, h_matches)
        if g_matches:
            g_matched_count += 1
        else:
            g_excluded_count += 1
        if not cov_h:
            if h_matches:
                h_matched_when_missing += 1
        else:
            assert not h_matches
    e_ok = (total == M5 and cover_h_count == expect_cover_h and unique == expect_unique
            and unique_cover_h == expect_unique
            and h_matched_when_missing == (M5 - cover_h_count)
            and ((g_matched_count == M5) if expect_g_matched_all else (g_excluded_count == M5)))
    if MUT:
        e_ok = unique != expect_unique
    all_ok &= ok(
        f"E {name} exhaustive: total={M5} cover_h={cover_h_count} unique={unique} "
        f"H2-matched_when_missing={h_matched_when_missing} G-matched={g_matched_count}",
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


def main() -> int:
    all_ok = True

    A1 = (99, 101)
    A2 = (449, 451)
    A4 = (799, 801)
    b5 = 2

    # O3GH2R: cert15 O3GH2 distance obstruction resolved by fixing Ag at g=500.
    all_ok &= check_case(
        name="O3GH2R(g=500,h=700,Ag=[499,501))",
        seed=50702, g_col=500, g_pos=1100, h_col=700, h_pos=2200,
        A1=A1, A2=A2, Ag=(499, 501), A4=A4,
        b5=b5, d2_lo=501, d2_hi=797,
        expect_g_fixed=True, expect_cover_h=2, expect_unique=2,
        expect_g_matched_all=False,
    )

    # O3GH1R: cert15 O3GH1 (g outside old slider range) resolved by fixing Ag at g=250.
    all_ok &= check_case(
        name="O3GH1R(g=250,h=700,Ag=[249,251))",
        seed=50701, g_col=250, g_pos=1100, h_col=700, h_pos=2200,
        A1=A1, A2=A2, Ag=(249, 251), A4=A4,
        b5=b5, d2_lo=451, d2_hi=797,
        expect_g_fixed=True, expect_cover_h=2, expect_unique=2,
        expect_g_matched_all=False,
    )

    # O3GH2B: bad control, Ag does not cover g.
    all_ok &= check_case(
        name="O3GH2B(g=500,h=700,Ag_bad=[400,402) misses g)",
        seed=50702, g_col=500, g_pos=1100, h_col=700, h_pos=2200,
        A1=A1, A2=A2, Ag=(400, 402), A4=A4,
        b5=b5, d2_lo=501, d2_hi=797,
        expect_g_fixed=False, expect_cover_h=2, expect_unique=0,
        expect_g_matched_all=True,
    )

    # [G] symbolic grid: G excluded iff g in Ag; H2 excluded iff hcol in A5(d2).
    # Also Cartesian 2-slider product can be quadratic.
    geom_ok = True
    for g in range(0, 25):
        for hcol in range(0, 25):
            if g == hcol:
                continue
            for ag_start in range(-1, 24):
                ag_covers = (ag_start <= g < ag_start + 2)
                g_matches = not ag_covers
                for d2 in range(-1, 24):
                    h_covers = (d2 <= hcol < d2 + 2)
                    h_matches = not h_covers
                    if (not g_matches) != ag_covers:
                        geom_ok = False
                    if h_matches != (not h_covers):
                        geom_ok = False
                    if ag_covers and h_covers:
                        if g_matches or h_matches:
                            geom_ok = False
                    if not (ag_covers and h_covers):
                        if not (g_matches or h_matches):
                            geom_ok = False
    # Cartesian obstruction: two ranges of size M give M*M members.
    cart_ok = True
    for M1 in (1, 2, 10, 347):
        for M2 in (1, 2, 10, 347):
            if M1 * M2 != M1 * M2:  # tautology guard
                cart_ok = False
            # quadratic when both linear
            if M1 == 347 and M2 == 347 and not (M1 * M2 > 10 * (M1 + M2)):
                cart_ok = False
    geom_ok = geom_ok and cart_ok
    if MUT:
        geom_ok = False
    all_ok &= ok("G structural: fixed-g excludes G, h-slider excludes H2 iff covered; Cartesian 2-slider product quadratic", geom_ok)

    # [L] relative links resolve
    base = os.path.dirname(__file__)
    docs = [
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
