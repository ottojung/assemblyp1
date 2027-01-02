#!/usr/bin/env python3
"""Verifier for o3-three-block-cert27-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert27.py [--mutate]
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
                 j_col: int, j_pos: int, k_col: int, k_pos: int,
                 m_col: int, m_pos: int, n_col: int, n_pos: int,
                 p_col: int, p_pos: int, q_col: int, q_pos: int,
                 r_col: int, r_pos: int, t_col: int, t_pos: int,
                 u_col: int, u_pos: int, v_col: int, v_pos: int,
                 w_col: int, w_pos: int
                 ) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus THIRTEEN extra one-column near-copies."""
    L = 1000
    hlen = 17000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col),
        ("H2", h_pos, h_col),
        ("J3", j_pos, j_col),
        ("K4", k_pos, k_col),
        ("M5", m_pos, m_col),
        ("N6", n_pos, n_col),
        ("P7", p_pos, p_col),
        ("Q8", q_pos, q_col),
        ("R9", r_pos, r_col),
        ("T10", t_pos, t_col),
        ("U11", u_pos, u_col),
        ("V12", v_pos, v_col),
        ("W13", w_pos, w_col),
        ("F1", 6000, 100),
        ("F2", 7000, 450),
        ("F3", 8000, 800),
    ]
    for _, pos, off in placements:
        assert pos + L <= hlen
        S[pos:pos + L] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), L, hlen, placements


def only_col_diffs(F: str, W: str) -> list[int]:
    return [i for i, (a, b) in enumerate(zip(F, W)) if a != b]


def covers(block: tuple[int, int], col: int) -> bool:
    return block[0] <= col < block[1]


def disjoint(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[1] <= b[0] or b[1] <= a[0]


def ok(okflag: bool, msg: str) -> None:
    if MUT:
        okflag = not okflag
    if not okflag:
        print("FAIL:", msg)
        sys.exit(1)


# Parameters
SEED = 50705
L = 1000
lam = L - 1
h = 17000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol, ncol, pcol, qcol, rcol, tcol, ucol, vcol, wcol = (
    500, 560, 620, 680, 700, 740, 760, 762, 790, 792, 794, 796, 798)
g_pos, h_pos, j_pos, k_pos, m_pos, n_pos, p_pos, q_pos, r_pos, t_pos, u_pos, v_pos, w_pos = (
    1000, 2000, 3000, 4000, 5000, 9000, 10000, 11000, 12000, 13000, 14000, 15000, 16000)

S, L2, h2, placements = make_witness(
    SEED, g, g_pos, hcol, h_pos, jcol, j_pos, kcol, k_pos, mcol, m_pos,
    ncol, n_pos, pcol, p_pos, qcol, q_pos, rcol, r_pos, tcol, t_pos,
    ucol, u_pos, vcol, v_pos, wcol, w_pos)
assert L2 == L and h2 == h
F = S[:L]
C = Counts(S, L + 5)

# Base structure checks
ok(is_prim(S), "S primitive")
ok(window_count(S, F) == 1, "c(F)==1")
ok(kS_of(h, L) == 43, "kS")

for name, pos, col in placements:
    W = ext(S, pos + L + 5)[pos:pos + L]
    diffs = only_col_diffs(F, W)
    ok(diffs == [col], f"{name} differs only at {col}")
    ok(window_count(S, W) >= 1, f"{name} appears as window")

ok(a2 - a1 >= beta and a3 - a2 >= beta, "beta spread")


def pairs_for_blocks(blocks: list[tuple[int, int]]) -> list[tuple[int, str]]:
    bs = sorted(blocks)
    for i in range(len(bs) - 1):
        assert bs[i][1] <= bs[i + 1][0]
    return [(s, F[s:e]) for s, e in bs]


def in_union(blocks: list[tuple[int, int]], col: int) -> bool:
    return any(covers(B, col) for B in blocks)


def anchor_agrees(W: str, blocks: list[tuple[int, int]]) -> bool:
    return all(W[i] == F[i] for s, e in blocks for i in range(s, e))


# --- O3GHJKMNPQRTUVW1: 15-block 1-slider obstruction ---
Ag = (499, 501)
Ah = (559, 561)
Aj = (619, 621)
Ak = (679, 681)
Am = (699, 701)
An = (739, 741)
Ap = (759, 761)
Aq = (761, 763)
Ar = (789, 791)
At = (791, 793)
Au = (793, 795)
fixed1 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol)
   and covers(Am, mcol) and covers(An, ncol) and covers(Ap, pcol) and covers(Aq, qcol)
   and covers(Ar, rcol) and covers(At, tcol) and covers(Au, ucol), "O3GHJKMNPQRTUVW1: fixed cover g..ucol")
ok(not any(in_union(fixed1, c) for c in [vcol, wcol]), "O3GHJKMNPQRTUVW1: fixed miss vcol,wcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "O3GHJKMNPQRTUVW1: fixed disjoint")

D15 = list(range(795, 798))  # 795..797
ok(len(D15) == 3, f"O3GHJKMNPQRTUVW1 |D15|={len(D15)}")
ok(len(D15) <= L, "O3GHJKMNPQRTUVW1 |D15|<=L")
cover_v = cover_w = cover_both = unique = v_match = w_match = matched_v_or_w = 0
for d in D15:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTUVW1 slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "O3GHJKMNPQRTUVW1 slider disjoint")
    blocks = fixed1 + [A]
    cv = covers(A, vcol)
    cw = covers(A, wcol)
    if cv:
        cover_v += 1
    if cw:
        cover_w += 1
    if cv and cw:
        cover_both += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    Wp = ext(S, p_pos + L + 5)[p_pos:p_pos + L]
    Wq = ext(S, q_pos + L + 5)[q_pos:q_pos + L]
    Wr = ext(S, r_pos + L + 5)[r_pos:r_pos + L]
    Wt = ext(S, t_pos + L + 5)[t_pos:t_pos + L]
    Wu = ext(S, u_pos + L + 5)[u_pos:u_pos + L]
    Wv = ext(S, v_pos + L + 5)[v_pos:v_pos + L]
    Ww = ext(S, w_pos + L + 5)[w_pos:w_pos + L]
    ok(anchor_agrees(Wg, blocks) == (not in_union(blocks, g)), "O3GHJKMNPQRTUVW1 G equiv")
    ok(anchor_agrees(Wh, blocks) == (not in_union(blocks, hcol)), "O3GHJKMNPQRTUVW1 H2 equiv")
    ok(anchor_agrees(Wj, blocks) == (not in_union(blocks, jcol)), "O3GHJKMNPQRTUVW1 J3 equiv")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKMNPQRTUVW1 K4 equiv")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKMNPQRTUVW1 M5 equiv")
    ok(anchor_agrees(Wn, blocks) == (not in_union(blocks, ncol)), "O3GHJKMNPQRTUVW1 N6 equiv")
    ok(anchor_agrees(Wp, blocks) == (not in_union(blocks, pcol)), "O3GHJKMNPQRTUVW1 P7 equiv")
    ok(anchor_agrees(Wq, blocks) == (not in_union(blocks, qcol)), "O3GHJKMNPQRTUVW1 Q8 equiv")
    ok(anchor_agrees(Wr, blocks) == (not in_union(blocks, rcol)), "O3GHJKMNPQRTUVW1 R9 equiv")
    ok(anchor_agrees(Wt, blocks) == (not in_union(blocks, tcol)), "O3GHJKMNPQRTUVW1 T10 equiv")
    ok(anchor_agrees(Wu, blocks) == (not in_union(blocks, ucol)), "O3GHJKMNPQRTUVW1 U11 equiv")
    ok(anchor_agrees(Wv, blocks) == (not in_union(blocks, vcol)), "O3GHJKMNPQRTUVW1 V12 equiv")
    ok(anchor_agrees(Ww, blocks) == (not in_union(blocks, wcol)), "O3GHJKMNPQRTUVW1 W13 equiv")
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTUVW1 G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTUVW1 H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTUVW1 J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTUVW1 K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTUVW1 M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTUVW1 N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTUVW1 P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTUVW1 Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTUVW1 R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTUVW1 T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "O3GHJKMNPQRTUVW1 U11 excluded")
    v_m = not in_union(blocks, vcol)
    w_m = not in_union(blocks, wcol)
    if v_m:
        v_match += 1
    if w_m:
        w_match += 1
    if v_m or w_m:
        matched_v_or_w += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not v_m and not w_m, "O3GHJKMNPQRTUVW1 unique but V12 or W13 matches")
    else:
        ok(v_m or w_m, "O3GHJKMNPQRTUVW1 non-unique but neither V12 nor W13 matches")
        ok(c >= 2, "O3GHJKMNPQRTUVW1 non-unique but c<2")

ok(cover_v == 2, f"O3GHJKMNPQRTUVW1 cover_v={cover_v}")
ok(cover_w == 1, f"O3GHJKMNPQRTUVW1 cover_w={cover_w}")
ok(cover_both == 0, f"O3GHJKMNPQRTUVW1 cover_both={cover_both}")
ok(matched_v_or_w == len(D15), f"O3GHJKMNPQRTUVW1 matched_v_or_w={matched_v_or_w} total={len(D15)}")
ok(unique == 0, f"O3GHJKMNPQRTUVW1 unique={unique}")
ok(abs(vcol - wcol) >= 2, "O3GHJKMNPQRTUVW1 distance >= b15")
ok(15 * L + 15 * len(D15) <= 30 * L, "O3GHJKMNPQRTUVW1 accounting")
print(f"[A/B/E/F] O3GHJKMNPQRTUVW1 OK total={len(D15)} cover_v={cover_v} cover_w={cover_w} cover_both={cover_both} matched_v_or_w={matched_v_or_w} unique={unique}")

# --- O3GHJKMNPQRTUVW1R: 16-block 15-fixed-1-sliding certified resolution ---
Av = (795, 797)
fixed2 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, Av, A4]
ok(covers(Av, vcol), "O3GHJKMNPQRTUVW1R: Av covers vcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "O3GHJKMNPQRTUVW1R: fixed disjoint")
ok(not in_union(fixed2, wcol), "O3GHJKMNPQRTUVW1R: fixed miss wcol")
D16 = list(range(797, 798))  # 797 only
ok(len(D16) == 1, f"O3GHJKMNPQRTUVW1R |D16|={len(D16)}")
ok(len(D16) <= L, "O3GHJKMNPQRTUVW1R |D16|<=L")
cover_w2 = unique2 = w_match2 = 0
for d in D16:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTUVW1R slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "O3GHJKMNPQRTUVW1R slider disjoint")
    blocks = fixed2 + [A]
    cw = covers(A, wcol)
    if cw:
        cover_w2 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    Wp = ext(S, p_pos + L + 5)[p_pos:p_pos + L]
    Wq = ext(S, q_pos + L + 5)[q_pos:q_pos + L]
    Wr = ext(S, r_pos + L + 5)[r_pos:r_pos + L]
    Wt = ext(S, t_pos + L + 5)[t_pos:t_pos + L]
    Wu = ext(S, u_pos + L + 5)[u_pos:u_pos + L]
    Wv = ext(S, v_pos + L + 5)[v_pos:v_pos + L]
    Ww = ext(S, w_pos + L + 5)[w_pos:w_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTUVW1R G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTUVW1R H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTUVW1R J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTUVW1R K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTUVW1R M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTUVW1R N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTUVW1R P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTUVW1R Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTUVW1R R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTUVW1R T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "O3GHJKMNPQRTUVW1R U11 excluded")
    ok(not anchor_agrees(Wv, blocks), "O3GHJKMNPQRTUVW1R V12 excluded")
    ok(anchor_agrees(Ww, blocks) == (not in_union(blocks, wcol)), "O3GHJKMNPQRTUVW1R W13 equiv")
    w_m = not cw
    if w_m:
        w_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not w_m, "O3GHJKMNPQRTUVW1R unique but W13 matches")
    else:
        ok(w_m, "O3GHJKMNPQRTUVW1R non-unique but W13 does not match")
        ok(c >= 2, "O3GHJKMNPQRTUVW1R non-unique but c<2")

ok(cover_w2 == 1, f"O3GHJKMNPQRTUVW1R cover_w={cover_w2}")
ok(unique2 == 1, f"O3GHJKMNPQRTUVW1R unique={unique2}")
ok(w_match2 == 0, f"O3GHJKMNPQRTUVW1R w_match={w_match2}")
ok(16 * L + 16 * len(D16) <= 32 * L, "O3GHJKMNPQRTUVW1R accounting")
print(f"[A/B/E/F] O3GHJKMNPQRTUVW1R OK total={len(D16)} cover_w={cover_w2} unique={unique2} w_match={w_match2}")

# --- O3GHJKMNPQRTUVW1B: bad 12th fixed block (misses vcol) ---
# Use a separate layout with larger gap: A4b=[801,803), a3b=802, wcol_b=800, vcol_b=795.
# Av_bad misses vcol_b and vcol_b lies below the whole slider domain.
def make_witness_b(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos, k_col, k_pos,
                   m_col, m_pos, n_col, n_pos, p_col, p_pos, q_col, q_pos,
                   r_col, r_pos, t_col, t_pos, u_col, u_pos, v_col, v_pos,
                   w_col, w_pos):
    L = 1000
    hlen = 17000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col), ("H2", h_pos, h_col), ("J3", j_pos, j_col), ("K4", k_pos, k_col),
        ("M5", m_pos, m_col), ("N6", n_pos, n_col), ("P7", p_pos, p_col), ("Q8", q_pos, q_col),
        ("R9", r_pos, r_col), ("T10", t_pos, t_col), ("U11", u_pos, u_col), ("V12", v_pos, v_col),
        ("W13", w_pos, w_col),
        ("F1", 6000, 100), ("F2", 7000, 450), ("F3", 8000, 802),
    ]
    for _, pos, off in placements:
        assert pos + L <= hlen
        S[pos:pos + L] = Z.copy()
        oldc = S[pos + off]
        S[pos + off] = LET[(LET.index(oldc) + 1) % 4]
    return "".join(S), L, hlen, placements

vcol_b, wcol_b = 795, 800
A4b = (801, 803)
a3b = 802
Sb, _, _, placements_b = make_witness_b(
    SEED, g, g_pos, hcol, h_pos, jcol, j_pos, kcol, k_pos, mcol, m_pos,
    ncol, n_pos, pcol, p_pos, qcol, q_pos, rcol, r_pos, tcol, t_pos,
    ucol, u_pos, vcol_b, v_pos, wcol_b, w_pos)
Fb = Sb[:L]
Cb = Counts(Sb, L + 5)
ok(is_prim(Sb), "O3GHJKMNPQRTUVW1B: S primitive")
ok(window_count(Sb, Fb) == 1, "O3GHJKMNPQRTUVW1B: c(F)==1")
for name, pos, col in placements_b:
    W = ext(Sb, pos + L + 5)[pos:pos + L]
    ok(only_col_diffs(Fb, W) == [col], f"O3GHJKMNPQRTUVW1B: {name} differs only at {col}")
Av_bad = (796, 798)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, Av_bad, A4b]
ok(not covers(Av_bad, vcol_b), "O3GHJKMNPQRTUVW1B: Av_bad misses vcol")
ok(not covers(Av_bad, wcol_b), "O3GHJKMNPQRTUVW1B: Av_bad misses wcol")
ok(covers(A4b, a3b), "O3GHJKMNPQRTUVW1B: A4b covers a3b")
ok(all(disjoint(B, Cc) for i, B in enumerate(fixed3) for Cc in fixed3[i + 1:]), "O3GHJKMNPQRTUVW1B: fixed disjoint")
D16b = list(range(798, 800))  # [798,800), [799,801)
ok(len(D16b) == 2, f"O3GHJKMNPQRTUVW1B |D16b|={len(D16b)}")
ok(all(d >= 798 for d in D16b), "O3GHJKMNPQRTUVW1B: vcol_b below domain")
cover_w3 = unique3 = v_match3 = w_match3 = 0
for d in D16b:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTUVW1B slider in range")
    ok(all(disjoint(A, B) for B in fixed3), "O3GHJKMNPQRTUVW1B slider disjoint")
    blocks = fixed3 + [A]
    cw = covers(A, wcol_b)
    if cw:
        cover_w3 += 1
    Wg = ext(Sb, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(Sb, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(Sb, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(Sb, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(Sb, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(Sb, n_pos + L + 5)[n_pos:n_pos + L]
    Wp = ext(Sb, p_pos + L + 5)[p_pos:p_pos + L]
    Wq = ext(Sb, q_pos + L + 5)[q_pos:q_pos + L]
    Wr = ext(Sb, r_pos + L + 5)[r_pos:r_pos + L]
    Wt = ext(Sb, t_pos + L + 5)[t_pos:t_pos + L]
    Wu = ext(Sb, u_pos + L + 5)[u_pos:u_pos + L]
    Wv = ext(Sb, v_pos + L + 5)[v_pos:v_pos + L]
    Ww = ext(Sb, w_pos + L + 5)[w_pos:w_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTUVW1B G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTUVW1B H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTUVW1B J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTUVW1B K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTUVW1B M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTUVW1B N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTUVW1B P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTUVW1B Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTUVW1B R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTUVW1B T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "O3GHJKMNPQRTUVW1B U11 excluded")
    ok(anchor_agrees(Wv, blocks) == (not in_union(blocks, vcol_b)), "O3GHJKMNPQRTUVW1B V12 equiv")
    ok(anchor_agrees(Ww, blocks) == (not in_union(blocks, wcol_b)), "O3GHJKMNPQRTUVW1B W13 equiv")
    v_m = not in_union(blocks, vcol_b)
    w_m = not cw
    if v_m:
        v_match3 += 1
    if w_m:
        w_match3 += 1
    c = Cb.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique3 += 1
        ok(not v_m and not w_m, "O3GHJKMNPQRTUVW1B unique but extra matches")
    else:
        ok(v_m or w_m, "O3GHJKMNPQRTUVW1B non-unique but neither V12 nor W13 matches")

ok(v_match3 == len(D16b), f"O3GHJKMNPQRTUVW1B v_match={v_match3} total={len(D16b)}")
ok(unique3 == 0, f"O3GHJKMNPQRTUVW1B unique={unique3}")
ok(cover_w3 == 1, f"O3GHJKMNPQRTUVW1B cover_w={cover_w3}")
ok(w_match3 == 1, f"O3GHJKMNPQRTUVW1B w_match={w_match3}")
print(f"[A/B/E/F] O3GHJKMNPQRTUVW1B OK total={len(D16b)} cover_w={cover_w3} unique={unique3} v_match={v_match3} w_match={w_match3}")

# --- [G] symbolic grid check ---


def grid_check():
    # check equivalence V12/W13 excluded iff slider covers both vcol and wcol
    for vcol_g in range(0, 20):
        for wcol_g in range(0, 20):
            if vcol_g == wcol_g:
                continue
            for d in range(-1, 21):
                A = (d, d + 2)
                in_v = (A[0] <= vcol_g < A[1])
                in_w = (A[0] <= wcol_g < A[1])
                v_matches = not in_v
                w_matches = not in_w
                both_excluded = in_v and in_w
                ok((not v_matches and not w_matches) == both_excluded, "grid equiv")
                if abs(vcol_g - wcol_g) >= 2:
                    ok(not both_excluded, "grid distance obstruction")


grid_check()
print("[G] symbolic grid check OK")

# --- [L] relative links resolve ---
base = os.path.dirname(__file__)
for rel in [
    "three-block-o3-506.md",
    "o3-three-block-affordable-obstruction-506.md",
    "o3-three-block-cert4-506.md",
    "o3-three-block-cert12-506.md",
    "o3-three-block-cert13-506.md",
    "o3-three-block-cert14-506.md",
    "o3-three-block-cert15-506.md",
    "o3-three-block-cert16-506.md",
    "o3-three-block-cert17-506.md",
    "o3-three-block-cert18-506.md",
    "o3-three-block-cert19-506.md",
    "o3-three-block-cert20-506.md",
    "o3-three-block-cert21-506.md",
    "o3-three-block-cert22-506.md",
    "o3-three-block-cert23-506.md",
    "o3-three-block-cert24-506.md",
    "o3-three-block-cert25-506.md",
    "o3-three-block-cert26-506.md",
]:
    ok(os.path.exists(os.path.join(base, rel)), f"missing link target {rel}")
print("[L] links OK")

print("OK")
