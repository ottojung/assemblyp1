#!/usr/bin/env python3
"""Verifier for o3-three-block-cert26-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert26.py [--mutate]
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
                 u_col: int, u_pos: int, v_col: int, v_pos: int
                 ) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus TWELVE extra one-column near-copies."""
    L = 1000
    hlen = 16000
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
h = 16000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol, ncol, pcol, qcol, rcol, tcol, ucol, vcol = (
    500, 560, 620, 680, 700, 740, 760, 762, 790, 792, 794, 798)
g_pos, h_pos, j_pos, k_pos, m_pos, n_pos, p_pos, q_pos, r_pos, t_pos, u_pos, v_pos = (
    1000, 2000, 3000, 4000, 5000, 9000, 10000, 11000, 12000, 13000, 14000, 15000)

S, L2, h2, placements = make_witness(
    SEED, g, g_pos, hcol, h_pos, jcol, j_pos, kcol, k_pos, mcol, m_pos,
    ncol, n_pos, pcol, p_pos, qcol, q_pos, rcol, r_pos, tcol, t_pos,
    ucol, u_pos, vcol, v_pos)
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


# --- O3GHJKMNPQRTUV1: 14-block 1-slider obstruction ---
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
fixed1 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol)
   and covers(Am, mcol) and covers(An, ncol) and covers(Ap, pcol) and covers(Aq, qcol)
   and covers(Ar, rcol) and covers(At, tcol), "O3GHJKMNPQRTUV1: fixed cover g..tcol")
ok(not any(in_union(fixed1, c) for c in [ucol, vcol]), "O3GHJKMNPQRTUV1: fixed miss ucol,vcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "O3GHJKMNPQRTUV1: fixed disjoint")

D14 = list(range(793, 798))  # 793..797
ok(len(D14) == 5, f"O3GHJKMNPQRTUV1 |D14|={len(D14)}")
ok(len(D14) <= L, "O3GHJKMNPQRTUV1 |D14|<=L")
cover_u = cover_v = cover_both = unique = u_match = v_match = matched_u_or_v = 0
for d in D14:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTUV1 slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "O3GHJKMNPQRTUV1 slider disjoint")
    blocks = fixed1 + [A]
    cu = covers(A, ucol)
    cv = covers(A, vcol)
    if cu:
        cover_u += 1
    if cv:
        cover_v += 1
    if cu and cv:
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
    ok(anchor_agrees(Wg, blocks) == (not in_union(blocks, g)), "O3GHJKMNPQRTUV1 G equiv")
    ok(anchor_agrees(Wh, blocks) == (not in_union(blocks, hcol)), "O3GHJKMNPQRTUV1 H2 equiv")
    ok(anchor_agrees(Wj, blocks) == (not in_union(blocks, jcol)), "O3GHJKMNPQRTUV1 J3 equiv")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKMNPQRTUV1 K4 equiv")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKMNPQRTUV1 M5 equiv")
    ok(anchor_agrees(Wn, blocks) == (not in_union(blocks, ncol)), "O3GHJKMNPQRTUV1 N6 equiv")
    ok(anchor_agrees(Wp, blocks) == (not in_union(blocks, pcol)), "O3GHJKMNPQRTUV1 P7 equiv")
    ok(anchor_agrees(Wq, blocks) == (not in_union(blocks, qcol)), "O3GHJKMNPQRTUV1 Q8 equiv")
    ok(anchor_agrees(Wr, blocks) == (not in_union(blocks, rcol)), "O3GHJKMNPQRTUV1 R9 equiv")
    ok(anchor_agrees(Wt, blocks) == (not in_union(blocks, tcol)), "O3GHJKMNPQRTUV1 T10 equiv")
    ok(anchor_agrees(Wu, blocks) == (not in_union(blocks, ucol)), "O3GHJKMNPQRTUV1 U11 equiv")
    ok(anchor_agrees(Wv, blocks) == (not in_union(blocks, vcol)), "O3GHJKMNPQRTUV1 V12 equiv")
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTUV1 G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTUV1 H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTUV1 J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTUV1 K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTUV1 M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTUV1 N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTUV1 P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTUV1 Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTUV1 R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTUV1 T10 excluded")
    u_m = not in_union(blocks, ucol)
    v_m = not in_union(blocks, vcol)
    if u_m:
        u_match += 1
    if v_m:
        v_match += 1
    if u_m or v_m:
        matched_u_or_v += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not u_m and not v_m, "O3GHJKMNPQRTUV1 unique but U11 or V12 matches")
    else:
        ok(u_m or v_m, "O3GHJKMNPQRTUV1 non-unique but neither U11 nor V12 matches")
        ok(c >= 2, "O3GHJKMNPQRTUV1 non-unique but c<2")

ok(cover_u == 2, f"O3GHJKMNPQRTUV1 cover_u={cover_u}")
ok(cover_v == 1, f"O3GHJKMNPQRTUV1 cover_v={cover_v}")
ok(cover_both == 0, f"O3GHJKMNPQRTUV1 cover_both={cover_both}")
ok(matched_u_or_v == len(D14), f"O3GHJKMNPQRTUV1 matched_u_or_v={matched_u_or_v} total={len(D14)}")
ok(unique == 0, f"O3GHJKMNPQRTUV1 unique={unique}")
ok(abs(ucol - vcol) >= 2, "O3GHJKMNPQRTUV1 distance >= b14")
ok(14 * L + 14 * len(D14) <= 28 * L, "O3GHJKMNPQRTUV1 accounting")
print(f"[A/B/E/F] O3GHJKMNPQRTUV1 OK total={len(D14)} cover_u={cover_u} cover_v={cover_v} cover_both={cover_both} matched_u_or_v={matched_u_or_v} unique={unique}")

# --- O3GHJKMNPQRTUV1R: 15-block 14-fixed-1-sliding certified resolution ---
Au = (793, 795)
fixed2 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, A4]
ok(covers(Au, ucol), "O3GHJKMNPQRTUV1R: Au covers ucol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "O3GHJKMNPQRTUV1R: fixed disjoint")
ok(not in_union(fixed2, vcol), "O3GHJKMNPQRTUV1R: fixed miss vcol")
D15 = list(range(795, 798))  # 795..797
ok(len(D15) == 3, f"O3GHJKMNPQRTUV1R |D15|={len(D15)}")
ok(len(D15) <= L, "O3GHJKMNPQRTUV1R |D15|<=L")
cover_v2 = unique2 = v_match2 = 0
for d in D15:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTUV1R slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "O3GHJKMNPQRTUV1R slider disjoint")
    blocks = fixed2 + [A]
    cv = covers(A, vcol)
    if cv:
        cover_v2 += 1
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
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTUV1R G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTUV1R H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTUV1R J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTUV1R K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTUV1R M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTUV1R N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTUV1R P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTUV1R Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTUV1R R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTUV1R T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "O3GHJKMNPQRTUV1R U11 excluded")
    ok(anchor_agrees(Wv, blocks) == (not in_union(blocks, vcol)), "O3GHJKMNPQRTUV1R V12 equiv")
    v_m = not cv
    if v_m:
        v_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not v_m, "O3GHJKMNPQRTUV1R unique but V12 matches")
    else:
        ok(v_m, "O3GHJKMNPQRTUV1R non-unique but V12 does not match")
        ok(c >= 2, "O3GHJKMNPQRTUV1R non-unique but c<2")

ok(cover_v2 == 1, f"O3GHJKMNPQRTUV1R cover_v={cover_v2}")
ok(unique2 == 1, f"O3GHJKMNPQRTUV1R unique={unique2}")
ok(v_match2 == 2, f"O3GHJKMNPQRTUV1R v_match={v_match2}")
ok(15 * L + 15 * len(D15) <= 30 * L, "O3GHJKMNPQRTUV1R accounting")
print(f"[A/B/E/F] O3GHJKMNPQRTUV1R OK total={len(D15)} cover_v={cover_v2} unique={unique2} v_match={v_match2}")

# --- O3GHJKMNPQRTUV1B: bad 11th fixed block (misses ucol) ---
Au_bad = (795, 797)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au_bad, A4]
ok(not covers(Au_bad, ucol), "O3GHJKMNPQRTUV1B: Au_bad misses ucol")
ok(not covers(Au_bad, vcol), "O3GHJKMNPQRTUV1B: Au_bad misses vcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed3) for Cb in fixed3[i + 1:]), "O3GHJKMNPQRTUV1B: fixed disjoint")
# contiguous domain to the right of Au_bad; ucol lies below the whole domain
D15b = list(range(797, 798))  # 797 only (disjoint from Au_bad and A4)
ok(len(D15b) == 1, f"O3GHJKMNPQRTUV1B |D15b|={len(D15b)}")
ok(len(D15b) <= L, "O3GHJKMNPQRTUV1B |D15b|<=L")
cover_v3 = unique3 = u_match3 = v_match3 = 0
for d in D15b:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTUV1B slider in range")
    ok(all(disjoint(A, B) for B in fixed3), "O3GHJKMNPQRTUV1B slider disjoint")
    blocks = fixed3 + [A]
    cv = covers(A, vcol)
    if cv:
        cover_v3 += 1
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
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTUV1B G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTUV1B H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTUV1B J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTUV1B K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTUV1B M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTUV1B N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTUV1B P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTUV1B Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTUV1B R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTUV1B T10 excluded")
    ok(anchor_agrees(Wu, blocks) == (not in_union(blocks, ucol)), "O3GHJKMNPQRTUV1B U11 equiv")
    ok(anchor_agrees(Wv, blocks) == (not in_union(blocks, vcol)), "O3GHJKMNPQRTUV1B V12 equiv")
    u_m = not in_union(blocks, ucol)
    v_m = not cv
    if u_m:
        u_match3 += 1
    if v_m:
        v_match3 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique3 += 1
        ok(not u_m and not v_m, "O3GHJKMNPQRTUV1B unique but extra matches")
    else:
        ok(u_m or v_m, "O3GHJKMNPQRTUV1B non-unique but neither U11 nor V12 matches")

ok(u_match3 == len(D15b), f"O3GHJKMNPQRTUV1B u_match={u_match3} total={len(D15b)}")
ok(unique3 == 0, f"O3GHJKMNPQRTUV1B unique={unique3}")
ok(cover_v3 == 1, f"O3GHJKMNPQRTUV1B cover_v={cover_v3}")
ok(v_match3 == 0, f"O3GHJKMNPQRTUV1B v_match={v_match3}")
print(f"[A/B/E/F] O3GHJKMNPQRTUV1B OK total={len(D15b)} cover_v={cover_v3} unique={unique3} u_match={u_match3} v_match={v_match3}")

# --- [G] symbolic grid check ---


def grid_check():
    # check equivalence U11/V12 excluded iff slider covers both ucol and vcol
    for ucol_g in range(0, 20):
        for vcol_g in range(0, 20):
            if ucol_g == vcol_g:
                continue
            for d in range(-1, 21):
                A = (d, d + 2)
                in_u = (A[0] <= ucol_g < A[1])
                in_v = (A[0] <= vcol_g < A[1])
                u_matches = not in_u
                v_matches = not in_v
                both_excluded = in_u and in_v
                ok((not u_matches and not v_matches) == both_excluded, "grid equiv")
                if abs(ucol_g - vcol_g) >= 2:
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
]:
    ok(os.path.exists(os.path.join(base, rel)), f"missing link target {rel}")
print("[L] links OK")

print("OK")
