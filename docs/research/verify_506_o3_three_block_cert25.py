#!/usr/bin/env python3
"""Verifier for o3-three-block-cert25-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert25.py [--mutate]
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
                 u_col: int, u_pos: int
                 ) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus ELEVEN extra one-column near-copies."""
    L = 1000
    hlen = 15000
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
h = 15000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol, ncol, pcol, qcol, rcol, tcol, ucol = 500, 560, 620, 680, 700, 740, 760, 762, 790, 792, 796
g_pos, h_pos, j_pos, k_pos, m_pos, n_pos, p_pos, q_pos, r_pos, t_pos, u_pos = 1000, 2000, 3000, 4000, 5000, 9000, 10000, 11000, 12000, 13000, 14000

S, L2, h2, placements = make_witness(SEED, g, g_pos, hcol, h_pos, jcol, j_pos,
                                     kcol, k_pos, mcol, m_pos, ncol, n_pos,
                                     pcol, p_pos, qcol, q_pos, rcol, r_pos,
                                     tcol, t_pos, ucol, u_pos)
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


# --- O3GHJKMNPQRTU1: 13-block 1-slider obstruction ---
Ag = (499, 501)
Ah = (559, 561)
Aj = (619, 621)
Ak = (679, 681)
Am = (699, 701)
An = (739, 741)
Ap = (759, 761)
Aq = (761, 763)
Ar = (789, 791)
fixed1 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol)
   and covers(Am, mcol) and covers(An, ncol) and covers(Ap, pcol) and covers(Aq, qcol)
   and covers(Ar, rcol), "O3GHJKMNPQRTU1: fixed cover g..rcol")
ok(not any(in_union(fixed1, c) for c in [tcol, ucol]), "O3GHJKMNPQRTU1: fixed miss tcol,ucol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "O3GHJKMNPQRTU1: fixed disjoint")

D13 = list(range(791, 798))  # 791..797
ok(len(D13) == 7, f"O3GHJKMNPQRTU1 |D13|={len(D13)}")
ok(len(D13) <= L, "O3GHJKMNPQRTU1 |D13|<=L")
cover_t = cover_u = cover_both = unique = t_match = u_match = matched_t_or_u = 0
for d in D13:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTU1 slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "O3GHJKMNPQRTU1 slider disjoint")
    blocks = fixed1 + [A]
    ct = covers(A, tcol)
    cu = covers(A, ucol)
    if ct:
        cover_t += 1
    if cu:
        cover_u += 1
    if ct and cu:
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
    ok(anchor_agrees(Wg, blocks) == (not in_union(blocks, g)), "O3GHJKMNPQRTU1 G equiv")
    ok(anchor_agrees(Wh, blocks) == (not in_union(blocks, hcol)), "O3GHJKMNPQRTU1 H2 equiv")
    ok(anchor_agrees(Wj, blocks) == (not in_union(blocks, jcol)), "O3GHJKMNPQRTU1 J3 equiv")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKMNPQRTU1 K4 equiv")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKMNPQRTU1 M5 equiv")
    ok(anchor_agrees(Wn, blocks) == (not in_union(blocks, ncol)), "O3GHJKMNPQRTU1 N6 equiv")
    ok(anchor_agrees(Wp, blocks) == (not in_union(blocks, pcol)), "O3GHJKMNPQRTU1 P7 equiv")
    ok(anchor_agrees(Wq, blocks) == (not in_union(blocks, qcol)), "O3GHJKMNPQRTU1 Q8 equiv")
    ok(anchor_agrees(Wr, blocks) == (not in_union(blocks, rcol)), "O3GHJKMNPQRTU1 R9 equiv")
    ok(anchor_agrees(Wt, blocks) == (not in_union(blocks, tcol)), "O3GHJKMNPQRTU1 T10 equiv")
    ok(anchor_agrees(Wu, blocks) == (not in_union(blocks, ucol)), "O3GHJKMNPQRTU1 U11 equiv")
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTU1 G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTU1 H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTU1 J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTU1 K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTU1 M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTU1 N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTU1 P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTU1 Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTU1 R9 excluded")
    t_m = not ct
    u_m = not cu
    if t_m:
        t_match += 1
    if u_m:
        u_match += 1
    if t_m or u_m:
        matched_t_or_u += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not t_m and not u_m, "O3GHJKMNPQRTU1 unique but extra matches")
    else:
        ok(c >= 2, "O3GHJKMNPQRTU1 non-unique but c<2")
        ok(t_m or u_m, "O3GHJKMNPQRTU1 non-unique but neither T10 nor U11 matches")

ok(cover_t == 2, f"O3GHJKMNPQRTU1 cover_t={cover_t}")
ok(cover_u == 2, f"O3GHJKMNPQRTU1 cover_u={cover_u}")
ok(cover_both == 0, f"O3GHJKMNPQRTU1 cover_both={cover_both}")
ok(unique == 0, f"O3GHJKMNPQRTU1 unique={unique}")
ok(t_match == 5, f"O3GHJKMNPQRTU1 t_match={t_match}")
ok(u_match == 5, f"O3GHJKMNPQRTU1 u_match={u_match}")
ok(matched_t_or_u == 7, f"O3GHJKMNPQRTU1 matched_t_or_u={matched_t_or_u}")
ok(abs(tcol - ucol) >= 2, "O3GHJKMNPQRTU1 distance")
ok(13 * L + 13 * len(D13) <= 26 * L, "O3GHJKMNPQRTU1 accounting")
print(f"[A/B/E/F] O3GHJKMNPQRTU1 OK total={len(D13)} cover_t={cover_t} cover_u={cover_u} cover_both={cover_both} unique={unique} t_match={t_match} u_match={u_match}")

# --- O3GHJKMNPQRTU1R: 14-block resolution ---
At = (791, 793)
fixed2 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol)
   and covers(Am, mcol) and covers(An, ncol) and covers(Ap, pcol) and covers(Aq, qcol)
   and covers(Ar, rcol) and covers(At, tcol), "O3GHJKMNPQRTU1R: fixed cover")
ok(not in_union(fixed2, ucol), "O3GHJKMNPQRTU1R: fixed miss ucol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "O3GHJKMNPQRTU1R: fixed disjoint")

D14 = list(range(793, 798))  # 793..797
ok(len(D14) == 5, f"O3GHJKMNPQRTU1R |D14|={len(D14)}")
ok(len(D14) <= L, "O3GHJKMNPQRTU1R |D14|<=L")
cover_u2 = unique2 = u_match2 = 0
for d in D14:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTU1R slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "O3GHJKMNPQRTU1R slider disjoint")
    blocks = fixed2 + [A]
    cu = covers(A, ucol)
    if cu:
        cover_u2 += 1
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
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTU1R G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTU1R H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTU1R J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTU1R K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTU1R M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTU1R N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTU1R P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTU1R Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTU1R R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "O3GHJKMNPQRTU1R T10 excluded")
    ok(anchor_agrees(Wu, blocks) == (not in_union(blocks, ucol)), "O3GHJKMNPQRTU1R U11 equiv")
    u_m = not cu
    if u_m:
        u_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not u_m, "O3GHJKMNPQRTU1R unique but U11 matches")
    else:
        ok(u_m, "O3GHJKMNPQRTU1R non-unique but U11 does not match")
        ok(c >= 2, "O3GHJKMNPQRTU1R non-unique but c<2")

ok(cover_u2 == 2, f"O3GHJKMNPQRTU1R cover_u={cover_u2}")
ok(unique2 == 2, f"O3GHJKMNPQRTU1R unique={unique2}")
ok(u_match2 == 3, f"O3GHJKMNPQRTU1R u_match={u_match2}")
ok(14 * L + 14 * len(D14) <= 28 * L, "O3GHJKMNPQRTU1R accounting")
print(f"[A/B/E/F] O3GHJKMNPQRTU1R OK total={len(D14)} cover_u={cover_u2} unique={unique2} u_match={u_match2}")

# --- O3GHJKMNPQRTU1B: bad tenth fixed block (misses tcol) ---
At_bad = (793, 795)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At_bad, A4]
ok(not covers(At_bad, tcol), "O3GHJKMNPQRTU1B: At_bad misses tcol")
ok(not covers(At_bad, ucol), "O3GHJKMNPQRTU1B: At_bad misses ucol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed3) for Cb in fixed3[i + 1:]), "O3GHJKMNPQRTU1B: fixed disjoint")
# contiguous domain to the right of At_bad; tcol lies below the whole domain
D14b = list(range(795, 798))  # 795..797
ok(len(D14b) == 3, f"O3GHJKMNPQRTU1B |D14b|={len(D14b)}")
ok(len(D14b) <= L, "O3GHJKMNPQRTU1B |D14b|<=L")
cover_u3 = unique3 = t_match3 = u_match3 = 0
for d in D14b:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNPQRTU1B slider in range")
    ok(all(disjoint(A, B) for B in fixed3), "O3GHJKMNPQRTU1B slider disjoint")
    blocks = fixed3 + [A]
    cu = covers(A, ucol)
    if cu:
        cover_u3 += 1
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
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNPQRTU1B G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNPQRTU1B H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNPQRTU1B J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNPQRTU1B K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNPQRTU1B M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNPQRTU1B N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "O3GHJKMNPQRTU1B P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "O3GHJKMNPQRTU1B Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "O3GHJKMNPQRTU1B R9 excluded")
    ok(anchor_agrees(Wt, blocks) == (not in_union(blocks, tcol)), "O3GHJKMNPQRTU1B T10 equiv")
    ok(anchor_agrees(Wu, blocks) == (not in_union(blocks, ucol)), "O3GHJKMNPQRTU1B U11 equiv")
    t_m = not in_union(blocks, tcol)
    u_m = not cu
    if t_m:
        t_match3 += 1
    if u_m:
        u_match3 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique3 += 1
        ok(not t_m and not u_m, "O3GHJKMNPQRTU1B unique but extra matches")
    else:
        ok(t_m or u_m, "O3GHJKMNPQRTU1B non-unique but neither T10 nor U11 matches")

ok(t_match3 == len(D14b), f"O3GHJKMNPQRTU1B t_match={t_match3} total={len(D14b)}")
ok(unique3 == 0, f"O3GHJKMNPQRTU1B unique={unique3}")
ok(cover_u3 == 2, f"O3GHJKMNPQRTU1B cover_u={cover_u3}")
ok(u_match3 == 1, f"O3GHJKMNPQRTU1B u_match={u_match3}")
print(f"[A/B/E/F] O3GHJKMNPQRTU1B OK total={len(D14b)} cover_u={cover_u3} unique={unique3} t_match={t_match3} u_match={u_match3}")

# --- [G] symbolic grid check ---
def grid_check():
    # check equivalence T10/U11 excluded iff slider covers both tcol and ucol
    for tcol_g in range(0, 20):
        for ucol_g in range(0, 20):
            if tcol_g == ucol_g:
                continue
            for d in range(-1, 21):
                A = (d, d + 2)
                in_t = (A[0] <= tcol_g < A[1])
                in_u = (A[0] <= ucol_g < A[1])
                t_matches = not in_t
                u_matches = not in_u
                both_excluded = in_t and in_u
                ok((not t_matches and not u_matches) == both_excluded, "grid equiv")
                if abs(tcol_g - ucol_g) >= 2:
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
]:
    ok(os.path.exists(os.path.join(base, rel)), f"missing link target {rel}")
print("[L] links OK")

print("OK")
