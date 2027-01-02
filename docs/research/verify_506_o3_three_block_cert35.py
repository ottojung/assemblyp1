#!/usr/bin/env python3
"""Verifier for o3-three-block-cert35-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert35.py [--mutate]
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
    def __init__(self, S: str, maxlen: int):
        self.S = S
        self.h = len(S)
        self.T = ext(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self._bylen = {}

    def masks_of_len(self, n: int):
        if n not in self._bylen:
            d = {}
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

    def pat(self, pairs):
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


def make_witness(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos, k_col, k_pos,
                 m_col, m_pos, n_col, n_pos, p_col, p_pos, q_col, q_pos,
                 r_col, r_pos, t_col, t_pos, u_col, u_pos, v_col, v_pos,
                 w_col, w_pos, x_col, x_pos, y_col, y_pos, z_col, z_pos,
                 i_col, i_pos, o_col, o_pos,
                 e_col, e_pos):
    L = 1000
    hlen = 25000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col), ("H2", h_pos, h_col), ("J3", j_pos, j_col),
        ("K4", k_pos, k_col), ("M5", m_pos, m_col), ("N6", n_pos, n_col),
        ("P7", p_pos, p_col), ("Q8", q_pos, q_col), ("R9", r_pos, r_col),
        ("T10", t_pos, t_col), ("U11", u_pos, u_col), ("V12", v_pos, v_col),
        ("W13", w_pos, w_col), ("X14", x_pos, x_col),
        ("Y15", y_pos, y_col), ("Z16", z_pos, z_col), ("I17", i_pos, i_col),
        ("O18", o_pos, o_col),
        ("F1", 6000, 100), ("F2", 7000, 450), ("F3", 8000, 800),
    ]
    for _, pos, off in placements:
        assert pos + L <= hlen
        S[pos:pos + L] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), L, hlen, placements


def make_witness_b(seed, g_col, g_pos, h_col, h_pos, j_col, j_pos, k_col, k_pos,
                   m_col, m_pos, n_col, n_pos, p_col, p_pos, q_col, q_pos,
                   r_col, r_pos, t_col, t_pos, u_col, u_pos, v_col, v_pos,
                   w_col, w_pos, x_col, x_pos):
    L = 1000
    hlen = 18000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col), ("H2", h_pos, h_col), ("J3", j_pos, j_col),
        ("K4", k_pos, k_col), ("M5", m_pos, m_col), ("N6", n_pos, n_col),
        ("P7", p_pos, p_col), ("Q8", q_pos, q_col), ("R9", r_pos, r_col),
        ("T10", t_pos, t_col), ("U11", u_pos, u_col), ("V12", v_pos, v_col),
        ("W13", w_pos, w_col), ("X14", x_pos, x_col),
        ("F1", 6000, 100), ("F2", 7000, 450), ("F3", 8000, 802),
    ]
    for _, pos, off in placements:
        assert pos + L <= hlen
        S[pos:pos + L] = Z.copy()
        oldc = S[pos + off]
        S[pos + off] = LET[(LET.index(oldc) + 1) % 4]
    return "".join(S), L, hlen, placements


def only_col_diffs(F, W):
    return [i for i, (a, b) in enumerate(zip(F, W)) if a != b]


def covers(block, col):
    return block[0] <= col < block[1]


def disjoint(a, b):
    return a[1] <= b[0] or b[1] <= a[0]


def ok(okflag, msg):
    if MUT:
        okflag = not okflag
    if not okflag:
        print("FAIL:", msg)
        sys.exit(1)


def admissible_positions(fixed_blocks, b, L):
    lam = L - 1
    res = []
    for d in range(0, lam + 1):
        A = (d, d + b)
        if A[1] > lam:
            continue
        if all(disjoint(A, B) for B in fixed_blocks):
            res.append(d)
    return res


SEED = 50707
L = 1000
lam = L - 1
h = 25000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol, ncol, pcol, qcol, rcol, tcol, ucol, vcol, wcol, xcol, ycol, zcol, icol, ocol, newcol = (
    500, 560, 620, 680, 700, 740, 760, 762, 790, 792, 794, 796, 798, 801, 803, 805, 807, 809, 811)
g_pos, h_pos, j_pos, k_pos, m_pos, n_pos, p_pos, q_pos, r_pos, t_pos, u_pos, v_pos, w_pos, x_pos, y_pos, z_pos, i_pos, o_pos, e_pos = (
    1000, 2000, 3000, 4000, 5000, 9000, 10000, 11000, 12000, 13000, 14000, 15000,
    16000, 17000, 18000, 19000, 20000, 21000, 22000)
scol = 530
s_pos = 23000
bcol = 540
b_pos = 24000

S, L2, h2, placements = make_witness(
    SEED, g, g_pos, hcol, h_pos, jcol, j_pos, kcol, k_pos, mcol, m_pos,
    ncol, n_pos, pcol, p_pos, qcol, q_pos, rcol, r_pos, tcol, t_pos,
    ucol, u_pos, vcol, v_pos, wcol, w_pos, xcol, x_pos, ycol, y_pos, zcol, z_pos,
    icol, i_pos, ocol, o_pos, newcol, e_pos)
assert L2 == L and h2 == h
F = S[:L]
C = Counts(S, L + 5)

ok(is_prim(S), "S primitive")
ok(window_count(S, F) == 1, "c(F)==1")
ok(kS_of(h, L) == 45, "kS")

for name, pos, col in placements:
    W = ext(S, pos + L + 5)[pos:pos + L]
    diffs = only_col_diffs(F, W)
    ok(diffs == [col], f"{name} differs only at {col}")
    ok(window_count(S, W) >= 1, f"{name} appears as window")

ok(a2 - a1 >= beta and a3 - a2 >= beta, "beta spread")


def pairs_for_blocks(blocks):
    bs = sorted(blocks)
    for i in range(len(bs) - 1):
        assert bs[i][1] <= bs[i + 1][0]
    return [(s, F[s:e]) for s, e in bs]


def in_union(blocks, col):
    return any(covers(B, col) for B in blocks)


def anchor_agrees(W, blocks):
    return all(W[i] == F[i] for s, e in blocks for i in range(s, e))


# --- obstruction ---
As = (529, 531)
Ab = (539, 541)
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
Av = (795, 797)
Aw = (797, 799)
Ax = (801, 803)
Ay = (803, 805)
Az = (805, 807)
Anew = (811, 813)
fixed1 = [A1, A2, As, Ab, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, Av, Aw, Ax, Ay, Az, Anew, A4]
ok(covers(As, scol) and covers(Ab, bcol) and covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol)
   and covers(Am, mcol) and covers(An, ncol) and covers(Ap, pcol) and covers(Aq, qcol)
   and covers(Ar, rcol) and covers(At, tcol) and covers(Au, ucol) and covers(Av, vcol)
   and covers(Aw, wcol) and covers(Ax, xcol) and covers(Ay, ycol) and covers(Az, zcol)
   and covers(Anew, newcol),
   "obstruction: fixed cover scol,g..zcol,newcol")
ok(not any(in_union(fixed1, c) for c in [icol, ocol]), "obstruction: fixed miss icol,ocol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "obstruction: fixed disjoint")

D18 = admissible_positions(fixed1, 2, L)
ok(len(D18) >= 1, f"obstruction |D18|={len(D18)}")
ok(len(D18) <= L, "obstruction |D18|<=L")
cover_i = cover_o = cover_both = unique = i_match = o_match = matched = 0
for d in D18:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "obstruction slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "obstruction slider disjoint")
    blocks = fixed1 + [A]
    ci = covers(A, icol)
    co = covers(A, ocol)
    if ci:
        cover_i += 1
    if co:
        cover_o += 1
    if ci and co:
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
    Wx = ext(S, x_pos + L + 5)[x_pos:x_pos + L]
    Wy = ext(S, y_pos + L + 5)[y_pos:y_pos + L]
    Wz = ext(S, z_pos + L + 5)[z_pos:z_pos + L]
    We = ext(S, e_pos + L + 5)[e_pos:e_pos + L]
    Ws = ext(S, s_pos + L + 5)[s_pos:s_pos + L]
    Wb = ext(S, b_pos + L + 5)[b_pos:b_pos + L]
    Wb = ext(S, b_pos + L + 5)[b_pos:b_pos + L]
    Wi = ext(S, i_pos + L + 5)[i_pos:i_pos + L]
    Wo = ext(S, o_pos + L + 5)[o_pos:o_pos + L]
    ok(not anchor_agrees(Wg, blocks), "obstruction G excluded")
    ok(not anchor_agrees(Wh, blocks), "obstruction H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "obstruction J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "obstruction K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "obstruction M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "obstruction N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "obstruction P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "obstruction Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "obstruction R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "obstruction T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "obstruction U11 excluded")
    ok(not anchor_agrees(Wv, blocks), "obstruction V12 excluded")
    ok(not anchor_agrees(Ww, blocks), "obstruction W13 excluded")
    ok(not anchor_agrees(Wx, blocks), "obstruction X14 excluded")
    ok(not anchor_agrees(Wy, blocks), "obstruction Y15 excluded")
    ok(not anchor_agrees(Wz, blocks), "obstruction Z16 excluded")
    ok(not anchor_agrees(We, blocks), "obstruction E19 excluded")
    ok(not anchor_agrees(Ws, blocks), "obstruction S20 excluded")
    ok(not anchor_agrees(Wb, blocks), "obstruction B21 excluded")
    ok(anchor_agrees(Wi, blocks) == (not in_union(blocks, icol)), "obstruction I17 equiv")
    ok(anchor_agrees(Wo, blocks) == (not in_union(blocks, ocol)), "obstruction O18 equiv")
    i_m = not in_union(blocks, icol)
    o_m = not in_union(blocks, ocol)
    if i_m:
        i_match += 1
    if o_m:
        o_match += 1
    if i_m or o_m:
        matched += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not i_m and not o_m, "obstruction unique but I17/O18 matches")
    else:
        ok(i_m or o_m, "obstruction non-unique but neither I17 nor O18 matches")
        ok(c >= 2, "obstruction non-unique but c<2")

ok(cover_i == 1, f"obstruction cover_i={cover_i}")
ok(cover_o == 2, f"obstruction cover_o={cover_o}")
ok(cover_both == 0, f"obstruction cover_both={cover_both}")
ok(matched == len(D18), f"obstruction matched={matched} total={len(D18)}")
ok(unique == 0, f"obstruction unique={unique}")
ok(abs(icol - ocol) >= 2, "obstruction distance >= b19")
ok(23 * L + 23 * len(D18) <= 46 * L, "obstruction accounting")
print(f"[A/B/E/F] obstruction OK total={len(D18)} cover_i={cover_i} cover_o={cover_o} cover_both={cover_both} matched={matched} unique={unique}")

# --- resolution ---
Ay = (803, 805)
Az = (805, 807)
Ai = (807, 809)
fixed2 = [A1, A2, As, Ab, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, Av, Aw, Ax, Ay, Az, Anew, Ai, A4]
ok(covers(As, scol), "resolution: As covers scol")
ok(covers(Ab, bcol), "resolution: Ab covers bcol")
ok(covers(Ay, ycol), "resolution: Ay covers ycol")
ok(covers(Az, zcol), "resolution: Az covers zcol")
ok(covers(Anew, newcol), "resolution: Anew covers newcol")
ok(covers(Ai, icol), "resolution: Ai covers icol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "resolution: fixed disjoint")
ok(not in_union(fixed2, ocol), "resolution: fixed miss ocol")
D19 = admissible_positions(fixed2, 2, L)
ok(len(D19) >= 1, f"resolution |D19|={len(D19)}")
ok(len(D19) <= L, "resolution |D19|<=L")
cover_o2 = unique2 = o_match2 = 0
for d in D19:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "resolution slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "resolution slider disjoint")
    blocks = fixed2 + [A]
    co = covers(A, ocol)
    if co:
        cover_o2 += 1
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
    Wx = ext(S, x_pos + L + 5)[x_pos:x_pos + L]
    Wy = ext(S, y_pos + L + 5)[y_pos:y_pos + L]
    Wz = ext(S, z_pos + L + 5)[z_pos:z_pos + L]
    We = ext(S, e_pos + L + 5)[e_pos:e_pos + L]
    Ws = ext(S, s_pos + L + 5)[s_pos:s_pos + L]
    Wb = ext(S, b_pos + L + 5)[b_pos:b_pos + L]
    Wi = ext(S, i_pos + L + 5)[i_pos:i_pos + L]
    Wo = ext(S, o_pos + L + 5)[o_pos:o_pos + L]
    ok(not anchor_agrees(Wg, blocks), "resolution G excluded")
    ok(not anchor_agrees(Wh, blocks), "resolution H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "resolution J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "resolution K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "resolution M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "resolution N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "resolution P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "resolution Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "resolution R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "resolution T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "resolution U11 excluded")
    ok(not anchor_agrees(Wv, blocks), "resolution V12 excluded")
    ok(not anchor_agrees(Ww, blocks), "resolution W13 excluded")
    ok(not anchor_agrees(Wx, blocks), "resolution X14 excluded")
    ok(not anchor_agrees(Wy, blocks), "resolution Y15 excluded")
    ok(not anchor_agrees(Wz, blocks), "resolution Z16 excluded")
    ok(not anchor_agrees(We, blocks), "resolution E19 excluded")
    ok(not anchor_agrees(Ws, blocks), "resolution S20 excluded")
    ok(not anchor_agrees(Wb, blocks), "resolution B21 excluded")
    ok(not anchor_agrees(Wi, blocks), "resolution I17 excluded")
    ok(anchor_agrees(Wo, blocks) == (not in_union(blocks, ocol)), "resolution O18 equiv")
    o_m = not in_union(blocks, ocol)
    if o_m:
        o_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not o_m, "resolution unique but O18 matches")
    else:
        ok(o_m, "resolution non-unique but O18 does not match")
        ok(c >= 2, "resolution non-unique but c<2")

ok(cover_o2 == 1, f"resolution cover_o={cover_o2}")
ok(unique2 == 1, f"resolution unique={unique2}")
ok(24 * L + 24 * len(D19) <= 48 * L, "resolution accounting")
print(f"[A/B/E/F] resolution OK total={len(D19)} cover_o={cover_o2} unique={unique2} o_match={o_match2}")

# --- bad control ---
vcol_b, wcol_b, xcol_b = 796, 797, 804
A4b = (801, 803)
a3b = 802
Sb, _, _, placements_b = make_witness_b(
    SEED, g, g_pos, hcol, h_pos, jcol, j_pos, kcol, k_pos, mcol, m_pos,
    ncol, n_pos, pcol, p_pos, qcol, q_pos, rcol, r_pos, tcol, t_pos,
    ucol, u_pos, vcol_b, v_pos, wcol_b, w_pos, xcol_b, x_pos)
Fb = Sb[:L]
Cb = Counts(Sb, L + 5)
ok(is_prim(Sb), "bad: S primitive")
ok(window_count(Sb, Fb) == 1, "bad: c(F)==1")
for name, pos, col in placements_b:
    W = ext(Sb, pos + L + 5)[pos:pos + L]
    ok(only_col_diffs(Fb, W) == [col], f"bad: {name} differs only at {col}")

Av_b = (795, 797)
Aw_bad = (798, 800)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, Ap, Aq, Ar, At, Au, Av_b, Aw_bad, A4b]
ok(covers(Av_b, vcol_b), "bad: Av covers vcol")
ok(not covers(Aw_bad, wcol_b), "bad: Aw_bad misses wcol")
ok(covers(A4b, a3b), "bad: A4b covers a3b")
ok(all(disjoint(B, Cc) for i, B in enumerate(fixed3) for Cc in fixed3[i + 1:]), "bad: fixed disjoint")
Dbad = admissible_positions(fixed3, 2, L)
ok(len(Dbad) >= 1, f"bad |D|={len(Dbad)}")
ok(not any(covers((d, d + 2), wcol_b) for d in Dbad), "bad: no admissible slider covers wcol_b")
w_match3 = unique3 = 0
for d in Dbad:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "bad slider in range")
    ok(all(disjoint(A, B) for B in fixed3), "bad slider disjoint")
    blocks = fixed3 + [A]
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
    Wx = ext(Sb, x_pos + L + 5)[x_pos:x_pos + L]
    ok(not anchor_agrees(Wg, blocks), "bad G excluded")
    ok(not anchor_agrees(Wh, blocks), "bad H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "bad J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "bad K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "bad M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "bad N6 excluded")
    ok(not anchor_agrees(Wp, blocks), "bad P7 excluded")
    ok(not anchor_agrees(Wq, blocks), "bad Q8 excluded")
    ok(not anchor_agrees(Wr, blocks), "bad R9 excluded")
    ok(not anchor_agrees(Wt, blocks), "bad T10 excluded")
    ok(not anchor_agrees(Wu, blocks), "bad U11 excluded")
    ok(not anchor_agrees(Wv, blocks), "bad V12 excluded")
    ok(anchor_agrees(Ww, blocks) == (not in_union(blocks, wcol_b)), "bad W13 equiv")
    ok(anchor_agrees(Wx, blocks) == (not in_union(blocks, xcol_b)), "bad X14 equiv")
    w_m = not in_union(blocks, wcol_b)
    if w_m:
        w_match3 += 1
    c = Cb.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique3 += 1
        ok(False, "bad unique but should not")
    else:
        ok(w_m, "bad non-unique but W13 does not match")

ok(w_match3 == len(Dbad), f"bad w_match={w_match3} total={len(Dbad)}")
ok(unique3 == 0, f"bad unique={unique3}")
print(f"[A/B/E/F] bad OK total={len(Dbad)} w_match={w_match3} unique={unique3}")

# --- grid check ---
def grid_check():
    for a in range(0, 20):
        for bcol in range(0, 20):
            if a == bcol:
                continue
            for d in range(-1, 21):
                A = (d, d + 2)
                in_a = (A[0] <= a < A[1])
                in_b = (A[0] <= bcol < A[1])
                a_matches = not in_a
                b_matches = not in_b
                both_excluded = in_a and in_b
                ok((not a_matches and not b_matches) == both_excluded, "grid equiv")
                if abs(a - bcol) >= 2:
                    ok(not both_excluded, "grid distance obstruction")


grid_check()
print("[G] symbolic grid check OK")

# --- links ---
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
    "o3-three-block-cert27-506.md",
    "o3-three-block-cert28-506.md",
    "o3-three-block-cert29-506.md",
    "o3-three-block-cert30-506.md",
    "o3-three-block-cert31-506.md",
    "o3-three-block-cert32-506.md",
    "o3-three-block-cert33-506.md",
    "o3-three-block-cert34-506.md",
]:
    ok(os.path.exists(os.path.join(base, rel)), f"missing link target {rel}")
print("[L] links OK")

print("OK")
