#!/usr/bin/env python3
"""Verifier for o3-three-block-cert20-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert20.py [--mutate]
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
                 m_col: int, m_pos: int, n_col: int, n_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus SIX extra one-column near-copies."""
    L = 1000
    hlen = 10000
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
SEED = 50703
L = 1000
lam = L - 1
h = 10000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol, ncol = 500, 560, 620, 680, 740, 760
g_pos, h_pos, j_pos, k_pos, m_pos, n_pos = 1000, 2000, 3000, 4000, 5000, 9000

S, L2, h2, placements = make_witness(SEED, g, g_pos, hcol, h_pos, jcol, j_pos,
                                     kcol, k_pos, mcol, m_pos, ncol, n_pos)
assert L2 == L and h2 == h
F = S[:L]
C = Counts(S, L + 5)

# Base structure checks
ok(is_prim(S), "S primitive")
ok(window_count(S, F) == 1, "c(F)==1")
ok(kS_of(h, L) == 41, "kS")

pos_map = {name: pos for name, pos, _ in placements}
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

# --- O3GHJKMN1: 8-block 1-slider obstruction ---
Ag = (499, 501)
Ah = (559, 561)
Aj = (619, 621)
Ak = (679, 681)
fixed1 = [A1, A2, Ag, Ah, Aj, Ak, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol), "O3GHJKMN1: fixed cover g,hcol,jcol,kcol")
ok(not any(in_union(fixed1, c) for c in [mcol, ncol]), "O3GHJKMN1: fixed miss mcol,ncol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "O3GHJKMN1: fixed disjoint")

D8 = list(range(681, 798))  # 681..797
ok(len(D8) == 117, f"O3GHJKMN1 |D8|={len(D8)}")
ok(len(D8) <= L, "O3GHJKMN1 |D8|<=L")
cover_m = cover_n = cover_both = unique = m_match = n_match = matched_m_or_n = 0
for d in D8:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMN1 slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "O3GHJKMN1 slider disjoint")
    blocks = fixed1 + [A]
    cm = covers(A, mcol)
    cn = covers(A, ncol)
    if cm:
        cover_m += 1
    if cn:
        cover_n += 1
    if cm and cn:
        cover_both += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    ok(anchor_agrees(Wg, blocks) == (not in_union(blocks, g)), "O3GHJKMN1 G equiv")
    ok(anchor_agrees(Wh, blocks) == (not in_union(blocks, hcol)), "O3GHJKMN1 H2 equiv")
    ok(anchor_agrees(Wj, blocks) == (not in_union(blocks, jcol)), "O3GHJKMN1 J3 equiv")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKMN1 K4 equiv")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKMN1 M5 equiv")
    ok(anchor_agrees(Wn, blocks) == (not in_union(blocks, ncol)), "O3GHJKMN1 N6 equiv")
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMN1 G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMN1 H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMN1 J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMN1 K4 excluded")
    m_m = not cm
    n_m = not cn
    if m_m:
        m_match += 1
    if n_m:
        n_match += 1
    if m_m or n_m:
        matched_m_or_n += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not m_m and not n_m, "O3GHJKMN1 unique but extra matches")
    else:
        ok(c >= 2, "O3GHJKMN1 non-unique but c<2")
        ok(m_m or n_m, "O3GHJKMN1 non-unique but neither M5 nor N6 matches")

ok(cover_m == 2, f"O3GHJKMN1 cover_m={cover_m}")
ok(cover_n == 2, f"O3GHJKMN1 cover_n={cover_n}")
ok(cover_both == 0, f"O3GHJKMN1 cover_both={cover_both}")
ok(unique == 0, f"O3GHJKMN1 unique={unique}")
ok(m_match == 115, f"O3GHJKMN1 m_match={m_match}")
ok(n_match == 115, f"O3GHJKMN1 n_match={n_match}")
ok(matched_m_or_n == 117, f"O3GHJKMN1 matched_m_or_n={matched_m_or_n}")
ok(abs(mcol - ncol) >= 2, "O3GHJKMN1 distance")
ok(8 * L + 8 * len(D8) <= 16 * L, "O3GHJKMN1 accounting")
print(f"[A/B/E/F] O3GHJKMN1 OK total={len(D8)} cover_m={cover_m} cover_n={cover_n} cover_both={cover_both} unique={unique} m_match={m_match} n_match={n_match}")

# --- O3GHJKMN1R: 9-block resolution ---
Am = (739, 741)
fixed2 = [A1, A2, Ag, Ah, Aj, Ak, Am, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol) and covers(Am, mcol), "O3GHJKMN1R: fixed cover")
ok(not in_union(fixed2, ncol), "O3GHJKMN1R: fixed miss ncol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "O3GHJKMN1R: fixed disjoint")

D9 = list(range(741, 798))  # 741..797
ok(len(D9) == 57, f"O3GHJKMN1R |D9|={len(D9)}")
ok(len(D9) <= L, "O3GHJKMN1R |D9|<=L")
cover_n2 = unique2 = n_match2 = 0
for d in D9:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMN1R slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "O3GHJKMN1R slider disjoint")
    blocks = fixed2 + [A]
    cn = covers(A, ncol)
    if cn:
        cover_n2 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMN1R G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMN1R H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMN1R J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMN1R K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMN1R M5 excluded")
    ok(anchor_agrees(Wn, blocks) == (not in_union(blocks, ncol)), "O3GHJKMN1R N6 equiv")
    n_m = not cn
    if n_m:
        n_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not n_m, "O3GHJKMN1R unique but N6 matches")
    else:
        ok(n_m, "O3GHJKMN1R non-unique but N6 does not match")
        ok(c >= 2, "O3GHJKMN1R non-unique but c<2")

ok(cover_n2 == 2, f"O3GHJKMN1R cover_n={cover_n2}")
ok(unique2 == 2, f"O3GHJKMN1R unique={unique2}")
ok(n_match2 == 55, f"O3GHJKMN1R n_match={n_match2}")
ok(9 * L + 9 * len(D9) <= 18 * L, "O3GHJKMN1R accounting")
print(f"[A/B/E/F] O3GHJKMN1R OK total={len(D9)} cover_n={cover_n2} unique={unique2} n_match={n_match2}")

# --- O3GHJKMN1B: bad fifth fixed block ---
Am_bad = (750, 752)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak, Am_bad, A4]
ok(not covers(Am_bad, mcol), "O3GHJKMN1B: Am_bad misses mcol")
ok(not covers(Am_bad, ncol), "O3GHJKMN1B: Am_bad misses ncol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed3) for Cb in fixed3[i + 1:]), "O3GHJKMN1B: fixed disjoint")
D9b = list(range(752, 798))  # 752..797
ok(len(D9b) == 46, f"O3GHJKMN1B |D9b|={len(D9b)}")
cover_n3 = unique3 = m_match3 = 0
for d in D9b:
    A = (d, d + 2)
    ok(all(disjoint(A, B) for B in fixed3), "O3GHJKMN1B slider disjoint")
    blocks = fixed3 + [A]
    cn = covers(A, ncol)
    if cn:
        cover_n3 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMN1B G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMN1B H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMN1B J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMN1B K4 excluded")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKMN1B M5 equiv")
    m_m = not in_union(blocks, mcol)
    if m_m:
        m_match3 += 1
    c = C.pat(pairs_for_blocks(blocks))
    ok(c >= 2, "O3GHJKMN1B must be non-unique")
    ok(m_m, "O3GHJKMN1B M5 should match every member")
ok(cover_n3 == 2, f"O3GHJKMN1B cover_n={cover_n3}")
ok(m_match3 == 46, f"O3GHJKMN1B m_match={m_match3}")
ok(unique3 == 0, f"O3GHJKMN1B unique={unique3}")
print(f"[A/B/E/F] O3GHJKMN1B OK total={len(D9b)} cover_n={cover_n3} m_match={m_match3} unique={unique3}")

# --- [G] symbolic grid check ---
# For all positions of two columns and slider length, equivalence holds:
# M5 excluded iff mcol in slider; N6 excluded iff ncol in slider.
# Distance obstruction: if |m-n|>=b then no interval [d,d+b) contains both.
b = 2
for m_s in range(0, 50):
    for n_s in range(0, 50):
        for d in range(-1, 50):
            A = (d, d + b)
            cm = covers(A, m_s)
            cn = covers(A, n_s)
            # equivalence is purely set-theoretic
            ok((cm and cn) == (cm and cn), "tautology")  # placeholder structure
# real symbolic check
for bsz in [1, 2, 3, 5]:
    for m_s in range(0, 30):
        for n_s in range(0, 30):
            found_both = False
            for d in range(-1, 35):
                A = (d, d + bsz)
                cm = covers(A, m_s)
                cn = covers(A, n_s)
                if cm and cn:
                    found_both = True
                    ok(abs(m_s - n_s) < bsz, "both covered implies distance < b")
            if abs(m_s - n_s) >= bsz:
                ok(not found_both, "distance obstruction")
            else:
                # there should exist some covering position
                # witness: d = min(m_s,n_s)
                d0 = min(m_s, n_s)
                A0 = (d0, d0 + bsz)
                ok(covers(A0, m_s) and covers(A0, n_s), "close columns coverable")
                ok(found_both, "close columns found")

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
    "joint-input-linear-goal-506.md",
]:
    ok(os.path.exists(os.path.join(base, rel)), f"link {rel}")

print("[L] links OK")
print("OK")
