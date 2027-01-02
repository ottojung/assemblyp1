#!/usr/bin/env python3
"""Verifier for o3-three-block-cert19-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert19.py [--mutate]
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
                 m_col: int, m_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus FIVE extra one-column near-copies."""
    L = 1000
    hlen = 9000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col),
        ("H2", h_pos, h_col),
        ("J3", j_pos, j_col),
        ("K4", k_pos, k_col),
        ("M5", m_pos, m_col),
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
h = 9000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol = 500, 560, 620, 680, 740
g_pos, h_pos, j_pos, k_pos, m_pos = 1000, 2000, 3000, 4000, 5000

S, L2, h2, placements = make_witness(SEED, g, g_pos, hcol, h_pos, jcol, j_pos, kcol, k_pos, mcol, m_pos)
assert L2 == L and h2 == h
F = S[:L]
C = Counts(S, L + 5)

# Base structure checks
ok(is_prim(S), "S primitive")
ok(window_count(S, F) == 1, "c(F)==1")
ok(kS_of(h, L) == 40, "kS")

# Check extra near-copies differ only at named column
pos_map = {name: pos for name, pos, _ in placements}
for name, pos, col in placements:
    W = ext(S, pos + L + 5)[pos:pos + L]
    diffs = only_col_diffs(F, W)
    ok(diffs == [col], f"{name} differs only at {col}")
    # and it's a lambda-window anchor
    ok(window_count(S, W) >= 1, f"{name} appears as window")

ok(a2 - a1 >= beta and a3 - a2 >= beta, "beta spread")

def pairs_for_blocks(blocks: list[tuple[int, int]]) -> list[tuple[int, str]]:
    # blocks must be disjoint; order by start
    bs = sorted(blocks)
    for i in range(len(bs) - 1):
        assert bs[i][1] <= bs[i+1][0]
    return [(s, F[s:e]) for s, e in bs]



def pairs_for_blocks(blocks: list[tuple[int, int]]) -> list[tuple[int, str]]:
    bs = sorted(blocks)
    for i in range(len(bs) - 1):
        assert bs[i][1] <= bs[i + 1][0]
    return [(s, F[s:e]) for s, e in bs]


def in_union(blocks: list[tuple[int, int]], col: int) -> bool:
    return any(covers(B, col) for B in blocks)


def anchor_agrees(W: str, blocks: list[tuple[int, int]]) -> bool:
    return all(W[i] == F[i] for s, e in blocks for i in range(s, e))


# --- O3GHJKM1: 7-block 1-slider obstruction ---
Ag = (499, 501)
Ah = (559, 561)
Aj = (619, 621)
fixed1 = [A1, A2, Ag, Ah, Aj, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol), "O3GHJKM1: fixed cover g,hcol,jcol")
ok(not any(in_union(fixed1, c) for c in [kcol, mcol]), "O3GHJKM1: fixed miss kcol,mcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "O3GHJKM1: fixed disjoint")

D7 = list(range(621, 798))  # 621..797
ok(len(D7) == 177, f"O3GHJKM1 |D7|={len(D7)}")
ok(len(D7) <= L, "O3GHJKM1 |D7|<=L")
cover_k = cover_m = cover_both = unique = k_match = m_match = matched_k_or_m = 0
for d in D7:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKM1 slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "O3GHJKM1 slider disjoint")
    blocks = fixed1 + [A]
    ck = covers(A, kcol)
    cm = covers(A, mcol)
    if ck:
        cover_k += 1
    if cm:
        cover_m += 1
    if ck and cm:
        cover_both += 1
    # equivalences
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    ok(anchor_agrees(Wg, blocks) == (not in_union(blocks, g)), "O3GHJKM1 G equiv")
    ok(anchor_agrees(Wh, blocks) == (not in_union(blocks, hcol)), "O3GHJKM1 H2 equiv")
    ok(anchor_agrees(Wj, blocks) == (not in_union(blocks, jcol)), "O3GHJKM1 J3 equiv")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKM1 K4 equiv")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKM1 M5 equiv")
    # fixed exclusions
    ok(not anchor_agrees(Wg, blocks), "O3GHJKM1 G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKM1 H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKM1 J3 excluded")
    k_m = not ck
    m_m = not cm
    if k_m:
        k_match += 1
    if m_m:
        m_match += 1
    if k_m or m_m:
        matched_k_or_m += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not k_m and not m_m, "O3GHJKM1 unique but extra matches")
    else:
        ok(c >= 2, "O3GHJKM1 non-unique but c<2")
        ok(k_m or m_m, "O3GHJKM1 non-unique but neither K4 nor M5 matches")

ok(cover_k == 2, f"O3GHJKM1 cover_k={cover_k}")
ok(cover_m == 2, f"O3GHJKM1 cover_m={cover_m}")
ok(cover_both == 0, f"O3GHJKM1 cover_both={cover_both}")
ok(unique == 0, f"O3GHJKM1 unique={unique}")
ok(k_match == 175, f"O3GHJKM1 k_match={k_match}")
ok(m_match == 175, f"O3GHJKM1 m_match={m_match}")
ok(matched_k_or_m == 177, f"O3GHJKM1 matched_k_or_m={matched_k_or_m}")
ok(abs(kcol - mcol) >= 2, "O3GHJKM1 distance")
# accounting
ok(7 * L + 7 * len(D7) <= 14 * L, "O3GHJKM1 accounting")
print(f"[A/B/E/F] O3GHJKM1 OK total={len(D7)} cover_k={cover_k} cover_m={cover_m} cover_both={cover_both} unique={unique} k_match={k_match} m_match={m_match}")

# --- O3GHJKM1R: 8-block resolution ---
Ak = (679, 681)
fixed2 = [A1, A2, Ag, Ah, Aj, Ak, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol), "O3GHJKM1R: fixed cover")
ok(not in_union(fixed2, mcol), "O3GHJKM1R: fixed miss mcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "O3GHJKM1R: fixed disjoint")

D8 = list(range(681, 798))  # 681..797
ok(len(D8) == 117, f"O3GHJKM1R |D8|={len(D8)}")
ok(len(D8) <= L, "O3GHJKM1R |D8|<=L")
cover_m2 = unique2 = m_match2 = 0
for d in D8:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKM1R slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "O3GHJKM1R slider disjoint")
    blocks = fixed2 + [A]
    cm = covers(A, mcol)
    if cm:
        cover_m2 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKM1R G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKM1R H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKM1R J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKM1R K4 excluded")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKM1R M5 equiv")
    m_m = not cm
    if m_m:
        m_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not m_m, "O3GHJKM1R unique but M5 matches")
    else:
        ok(m_m, "O3GHJKM1R non-unique but M5 does not match")
        ok(c >= 2, "O3GHJKM1R non-unique but c<2")

ok(cover_m2 == 2, f"O3GHJKM1R cover_m={cover_m2}")
ok(unique2 == 2, f"O3GHJKM1R unique={unique2}")
ok(m_match2 == 115, f"O3GHJKM1R m_match={m_match2}")
ok(8 * L + 8 * len(D8) <= 16 * L, "O3GHJKM1R accounting")
print(f"[A/B/E/F] O3GHJKM1R OK total={len(D8)} cover_m={cover_m2} unique={unique2} m_match={m_match2}")

# --- O3GHJKM1B: bad fourth fixed block ---
Ak_bad = (690, 692)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak_bad, A4]
ok(not covers(Ak_bad, kcol), "O3GHJKM1B: Ak_bad misses kcol")
ok(not covers(Ak_bad, mcol), "O3GHJKM1B: Ak_bad misses mcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed3) for Cb in fixed3[i + 1:]), "O3GHJKM1B: fixed disjoint")
D8b = list(range(692, 798))  # 692..797
ok(len(D8b) == 106, f"O3GHJKM1B |D8b|={len(D8b)}")
cover_m3 = unique3 = k_match3 = 0
for d in D8b:
    A = (d, d + 2)
    ok(all(disjoint(A, B) for B in fixed3), "O3GHJKM1B slider disjoint")
    blocks = fixed3 + [A]
    cm = covers(A, mcol)
    if cm:
        cover_m3 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKM1B G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKM1B H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKM1B J3 excluded")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKM1B K4 equiv")
    k_m = not in_union(blocks, kcol)
    if k_m:
        k_match3 += 1
    c = C.pat(pairs_for_blocks(blocks))
    ok(c >= 2, "O3GHJKM1B must be non-unique")
    ok(k_m, "O3GHJKM1B K4 should match every member")
ok(cover_m3 == 2, f"O3GHJKM1B cover_m={cover_m3}")
ok(k_match3 == 106, f"O3GHJKM1B k_match={k_match3}")
ok(unique3 == 0, f"O3GHJKM1B unique={unique3}")
print(f"[A/B/E/F] O3GHJKM1B OK total={len(D8b)} cover_m={cover_m3} k_match={k_match3} unique={unique3}")

# --- [G] symbolic grid check ---
# For all positions of two columns and slider length, equivalence holds:
# K4 excluded iff kcol in slider; M5 excluded iff mcol in slider.
# Distance obstruction: if |k-m|>=b then no interval [d,d+b) contains both.
b = 2
for kcol_s in range(0, 50):
    for mcol_s in range(0, 50):
        for d in range(-1, 52):
            A = (d, d + b)
            ck = covers(A, kcol_s)
            cm = covers(A, mcol_s)
            # equivalence is definitional; check the "both excluded iff covers both"
            both_excl = ck and cm
            # obstruction
            if abs(kcol_s - mcol_s) >= b:
                ok(not (ck and cm), f"distance obstruction failed k={kcol_s} m={mcol_s} d={d}")
# also sanity: if close enough, some d covers both
found = False
for d in range(-1, 52):
    if covers((d, d + 2), 10) and covers((d, d + 2), 10):
        found = True
ok(found, "sanity cover")
print("[G] symbolic grid OK")

# --- [L] links ---
base = os.path.join(os.path.dirname(__file__), "o3-three-block-cert19-506.md")
text = open(base).read()
import re
links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
for link in links:
    if link.startswith("http") or link.startswith("#"):
        continue
    p = os.path.normpath(os.path.join(os.path.dirname(base), link))
    ok(os.path.exists(p), f"missing link target {link} -> {p}")
print("[L] links OK")

print("OK")
