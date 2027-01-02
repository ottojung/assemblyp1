#!/usr/bin/env python3
"""Verifier for o3-three-block-cert21-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert21.py [--mutate]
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
                 p_col: int, p_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus SEVEN extra one-column near-copies."""
    L = 1000
    hlen = 11000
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
SEED = 50704
L = 1000
lam = L - 1
h = 11000
beta = 350
A1 = (99, 101)
A2 = (449, 451)
A4 = (799, 801)
a1, a2, a3 = 100, 450, 800

g, hcol, jcol, kcol, mcol, ncol, pcol = 500, 560, 620, 680, 740, 760, 780
g_pos, h_pos, j_pos, k_pos, m_pos, n_pos, p_pos = 1000, 2000, 3000, 4000, 5000, 9000, 10000

S, L2, h2, placements = make_witness(SEED, g, g_pos, hcol, h_pos, jcol, j_pos,
                                     kcol, k_pos, mcol, m_pos, ncol, n_pos, pcol, p_pos)
assert L2 == L and h2 == h
F = S[:L]
C = Counts(S, L + 5)

# Base structure checks
ok(is_prim(S), "S primitive")
ok(window_count(S, F) == 1, "c(F)==1")
ok(kS_of(h, L) == 41, "kS")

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


# --- O3GHJKMNP1: 9-block 1-slider obstruction ---
Ag = (499, 501)
Ah = (559, 561)
Aj = (619, 621)
Ak = (679, 681)
Am = (739, 741)
fixed1 = [A1, A2, Ag, Ah, Aj, Ak, Am, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol) and covers(Am, mcol),
   "O3GHJKMNP1: fixed cover g,hcol,jcol,kcol,mcol")
ok(not any(in_union(fixed1, c) for c in [ncol, pcol]), "O3GHJKMNP1: fixed miss ncol,pcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed1) for Cb in fixed1[i + 1:]), "O3GHJKMNP1: fixed disjoint")

D9 = list(range(741, 798))  # 741..797
ok(len(D9) == 57, f"O3GHJKMNP1 |D9|={len(D9)}")
ok(len(D9) <= L, "O3GHJKMNP1 |D9|<=L")
cover_n = cover_p = cover_both = unique = n_match = p_match = matched_n_or_p = 0
for d in D9:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNP1 slider in range")
    ok(all(disjoint(A, B) for B in fixed1), "O3GHJKMNP1 slider disjoint")
    blocks = fixed1 + [A]
    cn = covers(A, ncol)
    cp = covers(A, pcol)
    if cn:
        cover_n += 1
    if cp:
        cover_p += 1
    if cn and cp:
        cover_both += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    Wp = ext(S, p_pos + L + 5)[p_pos:p_pos + L]
    ok(anchor_agrees(Wg, blocks) == (not in_union(blocks, g)), "O3GHJKMNP1 G equiv")
    ok(anchor_agrees(Wh, blocks) == (not in_union(blocks, hcol)), "O3GHJKMNP1 H2 equiv")
    ok(anchor_agrees(Wj, blocks) == (not in_union(blocks, jcol)), "O3GHJKMNP1 J3 equiv")
    ok(anchor_agrees(Wk, blocks) == (not in_union(blocks, kcol)), "O3GHJKMNP1 K4 equiv")
    ok(anchor_agrees(Wm, blocks) == (not in_union(blocks, mcol)), "O3GHJKMNP1 M5 equiv")
    ok(anchor_agrees(Wn, blocks) == (not in_union(blocks, ncol)), "O3GHJKMNP1 N6 equiv")
    ok(anchor_agrees(Wp, blocks) == (not in_union(blocks, pcol)), "O3GHJKMNP1 P7 equiv")
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNP1 G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNP1 H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNP1 J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNP1 K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNP1 M5 excluded")
    n_m = not cn
    p_m = not cp
    if n_m:
        n_match += 1
    if p_m:
        p_match += 1
    if n_m or p_m:
        matched_n_or_p += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique += 1
        ok(not n_m and not p_m, "O3GHJKMNP1 unique but extra matches")
    else:
        ok(c >= 2, "O3GHJKMNP1 non-unique but c<2")
        ok(n_m or p_m, "O3GHJKMNP1 non-unique but neither N6 nor P7 matches")

ok(cover_n == 2, f"O3GHJKMNP1 cover_n={cover_n}")
ok(cover_p == 2, f"O3GHJKMNP1 cover_p={cover_p}")
ok(cover_both == 0, f"O3GHJKMNP1 cover_both={cover_both}")
ok(unique == 0, f"O3GHJKMNP1 unique={unique}")
ok(n_match == 55, f"O3GHJKMNP1 n_match={n_match}")
ok(p_match == 55, f"O3GHJKMNP1 p_match={p_match}")
ok(matched_n_or_p == 57, f"O3GHJKMNP1 matched_n_or_p={matched_n_or_p}")
ok(abs(ncol - pcol) >= 2, "O3GHJKMNP1 distance")
ok(9 * L + 9 * len(D9) <= 18 * L, "O3GHJKMNP1 accounting")
print(f"[A/B/E/F] O3GHJKMNP1 OK total={len(D9)} cover_n={cover_n} cover_p={cover_p} cover_both={cover_both} unique={unique} n_match={n_match} p_match={p_match}")

# --- O3GHJKMNP1R: 10-block resolution ---
An = (759, 761)
fixed2 = [A1, A2, Ag, Ah, Aj, Ak, Am, An, A4]
ok(covers(Ag, g) and covers(Ah, hcol) and covers(Aj, jcol) and covers(Ak, kcol) and covers(Am, mcol) and covers(An, ncol),
   "O3GHJKMNP1R: fixed cover")
ok(not in_union(fixed2, pcol), "O3GHJKMNP1R: fixed miss pcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed2) for Cb in fixed2[i + 1:]), "O3GHJKMNP1R: fixed disjoint")

D10 = list(range(761, 798))  # 761..797
ok(len(D10) == 37, f"O3GHJKMNP1R |D10|={len(D10)}")
ok(len(D10) <= L, "O3GHJKMNP1R |D10|<=L")
cover_p2 = unique2 = p_match2 = 0
for d in D10:
    A = (d, d + 2)
    ok(0 <= A[0] and A[1] <= L, "O3GHJKMNP1R slider in range")
    ok(all(disjoint(A, B) for B in fixed2), "O3GHJKMNP1R slider disjoint")
    blocks = fixed2 + [A]
    cp = covers(A, pcol)
    if cp:
        cover_p2 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    Wp = ext(S, p_pos + L + 5)[p_pos:p_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNP1R G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNP1R H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNP1R J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNP1R K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNP1R M5 excluded")
    ok(not anchor_agrees(Wn, blocks), "O3GHJKMNP1R N6 excluded")
    ok(anchor_agrees(Wp, blocks) == (not in_union(blocks, pcol)), "O3GHJKMNP1R P7 equiv")
    p_m = not cp
    if p_m:
        p_match2 += 1
    c = C.pat(pairs_for_blocks(blocks))
    if c == 1:
        unique2 += 1
        ok(not p_m, "O3GHJKMNP1R unique but P7 matches")
    else:
        ok(p_m, "O3GHJKMNP1R non-unique but P7 does not match")
        ok(c >= 2, "O3GHJKMNP1R non-unique but c<2")

ok(cover_p2 == 2, f"O3GHJKMNP1R cover_p={cover_p2}")
ok(unique2 == 2, f"O3GHJKMNP1R unique={unique2}")
ok(p_match2 == 35, f"O3GHJKMNP1R p_match={p_match2}")
ok(10 * L + 10 * len(D10) <= 20 * L, "O3GHJKMNP1R accounting")
print(f"[A/B/E/F] O3GHJKMNP1R OK total={len(D10)} cover_p={cover_p2} unique={unique2} p_match={p_match2}")

# --- O3GHJKMNP1B: bad sixth fixed block (misses ncol) ---
An_bad = (770, 772)
fixed3 = [A1, A2, Ag, Ah, Aj, Ak, Am, An_bad, A4]
ok(not covers(An_bad, ncol), "O3GHJKMNP1B: An_bad misses ncol")
ok(not covers(An_bad, pcol), "O3GHJKMNP1B: An_bad misses pcol")
ok(all(disjoint(B, Cb) for i, B in enumerate(fixed3) for Cb in fixed3[i + 1:]), "O3GHJKMNP1B: fixed disjoint")
D10b = list(range(772, 798))  # 772..797
ok(len(D10b) == 26, f"O3GHJKMNP1B |D10b|={len(D10b)}")
cover_p3 = unique3 = n_match3 = p_match3 = 0
for d in D10b:
    A = (d, d + 2)
    ok(all(disjoint(A, B) for B in fixed3), "O3GHJKMNP1B slider disjoint")
    blocks = fixed3 + [A]
    cp = covers(A, pcol)
    if cp:
        cover_p3 += 1
    Wg = ext(S, g_pos + L + 5)[g_pos:g_pos + L]
    Wh = ext(S, h_pos + L + 5)[h_pos:h_pos + L]
    Wj = ext(S, j_pos + L + 5)[j_pos:j_pos + L]
    Wk = ext(S, k_pos + L + 5)[k_pos:k_pos + L]
    Wm = ext(S, m_pos + L + 5)[m_pos:m_pos + L]
    Wn = ext(S, n_pos + L + 5)[n_pos:n_pos + L]
    Wp = ext(S, p_pos + L + 5)[p_pos:p_pos + L]
    ok(not anchor_agrees(Wg, blocks), "O3GHJKMNP1B G excluded")
    ok(not anchor_agrees(Wh, blocks), "O3GHJKMNP1B H2 excluded")
    ok(not anchor_agrees(Wj, blocks), "O3GHJKMNP1B J3 excluded")
    ok(not anchor_agrees(Wk, blocks), "O3GHJKMNP1B K4 excluded")
    ok(not anchor_agrees(Wm, blocks), "O3GHJKMNP1B M5 excluded")
    n_m = not in_union(blocks, ncol)
    p_m = not in_union(blocks, pcol)
    ok(n_m, "O3GHJKMNP1B N6 must match (ncol not covered)")
    ok(anchor_agrees(Wn, blocks) == n_m, "O3GHJKMNP1B N6 equiv")
    ok(anchor_agrees(Wp, blocks) == p_m, "O3GHJKMNP1B P7 equiv")
    if n_m:
        n_match3 += 1
    if p_m:
        p_match3 += 1
    c = C.pat(pairs_for_blocks(blocks))
    ok(c >= 2, "O3GHJKMNP1B should be non-unique")
    if c == 1:
        unique3 += 1

ok(n_match3 == 26, f"O3GHJKMNP1B n_match={n_match3}")
ok(cover_p3 == 2, f"O3GHJKMNP1B cover_p={cover_p3}")
ok(p_match3 == 24, f"O3GHJKMNP1B p_match={p_match3}")
ok(unique3 == 0, f"O3GHJKMNP1B unique={unique3}")
print(f"[A/B/E/F] O3GHJKMNP1B OK total={len(D10b)} n_match={n_match3} cover_p={cover_p3} p_match={p_match3} unique={unique3}")

# --- [G] symbolic grid: exclusion equivalence + distance obstruction ---
# For 1D slider A=[d,d+b), b>=1: covers x iff d <= x <= d+b-1.
# Two columns x<y are both covered iff exists d with d<=x and y<=d+b-1 and d in domain
# which requires y-x <= b-1, i.e. |y-x| < b. Contrapositive gives obstruction.
for b in [1, 2, 3, 5]:
    for x in range(0, 30):
        for y in range(x + 1, 40):
            can_cover_x = any((d <= x < d + b) for d in range(-5, 45))
            can_cover_y = any((d <= y < d + b) for d in range(-5, 45))
            can_cover_both = any((d <= x < d + b and d <= y < d + b) for d in range(-5, 45))
            # equivalence: covers iff inside interval
            for d in range(-5, 45):
                ok((d <= x < d + b) == (x in range(d, d + b)), "grid covers equiv")
            # distance obstruction
            if abs(x - y) >= b:
                ok(not can_cover_both, f"grid distance obstruction b={b} x={x} y={y}")
            # if both coverable individually in an unconstrained domain, close-enough means coverable together
            if abs(x - y) < b:
                # place d at y-b+1 or x
                d0 = y - b + 1
                ok(d0 <= x and y < d0 + b, "grid close cover exists")
                ok(can_cover_both, "grid close both")
print("[G] symbolic grid OK")

# --- [L] relative links resolve ---
base = os.path.join(os.path.dirname(__file__))
for name in [
    "o3-three-block-cert20-506.md",
    "o3-three-block-cert19-506.md",
    "o3-three-block-cert18-506.md",
    "o3-three-block-cert17-506.md",
    "o3-three-block-cert16-506.md",
    "o3-three-block-cert15-506.md",
    "o3-three-block-cert14-506.md",
    "o3-three-block-cert13-506.md",
    "o3-three-block-cert12-506.md",
    "o3-three-block-cert4-506.md",
    "o3-three-block-affordable-obstruction-506.md",
    "three-block-o3-506.md",
    "joint-input-linear-goal-506.md",
]:
    ok(os.path.exists(os.path.join(base, name)), f"link exists {name}")
print("[L] links OK")

print("OK")
