#!/usr/bin/env python3
"""Verifier for o3-three-block-cert13-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert13.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import os
import random
import sys

MUT = "--mutate" in sys.argv
LET = "ACGT"


def cyc(S: str, x: int, j: int) -> str:
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    return S[x:] + S[: j - (h - x)]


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


def make_witness() -> tuple[str, int, int, list[tuple[str, int, int]]]:
    L = 1000
    lam = L - 1
    h = 7000
    random.seed(50661)
    S = list(random.choices(LET, k=h))
    Z = S[0:L].copy()
    placements = [
        ("G4", 1500, 600),
        ("F1", 3000, 100),
        ("F2", 4500, 450),
        ("F3", 5800, 800),
    ]
    for _, pos, off in placements:
        assert pos + L <= h
        S[pos:pos + L] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), L, h, placements


def ok(label: str, cond: bool) -> bool:
    status = "OK" if cond else "FAIL"
    print(f"[{label}] {status}")
    return bool(cond)


def main() -> int:
    S, L, h, placements = make_witness()
    lam = L - 1
    F = S[0:lam]
    a1, a2, g4_col, a3 = 100, 450, 600, 800
    kS = kS_of(h, L)
    g4_anchor = 1500
    all_ok = True
    C = Counts(S, lam + 2)

    # [A] witness structure
    cF = window_count(S, F)
    prim = is_prim(S)
    diffs = {}
    for name, pos, off in placements:
        d = [i for i in range(lam) if S[(pos + i) % h] != F[i]]
        diffs[name] = d
    a_ok = (prim and cF == 1 and kS == 39 and L == 1000 and h == 7000
            and diffs["F1"] == [100] and diffs["F2"] == [450]
            and diffs["F3"] == [800] and diffs["G4"] == [600])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok("A witness O3G4: prim, c(F)=1, k_S=39, diffs 100/450/800/600", a_ok)

    # [B] 3-fixed-1-sliding 4-block family (Lemma-A shape).
    # Fixed: A1=[99,101) covers a1, A2=[449,451) covers a2, A4=[799,801) covers a3.
    # Sliding: A3(d)=[d,d+2), d in [451,797], covers g4 iff d in {599,600}.
    A1 = (99, 101)
    A2 = (449, 451)
    A4 = (799, 801)
    b3 = 2
    d_lo = A2[1]          # 451
    d_hi = A4[0] - b3     # 797
    M = d_hi - d_lo + 1
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    family_ok_geom = (covers_a1 and covers_a2 and covers_a3 and d_lo == 451
                      and d_hi == 797 and M == 347 and M <= L)
    if MUT:
        family_ok_geom = M > L
    all_ok &= ok("B 3-fixed-1-sliding family geometry: covers a1,a2,a3, M=347<=L", family_ok_geom)

    # [C] explicit certifying member d=599 (cert12 P*).
    d_star = 599
    Pstar = [(A1[0], A1[1]), (A2[0], A2[1]), (d_star, d_star + b3), (A4[0], A4[1])]
    disjoint = all(Pstar[i][1] <= Pstar[i + 1][0] for i in range(len(Pstar) - 1))
    in_range = all(0 <= s < e <= lam for s, e in Pstar)
    covers_g4 = d_star <= g4_col < d_star + b3
    pairs_star = [(s, F[s:e]) for s, e in Pstar]
    c_star = C.pat(pairs_star)
    # direct scan
    matches = []
    for y in range(h):
        good = True
        for s, e in Pstar:
            for i in range(s, e):
                if S[(y + i) % h] != F[i]:
                    good = False
                    break
            if not good:
                break
        if good:
            matches.append(y)
    c_ok = (disjoint and in_range and covers_g4 and c_star == 1 and matches == [0])
    if MUT:
        c_ok = c_star != 1
    all_ok &= ok("C explicit member d=599: covers g4, c(P*)=1 (certificate)", c_ok)

    # [D] control: member missing g4 is matched by G4 (fail-closed for that member).
    d_ctrl = 451
    Pctrl = [(A1[0], A1[1]), (A2[0], A2[1]), (d_ctrl, d_ctrl + b3), (A4[0], A4[1])]
    covers_g4_ctrl = d_ctrl <= g4_col < d_ctrl + b3
    pairs_ctrl = [(s, F[s:e]) for s, e in Pctrl]
    c_ctrl = C.pat(pairs_ctrl)
    g4_matches_ctrl = all(S[(g4_anchor + o) % h] == F[o] for s, e in Pctrl for o in range(s, e))
    d_ok = (not covers_g4_ctrl and c_ctrl >= 2 and g4_matches_ctrl)
    if MUT:
        d_ok = c_ctrl == 1
    all_ok &= ok("D control d=451 misses g4: c>=2 and G4 matches (fail-closed member)", d_ok)

    # [E] exhaustive over admissible sliding positions.
    total = 0
    cover_g4 = 0
    g4_matched_when_missing = 0
    unique = 0
    unique_covering = 0
    for d in range(d_lo, d_hi + 1):
        total += 1
        cov = (d <= g4_col < d + b3)
        if cov:
            cover_g4 += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (d, F[d:d + b3]), (A4[0], F[A4[0]:A4[1]])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov:
                unique_covering += 1
        if not cov:
            # G4 differs from F only at g4_col; if block does not cover g4_col, G4 matches.
            g4m = all(S[(g4_anchor + o) % h] == F[o] for o in range(d, d + b3))
            # also fixed blocks do not cover g4 and G4 agrees there
            if g4m:
                g4_matched_when_missing += 1
    e_ok = (total == M and cover_g4 == 2 and g4_matched_when_missing == (M - cover_g4)
            and unique >= 1 and unique_covering >= 1)
    if MUT:
        e_ok = g4_matched_when_missing != (M - cover_g4)
    all_ok &= ok(
        f"E exhaustive slide: total={total} cover_g4={cover_g4} g4_matched_when_missing={g4_matched_when_missing} unique={unique} unique_covering={unique_covering}",
        e_ok,
    )

    # [F] Lemma-A-style affordability arithmetic (3 fixed contiguous + 1 sliding, M<=L).
    # A family of M fixed-position 4-block patterns: per-read cost <= 4L + 4M <= 8L word ops
    # (4 prefix-sum passes over L positions each, 4*M lookups) and M <= L positions.
    # Sample/union: over <= 6H*L candidate patterns total (6H heads * L positions) the
    # Bernstein union event has failure <= 2^-12 at m_2 = B(k,e_2,8192*H*L^2) (same shape
    # as Lemma A with pattern count 6H*L <= 6H*L^2).
    H = h
    patterns_total = 6 * H * L  # <= 6HL
    ops_per_read = 4 * L + 4 * M
    f_ok = (M <= L and patterns_total == 42_000_000 and ops_per_read <= 8 * L
            and kS == 39)
    if MUT:
        f_ok = M > 2 * L
    all_ok &= ok("F Lemma-A-shape accounting: M<=L, 4L+4M<=8L, <=6HL patterns", f_ok)

    # [L] relative links resolve
    base = os.path.dirname(__file__)
    docs = [
        "o3-three-block-cert13-506.md",
        "o3-three-block-cert12-506.md",
        "o3-three-block-cert4-506.md",
        "o3-three-block-affordable-obstruction-506.md",
        "three-block-o3-506.md",
        "joint-input-linear-goal-506.md",
    ]
    missing = [d for d in docs if not os.path.exists(os.path.join(base, d))]
    # cert13 will be created; only check existing ones for now in-run except self
    missing_existing = [d for d in docs if d != "o3-three-block-cert13-506.md"
                        and not os.path.exists(os.path.join(base, d))]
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
