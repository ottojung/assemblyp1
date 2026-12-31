#!/usr/bin/env python3
"""Verifier for o3-lart-grid-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_lart_grid.py [--mutate]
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


class Counts:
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

    def pat_count(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()


def make_o3(cols: tuple[int, int, int] = (100, 450, 800)) -> tuple[str, int]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    for (pos, off) in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000


def da_patterns(F: str, b1: int, b2: int, b3: int) -> list[list[tuple[int, str]]]:
    lam = len(F)
    out = []
    for d in range(b1 + b2, lam - b3 + 1):
        out.append([
            (0, F[0:b1]),
            (d - b2, F[d - b2:d]),
            (lam - b3, F[lam - b3:lam]),
        ])
    return out


def lart_patterns(F: str, b1: int, b2: int, b3: int, g: int) -> list[tuple[int, list[tuple[int, str]]]]:
    lam = len(F)
    out = []
    for d in range(b1 + b2, lam - g + 1):
        out.append((d, [
            (0, F[0:b1]),
            (d - b2, F[d - b2:d]),
            (d + g - b3, F[d + g - b3:d + g]),
        ]))
    return out


def covers(blocks: list[tuple[int, int]], c: int) -> bool:
    return any(s <= c < s + bl for s, bl in blocks)


def I_interval(a2: int, a3: int, b1: int, b2: int, b3: int, g: int, lam: int) -> list[int]:
    lo = max(a2 + 1, a3 + 1 - g, b1 + b2)
    hi = min(a2 + b2, a3 + b3 - g, lam - g)
    return list(range(lo, hi + 1))


def feasible(g: int, b1: int, b2: int, b3: int, lam: int) -> bool:
    return b3 <= g <= lam - b3 - (b1 + b2)


def grid(g0: int, m: int, b1: int, b2: int, b3: int) -> list[int]:
    s = b2 + b3 - 1
    return [g0 + j * s for j in range(m)]


def check_A() -> None:
    # Lemma 1(c)-(d): arithmetic tail-distance window and contiguous-grid coverage.
    cases = [
        # (a1,a2,a3,b1,b2,b3,lam,g0,m)
        (5, 450, 800, 13, 13, 13, 999, 100, 11),
        (5, 450, 520, 13, 13, 13, 999, 58, 3),
        (2, 100, 300, 5, 10, 7, 999, 180, 4),
        (1, 200, 700, 5, 10, 7, 999, 480, 5),
        (3, 300, 900, 4, 8, 9, 1200, 580, 6),
    ]
    for (a1, a2, a3, b1, b2, b3, lam, g0, m) in cases:
        assert a1 < b1
        D32 = a3 - a2
        s = b2 + b3 - 1
        G = grid(g0, m, b1, b2, b3)
        assert all(feasible(g, b1, b2, b3, lam) for g in G)
        # (c) per-gap arithmetic window
        for g in G:
            arith = (D32 - b2 + 1 <= g <= D32 + b3 - 1)
            eq = (g - b3 + 1 <= D32 <= g + b2 - 1)
            assert arith == eq
            arith_interval = list(range(max(a2 + 1, a3 + 1 - g), min(a2 + b2, a3 + b3 - g) + 1))
            assert (len(arith_interval) > 0) == arith
            # interior condition => I(g) nonempty when arith holds
            if a2 >= b1 + b2 - 1 and a3 + b3 <= lam and arith:
                I = I_interval(a2, a3, b1, b2, b3, g, lam)
                assert len(I) > 0
        # (d) contiguous coverage interval is exact
        J_lo = g0 - b3 + 1
        J_hi = g0 - b3 + 1 + m * s - 1
        covered = set()
        for g in G:
            lo = g - b3 + 1
            hi = g + b2 - 1
            assert hi - lo + 1 == s
            covered.update(range(lo, hi + 1))
        assert covered == set(range(J_lo, J_hi + 1))
        assert len(covered) == m * s
        # per-gap windows are adjacent/disjoint in order
        for j in range(m - 1):
            g = G[j]
            g2 = G[j + 1]
            assert g2 == g + s
            assert (g + b2 - 1) + 1 == (g2 - b3 + 1)
        # grid certificate/obstruction form matches per-gap I(g)
        grid_cert = any(len(I_interval(a2, a3, b1, b2, b3, g, lam)) > 0 for g in G)
        covered_by_arith = (D32 in covered)
        # with interior condition, these coincide
        if a2 >= b1 + b2 - 1 and a3 + b3 <= lam:
            ok = (grid_cert == covered_by_arith)
        else:
            ok = (grid_cert <= covered_by_arith)  # cert => arith; converse needs interior
        # obstruction pigeonhole: any gap covers at most s values
        for g in G:
            covg = set(range(g - b3 + 1, g + b2 - 1 + 1))
            assert len(covg) == s
        ok = ok and True
        if MUT:
            ok = not ok
        if not ok:
            raise SystemExit(f"A: grid arithmetic failed for D32={D32} G={G[:2]}...")


def check_A_pigeonhole() -> None:
    # Explicit pigeonhole obstruction (Lemma 1(d) second part)
    b1, b2, b3 = 13, 13, 13
    s = b2 + b3 - 1
    lam = 999
    # feasible interior D32 range sample
    U, D = 50, 900
    # a deliberately too-small grid
    G = grid(100, 5, b1, b2, b3)  # covers 125 values
    assert all(feasible(g, b1, b2, b3, lam) for g in G)
    covered = set()
    for g in G:
        covered.update(range(g - b3 + 1, g + b2 - 1 + 1))
    assert len(covered) <= len(G) * s
    uncovered = [x for x in range(U, D + 1) if x not in covered]
    ok = (D - U + 1 > len(G) * s) and len(uncovered) > 0
    # a specific uncovered value is really uncovered arithmetically
    x = uncovered[0]
    ok = ok and all(not (g - b3 + 1 <= x <= g + b2 - 1) for g in G)
    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("A_pigeonhole: obstruction failed")


def check_B() -> None:
    # Constructed witnesses: fixed-gap obstruction but grid extension, and grid obstruction.
    b1, b2, b3 = 13, 13, 13
    s = b2 + b3 - 1
    assert s == 25

    # Witness 1: D32=350, certified by g=350 but not by g=100; grid G_11(100) certifies.
    S, L = make_o3((5, 450, 800))
    h = len(S)
    lam = L - 1
    F = S[:lam]
    cols = (5, 450, 800)
    D32 = cols[2] - cols[1]
    assert D32 == 350
    assert h == 7000 and L == 1000 and is_prim(S)
    C = Counts(S, 1205)
    assert C.pat_count([(0, F)]) == 1
    for off, col in ((2000, 5), (3500, 450), (5000, 800)):
        Gc = cyc(S, off, lam)
        assert Gc != F and [i for i in range(lam) if F[i] != Gc[i]] == [col]
    assert cols[0] < b1  # left-captured
    assert cols[2] < lam - b3  # right-avoiding
    assert cols[1] >= b1 + b2 - 1 and cols[2] + b3 <= lam

    # single gap g=100 obstructed
    g_bad = 100
    I_bad = I_interval(cols[1], cols[2], b1, b2, b3, g_bad, lam)
    bad_counts = [C.pat_count(p) for _, p in lart_patterns(F, b1, b2, b3, g_bad)]
    ok = (len(I_bad) == 0) and len(bad_counts) > 0 and min(bad_counts) >= 2

    # grid G_2(100) = {100,125} still obstructed (covers up to 137)
    G2 = grid(100, 2, b1, b2, b3)
    assert G2 == [100, 125]
    cov2 = set()
    for g in G2:
        cov2.update(range(g - b3 + 1, g + b2 - 1 + 1))
    assert D32 not in cov2
    G2_counts = []
    for g in G2:
        for _, p in lart_patterns(F, b1, b2, b3, g):
            G2_counts.append(C.pat_count(p))
    ok = ok and len(G2_counts) > 0 and min(G2_counts) >= 2

    # grid G_11(100) covers up to 362 and certifies D32=350
    G11 = grid(100, 11, b1, b2, b3)
    assert G11[-1] == 350
    cov11 = set()
    for g in G11:
        cov11.update(range(g - b3 + 1, g + b2 - 1 + 1))
    assert D32 in cov11
    certs = []
    for g in G11:
        I = I_interval(cols[1], cols[2], b1, b2, b3, g, lam)
        for d, p in lart_patterns(F, b1, b2, b3, g):
            c = C.pat_count(p)
            if c == 1:
                assert d in I
                blocks = [(0, b1), (d - b2, b2), (d + g - b3, b3)]
                assert all(covers(blocks, col) for col in cols)
                certs.append((g, d))
    ok = ok and len(certs) >= 1
    # the certifying gap is the one whose window contains D32
    ok = ok and any(g - b3 + 1 <= D32 <= g + b2 - 1 for g, _ in certs)

    # Witness 2: D32=70, incompatible with g=100 but certified by g=70 / G_1(70)
    S2, L2 = make_o3((5, 450, 520))
    lam2 = L2 - 1
    F2 = S2[:lam2]
    cols2 = (5, 450, 520)
    D32_2 = 70
    C2 = Counts(S2, 1205)
    assert C2.pat_count([(0, F2)]) == 1
    assert cols2[0] < b1 and cols2[2] < lam2 - b3
    I100 = I_interval(cols2[1], cols2[2], b1, b2, b3, 100, lam2)
    counts100 = [C2.pat_count(p) for _, p in lart_patterns(F2, b1, b2, b3, 100)]
    ok = ok and len(I100) == 0 and min(counts100) >= 2
    I70 = I_interval(cols2[1], cols2[2], b1, b2, b3, 70, lam2)
    assert len(I70) > 0
    certs2 = [(d, C2.pat_count(p)) for d, p in lart_patterns(F2, b1, b2, b3, 70) if C2.pat_count(p) == 1]
    ok = ok and len(certs2) >= 1

    # Grid obstruction outside covered interval: D32=70 not in G_2(100)=[88,137]
    G2b = grid(100, 2, b1, b2, b3)
    cov2b = set()
    for g in G2b:
        cov2b.update(range(g - b3 + 1, g + b2 - 1 + 1))
    assert D32_2 not in cov2b
    outside_counts = []
    for g in G2b:
        for _, p in lart_patterns(F2, b1, b2, b3, g):
            outside_counts.append(C2.pat_count(p))
    ok = ok and min(outside_counts) >= 2

    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("B: witness/grid checks failed")


def check_C() -> None:
    # Original O3 is not left-captured (sanity)
    S, L = make_o3((100, 450, 800))
    lam = L - 1
    F = S[:lam]
    cols = (100, 450, 800)
    b1, b2, b3 = 13, 13, 13
    C = Counts(S, 1205)
    assert C.pat_count([(0, F)]) == 1
    left_captured = cols[0] < b1
    right_captured = cols[2] >= lam - b3
    ok = (not left_captured) and (not right_captured)
    ok = ok and (not covers([(0, b1)], cols[0]))
    da = da_patterns(F, b1, b2, b3)
    da_counts = [C.pat_count(p) for p in da]
    ok = ok and len(da) > 0 and min(da_counts) >= 2
    if MUT:
        ok = not ok
    if not ok:
        raise SystemExit("C: original O3 sanity failed")


def check_D() -> None:
    root = os.path.dirname(__file__)
    # o3-one-end-lart-506.md and o3-da-end-extremes-extension-506.md are
    # merged-packet context (commits 87580f437, 79fe676e4) not present in this
    # worktree; the note references them by name.
    for name in [
        'o3-lart-grid-506.md',
        'verify_506_o3_lart_grid.py',
        'three-block-o3-506.md',
        'o3-variant-column-coverage-constraint-506.md',
        'o3-three-block-affordable-obstruction-506.md',
    ]:
        ok = os.path.exists(os.path.join(root, name))
        if MUT:
            ok = not ok
        if not ok:
            raise SystemExit(f"D: missing {name}")


def main() -> None:
    check_A()
    check_A_pigeonhole()
    check_B()
    check_C()
    check_D()
    if MUT:
        raise SystemExit("MUTATION: checks unexpectedly passed")
    print("OK")


if __name__ == "__main__":
    main()
