#!/usr/bin/env python3
"""Verifier for o3-da-end-extremes-extension-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_da_end_extremes_extension.py [--mutate]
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


def covers_column(blocks: list[tuple[int, int]], c: int) -> bool:
    return any(s <= c < s + bl for s, bl in blocks)


def uncovered(cols: list[int], blocks: list[tuple[int, int]]) -> list[int]:
    return [c for c in cols if not covers_column(blocks, c)]


def end_capture(a1: int, a3: int, b1: int, b3: int, lam: int) -> tuple[bool, bool]:
    return (a1 < b1, a3 >= lam - b3)


def all_splits(k: int):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            yield b1, b2, b3


def ok_a() -> None:
    # Lemma 1 algebraic/combinatorial dichotomy on constructed O3-type windows.
    rng = random.Random(50677)
    for cols, lam in [((5, 450, 990), 999), ((100, 450, 800), 999), ((10, 300, 700), 999), ((30, 500, 980), 999)]:
        a1, a2, a3 = cols
        beta = min(a2 - a1, a3 - a2)
        F = "".join(rng.choice(LET) for _ in range(lam))  # abstract window string
        for b1, b2, b3 in all_splits(39):
            k = b1 + b2 + b3
            if k > beta:
                continue
            left, right = end_capture(a1, a3, b1, b3, lam)
            for d in range(b1 + b2, lam - b3 + 1):
                blocks = [(0, b1), (d - b2, b2), (lam - b3, b3)]
                miss = uncovered(list(cols), blocks)
                if (not left) and (not right):
                    # (a) end-avoiding: Lemma 5
                    cond = len(miss) >= 1
                elif left and right:
                    # (b) both-end-captured: misses only when middle misses a2
                    mid_covers_a2 = (d - b2 <= a2 < d)
                    cond = (len(miss) == 0) if mid_covers_a2 else (a2 in miss and len(miss) == 1)
                    # also check middle can cover a2 for some d
                else:
                    # (c) one-end-captured
                    cond = len(miss) >= 1
                if MUT:
                    cond = not cond
                assert cond, (cols, b1, b2, b3, d, left, right, miss)
            # existence of middle cover in both-end-captured case
            if left and right and 39 <= beta:
                exists = any((d - b2 <= a2 < d) for b1, b2, b3 in [(13, 13, 13)] for d in range(b1 + b2, lam - b3 + 1))
                cond = exists
                if MUT:
                    cond = not cond
                assert cond
    # explicit one-end-captured boundary: left captured, right not
    a1, a2, a3 = (5, 450, 800)
    lam = 999
    b1, b2, b3 = 13, 13, 13
    left, right = end_capture(a1, a3, b1, b3, lam)
    cond = left and (not right)
    if MUT:
        cond = not cond
    assert cond
    for d in range(b1 + b2, lam - b3 + 1):
        miss = uncovered([a1, a2, a3], [(0, b1), (d - b2, b2), (lam - b3, b3)])
        # a1 covered by left, a3 not covered by right; a2 not covered by left; middle can cover at most one of a2,a3
        cond = (len(miss) >= 1)
        if MUT:
            cond = not cond
        assert cond, (d, miss)


def build_witness(cols: tuple[int, int, int]) -> tuple[str, int, str]:
    S, L = make_o3(cols)
    F = S[: L - 1]
    return S, L, F


def ok_b() -> None:
    # Both-end-captured O3-type witness and one-end-captured obstruction.
    cols = (5, 450, 990)
    S, L, F = build_witness(cols)
    lam = L - 1
    h = len(S)
    C = Counts(S, lam)
    ks = klog(h)
    # witness sanity
    cond = (h == 7000 and L == 1000 and lam == 999 and ks == 39)
    if MUT:
        cond = not cond
    assert cond
    cond = is_prim(S)
    if MUT:
        cond = not cond
    assert cond
    # O3-type window: count 1 and exact one-column differences
    F_count = C.pat_count([(0, F)])
    cond = (F_count == 1)
    if MUT:
        cond = not cond
    assert cond, F_count
    # near-copies differ only at variant columns
    for (pos, off) in ((2000, 5), (3500, 450), (5000, 990)):
        G = cyc(S, pos, lam)
        diffs = [i for i in range(lam) if F[i] != G[i]]
        cond = (diffs == [off])
        if MUT:
            cond = not cond
        assert cond, diffs
    # end-capture under natural split
    b1, b2, b3 = 13, 13, 13
    left, right = end_capture(cols[0], cols[2], b1, b3, lam)
    cond = left and right
    if MUT:
        cond = not cond
    assert cond
    # DA member covering a2 exists and certifies (count 1)
    found = False
    for d in range(b1 + b2, lam - b3 + 1):
        if d - b2 <= cols[1] < d:
            P = [(0, F[0:b1]), (d - b2, F[d - b2:d]), (lam - b3, F[lam - b3:lam])]
            c = C.pat_count(P)
            cond = (c == 1)
            if MUT:
                cond = not cond
            assert cond, (d, c)
            found = True
            break
    cond = found
    if MUT:
        cond = not cond
    assert cond

    # one-end-captured variant: move right extreme inward so right end misses
    cols2 = (5, 450, 800)  # left captured for b1=13, right not (800 < 986)
    S2, L2, F2 = build_witness(cols2)
    C2 = Counts(S2, L2 - 1)
    lam2 = L2 - 1
    left2, right2 = end_capture(cols2[0], cols2[2], b1, b3, lam2)
    cond = left2 and (not right2)
    if MUT:
        cond = not cond
    assert cond
    # every DA member has count >=2
    for P in da_patterns(F2, b1, b2, b3):
        c = C2.pat_count(P)
        cond = (c >= 2)
        if MUT:
            cond = not cond
        assert cond, c
    # also check original O3 end-avoiding DA obstruction for all splits (small sample of splits)
    S3, L3, F3 = build_witness((100, 450, 800))
    C3 = Counts(S3, L3 - 1)
    lam3 = L3 - 1
    for b1s, b2s, b3s in [(13, 13, 13), (20, 6, 13), (1, 36, 2), (10, 10, 19)]:
        left3, right3 = end_capture(100, 800, b1s, b3s, lam3)
        cond = (not left3) and (not right3)
        if MUT:
            cond = not cond
        assert cond
        for P in da_patterns(F3, b1s, b2s, b3s):
            c = C3.pat_count(P)
            cond = (c >= 2)
            if MUT:
                cond = not cond
            assert cond, (b1s, b2s, b3s, c)


def ok_c() -> None:
    # Original O3 is end-avoiding for the standard split (sanity/imported).
    S, L, F = build_witness((100, 450, 800))
    C = Counts(S, L - 1)
    lam = L - 1
    b1, b2, b3 = 13, 13, 13
    left, right = end_capture(100, 800, b1, b3, lam)
    cond = (not left) and (not right)
    if MUT:
        cond = not cond
    assert cond
    # explicit DA certificate exists? no - obstruction says none.
    any_cert = any(C.pat_count(P) == 1 for P in da_patterns(F, b1, b2, b3))
    cond = (not any_cert)
    if MUT:
        cond = not cond
    assert cond
    # but the 3-block around-variant-columns cert exists (imported fact)
    P3 = [(94, F[94:107]), (444, F[444:457]), (794, F[794:807])]
    cond = (C.pat_count(P3) == 1)
    if MUT:
        cond = not cond
    assert cond


def ok_l() -> None:
    base = os.path.join(os.path.dirname(__file__))
    note = os.path.join(base, 'o3-da-end-extremes-extension-506.md')
    text = open(note, encoding='utf-8').read()
    for ref in [
        'three-block-o3-506.md',
        'three-block-next-506.md',
        'o3-three-block-affordable-obstruction-506.md',
        'verify_506_o3_da_end_extremes_extension.py',
    ]:
        cond = ref in text
        if MUT:
            cond = not cond
        assert cond, ref


def main() -> None:
    try:
        ok_a(); ok_b(); ok_c(); ok_l()
    except AssertionError as e:
        if MUT:
            print(f'MUTATE: caught {e}')
            raise SystemExit(1)
        raise
    if MUT:
        print('MUTATE: FAIL (a mutation was not caught)')
        raise SystemExit(1)
    print('OK: o3-da-end-extremes-extension-506 checks passed (A-C/L).')


if __name__ == '__main__':
    main()
