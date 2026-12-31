#!/usr/bin/env python3
"""Independent audit checks for o3-da-end-extremes-extension-506.md.

Audit target: commit 2803f744a (research/506-s51-o3-family4-20261231).
Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure. --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import random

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


def da_patterns(F: str, b1: int, b2: int, b3: int):
    lam = len(F)
    for d in range(b1 + b2, lam - b3 + 1):
        yield d, [(0, F[0:b1]), (d - b2, F[d - b2:d]), (lam - b3, F[lam - b3:lam])]


def covers(blocks, c):
    return any(s <= c < s + bl for s, bl in blocks)


def uncovered(cols, blocks):
    return [c for c in cols if not covers(blocks, c)]


def end_capture(a1, a3, b1, b3, lam):
    return (a1 < b1, a3 >= lam - b3)


def all_splits(k):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            yield b1, b2, b3


def check_admissible_middle_exists(mutate: bool) -> None:
    # Lemma D(b): for both-end-captured O3-type windows with k<=beta,
    # there is an admissible d with a2 in [d-b2,d).
    cases = [
        (5, 450, 990, 999, 13, 13, 13),
        (5, 450, 990, 999, 10, 15, 14),
        (10, 500, 992, 999, 13, 13, 13),
        (1, 200, 998, 999, 5, 20, 5),
    ]
    for a1, a2, a3, lam, b1, b2, b3 in cases:
        k = b1 + b2 + b3
        beta = min(a2 - a1, a3 - a2)
        left, right = end_capture(a1, a3, b1, b3, lam)
        assert left and right
        assert k <= beta
        # note's inequalities
        assert a2 <= a3 - beta <= lam - 1 - beta <= lam - b3 - 1
        assert a2 >= a1 + beta >= beta >= k >= b1 + b2
        d = min(lam - b3, a2 + b2)
        assert b1 + b2 <= d <= lam - b3
        assert d - b2 <= a2 < d
        # d=a2+1 also admissible
        d2 = a2 + 1
        ok = (b1 + b2 <= d2 <= lam - b3 and d2 - b2 <= a2 < d2)
        if mutate:
            ok = not ok
        assert ok, (a1, a2, a3, b1, b2, b3)


def check_combinatorial_dichotomy(mutate: bool) -> None:
    # Lemma D(a)-(c) combinatorial coverage, including symmetric one-end case.
    configs = [
        ((5, 450, 990), 999),   # both-end-captured for many splits
        ((100, 450, 800), 999), # end-avoiding
        ((10, 300, 700), 999),  # left-captured / right-avoiding
        ((300, 700, 990), 999), # right-captured / left-avoiding (symmetric)
        ((30, 500, 980), 999),  # end-avoiding for b1=b3=13
    ]
    for cols, lam in configs:
        a1, a2, a3 = cols
        beta = min(a2 - a1, a3 - a2)
        for b1, b2, b3 in all_splits(39):
            k = b1 + b2 + b3
            if k > beta:
                continue
            left, right = end_capture(a1, a3, b1, b3, lam)
            for d in range(b1 + b2, lam - b3 + 1):
                miss = uncovered(list(cols), [(0, b1), (d - b2, b2), (lam - b3, b3)])
                if (not left) and (not right):
                    ok = len(miss) >= 1
                elif left and right:
                    mid = (d - b2 <= a2 < d)
                    ok = (len(miss) == 0) if mid else (a2 in miss and len(miss) == 1)
                else:
                    ok = len(miss) >= 1
                    # strengthen one-end-captured: the non-fixed extreme pair is not both covered
                    if left and not right:
                        # a1 covered by left; a2,a3 not covered by fixed ends
                        ok = ok and (a2 in miss or a3 in miss)
                    if right and not left:
                        # a3 covered by right; a1,a2 not covered by fixed ends
                        ok = ok and (a1 in miss or a2 in miss)
                if mutate:
                    ok = not ok
                assert ok, (cols, b1, b2, b3, d, left, right, miss)


def check_witnesses(mutate: bool) -> None:
    # Both-end-captured witness
    S, L = make_o3((5, 450, 990))
    F = S[: L - 1]
    lam = L - 1
    C = Counts(S, lam)
    assert len(S) == 7000 and L == 1000 and lam == 999
    assert klog(len(S)) == 39
    assert is_prim(S)
    assert C.pat_count([(0, F)]) == 1
    for (pos, off) in ((2000, 5), (3500, 450), (5000, 990)):
        G = cyc(S, pos, lam)
        diffs = [i for i in range(lam) if F[i] != G[i]]
        assert diffs == [off]
    b1, b2, b3 = 13, 13, 13
    left, right = end_capture(5, 990, b1, b3, lam)
    assert left and right
    found = False
    for d, P in da_patterns(F, b1, b2, b3):
        if d - b2 <= 450 < d:
            assert C.pat_count(P) == 1
            found = True
            break
    assert found

    # One-end-captured variant is also O3-type (audit strengthening)
    S2, L2 = make_o3((5, 450, 800))
    F2 = S2[: L2 - 1]
    C2 = Counts(S2, L2 - 1)
    lam2 = L2 - 1
    assert is_prim(S2)
    assert C2.pat_count([(0, F2)]) == 1
    for (pos, off) in ((2000, 5), (3500, 450), (5000, 800)):
        G = cyc(S2, pos, lam2)
        diffs = [i for i in range(lam2) if F2[i] != G[i]]
        assert diffs == [off]
    left2, right2 = end_capture(5, 800, b1, b3, lam2)
    assert left2 and not right2
    for _, P in da_patterns(F2, b1, b2, b3):
        c = C2.pat_count(P)
        ok = c >= 2
        if mutate:
            ok = not ok
        assert ok, c

    # Original O3
    S3, L3 = make_o3((100, 450, 800))
    F3 = S3[: L3 - 1]
    C3 = Counts(S3, L3 - 1)
    lam3 = L3 - 1
    left3, right3 = end_capture(100, 800, b1, b3, lam3)
    assert (not left3) and (not right3)
    assert all(C3.pat_count(P) >= 2 for _, P in da_patterns(F3, b1, b2, b3))
    P3 = [(94, F3[94:107]), (444, F3[444:457]), (794, F3[794:807])]
    assert C3.pat_count(P3) == 1


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    check_admissible_middle_exists(args.mutate)
    check_combinatorial_dichotomy(args.mutate)
    check_witnesses(args.mutate)
    if args.mutate:
        print("MUTATION NOT CAUGHT")
        raise SystemExit(1)
    print("PASS: DA end-extremes O3 audit checks (scope, dichotomy, admissibility, witnesses).")


if __name__ == "__main__":
    main()
