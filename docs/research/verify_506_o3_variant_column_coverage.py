#!/usr/bin/env python3
"""Verifier for o3-variant-column-coverage-constraint-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_variant_column_coverage.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import math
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

    def pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()


def make_o3() -> tuple[str, int]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    for (pos, off) in ((2000, 100), (3500, 450), (5000, 800)):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000


def three_block_pat(F: str, s1: int, s2: int, s3: int, b1: int, b2: int, b3: int) -> list[tuple[int, str]]:
    # blocks are absolute [s1,s1+b1), [s2,s2+b2), [s3,s3+b3) inside F
    return [
        (s1, F[s1:s1 + b1]),
        (s2, F[s2:s2 + b2]),
        (s3, F[s3:s3 + b3]),
    ]


def splits(k: int):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            yield b1, b2, b3


def p3_placement() -> tuple[int, int, int, int, int, int]:
    # P_3 from three-block-o3-506: k_S=39, b3size=ceil(39/3)=13, blocks centered at 100,450,800
    k = 39
    b = (k + 2) // 3  # 13
    b1 = b2 = b3 = b
    # but note 13+13+13=39
    off = b // 2  # 6
    return (100 - off, 450 - off, 800 - off, b1, b2, b3)


def window_str(S: str, anchor: int, lam: int) -> str:
    return ext(S, anchor + lam)[anchor:anchor + lam]


def matches_window_at(S: str, Fpat: list[tuple[int, str]], anchor: int) -> bool:
    T = ext(S, anchor + 1005)
    for o, u in Fpat:
        if T[anchor + o:anchor + o + len(u)] != u:
            return False
    return True


def block_A() -> tuple[str, bool, str]:
    S, L = make_o3()
    lam = L - 1
    F = S[:lam]
    ks = klog(len(S))
    ct = Counts(S, L + 5)
    ok = True
    ok &= is_prim(S)
    ok &= (len(S) == 7000 and L == 1000 and lam == 999)
    ok &= (ks == 39)
    # O3-type variant columns
    a1, a2, a3 = 100, 450, 800
    ok &= (S[2000 + a1] != S[a1] and S[3500 + a2] != S[a2] and S[5000 + a3] != S[a3])
    # differ only at those columns
    for pos, off in ((2000, 100), (3500, 450), (5000, 800)):
        diffs = [i for i in range(lam) if S[pos + i] != S[i]]
        ok &= (diffs == [off])
    # counts
    ok &= (ct.pat([(0, F)]) == 1)
    s1, s2, s3, b1, b2, b3 = p3_placement()
    P3 = three_block_pat(F, s1, s2, s3, b1, b2, b3)
    ok &= (b1 + b2 + b3 == 39)
    ok &= (ct.pat(P3) == 1)
    # P3 covers all three
    blocks = [(s1, b1), (s2, b2), (s3, b3)]
    for a in (a1, a2, a3):
        ok &= any(s <= a < s + b for s, b in blocks)
    if MUT:
        ok = not ok
    return ("A", ok, f"prim={is_prim(S)} ks={ks} cF={ct.pat([(0,F)])} cP3={ct.pat(P3)}")


def block_B() -> tuple[str, bool, str]:
    # normal form / count
    k = 39
    a1, a2, a3 = 100, 450, 800
    lam = 999
    beta = 350
    total_cover = 0
    nsplits = 0
    for b1, b2, b3 in splits(k):
        nsplits += 1
        # boundary condition for O3 columns
        okb = (a1 - b1 + 1 >= 0 and a1 <= lam - b1)
        okb &= (a2 - b2 + 1 >= 0 and a2 <= lam - b2)
        okb &= (a3 - b3 + 1 >= 0 and a3 <= lam - b3)
        if not okb:
            return ("B", (False if not MUT else True), f"boundary fail {b1,b2,b3}")
        # disjointness/order forced by beta: max end of B1 < min start of B2 etc.
        # B1 covers a1 => ends <= a1+b1-1, B2 covers a2 => starts >= a2-b2+1
        gap12 = (a2 - b2 + 1) - (a1 + b1)  # min start B2 minus (max end B1 + 1)
        gap23 = (a3 - b3 + 1) - (a2 + b2)
        if gap12 < 0 or gap23 < 0:
            return ("B", (False if not MUT else True), f"disjoint fail {b1,b2,b3,gap12,gap23}")
        # also by formula: >= beta - k + 1
        if gap12 < beta - (b1 + b2) + 1 or gap23 < beta - (b2 + b3) + 1:
            return ("B", (False if not MUT else True), f"gap formula fail {b1,b2,b3}")
        # at most one variant column per block: b_i-1 <= k-2 < beta
        if b1 - 1 >= beta or b2 - 1 >= beta or b3 - 1 >= beta:
            return ("B", (False if not MUT else True), f"width fail {b1,b2,b3}")
        total_cover += b1 * b2 * b3
    ok = (nsplits == math.comb(38, 2) == 703)
    ok &= (total_cover == math.comb(41, 5) == 749398)
    # P3 split
    ok &= (13 * 13 * 13 == 2197)
    if MUT:
        ok = not ok
    return ("B", ok, f"splits={nsplits} cover={total_cover}")


def block_C() -> tuple[str, bool, str]:
    S, L = make_o3()
    lam = L - 1
    F = S[:lam]
    a = [100, 450, 800]
    near_anchors = [2000, 3500, 5000]
    ok = True
    # named near-copies differ only at variant columns
    for anchor, ai in zip(near_anchors, a):
        W = window_str(S, anchor, lam)
        diffs = [i for i in range(lam) if W[i] != F[i]]
        ok &= (diffs == [ai])
    # P3 covers all three and excludes named near-copies, matches F
    s1, s2, s3, b1, b2, b3 = p3_placement()
    P3 = three_block_pat(F, s1, s2, s3, b1, b2, b3)
    for anchor in near_anchors:
        ok &= (not matches_window_at(S, P3, anchor))
    ok &= matches_window_at(S, P3, 0)
    # deterministic sample of non-covering placements: for each, some named near-copy matches
    rng = random.Random(50699)
    checked = 0
    for b1, b2, b3 in splits(39):
        # sample a few placements per split
        for _ in range(4):
            # random valid placement (s, d2, d3) in gap coords
            N = lam - 39
            # sample g0,g1,g2,g3 summing to N (g0=s, g1=d2-b2-b1, g2=d3-d2-b3, g3=lambda-s-d3)
            cuts = sorted(rng.sample(range(N + 3), 3))
            g0 = cuts[0]
            g1 = cuts[1] - cuts[0] - 1
            g2 = cuts[2] - cuts[1] - 1
            g3 = N - g0 - g1 - g2
            s = g0
            d2 = b1 + b2 + g1        # from g1=d2-b2-b1
            d3 = d2 + b3 + g2        # from g2=d3-d2-b3
            # build blocks
            B1s = s
            B2s = s + d2 - b2        # = s + b1 + g1
            B3s = s + d3 - b3        # = s + d2 + g2
            blocks = [(B1s, b1), (B2s, b2), (B3s, b3)]
            # sanity
            if not (0 <= B1s and B1s + b1 <= B2s and B2s + b2 <= B3s and B3s + b3 <= lam):
                continue
            covered = [any(st <= ai < st + bl for st, bl in blocks) for ai in a]
            P = [(B1s, F[B1s:B1s + b1]), (B2s, F[B2s:B2s + b2]), (B3s, F[B3s:B3s + b3])]
            if all(covered):
                # then named near-copies must NOT match
                for anchor in near_anchors:
                    ok &= (not matches_window_at(S, P, anchor))
            else:
                # some named near-copy must match
                matched_some = False
                for i, (anchor, ai) in enumerate(zip(near_anchors, a)):
                    if not covered[i]:
                        ok &= matches_window_at(S, P, anchor)
                        matched_some = True
                ok &= matched_some
            checked += 1
    ok &= (checked > 2000)
    # also exhaustively check the one-per-column property for all covering placements:
    # for each split, every (p1,p2,p3) with p_i in [a_i-b_i+1,a_i] covers a_i and excludes named near-copies
    cov_checked = 0
    for b1, b2, b3 in splits(39):
        # check a small deterministic selection of covering placements per split (all corners + center)
        choices1 = [a[0] - b1 + 1, a[0], a[0] - b1 // 2]
        choices2 = [a[1] - b2 + 1, a[1], a[1] - b2 // 2]
        choices3 = [a[2] - b3 + 1, a[2], a[2] - b3 // 2]
        for p1 in choices1:
            for p2 in choices2:
                for p3 in choices3:
                    if not (0 <= p1 <= a[0] < p1 + b1):
                        continue
                    if not (0 <= p2 <= a[1] < p2 + b2):
                        continue
                    if not (0 <= p3 <= a[2] < p3 + b3):
                        continue
                    P = [(p1, F[p1:p1 + b1]), (p2, F[p2:p2 + b2]), (p3, F[p3:p3 + b3])]
                    # covers all three
                    for ai, (ps, bl) in zip(a, [(p1,b1),(p2,b2),(p3,b3)]):
                        ok &= (ps <= ai < ps + bl)
                    # excludes named near-copies
                    for anchor in near_anchors:
                        ok &= (not matches_window_at(S, P, anchor))
                    cov_checked += 1
    ok &= (cov_checked > 5000)
    if MUT:
        ok = not ok
    return ("C", ok, f"sampled={checked} covering_checked={cov_checked}")


def block_D() -> tuple[str, bool, str]:
    k = 39
    lam = 999
    N = lam - k
    ok = True
    ok &= (N == 960)
    ok &= (math.comb(N + 3, 3) == 148379361)
    ok &= (math.comb(k + 2, 5) == 749398)
    ok &= (math.comb(38, 2) == 703)
    ok &= (703 * math.comb(N + 3, 3) == 104310690783)
    ok &= (13 * 13 * 13 == 2197)
    # identity check for small k
    for kk in range(3, 50):
        s = 0
        for b1, b2, b3 in splits(kk):
            s += b1 * b2 * b3
        if s != math.comb(kk + 2, 5):
            ok = False
    if MUT:
        ok = not ok
    return ("D", ok, f"C(N+3,3)={math.comb(N+3,3)} C(k+2,5)={math.comb(k+2,5)}")


def block_L() -> tuple[str, bool, str]:
    # relative links from docs/research/
    import os
    base = os.path.dirname(__file__)
    targets = [
        "o3-three-block-affordable-obstruction-506.md",
        "three-block-o3-506.md",
        "three-block-next-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_o3_variant_column_coverage.py",
    ]
    missing = [t for t in targets if not os.path.exists(os.path.join(base, t))]
    ok = (missing == [])
    if MUT:
        ok = not ok
    return ("L", ok, f"missing={missing}")


def main() -> int:
    blocks = [block_A, block_B, block_C, block_D, block_L]
    all_ok = True
    for fn in blocks:
        name, ok, msg = fn()
        print(f"[{name}] {'OK' if ok else 'FAIL'} {msg}")
        all_ok &= ok
    if all_ok:
        print("OK")
        return 0
    print("FAIL")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
