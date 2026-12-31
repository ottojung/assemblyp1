#!/usr/bin/env python3
"""Verifier for o3-three-block-cert4-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert4.py [--mutate]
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

    def string(self, u: str) -> int:
        return self.m(u).bit_count()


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


def matches_at(S: str, F: str, y: int, offsets: list[int]) -> bool:
    h = len(S)
    for o in offsets:
        if S[(y + o) % h] != F[o]:
            return False
    return True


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


def splits(k: int):
    for b1 in range(1, k - 1):
        for b2 in range(1, k - b1):
            b3 = k - b1 - b2
            if b3 >= 1:
                yield b1, b2, b3


def one_per_column_placements(a1: int, a2: int, a3: int, b1: int, b2: int, b3: int):
    for s1 in range(a1 - b1 + 1, a1 + 1):
        for s2 in range(a2 - b2 + 1, a2 + 1):
            for s3 in range(a3 - b3 + 1, a3 + 1):
                yield s1, s2, s3


def block_offsets(s: int, b: int) -> list[int]:
    return list(range(s, s + b))


def ok(label: str, cond: bool) -> bool:
    status = "OK" if cond else "FAIL"
    print(f"[{label}] {status}")
    return bool(cond)


def main() -> int:
    S, L, h, placements = make_witness()
    lam = L - 1
    F = S[0:lam]
    a1, a2, a3 = 100, 450, 800
    g4_col = 600
    kS = kS_of(h, L)
    beta = 350
    g4_anchor = 1500

    all_ok = True

    # [A] witness structure
    cF = window_count(S, F)
    prim = is_prim(S)
    diffs = {}
    for name, pos, off in placements:
        d = [i for i in range(lam) if S[(pos + i) % h] != F[i]]
        diffs[name] = d
    a_ok = (h == 7000 and L == 1000 and lam == 999 and kS == 39 and prim and cF == 1
            and diffs["F1"] == [100] and diffs["F2"] == [450] and diffs["F3"] == [800]
            and diffs["G4"] == [600])
    if MUT:
        a_ok = cF == 2  # false
    all_ok &= ok("A witness structure / O3-type + 4th near-copy", a_ok)

    # [B] distance argument: no block of length <= kS covering a variant column reaches 600
    dist_ok = True
    for b1, b2, b3 in splits(kS):
        for ai, bi in ((a1, b1), (a2, b2), (a3, b3)):
            lo = ai - (bi - 1)
            hi = ai + (bi - 1)
            # block covering ai lies within [ai-bi+1, ai+bi-1]
            if lo <= g4_col <= hi:
                dist_ok = False
        # also direct support check for all one-per-column placements in this split
        # (cheap arithmetic only)
        for s1, s2, s3 in one_per_column_placements(a1, a2, a3, b1, b2, b3):
            for s, b in ((s1, b1), (s2, b2), (s3, b3)):
                if s <= g4_col < s + b:
                    dist_ok = False
    # also the specific numeric gaps
    dist_ok = dist_ok and (g4_col - a2 == 150) and (a3 - g4_col == 200) and (kS == 39)
    if MUT:
        dist_ok = (g4_col - a2 == 1)
    all_ok &= ok("B distance argument: G4 column outside every one-per-column small block", dist_ok)

    # [C] exhaustive obstruction: every one-per-column 3-block placement of total length kS
    # is matched by G4 (and hence has count >= 2); also by named near-copies when missing a column.
    total = 0
    matched_by_g4 = 0
    missed_variant = 0
    for b1, b2, b3 in splits(kS):
        for s1, s2, s3 in one_per_column_placements(a1, a2, a3, b1, b2, b3):
            offs = block_offsets(s1, b1) + block_offsets(s2, b2) + block_offsets(s3, b3)
            total += 1
            # sanity: covers all variant columns
            covers = (a1 >= s1 and a1 < s1 + b1 and a2 >= s2 and a2 < s2 + b2 and a3 >= s3 and a3 < s3 + b3)
            if not covers:
                missed_variant += 1
            # G4 matches?
            if matches_at(S, F, g4_anchor, offs):
                matched_by_g4 += 1
    c_ok = (total == 749398 and matched_by_g4 == total and missed_variant == 0)
    if MUT:
        c_ok = (matched_by_g4 == total - 1)
    all_ok &= ok(f"C exhaustive one-per-column obstruction (total={total}, G4 matches={matched_by_g4})", c_ok)

    # [D] 1/2-block obstruction by Lemma 1 argument on this witness (finite structural check)
    # Every contiguous 1-block or 2-block pattern of total length <= kS misses a variant column.
    d_ok = True
    # 1-block
    for s in range(0, lam - kS + 1):
        covered = [ai for ai in (a1, a2, a3) if s <= ai < s + kS]
        if len(covered) == 3:
            d_ok = False
    # 2-block: total length <= kS
    for b1 in range(1, kS):
        b2 = kS - b1
        # enumerate all placements of two disjoint contiguous blocks in window
        # (any positions)
        # just check the covering possibility: two intervals of lengths b1,b2 can cover all 3 only if
        # one interval covers two variant columns, impossible since gap >= beta > kS-1.
        # finite check: no interval of length <=kS covers two variant columns.
        for b in (b1, b2, kS):
            for ai, aj in ((a1, a2), (a2, a3), (a1, a3)):
                # can one block of length b cover both ai and aj?
                # needs aj-ai <= b-1
                if aj - ai <= b - 1:
                    d_ok = False
    # also exhaustively: no 2-block pattern (any split/positions, total <=kS) is a certificate because
    # it misses some variant column.
    two_block_cert = False
    # sample-free structural check: for any 2 blocks total <=kS, at most 2 variant columns covered.
    # This is implied by gap condition; verify by exhaustive over all 2-block placements.
    for b1 in range(1, kS):
        b2 = kS - b1
        for s1 in range(0, lam - b1 + 1):
            e1 = s1 + b1
            covers1 = {ai for ai in (a1, a2, a3) if s1 <= ai < e1}
            # second block must be disjoint; try placements
            # but exhaustive over positions is large; use the structural argument instead.
            pass
    # structural: a contiguous block of length b <= kS covers an interval of width b-1 <= kS-1 = 38 < 350 = beta.
    # so cannot cover two variant columns separated by >=beta.
    structural = (kS - 1 < beta) and (a2 - a1 >= beta) and (a3 - a2 >= beta)
    d_ok = d_ok and structural
    if MUT:
        d_ok = False
    all_ok &= ok("D 1/2-block impossibility (structural gap argument, total length <= kS)", d_ok)

    # [E] control: the 3 variant points alone are NOT a certificate (G4 matches them) but are matched by G4;
    # and a pattern that also includes column 600 would exclude G4 but may still not certify.
    pat3 = [(100, F[100]), (450, F[450]), (800, F[800])]
    C = Counts(S, 1200)
    c3 = C.pat(pat3)
    # pattern including 600 as well excludes G4
    pat4 = pat3 + [(600, F[600])]
    c4 = C.pat(pat4)
    # G4 matches pat3 but not pat4
    g4_matches_pat3 = matches_at(S, F, g4_anchor, [100, 450, 800])
    g4_matches_pat4 = matches_at(S, F, g4_anchor, [100, 450, 800, 600])
    e_ok = (c3 >= 2 and g4_matches_pat3 and (not g4_matches_pat4) and c4 >= 1)
    if MUT:
        e_ok = (c3 == 1)
    all_ok &= ok(f"E 3-point control (c(3pts)={c3}, c(3pts+col600)={c4}, G4 matches 3pts={g4_matches_pat3})", e_ok)

    # [L] links
    base = os.path.join(os.path.dirname(__file__))
    note = os.path.join(base, "o3-three-block-cert4-506.md")
    text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
    links = [
        "o3-three-block-affordable-obstruction-506.md",
        "o3-variant-column-coverage-constraint-506.md",
        "three-block-o3-506.md",
        "three-block-next-506.md",
        "two-block-certificates-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_o3_three_block_cert4.py",
    ]
    missing = [ln for ln in links if ln not in text]
    l_ok = (len(missing) == 0)
    if MUT:
        l_ok = False
    all_ok &= ok("L relative links present in note", l_ok)

    if all_ok:
        print("OK: o3-three-block-cert4-506 checks passed")
        return 0
    print("FAIL: o3-three-block-cert4-506 checks failed")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
