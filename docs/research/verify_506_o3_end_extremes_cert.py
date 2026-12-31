#!/usr/bin/env python3
"""Verifier for o3-end-extremes-cert-506.md (#506 M2, epsilon=1/20).

Checks a named next O3 subclass: O3-end-extremes (variant columns at both
end blocks) vs O3-left-captured-right-interior (left end captured, right
interior). Stdlib only. Run:
  python3 -I docs/research/verify_506_o3_end_extremes_cert.py [--mutate]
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

    def string(self, u: str) -> int:
        return self.m(u).bit_count()


def make_witness(cols: tuple[int, int, int], seed: int = 50661) -> tuple[str, int, int]:
    """Deterministic O3-type witness with variant columns `cols` in Z[0,999)."""
    rng = random.Random(seed)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    positions = (2000, 3500, 5000)
    for pos, off in zip(positions, cols):
        S[pos:pos + 999] = Z[:]
        old = S[pos + off]
        choices = [c for c in LET if c != old]
        S[pos + off] = choices[0]
    return "".join(S), 1000, 7000


def three_block_end_sweep(C: Counts, F: str, b: int) -> list[tuple[int, int]]:
    """Return (middle_offset, count) for end-sweep 3-block family.

    Pattern: left end F[0,b) at 0, middle F[m,m+b) at m, right end F[lam-b,lam) at lam-b.
    Middle offset m ranges so the middle block is inside [0,lam).
    """
    lam = len(F)
    out = []
    # include positions that cover every possible interior column
    for m in range(0, lam - b + 1):
        pairs = [(0, F[0:b]), (m, F[m:m + b]), (lam - b, F[lam - b:lam])]
        # dedupe overlapping blocks by keeping left-to-right distinct segments
        # but Counts.pat handles repeated/overlapping offsets by intersection; easier to
        # pass canonical disjoint-ish list. Build from sorted unique offsets.
        # merge overlaps for cleanliness
        segs = [(0, b), (m, m + b), (lam - b, lam)]
        segs.sort()
        merged = []
        for s, e in segs:
            if not merged or s > merged[-1][1]:
                merged.append([s, e])
            else:
                merged[-1][1] = max(merged[-1][1], e)
        mpairs = [(s, F[s:e]) for s, e in merged]
        out.append((m, C.pat(mpairs)))
    return out


def data_anchored_3block(C: Counts, F: str, cols: list[int], b: int) -> int:
    """3-block pattern centered on the given variant columns (clamped)."""
    lam = len(F)
    starts = []
    for a in cols:
        s = a - b // 2
        s = max(0, min(lam - b, s))
        starts.append(s)
    # normalize to first start
    base = starts[0]
    pairs = [(s - base, F[s:s + b]) for s in starts]
    # merge overlaps in absolute coordinates for the mask computation
    segs = sorted((s, s + b) for s in starts)
    merged = []
    for s, e in segs:
        if not merged or s > merged[-1][1]:
            merged.append([s, e])
        else:
            merged[-1][1] = max(merged[-1][1], e)
    mpairs = [(s, F[s:e]) for s, e in merged]
    return C.pat(mpairs)


def covers(cols: list[int], blocks: list[tuple[int, int]]) -> bool:
    for col in cols:
        if not any(s <= col < s + b for s, b in blocks):
            return False
    return True


def block_A() -> tuple[str, bool, str]:
    # Lemma 1 (obstruction): end-sweep 3-block family does not cover all three
    # variant columns for an O3-left-captured-right-interior window when the
    # right-interior column is outside the right end block and also outside the
    # middle block placed at a2.
    rng = random.Random(506700)
    cases = 0
    for _ in range(200):
        b = rng.randint(5, 20)
        lam = rng.randint(6 * b, 12 * b)
        a1 = rng.randint(0, b - 1)  # left-captured
        a3 = rng.randint(3 * b, lam - b - 1)  # right-interior
        gap = max(b, (a3 - a1) // 3)
        a2 = a1 + gap
        if a2 >= a3 - b:
            a2 = (a1 + a3) // 2
        if not (a1 < a2 < a3):
            continue
        if a3 - a2 < b or a2 - a1 < b:
            continue
        # end-sweep member with middle at a2 (best chance): covers a1,a2 but not a3?
        mid = max(0, min(lam - b, a2 - b // 2))
        blocks = [(0, b), (mid, b), (lam - b, b)]
        # a3 must not be in right end block by construction; it may be in middle block.
        # The obstruction is: no single end-sweep member covers a3 unless middle covers a3.
        # For this subclass there exist choices where no middle position covers both a2 and a3.
        if a3 - a2 >= b:
            # no contiguous block of length b covers both a2 and a3
            for m in range(0, lam - b + 1):
                blks = [(0, b), (m, b), (lam - b, b)]
                if covers([a1, a2, a3], blks):
                    # then this middle block covers a3 (and maybe a2 too? impossible since a3-a2>=b)
                    if not (m <= a3 < m + b):
                        return ("A", False, f"cover without middle covering a3: {a1,a2,a3,b,m}")
                    if m <= a2 < m + b:
                        return ("A", False, f"one block covers both a2 and a3: {a1,a2,a3,b,m}")
            cases += 1
    if MUT:
        return ("A", False, "mutated")
    return ("A", True, f"{cases} random right-interior-separated cases, no end-sweep cover")


def block_B() -> tuple[str, bool, str]:
    # Concrete O3-end-extremes witness: a1 in left end block, a3 in right end block.
    L = 1000
    lam = L - 1
    h = 7000
    kS = kS_of(h, L)
    b = (kS + 2) // 3  # 13 for kS=39
    # end-extremes: a1 near left end, a3 near right end, a2 middle
    cols = (5, 450, lam - 6)  # 5 in [0,13), 993 in [986,999)
    S, L2, h2 = make_witness(cols, seed=50661)
    assert L2 == L and h2 == h
    F = S[0:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    # basic O3-type checks
    ok = True
    reasons = []
    if not is_prim(S):
        reasons.append("not primitive")
    if cF != 1:
        reasons.append(f"c(F)={cF}")
    T = ext(S, lam + 2)
    # near-copy differences
    for pos, off in zip((2000, 3500, 5000), cols):
        w = T[pos:pos + lam]
        diff = [j for j in range(lam) if w[j] != F[j]]
        if diff != [off]:
            reasons.append(f"diff at pos {pos} off {off}: {diff[:5]}")
    # columns are in the named end-extremes positions
    if not (cols[0] < b):
        reasons.append("a1 not in left end block")
    if not (cols[2] >= lam - b):
        reasons.append("a3 not in right end block")
    if not (cols[1] >= b and cols[1] < lam - b):
        reasons.append("a2 not interior")
    # the 2-block end pattern still fails (it misses a2)
    b1 = (kS + 1) // 2
    b2 = kS // 2
    end2 = C.pat([(0, F[0:b1]), (lam - b2, F[lam - b2:lam])])
    if end2 < 2:
        reasons.append(f"2-block end pattern unexpectedly certified: {end2}")
    # end-sweep 3-block: some member covers all three and certifies
    sweep = three_block_end_sweep(C, F, b)
    certs = [(m, cnt) for m, cnt in sweep if cnt == cF]
    covers_all = []
    for m, cnt in sweep:
        mid = m
        blks = [(0, b), (mid, b), (lam - b, b)]
        if covers(list(cols), blks):
            covers_all.append((m, cnt))
    if not covers_all:
        reasons.append("no end-sweep member covers all three variant columns")
    else:
        # the covering member should certify (Lemma 2(1) criterion on this witness)
        if not any(cnt == cF for m, cnt in covers_all):
            reasons.append(f"covering members exist but none certify: {covers_all[:3]}")
    # also report that the data-anchored 3-block certifies
    da = data_anchored_3block(C, F, list(cols), b)
    if da != cF:
        reasons.append(f"data-anchored 3-block count {da} != {cF}")
    if MUT:
        reasons.append("mutated")
    ok = len(reasons) == 0
    detail = f"cols={cols} b={b} end2={end2} covers={len(covers_all)} certs={len(certs)} da={da}"
    if reasons:
        detail += " FAIL:" + ";".join(reasons)
    return ("B", ok, detail)


def block_C() -> tuple[str, bool, str]:
    # O3-left-captured-right-interior witness: end-sweep 3-block family fails to cover.
    L = 1000
    lam = L - 1
    h = 7000
    kS = kS_of(h, L)
    b = (kS + 2) // 3  # 13
    cols = (5, 300, 700)  # a1 in left end, a3 interior (700 < 986)
    S, L2, h2 = make_witness(cols, seed=50662)
    F = S[0:lam]
    C = Counts(S, lam + 2)
    cF = C.string(F)
    reasons = []
    if not is_prim(S):
        reasons.append("not primitive")
    if cF != 1:
        reasons.append(f"c(F)={cF}")
    T = ext(S, lam + 2)
    for pos, off in zip((2000, 3500, 5000), cols):
        w = T[pos:pos + lam]
        diff = [j for j in range(lam) if w[j] != F[j]]
        if diff != [off]:
            reasons.append(f"diff at pos {pos}: {diff[:5]}")
    if not (cols[0] < b):
        reasons.append("a1 not left-captured")
    if cols[2] >= lam - b:
        reasons.append("a3 should be right-interior")
    # no end-sweep member covers all three because a3-a2 = 400 >= b and a3 is right-interior
    sweep = three_block_end_sweep(C, F, b)
    covers_all = []
    certs = []
    for m, cnt in sweep:
        blks = [(0, b), (m, b), (lam - b, b)]
        if covers(list(cols), blks):
            covers_all.append((m, cnt))
        if cnt == cF:
            certs.append((m, cnt))
    # with a3-a2=400 >= 13 and a3 not in right end, middle cannot cover a2 and a3 together
    if covers_all:
        reasons.append(f"unexpected end-sweep cover: {covers_all[:3]}")
    # but a data-anchored 3-block cert still exists
    da = data_anchored_3block(C, F, list(cols), b)
    if da != cF:
        reasons.append(f"data-anchored 3-block failed: {da}")
    # also exhaustive 2-block failure is not required (would be slow) but sanity check end pattern
    kS = kS_of(h, L)
    b1 = (kS + 1) // 2
    b2 = kS // 2
    end2 = C.pat([(0, F[0:b1]), (lam - b2, F[lam - b2:lam])])
    if end2 < 2:
        reasons.append(f"2-block end pattern unexpectedly certified: {end2}")
    if MUT:
        reasons.append("mutated")
    ok = len(reasons) == 0
    detail = f"cols={cols} b={b} end2={end2} covers={len(covers_all)} certs={len(certs)} da={da}"
    if reasons:
        detail += " FAIL:" + ";".join(reasons)
    return ("C", ok, detail)


def block_L() -> tuple[str, bool, str]:
    # links
    base = os.path.join(os.path.dirname(__file__), "o3-end-extremes-cert-506.md")
    text = open(base).read()
    needed = [
        "three-block-o3-506.md",
        "two-block-certificates-506.md",
        "verify_506_o3_end_extremes_cert.py",
        "joint-input-linear-goal-506.md",
        "list-completeness-map-v2-506.md",
    ]
    missing = [n for n in needed if n not in text]
    if MUT:
        missing.append("MUTATED")
    return ("L", len(missing) == 0, "missing=" + ",".join(missing) if missing else "all links present")


def main() -> int:
    blocks = [block_A, block_B, block_C, block_L]
    ok = True
    for fn in blocks:
        name, good, detail = fn()
        status = "OK" if good else "FAIL"
        print(f"[{name}] {status} {detail}")
        ok = ok and good
    if ok:
        print("OK: o3-end-extremes-cert verifier passed")
        return 0
    print("FAIL: o3-end-extremes-cert verifier failed")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
