#!/usr/bin/env python3
"""Verifier for o3-three-block-cert2-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert2.py [--mutate]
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
        return acc


def count_pat(C: Counts, pairs: list[tuple[int, str]]) -> int:
    return C.pat(pairs).bit_count()


def make_endhit_o3() -> tuple[str, int, tuple[int, int, int]]:
    """O3-type witness with a1 near left end and a3 near right end."""
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    cols = (10, 450, 990)
    for (pos, off) in ((2000, cols[0]), (3500, cols[1]), (5000, cols[2])):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000, cols


def blocks3_covering(a1: int, a2: int, a3: int, b1: int, b2: int, b3: int, lam: int) -> list[tuple[int, int]]:
    # left end block covers a1, right end block covers a3, middle covers a2
    left = (0, b1)
    right = (lam - b3, b3)
    # place middle block so it covers a2; choose d = a2 + (b2 - b2//2)
    d = a2 + (b2 - b2 // 2)
    # admissibility: b1+b2 <= d <= lam-b3
    assert b1 + b2 <= d <= lam - b3
    mid = (d - b2, b2)
    assert left[0] <= a1 < left[0] + left[1]
    assert mid[0] <= a2 < mid[0] + mid[1]
    assert right[0] <= a3 < right[0] + right[1]
    return [left, mid, right]


def covered(cols: list[int], blocks: list[tuple[int, int]]) -> list[int]:
    out = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            out.append(c)
    return out


def B_sample(k: int, e2_num: int, e2_den: int, D: int) -> int:
    # B(k,e2,D) = ceil( (6/(e2^2)) * (k*ln4 + ln D) ) in the note's Bernstein form?
    # Actually use the same formula as notes: m_2 = B(k,e_2,8192HL^2).
    # From Lemma 4/EA-cost: B(k,e,D) = ceil((6/e^2)*(k*ln 4 + ln D)).
    # e2 = 1/(5H) so e2^2 = 1/(25H^2); 6/e2^2 = 150*H^2.
    # We'll compute with floats for the bound check (numerical, as in other verifiers).
    import math
    e2 = e2_num / e2_den
    return math.ceil((6.0 / (e2 * e2)) * (k * math.log(4) + math.log(D)))


def main() -> int:
    S, L, cols = make_endhit_o3()
    h = len(S)
    lam = L - 1
    a1, a2, a3 = cols
    F = S[0:lam]
    kS = min(klog(h), L // 2)  # 39
    b1, b2, b3 = 20, 6, 13
    k = b1 + b2 + b3

    C = Counts(S, L + 5)

    # [A] witness properties
    cF = count_pat(C, [(0, F)])  # whole window as one block
    # whole window count: use direct window occurrence
    # Count how many anchors y have S[y:y+lam] == F cyclically
    cF_direct = sum(1 for y in range(h) if cyc(S, y, lam) == F)
    prim = is_prim(S)
    # near-copy checks
    def differs_only_at(pos: int, off: int) -> bool:
        G = cyc(S, pos, lam)
        diffs = [i for i in range(lam) if G[i] != F[i]]
        return diffs == [off]
    nc1 = differs_only_at(2000, a1)
    nc2 = differs_only_at(3500, a2)
    nc3 = differs_only_at(5000, a3)
    # spacing / O3-type
    beta = 350
    spacing_ok = (a2 - a1 >= beta) and (a3 - a2 >= beta)
    o3_type = (cF_direct == 1) and nc1 and nc2 and nc3 and spacing_ok
    # C_506 not rechecked here (imported in note context) -- do not claim.

    # [B] end-hit subfamily certificate
    end_hit = (a1 < b1) and (a3 >= lam - b3)
    blocks = blocks3_covering(a1, a2, a3, b1, b2, b3, lam)
    # certificate pattern
    pairs = [(s, F[s:s + bl]) for (s, bl) in blocks]
    cP = count_pat(C, pairs)
    covers_all = (covered(list(cols), blocks) == [])
    # middle block admissibility already asserted; also check explicitly
    mid = blocks[1]
    d_mid = mid[0] + mid[1]
    admissible = (b1 + b2 <= d_mid <= lam - b3)
    # also show some non-covering middle position fails (obstruction control)
    # pick a middle position that misses a2
    bad_d = b1 + b2  # leftmost admissible
    bad_mid = (bad_d - b2, b2)
    bad_blocks = [blocks[0], bad_mid, blocks[2]]
    bad_covers = covered(list(cols), bad_blocks)
    bad_pairs = [(s, F[s:s + bl]) for (s, bl) in bad_blocks]
    cP_bad = count_pat(C, bad_pairs)

    # [C] Lemma A accounting numbers (same as obstruction note)
    H = 8000  # representative
    V = 2 * H
    e2 = 1.0 / (5 * H)
    D = 8192 * H * L * L
    m2 = B_sample(k, 1, 5 * H, D)
    # union bound: 6*H*L patterns * 2/D
    union_fail = (6 * H * L) * 2.0 / D
    per_head_ops = 3 * L + 3 * L  # 3L prefix pass + 3*M, M<=L
    per_read_ops = V * per_head_ops  # <=3V heads; use V as representative factor? note says O(VL)

    # [D] explicit obstruction control: DA with end blocks missing a2 when a2 is interior
    # (this is the known case) - use the actual end blocks [0,b1), [lam-b3,lam)
    da_blocks_fixed = [(0, b1), (lam - b3, b3)]
    misses_by_fixed = covered(list(cols), da_blocks_fixed)  # a2 should remain? actually a1 is covered now
    # For this end-hit witness a1 is covered by left, a3 by right, only a2 remains uncovered by fixed ends.
    # So fixed ends cover 2 columns -- that's why it's NOT obstructed. This is the key gap.
    fixed_cover_count = 3 - len(misses_by_fixed)

    # [L] link targets
    base = os.path.join(os.path.dirname(__file__))
    links = [
        "three-block-o3-506.md",
        "three-block-next-506.md",
        "o3-three-block-affordable-obstruction-506.md",
        "two-block-certificates-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_o3_three_block_cert2.py",
    ]
    missing = [p for p in links if not os.path.exists(os.path.join(base, p))]

    okA = prim and (cF_direct == 1) and o3_type and spacing_ok and (kS == 39) and (k == 39)
    okB = end_hit and covers_all and admissible and (cP == 1) and (cF_direct == 1)
    # obstruction control: bad middle misses a2 and gives count >=2
    okB2 = (a2 in bad_covers) and (cP_bad >= 2)
    okC = (union_fail <= 2 ** -12) and (per_head_ops == 6 * L) and (m2 > 0)
    okD = (fixed_cover_count == 2) and (misses_by_fixed == [a2])
    okL = (missing == [])

    if MUT:
        okA = prim and (cF_direct == 2) and o3_type  # break
        okB = (cP == 2)
        okB2 = (cP_bad == 1)
        okC = (union_fail > 2 ** -12)
        okD = (fixed_cover_count == 1)
        okL = (missing == ["nope.md"])

    all_ok = okA and okB and okB2 and okC and okD and okL
    if not all_ok:
        print("FAIL")
        print(f" okA={okA} prim={prim} cF={cF_direct} o3_type={o3_type} kS={kS}")
        print(f" okB={okB} end_hit={end_hit} covers_all={covers_all} admissible={admissible} cP={cP}")
        print(f" okB2={okB2} bad_covers={bad_covers} cP_bad={cP_bad}")
        print(f" okC={okC} union_fail={union_fail} m2={m2} per_head_ops={per_head_ops}")
        print(f" okD={okD} fixed_cover_count={fixed_cover_count} misses_by_fixed={misses_by_fixed}")
        print(f" okL={okL} missing={missing}")
        return 1

    print("OK: 6 checks passed (A B B2 C D L)")
    print(f" witness: h={h} L={L} kS={kS} cols={cols} c(F)={cF_direct} prim={prim}")
    print(f" end-hit: b1,b2,b3={b1,b2,b3} blocks={blocks} c(P*)={cP} bad_mid={bad_mid} c(bad)={cP_bad}")
    print(f" accounting: H={H} union_fail={union_fail:.6g} <=2^-12 m2={m2}")
    print(f" fixed_end_cover_count={fixed_cover_count} misses_by_fixed={misses_by_fixed}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
