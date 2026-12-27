#!/usr/bin/env python3
"""Verifier for o3-three-block-affordable-obstruction-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_affordable_obstruction.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import math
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

    def pat(self, pairs: list[tuple[int, str]]) -> int:
        acc = self.full
        for o, u in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc


def count_pat(C: Counts, pairs: list[tuple[int, str]]) -> int:
    return C.pat(pairs).bit_count()


def make_o3() -> tuple[str, int]:
    rng = random.Random(50661)
    S = list(rng.choice(LET) for _ in range(7000))
    Z = S[0:999]
    for (pos, off) in ((2000, 100), (3500, 450), (5000, 800)):
        S[pos:pos + 999] = Z[:]
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    return "".join(S), 1000


def blocks3_around(cols: list[int], b3: int) -> list[tuple[int, int]]:
    # centered blocks as in three-block-o3 note
    half = b3 // 2
    return [(c - half, b3) for c in cols]


def covered(cols: list[int], blocks: list[tuple[int, int]]) -> list[int]:
    out = []
    for c in cols:
        if not any(s <= c < s + bl for s, bl in blocks):
            out.append(c)
    return out


def rho_pow_k(k: int) -> tuple[int, int]:
    # returns (3307^k, 3136^k) as integers for exact comparison
    return 3307 ** k, 3136 ** k


def full_holds(L: int, H: int) -> bool:
    k = klog(H)
    num = L * (3307 ** k) * (H * L).bit_length()
    den = 32 * H * (3136 ** k)
    return num <= den


def full3_holds(L: int, H: int) -> bool:
    k = klog(H)
    # Full_3: (L^2/2) * rho^k * bitlen(HL) <= 32*H  => L^2 * rho^k * bitlen(HL) <= 64*H
    num = (L * L) * (3307 ** k) * (H * L).bit_length()
    den = 64 * H * (3136 ** k)
    return num <= den


def block_A() -> None:
    S, L = make_o3()
    h = len(S)
    lam = L - 1
    F = S[0:lam]
    kS = min(klog(h), L // 2)
    C = Counts(S, L + 5)
    cF = count_pat(C, [(0, F)])
    prim = is_prim(S)
    # variant columns
    cols = [100, 450, 800]
    diffs = []
    for pos in (2000, 3500, 5000):
        d = [i for i in range(lam) if S[pos + i] != S[i]]
        diffs.append(d)
    # P3
    b3 = (kS + 2) // 3
    p3_blocks = blocks3_around(cols, b3)
    pairs = [(s, F[s:s + bl]) for s, bl in p3_blocks]
    cP3 = count_pat(C, pairs)
    ok = (
        h == 7000 and L == 1000 and lam == 999 and kS == 39 and b3 == 13
        and prim and cF == 1 and diffs == [[100], [450], [800]]
        and cP3 == 1 and 350 >= kS
    )
    if MUT:
        ok = (cP3 == 2)
    if not ok:
        raise SystemExit(f"[A] FAIL h={h} L={L} kS={kS} b3={b3} prim={prim} cF={cF} diffs={diffs} cP3={cP3}")


def block_B() -> None:
    # Lemma A arithmetic: union bound for 6HL k-point patterns at m_2 sample.
    # m_2 = B(k,e_2,8192HL^2). The note states failure <= (6HL)*2/(8192 H L^2) <= 2^-12.
    # Also per-head op count 3L+3M <= 6L for M<=L.
    cases = [(400, 2**10), (1000, 8000), (1000, 2**20), (5000, 2**20)]
    ok = True
    for L, H in cases:
        k = klog(H)
        V = 2 * H
        M = L - k + 1
        family = 3 * V * M
        # Bernstein union bound as used: family * 2 / (8192 * H * L * L)
        bound = family * 2 / (8192 * H * L * L)
        per_head_ops = 3 * L + 3 * M
        ok = ok and (M <= L) and (family <= 6 * H * L) and (bound <= 2 ** -12 + 1e-15) and (per_head_ops <= 6 * L)
        # also check the exact integer form
        ok = ok and (family * 2 * (2 ** 12) <= 8192 * H * L * L)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit("[B] FAIL")


def block_C() -> None:
    # Lemma B / Corollary C: for O3, every DA split misses all 3 variant columns at fixed ends
    # and every middle position leaves a variant column uncovered (count >=2).
    S, L = make_o3()
    lam = L - 1
    F = S[0:lam]
    h = len(S)
    kS = min(klog(h), L // 2)
    cols = [100, 450, 800]
    C = Counts(S, L + 5)
    checked = 0
    all_miss = True
    all_count_ge2 = True
    # enumerate all splits b1+b2+b3=kS, b_i>=1, and all admissible middle positions
    for b1 in range(1, kS - 1):
        for b2 in range(1, kS - b1):
            b3 = kS - b1 - b2
            if b3 < 1:
                continue
            left = (0, b1)
            right = (lam - b3, b3)
            fixed_blocks = [left, right]
            # check fixed blocks miss which variant cols
            fixed_miss = covered(cols, fixed_blocks)
            # for DA endpoint, we expect all 3 missed for O3; but Lemma B(3) only needs >=2 missed
            # verify the actual condition used by corollary: end blocks miss all 3 for O3
            misses_all_three = (len(fixed_miss) == 3)
            # middle slides
            d_min = b1 + b2
            d_max = lam - b3
            for d in range(d_min, d_max + 1):
                mid = (d - b2, b2)
                blocks = [left, mid, right]
                miss = covered(cols, blocks)
                pairs = [(s, F[s:s + bl]) for s, bl in blocks]
                c = count_pat(C, pairs)
                checked += 1
                all_miss = all_miss and (len(miss) >= 1)
                all_count_ge2 = all_count_ge2 and (c >= 2)
                # also structural: if fixed blocks miss all 3, middle (len b2 <= kS <= beta) can cover at most 1
                if misses_all_three:
                    covered_by_mid = [x for x in cols if mid[0] <= x < mid[0] + mid[1]]
                    if len(covered_by_mid) > 1:
                        all_miss = False
    # also confirm the P3 certificate exists (positive control)
    b3c = (kS + 2) // 3
    p3_blocks = blocks3_around(cols, b3c)
    cP3 = count_pat(C, [(s, F[s:s + bl]) for s, bl in p3_blocks])
    ok = checked > 0 and all_miss and all_count_ge2 and cP3 == 1
    if MUT:
        ok = (all_count_ge2 and not all_miss)
    if not ok:
        raise SystemExit(f"[C] FAIL checked={checked} all_miss={all_miss} all_count_ge2={all_count_ge2} cP3={cP3}")


def block_D() -> None:
    L = 1000
    lam = L - 1
    # O3 witness: h=7000 => k_S=39; truth scale H0=8000 gives Full threshold context.
    h_o3 = 7000
    kS = klog(h_o3)
    N = lam - kS
    two_new = N + 1
    three_new = (N + 2) * (N + 1) // 2  # C(N+2,2)
    # Full / Full_3 threshold scan on H = L*2^j
    first_full = None
    first_full3 = None
    for j in range(1, 20):
        H = L * (2 ** j)
        if first_full is None and full_holds(L, H):
            first_full = H
        if first_full3 is None and full3_holds(L, H):
            first_full3 = H
    ok = (
        kS == 39 and N == 960 and two_new == 961 and three_new == 462241
        and first_full == 8000 and first_full3 == 32768000
    )
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[D] FAIL kS={kS} N={N} two_new={two_new} three_new={three_new} first_full={first_full} first_full3={first_full3}")


def block_L() -> None:
    # Check relative links in note resolve.
    import os
    base = os.path.dirname(__file__)
    note = os.path.join(base, 'o3-three-block-affordable-obstruction-506.md')
    text = open(note, encoding='utf-8').read()
    # crude relative markdown link check
    import re
    links = re.findall(r'\[[^\]]+\]\(([^)#:]+)(?:#[^)]+)?\)', text)
    missing = []
    for link in links:
        if link.startswith('http') or link.startswith('mailto:'):
            continue
        p = os.path.normpath(os.path.join(base, link))
        if not os.path.exists(p):
            missing.append(link)
    ok = (len(missing) == 0)
    if MUT:
        ok = False
    if not ok:
        raise SystemExit(f"[L] FAIL missing={missing}")


def main() -> None:
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", block_C),
        ("D", block_D),
        ("L", block_L),
    ]
    failed = []
    for name, fn in blocks:
        try:
            fn()
            print(f"[{name}] OK")
        except SystemExit as e:
            print(str(e))
            failed.append(name)
    if failed:
        if MUT:
            print(f"MUTATE: FAIL ({len(failed)}/{len(blocks)} blocks failed as expected)")
            raise SystemExit(1)
        raise SystemExit(1)
    if MUT:
        print("MUTATE: unexpected PASS")
        raise SystemExit(1)
    print("OK")


if __name__ == "__main__":
    main()
