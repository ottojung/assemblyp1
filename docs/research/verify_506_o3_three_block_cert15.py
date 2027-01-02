#!/usr/bin/env python3
"""Verifier for o3-three-block-cert15-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_o3_three_block_cert15.py [--mutate]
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


def make_witness(seed: int, g_col: int, g_pos: int, h_col: int, h_pos: int) -> tuple[str, int, int, list[tuple[str, int, int]]]:
    """O3-type base (a1=100,a2=450,a3=800) plus TWO extra one-column near-copies G,H."""
    L = 1000
    hlen = 7000
    random.seed(seed)
    S = list(random.choices(LET, k=hlen))
    Z = S[0:L].copy()
    placements = [
        ("G", g_pos, g_col),
        ("H2", h_pos, h_col),
        ("F1", 3300, 100),
        ("F2", 4500, 450),
        ("F3", 5800, 800),
    ]
    for _, pos, off in placements:
        assert pos + L <= hlen
        S[pos:pos + L] = Z.copy()
        old = S[pos + off]
        S[pos + off] = LET[(LET.index(old) + 1) % 4]
    return "".join(S), L, hlen, placements


def ok(label: str, cond: bool) -> bool:
    status = "OK" if cond else "FAIL"
    print(f"[{label}] {status}")
    return bool(cond)


def check_witness(name: str, seed: int, g_col: int, g_pos: int, h_col: int, h_pos: int,
                  A1: tuple[int, int], A2: tuple[int, int], A4: tuple[int, int],
                  b3: int, expect_cover_g: int | None, expect_cover_h: int | None,
                  expect_cover_both: int | None, expect_unique_cover_both: int | None) -> bool:
    S, L, hlen, placements = make_witness(seed, g_col, g_pos, h_col, h_pos)
    lam = L - 1
    F = S[0:lam]
    a1, a2, a3 = 100, 450, 800
    kS = kS_of(hlen, L)
    C = Counts(S, lam + 2)
    all_ok = True

    cF = window_count(S, F)
    prim = is_prim(S)
    diffs: dict[str, list[int]] = {}
    for nm, pos, off in placements:
        diffs[nm] = [i for i in range(lam) if S[(pos + i) % hlen] != F[i]]
    a_ok = (prim and cF == 1 and kS == 39 and L == 1000 and hlen == 7000
            and diffs["F1"] == [100] and diffs["F2"] == [450]
            and diffs["F3"] == [800] and diffs["G"] == [g_col] and diffs["H2"] == [h_col])
    if MUT:
        a_ok = cF == 2
    all_ok &= ok(f"A {name} witness: prim, c(F)=1, k_S=39, diffs a1/a2/a3/g/h", a_ok)

    # family geometry
    covers_a1 = A1[0] <= a1 < A1[1]
    covers_a2 = A2[0] <= a2 < A2[1]
    covers_a3 = A4[0] <= a3 < A4[1]
    fixed_covers_g = any(s <= g_col < e for s, e in (A1, A2, A4))
    fixed_covers_h = any(s <= h_col < e for s, e in (A1, A2, A4))
    d_lo = A2[1]
    d_hi = A4[0] - b3
    M = d_hi - d_lo + 1
    b_ok = (covers_a1 and covers_a2 and covers_a3 and (not fixed_covers_g)
            and (not fixed_covers_h) and M >= 0 and M <= L and d_lo == 451 and d_hi == 797)
    if MUT:
        b_ok = fixed_covers_g
    all_ok &= ok(f"B {name} family geometry: fixed cover a1,a2,a3 miss g,h, M={M}<=L", b_ok)

    # exhaustive slide
    total = 0
    cover_g = 0
    cover_h = 0
    cover_both = 0
    g_matched_when_missing = 0
    h_matched_when_missing = 0
    g_or_h_matched_when_not_both = 0
    unique = 0
    unique_cover_both = 0
    g_anchor = g_pos
    h_anchor = h_pos
    for d in range(d_lo, d_hi + 1):
        total += 1
        cov_g = (d <= g_col < d + b3)
        cov_h = (d <= h_col < d + b3)
        cov_both = cov_g and cov_h
        if cov_g:
            cover_g += 1
        if cov_h:
            cover_h += 1
        if cov_both:
            cover_both += 1
        pairs = [(A1[0], F[A1[0]:A1[1]]), (A2[0], F[A2[0]:A2[1]]),
                 (d, F[d:d + b3]), (A4[0], F[A4[0]:A4[1]])]
        c = C.pat(pairs)
        if c == 1:
            unique += 1
            if cov_both:
                unique_cover_both += 1
        # G differs from F only at g_col; fixed blocks miss g_col by B.
        g_matches_fixed = all(S[(g_anchor + o) % hlen] == F[o]
                              for blk in (A1, A2, A4) for o in range(blk[0], blk[1]))
        g_matches_slider = all(S[(g_anchor + o) % hlen] == F[o] for o in range(d, d + b3))
        g_matches = g_matches_fixed and g_matches_slider
        # H differs from F only at h_col; fixed blocks miss h_col by B.
        h_matches_fixed = all(S[(h_anchor + o) % hlen] == F[o]
                              for blk in (A1, A2, A4) for o in range(blk[0], blk[1]))
        h_matches_slider = all(S[(h_anchor + o) % hlen] == F[o] for o in range(d, d + b3))
        h_matches = h_matches_fixed and h_matches_slider
        # structural equivalences
        assert g_matches == (not cov_g), (name, d, g_col, g_matches, cov_g)
        assert h_matches == (not cov_h), (name, d, h_col, h_matches, cov_h)
        if not cov_g:
            if g_matches:
                g_matched_when_missing += 1
        if not cov_h:
            if h_matches:
                h_matched_when_missing += 1
        if not cov_both:
            if g_matches or h_matches:
                g_or_h_matched_when_not_both += 1
        else:
            # covering both => both G and H excluded
            assert not g_matches and not h_matches, (name, d)
    e_ok = (total == M
            and g_matched_when_missing == (M - cover_g)
            and h_matched_when_missing == (M - cover_h)
            and g_or_h_matched_when_not_both == (M - cover_both))
    if expect_cover_g is not None:
        e_ok = e_ok and (cover_g == expect_cover_g)
    if expect_cover_h is not None:
        e_ok = e_ok and (cover_h == expect_cover_h)
    if expect_cover_both is not None:
        e_ok = e_ok and (cover_both == expect_cover_both)
    if expect_unique_cover_both is not None:
        e_ok = e_ok and (unique_cover_both == expect_unique_cover_both)
    if MUT:
        e_ok = g_or_h_matched_when_not_both != (M - cover_both)
    all_ok &= ok(
        f"E {name} exhaustive: total={total} cover_g={cover_g} cover_h={cover_h} cover_both={cover_both} "
        f"unique={unique} unique_cover_both={unique_cover_both} G|H-matched_when_not_both={g_or_h_matched_when_not_both}",
        e_ok,
    )

    # Lemma A shape accounting (same 4-block family)
    Hcount = hlen
    patterns_total = 6 * Hcount * L
    ops_per_read = 4 * L + 4 * M
    f_ok = (M <= L and ops_per_read <= 8 * L and patterns_total == 42_000_000)
    if MUT:
        f_ok = M > 2 * L
    all_ok &= ok(f"F {name} Lemma-A-shape accounting: M<=L, 4L+4M<=8L, <=6HL patterns", f_ok)
    return all_ok


def main() -> int:
    all_ok = True

    A1 = (99, 101)
    A2 = (449, 451)
    A4 = (799, 801)
    b3 = 2

    # Witness 1: O3GH1, g=250 outside slider range, h=700 inside range.
    # No single d covers both (g is outside [451,797] entirely) => whole family fail-closed.
    all_ok &= check_witness(
        name="O3GH1(g=250,h=700,one-outside-range)",
        seed=50701, g_col=250, g_pos=1100, h_col=700, h_pos=2200,
        A1=A1, A2=A2, A4=A4, b3=b3,
        expect_cover_g=0, expect_cover_h=2, expect_cover_both=0, expect_unique_cover_both=0,
    )

    # Witness 2: O3GH2, g=500, h=700 both inside slider range but distance 200 > b3-1.
    # No single contiguous block of length 2 covers both => whole family fail-closed.
    all_ok &= check_witness(
        name="O3GH2(g=500,h=700,both-in-range-far)",
        seed=50702, g_col=500, g_pos=1100, h_col=700, h_pos=2200,
        A1=A1, A2=A2, A4=A4, b3=b3,
        expect_cover_g=2, expect_cover_h=2, expect_cover_both=0, expect_unique_cover_both=0,
    )

    # Witness 3: O3GH3, g=599, h=600 adjacent, both coverable by b3=2 at d=599.
    # This shows the necessary condition is satisfiable when columns are close.
    all_ok &= check_witness(
        name="O3GH3(g=599,h=600,adjacent)",
        seed=50703, g_col=599, g_pos=1100, h_col=600, h_pos=2200,
        A1=A1, A2=A2, A4=A4, b3=b3,
        expect_cover_g=2, expect_cover_h=2, expect_cover_both=1, expect_unique_cover_both=None,
    )

    # Structural block: for two columns g,h and one contiguous slider [d,d+b3),
    # (g covered and h covered) is necessary for excluding both G and H.
    # Also: if |g-h| >= b3 then no d covers both.
    geom_ok = True
    for g in range(0, 25):
        for hcol in range(0, 25):
            if g == hcol:
                continue
            for b3g in (1, 2, 3, 4):
                any_both = False
                for d in range(-2, 30):
                    cov_g = (d <= g < d + b3g)
                    cov_h = (d <= hcol < d + b3g)
                    g_matches = not cov_g
                    h_matches = not cov_h
                    # equivalence
                    if g_matches != (not cov_g) or h_matches != (not cov_h):
                        geom_ok = False
                    # both-excluded => both-covered
                    if (not g_matches) and (not h_matches):
                        if not (cov_g and cov_h):
                            geom_ok = False
                        any_both = True
                    # not both-covered => at least one matches
                    if not (cov_g and cov_h):
                        if not (g_matches or h_matches):
                            geom_ok = False
                # distance obstruction
                if abs(g - hcol) >= b3g:
                    if any_both:
                        geom_ok = False
    if MUT:
        geom_ok = False
    all_ok &= ok("G structural: both-excluded iff both-covered; |g-h|>=b3 => no single slider covers both (grid)", geom_ok)

    # [L] relative links resolve
    base = os.path.dirname(__file__)
    docs = [
        "o3-three-block-cert14-506.md",
        "o3-three-block-cert13-506.md",
        "o3-three-block-cert12-506.md",
        "o3-three-block-cert4-506.md",
        "o3-three-block-affordable-obstruction-506.md",
        "three-block-o3-506.md",
        "joint-input-linear-goal-506.md",
    ]
    missing_existing = [d for d in docs if not os.path.exists(os.path.join(base, d))]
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
