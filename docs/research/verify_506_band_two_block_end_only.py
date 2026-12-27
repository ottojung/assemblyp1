#!/usr/bin/env python3
"""Verifier for docs/research/band-two-block-end-only-506.md."""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

RHO_NUM = 3307
RHO_DEN = 3136
KAPPA = 32


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while 5 * p5 <= 4 * p4 * x:
        p5 *= 5
        p4 *= 4
        j += 1
    return j


def kH(H: int, L: int) -> int:
    return min(klog(H), L // 2)


def bitlen(n: int) -> int:
    return n.bit_length()


def full_H(L: int, H: int) -> bool:
    k = kH(H, L)
    return L * (RHO_NUM ** k) * bitlen(H * L) <= KAPPA * H * (RHO_DEN ** k)


def H0(h: int, L: int) -> int:
    H = 2 * L
    while H < h:
        H *= 2
    return H


def placements(k: int, lam: int):
    b1 = (k + 1) // 2
    b2 = k // 2
    out = []
    for d in range(k + 1, lam + 1):
        for s in range(0, lam - d + 1):
            left = (s, s + b1)
            right = (s + d - b2, s + d)
            out.append((s, d, left, right))
    return out


def in_D_end(d: int, lam: int) -> bool:
    return d == lam


def in_D_full(k: int, d: int, lam: int) -> bool:
    return (k + 1) <= d <= lam


def check_A(mut: bool) -> None:
    bad = []
    for L in range(400, 2001):
        H = 2 * L
        expect = False
        got = full_H(L, H)
        if mut and L == 777:
            expect = True
        if got != expect:
            bad.append(L)
    for L in list(range(2001, 50001, 137)) + [100000, 200000, 10**6]:
        H = 2 * L
        expect = False
        got = full_H(L, H)
        if mut and L == 100000:
            expect = True
        if got != expect:
            bad.append(L)
    assert not bad, f"Full(2L) unexpected: {bad[:10]}"

    for h in [1001, 1200, 1599, 1600, 1999]:
        L = 1000
        assert L < h < 2 * L
        assert H0(h, L) == 2000
    if mut:
        assert H0(1600, 1000) == 4000


def check_B(mut: bool) -> None:
    cases = [(1000, 1600), (1000, 1001), (400, 401), (400, 799)]
    for L, h in cases:
        assert L < h < 2 * L
        H = H0(h, L)
        assert H == 2 * L
        assert not full_H(L, H)
        lam = L - 1
        k = kH(H, L)
        b1 = (k + 1) // 2
        b2 = k // 2
        ps = placements(k, lam)
        end_only = [(s, d, left, right) for (s, d, left, right) in ps if in_D_end(d, lam)]
        if mut and (L, h) == (1000, 1600):
            # falsely allow an interior placement
            end_only = [(0, lam - 1, (0, b1), (lam - 1 - b2, lam - 1))] + end_only
        assert len(end_only) == 1, (L, h, len(end_only))
        s, d, left, right = end_only[0]
        assert (s, d) == (0, lam)
        assert left == (0, b1)
        assert right == (lam - b2, lam)
        # touches both ends
        assert left[0] == 0
        assert right[1] == lam
        # no other placement is in D_end
        for (s2, d2, _, _) in ps:
            if (s2, d2) != (0, lam):
                assert not in_D_end(d2, lam)
                # it is outside end-regime family: either offset nonzero or span shorter
                assert s2 > 0 or d2 < lam

    # specific B2 parameters
    L, h = 1000, 1600
    H = 2000
    k = kH(H, L)
    assert k == 34
    assert ((k + 1) // 2, k // 2) == (17, 17)
    lam = 999
    s, d, left, right = placements(k, lam)[-1]  # not the one; find end
    matches = [(s, d, left, right) for (s, d, left, right) in placements(k, lam) if d == lam]
    assert matches == [(0, 999, (0, 17), (982, 999))]
    if mut:
        assert matches[0][0] == 1


def check_C(mut: bool) -> None:
    L = 1000
    # Full regime example
    H = 8000
    assert full_H(L, H)
    lam = L - 1
    k = kH(H, L)
    ps = placements(k, lam)
    full_family = [(s, d) for (s, d, _, _) in ps if in_D_full(k, d, lam)]
    # many placements: all valid placements are in D_full when full
    assert len(full_family) == len(ps)
    assert len(full_family) > 1000
    if mut:
        assert len(full_family) == 1

    # band scales: not full
    for H in [2000, 4000]:
        assert not full_H(L, H)
        k2 = kH(H, L)
        ps2 = placements(k2, lam)
        end_only = [(s, d) for (s, d, _, _) in ps2 if in_D_end(d, lam)]
        assert end_only == [(0, lam)]
        # but there are many placements total (geometric), only one affordable
        assert len(ps2) > 1000
    if mut:
        assert full_H(1000, 2000)


def check_L(mut: bool) -> None:
    base = Path(__file__).resolve().parent
    text = (base / 'band-two-block-end-only-506.md').read_text(encoding='utf-8')
    links = re.findall(r'\[[^\]]+\]\(([^)#?]+)', text)
    missing = []
    for link in links:
        if link.startswith('http') or link.startswith('mailto:'):
            continue
        target = (base / link).resolve()
        if not target.exists():
            missing.append(link)
    if mut:
        missing.append('nonexistent-506.md')
    assert not missing, f'missing links: {missing}'


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()

    checks = [
        ('A', check_A),
        ('B', check_B),
        ('C', check_C),
        ('L', check_L),
    ]
    failed = []
    for name, fn in checks:
        try:
            fn(args.mutate)
            print(f'[{name}] PASS')
        except Exception as e:
            print(f'[{name}] FAIL: {e}')
            failed.append(name)
    if failed:
        print(f'FAIL: {len(failed)} blocks failed: {failed}')
        return 1
    print(f'OK: {len(checks)} checks passed ({", ".join(name for name, _ in checks)})')
    return 0


if __name__ == '__main__':
    sys.exit(main())
