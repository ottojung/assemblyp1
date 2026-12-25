#!/usr/bin/env python3
"""Verifier for docs/research/band-two-block-506.md."""
from __future__ import annotations

import argparse
import math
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
    # L * rho^k * bitlen(H*L) <= kappa * H
    return L * (RHO_NUM ** k) * bitlen(H * L) <= KAPPA * H * (RHO_DEN ** k)


def check_A(mut: bool) -> None:
    # Lemma B1: Full(2L) fails for all L>=400.
    # Exhaustive 400..20000 and sampled up to 10^6.
    bad = []
    for L in range(400, 20001):
        H = 2 * L
        val = full_H(L, H)
        expect = False
        if mut and L == 777:
            expect = True
        if val != expect:
            bad.append(L)
    # sampled larger L
    for L in list(range(20001, 100001, 137)) + [200000, 400000, 10**6]:
        H = 2 * L
        val = full_H(L, H)
        expect = False
        if mut and L == 200000:
            expect = True
        if val != expect:
            bad.append(L)
    assert not bad, f"Full(2L) unexpected values at L samples: {bad[:10]}"

    # monotonicity sanity: k(2L) and bitlen(2L^2) nondecreasing on range
    prev_k = -1
    prev_bl = -1
    for L in range(400, 5001):
        H = 2 * L
        k = kH(H, L)
        bl = bitlen(H * L)
        assert k >= prev_k
        assert bl >= prev_bl
        prev_k, prev_bl = k, bl
    # specific anchor
    L = 400
    H = 800
    k = kH(H, L)
    assert k == 29
    # rho^29 * 19 > 64
    lhs = (RHO_NUM ** k) * bitlen(H * L)
    rhs = 64 * (RHO_DEN ** k)  # kappa*H/L = 64
    assert bitlen(H * L) == 19
    assert lhs > rhs
    if mut:
        # force a bad claim: say it holds at 400
        assert lhs <= rhs, "mutate A"


def cyclic_window(S: str, s: int, length: int) -> str:
    h = len(S)
    return ''.join(S[(s + i) % h] for i in range(length))


def count_subpattern(S: str, positions: list[tuple[int, str]]) -> int:
    h = len(S)
    c = 0
    for y in range(h):
        ok = True
        for col, ch in positions:
            if S[(y + col) % h] != ch:
                ok = False
                break
        if ok:
            c += 1
    return c


def smallest_period(w: str) -> int:
    n = len(w)
    for p in range(1, n + 1):
        if all(w[i] == w[i % p] for i in range(n)):
            return p
    return n


def is_primitive(w: str) -> bool:
    return smallest_period(w) == len(w)


def check_B(mut: bool) -> None:
    L = 1000
    lam = L - 1
    S = 'A' * 1098 + 'C' + 'A' * 500 + 'C'
    h = len(S)
    assert h == 1600
    assert L < h < 2 * L
    assert is_primitive(S)
    k = min(klog(h), L // 2)
    assert k == 33
    b1 = (k + 1) // 2
    b2 = k // 2
    assert b1 == 17
    assert b2 == 16
    assert b1 + b2 == k

    s = 100
    F = cyclic_window(S, s, lam)
    assert F == 'A' * 998 + 'C'
    assert smallest_period(F) == lam  # non-run (period lambda, much larger than tau)
    tau = (lam - (L // 2)) // 2  # p_R(L) = floor((L-1-floor(L/2))/2)
    assert tau == 249
    assert smallest_period(F) > tau

    # c(F)
    cF = count_subpattern(S, [(i, F[i]) for i in range(lam)])
    assert cF == 1

    # contiguous k-mers
    kmer_counts = []
    for off in range(lam - k + 1):
        pat = [(i, F[off + i]) for i in range(k)]
        kmer_counts.append(count_subpattern(S, pat))
    assert min(kmer_counts) == 2
    # the two types
    assert kmer_counts[0] == count_subpattern(S, [(i, 'A') for i in range(k)])  # A^33
    assert kmer_counts[-1] == count_subpattern(S, [(i, 'A') for i in range(k - 1)] + [(k - 1, 'C')])

    # end pattern
    end_pat = [(i, F[i]) for i in range(b1)] + [(lam - b2 + i, F[lam - b2 + i]) for i in range(b2)]
    assert len(end_pat) == k
    c_end = count_subpattern(S, end_pat)
    assert c_end == 2
    # explicit occurrence positions
    occ = []
    for y in range(h):
        ok = True
        for col, ch in end_pat:
            if S[(y + col) % h] != ch:
                ok = False
                break
        if ok:
            occ.append(y)
    assert occ == [100, 601]

    # end-regime family minimum >=2
    all_counts = list(kmer_counts) + [c_end]
    if mut:
        # false claim: end pattern certifies
        assert min(all_counts) == cF, "mutate B"
    else:
        assert min(all_counts) >= 2
        assert min(all_counts) > cF


def check_L(mut: bool) -> None:
    note = Path(__file__).with_name('band-two-block-506.md')
    text = note.read_text()
    # find markdown links
    links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
    bad = []
    for link in links:
        if link.startswith('http') or link.startswith('#') or link.startswith('mailto:'):
            continue
        target = link.split('#')[0]
        if not target:
            continue
        p = (note.parent / target).resolve()
        if mut and target.endswith('two-block-certificates-506.md'):
            # mutation: wrongly treat existing link as missing
            bad.append(link)
            break
        if not p.exists():
            bad.append(link)
    if mut:
        assert not bad, "mutate L: broken-link detector was disabled but mutation should be caught"
    else:
        assert not bad, f"broken links: {bad}"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    checks = [
        ('A', check_A),
        ('B', check_B),
        ('L', check_L),
    ]
    if args.mutate:
        caught = 0
        for name, fn in checks:
            try:
                fn(True)
            except Exception as e:
                print(f'MUTATE: FAIL block {name}: {e}')
                caught += 1
            else:
                print(f'MUTATE: block {name} unexpectedly passed')
                sys.exit(2)
        if caught != len(checks):
            print(f'MUTATE: caught {caught}/{len(checks)}')
            sys.exit(2)
        print(f'MUTATE: caught {caught}/{len(checks)} blocks')
        sys.exit(1)
    for name, fn in checks:
        fn(False)
    print('OK: verify_506_band_two_block.py passed (A,B,L)')


if __name__ == '__main__':
    main()
