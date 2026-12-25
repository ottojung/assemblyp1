#!/usr/bin/env python3
"""Verifier for docs/research/band-witness-506.md.

Exact finite/arithmetic checks for the parameterized band shadow family.
Prints OK on success. --mutate flips one checked claim and must fail.
"""
from __future__ import annotations

import argparse
import os
import re
import sys


NOTE = "band-witness-506.md"


def klog(x: int) -> int:
    # largest j >= 0 with 5^j <= 4^j * x
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


def b1(k: int) -> int:
    return (k + 1) // 2


def b2(k: int) -> int:
    return k // 2


def cyclic_word(p: int, q: int) -> str:
    return ("A" * p) + "C" + ("A" * q) + "C"


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n // 2 + 1):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def find_all_cyclic(s: str, pat: str) -> set[int]:
    """Start positions y in Z_n where s[(y+j) mod n] == pat[j] for all j."""
    n = len(s)
    m = len(pat)
    if m > n:
        return set()
    doubled = s + s
    out = set()
    start = 0
    while True:
        idx = doubled.find(pat, start, n + m)
        if idx < 0 or idx >= n:
            break
        out.add(idx)
        start = idx + 1
    return out


def count_substring_cyclic(s: str, pat: str) -> int:
    return len(find_all_cyclic(s, pat))


def contiguous_kmers(window: str, k: int) -> list[str]:
    return [window[i:i + k] for i in range(len(window) - k + 1)]


def end_pattern(window: str, k: int) -> tuple[list[int], list[str]]:
    lam = len(window)
    B1 = b1(k)
    B2 = b2(k)
    offsets = list(range(0, B1)) + list(range(lam - B2, lam))
    chars = [window[i] for i in offsets]
    return offsets, chars


def count_pattern_blocks(s: str, offsets: list[int], chars: list[str]) -> int:
    """Exact cyclic count of a pattern given by sorted offsets and chars."""
    n = len(s)
    if not offsets:
        return n
    # split into maximal contiguous runs
    runs = []
    i = 0
    while i < len(offsets):
        j = i
        while j + 1 < len(offsets) and offsets[j + 1] == offsets[j] + 1:
            j += 1
        runs.append((offsets[i], "".join(chars[i:j + 1])))
        i = j + 1
    # pick longest run to generate candidate anchors y (offset o means s[y+o..] = run)
    chosen = max(runs, key=lambda r: len(r[1]))
    o0, pat0 = chosen
    starts = find_all_cyclic(s, pat0)  # positions z with s[z:z+len] == pat0
    anchors = {(z - o0) % n for z in starts}
    doubled = s + s
    out = 0
    for y in anchors:
        ok = True
        for o, chs in runs:
            m = len(chs)
            # cyclic substring at y+o
            st = y + o
            if st + m <= 2 * n:
                got = doubled[st:st + m]
            else:
                got = "".join(s[(st + t) % n] for t in range(m))
            if got != chs:
                ok = False
                break
        if ok:
            out += 1
    return out


def valid(L: int, k: int, p: int, q: int) -> bool:
    h = p + q + 2
    return (L >= 6 and 2 <= k <= L // 2 and p >= L - 2
            and k <= q <= L - 3 - b1(k) and L < h < 2 * L)


def family_params():
    out = []
    seen = set()
    for L in [6, 7, 8, 13, 20, 50, 100, 399, 400, 401, 999, 1000, 2000]:
        maxk = L // 2
        ks_cand = [2, 3, max(2, min(maxk, 5)), max(2, min(maxk, 17)),
                   max(2, min(maxk, 33)), maxk]
        for k in ks_cand:
            if k < 2 or k > maxk:
                continue
            for (p, q) in [(L - 1, k), (L - 2, L - 3 - b1(k)),
                           (L, (k + L - 3 - b1(k)) // 2),
                           (L + 50, k)]:
                if valid(L, k, p, q):
                    t = (L, k, p, q)
                    if t not in seen:
                        seen.add(t)
                        out.append(t)
    for t in [(400, 29, 450, 60), (1000, 33, 1098, 500),
              (1000, 33, 1005, 80)]:
        if valid(*t) and t not in seen:
            seen.add(t)
            out.append(t)
    return out


def check_A(params, mutate: bool) -> None:
    assert params
    for (L, k, p, q) in params:
        h = p + q + 2
        assert L < h < 2 * L
        assert p >= L - 2
        assert k <= q <= L - 3 - b1(k)
        s = cyclic_word(p, q)
        assert len(s) == h
        prim = is_primitive(s)
        if p == q:
            assert not prim
        else:
            assert prim
        s0 = p - (L - 2)
        F = s[s0:s0 + L - 1]
        assert F == ("A" * (L - 2)) + "C"
        cF = count_substring_cyclic(s, F)
        if mutate and (L, k, p, q) == params[0]:
            assert cF == 2, "mutate A did not fail as expected"
        assert cF == 1, (L, k, p, q, cF)


def check_B(params, mutate: bool) -> None:
    for idx, (L, k, p, q) in enumerate(params):
        s = cyclic_word(p, q)
        s0 = p - (L - 2)
        F = s[s0:s0 + L - 1]
        assert count_substring_cyclic(s, F) == 1
        kmers = contiguous_kmers(F, k)
        minc = min(count_substring_cyclic(s, km) for km in kmers)
        if mutate and idx == 0:
            assert minc == 1, "mutate B did not fail as expected"
        assert minc >= 2, (L, k, p, q, minc)


def check_C(params, mutate: bool) -> None:
    for idx, (L, k, p, q) in enumerate(params):
        s = cyclic_word(p, q)
        s0 = p - (L - 2)
        F = s[s0:s0 + L - 1]
        assert count_substring_cyclic(s, F) == 1
        offs, chars = end_pattern(F, k)
        cE = count_pattern_blocks(s, offs, chars)
        kmers = contiguous_kmers(F, k)
        min_kmer = min(count_substring_cyclic(s, km) for km in kmers)
        d_end_min = min(min_kmer, cE)
        if mutate and idx == 0:
            assert cE == 1, "mutate C did not fail as expected"
        assert cE >= 2, (L, k, p, q, cE)
        assert d_end_min >= 2, (L, k, p, q, d_end_min)


def check_D(mutate: bool) -> None:
    # B2-like instance from band-two-block-506.md
    L, p, q, k = 1000, 1098, 500, 33
    h = p + q + 2
    assert h == 1600
    assert L < h < 2 * L
    s = cyclic_word(p, q)
    s0 = p - (L - 2)
    F = s[s0:s0 + L - 1]
    assert F == ("A" * 998) + "C"
    assert count_substring_cyclic(s, F) == 1
    assert valid(L, k, p, q)
    offs, chars = end_pattern(F, k)
    cE = count_pattern_blocks(s, offs, chars)
    if mutate:
        assert cE == 1, "mutate D did not fail as expected"
    assert cE == 2
    min_kmer = min(count_substring_cyclic(s, km)
                   for km in contiguous_kmers(F, k))
    assert min_kmer >= 2


def check_L(mutate: bool) -> None:
    note_path = os.path.join(os.path.dirname(__file__), NOTE)
    text = open(note_path, encoding="utf-8").read()
    links = re.findall(r'\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)', text)
    missing = []
    for link in links:
        if link.startswith("http://") or link.startswith("https://") or link.startswith("mailto:"):
            continue
        target = os.path.normpath(os.path.join(os.path.dirname(note_path), link))
        if mutate and not missing:
            target = target + ".missing"
        if not os.path.exists(target):
            missing.append(link)
    if mutate:
        assert missing, "mutate L did not fail as expected"
    assert not missing, f"missing links: {missing}"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    params = family_params()
    blocks = [
        ("A", lambda m: check_A(params, m)),
        ("B", lambda m: check_B(params, m)),
        ("C", lambda m: check_C(params, m)),
        ("D", lambda m: check_D(m)),
        ("L", lambda m: check_L(m)),
    ]
    if args.mutate:
        caught = 0
        for name, fn in blocks:
            try:
                fn(True)
            except AssertionError:
                caught += 1
            else:
                print(f"MUTATE: block {name} NOT caught")
        print(f"MUTATION: {caught}/{len(blocks)} blocks caught")
        sys.exit(1 if caught == len(blocks) else 0)
    for name, fn in blocks:
        fn(False)
    print("OK")


if __name__ == "__main__":
    main()
