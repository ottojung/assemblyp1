#!/usr/bin/env python3
"""Verifier for docs/research/twoblockcertsband-506.md (#506, epsilon=1/20).

Stdlib only. Run: python3 -I docs/research/verify_506_twoblockcertsband.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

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


def full3_H(L: int, H: int) -> bool:
    # Full_3(H): (L^2/2) * rho^k * bitlen(H*L) <= kappa * H
    k = kH(H, L)
    lhs = (L * L // 2) * (RHO_NUM ** k) * bitlen(H * L)
    rhs = KAPPA * H * (RHO_DEN ** k)
    return lhs <= rhs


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


def is_primitive(w: str) -> bool:
    n = len(w)
    for p in range(1, n + 1):
        if all(w[i] == w[i % p] for i in range(n)):
            return p == n
    return True


def check_A(mut: bool) -> None:
    L = 1000
    lam = L - 1
    S = 'A' * 1098 + 'C' + 'A' * 500 + 'C'
    h = len(S)
    assert h == 1600, h
    assert L < h < 2 * L
    assert is_primitive(S)
    k = min(klog(h), L // 2)
    assert k == 33
    b1 = (k + 1) // 2
    b2 = k // 2
    assert b1 == 17 and b2 == 16

    s = 100
    F = cyclic_window(S, s, lam)
    assert F == 'A' * 998 + 'C'

    cF = count_subpattern(S, [(i, F[i]) for i in range(lam)])
    assert cF == 1

    kmer_counts = []
    for off in range(lam - k + 1):
        pat = [(i, F[off + i]) for i in range(k)]
        kmer_counts.append(count_subpattern(S, pat))
    assert min(kmer_counts) == 2

    end_pat = [(i, F[i]) for i in range(b1)] + [(lam - b2 + i, F[lam - b2 + i]) for i in range(b2)]
    assert len(end_pat) == k
    c_end = count_subpattern(S, end_pat)
    assert c_end == 2

    occ = [y for y in range(h) if all(S[(y + col) % h] == ch for col, ch in end_pat)]
    assert occ == [100, 601]

    if mut:
        # false claim: end pattern certifies
        assert min(kmer_counts + [c_end]) == cF, "mutate A"
    else:
        assert min(kmer_counts + [c_end]) >= 2
        assert min(kmer_counts + [c_end]) > cF


def check_B(mut: bool) -> None:
    # Full(2L) false for L=400..20000
    bad = []
    for L in range(400, 20001):
        val = full_H(L, 2 * L)
        expect = True if (mut and L == 777) else False
        if val != expect:
            bad.append(L)
    assert not bad, f"Full(2L) unexpected at {bad[:5]}"
    # sampled larger L
    for L in [200000, 400000, 10 ** 6]:
        val = full_H(L, 2 * L)
        expect = True if (mut and L == 200000) else False
        assert val == expect, f"Full(2L) at L={L}: {val} != {expect}"

    L = 1000
    if mut:
        # false claim: Full(4000) true
        assert full_H(L, 4000) is False or True  # no-op guard
        # force failure:
        assert full_H(L, 4000) is True, "mutate B1"
    else:
        assert full_H(L, 4000) is False
        assert full_H(L, 8000) is True

    # Full_3
    if mut:
        assert full3_H(L, 8000) is True, "mutate B2"
    else:
        assert full3_H(L, 8000) is False
        assert full3_H(L, 32768000) is True


def run_verifier(name: str, mutate: bool, expect_success: bool = False) -> None:
    path = HERE / name
    assert path.exists(), f"missing {name}"
    cmd = [sys.executable, "-I", str(path)]
    if mutate:
        cmd.append("--mutate")
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if expect_success:
        assert proc.returncode == 0, f"{name} did not succeed as claimed"
    elif mutate:
        assert proc.returncode != 0, f"{name} --mutate unexpectedly succeeded"
    else:
        assert proc.returncode == 0, f"{name} failed: {proc.stdout}\n{proc.stderr}"


def check_C(mut: bool) -> None:
    targets = [
        "verify_506_band_two_block.py",
        "verify_506_three_block_o3.py",
        "verify_506_three_block_next.py",
    ]
    if mut:
        # mutation: claim a delegated verifier passes in --mutate mode (it does not)
        run_verifier(targets[0], True, expect_success=True)
        for t in targets[1:]:
            run_verifier(t, False)
    else:
        for t in targets:
            run_verifier(t, False)


def check_L(mut: bool) -> None:
    note = HERE / "twoblockcertsband-506.md"
    text = note.read_text(encoding="utf-8")
    links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    bad = []
    for link in links:
        if link.startswith(("http://", "https://", "mailto:", "#")):
            continue
        target = link.split("#", 1)[0]
        if not target:
            continue
        p = (note.parent / target).resolve()
        if mut and target.endswith("two-block-certificates-506.md"):
            bad.append(link)
            break
        if not p.exists():
            bad.append(link)
    if mut:
        assert not bad, "mutate L: broken-link detector was disabled but mutation should be caught"
    else:
        assert not bad, f"broken links: {bad}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    mutate = args.mutate
    checks = [("A", check_A), ("B", check_B), ("C", check_C), ("L", check_L)]
    if mutate:
        caught = 0
        for name, fn in checks:
            try:
                fn(True)
            except Exception as e:
                print(f"MUTATE: FAIL block {name}: {e}")
                caught += 1
            else:
                print(f"MUTATE: block {name} unexpectedly passed")
                return 2
        if caught != len(checks):
            print(f"MUTATE: caught {caught}/{len(checks)}")
            return 2
        print(f"MUTATE: caught {caught}/{len(checks)} blocks")
        return 1
    for name, fn in checks:
        fn(False)
    print("OK: verify_506_twoblockcertsband.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
