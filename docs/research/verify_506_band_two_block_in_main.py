#!/usr/bin/env python3
"""Verifier for docs/research/two-block-certificates-506.md (Section 10).

Standard library only.  Run: python3 -I verify_506_band_two_block_in_main.py [--mutate]
Prints OK and exits 0 on success; --mutate makes every block fail (exit 1).
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "two-block-certificates-506.md"

L = 1000
H = 1600
LAM = 999
K = 33
B1 = 17
B2 = 16
S = "A" * 1098 + "C" + "A" * 500 + "C"
F = S[100:100 + LAM]


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while 5 * p5 <= 4 * p4 * x:
        p5 *= 5
        p4 *= 4
        j += 1
    return j


def bitlen(x: int) -> int:
    return x.bit_length()


def kH(Hv: int, Lv: int) -> int:
    return min(klog(Hv), Lv // 2)


def full_H(Lv: int, Hv: int) -> bool:
    k = kH(Hv, Lv)
    return Lv * (3307 ** k) * bitlen(Hv * Lv) <= 32 * Hv * (3136 ** k)


def is_primitive(word: str) -> bool:
    h = len(word)
    for s in range(1, h):
        if word == word[s:] + word[:s]:
            return False
    return True


def count_pattern(pattern: list[tuple[int, str]]) -> tuple[int, list[int]]:
    h = len(S)
    cnt = 0
    occ: list[int] = []
    for y in range(h):
        if all(S[(y + c) % h] == w for c, w in pattern):
            cnt += 1
            occ.append(y)
    return cnt, occ


def block_A(mutate: bool) -> bool:
    ok = True
    # Lemma B1: Full(2L) fails for all L>=400.
    for Lv in range(400, 20001):
        full = full_H(Lv, 2 * Lv)
        expect = False
        if mutate:
            expect = True  # false claim: Full(2L) holds
        if full != expect:
            ok = False
    for Lv in (400, 500, 1000, 1234, 2000, 5000, 10000, 100000, 1000000):
        full = full_H(Lv, 2 * Lv)
        expect = False
        if mutate:
            expect = True
        if full != expect:
            ok = False
    # Exact L=400 anchor
    k0 = kH(800, 400)
    b0 = bitlen(320000)
    lhs = (3307 ** k0) * b0
    rhs = 64 * (3136 ** k0)
    if not (k0 == 29 and b0 == 19 and lhs > rhs):
        ok = False
    # Monotonicity sanity
    prev_k = -1
    prev_b = -1
    for Lv in range(400, 20001):
        k = kH(2 * Lv, Lv)
        b = bitlen(2 * Lv * Lv)
        if k < prev_k or b < prev_b:
            ok = False
        prev_k, prev_b = k, b
    # Band sanity for the fixed instance
    if not (L < H < 2 * L):
        ok = False
    if mutate:
        # force-fail: claim band holds for L=400 too
        if not (400 < H < 2 * 400):
            ok = False
    return ok


def block_B(mutate: bool) -> bool:
    ok = True
    if len(S) != H:
        ok = False
    if [i for i, ch in enumerate(S) if ch == "C"] != [1098, 1599]:
        ok = False
    if not is_primitive(S):
        ok = False
    if F != "A" * 998 + "C":
        ok = False
    if klog(1600) != 33 or kH(1600, L) != 33:
        ok = False
    # c(F)=1, only anchor 100
    cfpat = [(i, F[i]) for i in range(LAM)]
    cf_cnt, cf_occ = count_pattern(cfpat)
    expect_cf = 1
    expect_occ = [100]
    if mutate:
        expect_cf = 2
        expect_occ = [100, 601]
    if cf_cnt != expect_cf or cf_occ != expect_occ:
        ok = False
    # contiguous k_S-mers
    kmer_counts: dict[str, int] = {}
    for s in range(LAM - K + 1):
        p = F[s:s + K]
        if p in kmer_counts:
            continue
        pat = [(j, p[j]) for j in range(K)]
        c, _ = count_pattern(pat)
        kmer_counts[p] = c
    expected_kmers = {"A" * 33: 1534, "A" * 32 + "C": 2}
    if mutate:
        expected_kmers = {"A" * 33: 1534, "A" * 32 + "C": 1}
    if kmer_counts != expected_kmers:
        ok = False
    # end pattern
    end_cols = list(range(B1)) + list(range(LAM - B2, LAM))
    endpat = [(c, F[c]) for c in end_cols]
    end_cnt, end_occ = count_pattern(endpat)
    expect_end = (2, [100, 601])
    if mutate:
        expect_end = (1, [100])
    if (end_cnt, end_occ) != expect_end:
        ok = False
    # family min
    fam_min = min([*kmer_counts.values(), end_cnt])
    if mutate:
        if not (fam_min == 1 and cf_cnt >= 1):
            ok = False
    else:
        if not (fam_min == 2 and cf_cnt == 1):
            ok = False
    return ok


def block_L(mutate: bool) -> bool:
    ok = True
    text = NOTE.read_text(encoding="utf-8")
    links = re.findall(r"\[[^\]]*\]\(([^)]+)\)", text)
    for target in links:
        if target.startswith(("http://", "https://", "mailto:", "#")):
            continue
        path = (NOTE.parent / target.split("#", 1)[0]).resolve()
        if mutate and target.endswith("verify_506_band_two_block_in_main.py"):
            path = NOTE.parent / "missing_verify_506_band_two_block_in_main.py"
        if not path.exists():
            ok = False
    return ok


BLOCKS = (("A", block_A), ("B", block_B), ("L", block_L))


def run_mutation(target: str) -> bool:
    # A mutation is caught if any block returns False when target is mutated.
    for name, fn in BLOCKS:
        if not fn(name == target):
            return False
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        caught = 0
        total = len(BLOCKS)
        for target, _ in BLOCKS:
            if not run_mutation(target):
                caught += 1
                print(f"MUTATE: FAIL block {target}")
            else:
                print(f"MUTATE: did not catch block {target}")
        print(f"MUTATE: caught {caught}/{total} blocks")
        return 1 if caught == total else 0

    all_ok = True
    for name, fn in BLOCKS:
        if not fn(False):
            all_ok = False
            print(f"FAIL block {name}")
    if all_ok:
        print("OK: verify_506_band_two_block_in_main.py passed (A,B,L)")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
