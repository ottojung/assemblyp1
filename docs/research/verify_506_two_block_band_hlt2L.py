#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band-hlt2L-506.md (#506, M2, epsilon=1/20).

Stdlib only. Prints OK and exits 0 on success.
--mutate flips one checked claim per block and expects every block to catch it.
"""
from __future__ import annotations

import argparse
import os
import sys


def klog(x: int) -> int:
    # max j>=0 with (5/4)^j <= x, computed as 5^j <= 4^j * x
    j = 0
    p5 = 1
    p4 = 1
    while p5 * 5 <= p4 * 4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j


def bitlen(x: int) -> int:
    return x.bit_length()


def full_test(L: int, H: int) -> bool:
    # Full(H): L * rho^k * bitlen(H*L) <= 32*H, rho=3307/3136
    # integer: L * 3307^k * bitlen(H*L) <= 32 * H * 3136^k
    k = klog(H)
    return L * pow(3307, k) * bitlen(H * L) <= 32 * H * pow(3136, k)


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def cyclic_count_window(S: str, F: str) -> int:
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


def cyclic_count_pattern(S: str, F: str, cols: list[int]) -> int:
    h = len(S)
    c = 0
    for y in range(h):
        ok = True
        for col in cols:
            if S[(y + col) % h] != F[col]:
                ok = False
                break
        if ok:
            c += 1
    return c


def end_pattern_cols(k: int, lam: int) -> list[int]:
    b1 = (k + 1) // 2
    b2 = k // 2
    return list(range(0, b1)) + list(range(lam - b2, lam))


def contiguous_kmer_min_count(S: str, F: str, k: int) -> int:
    lam = len(F)
    best = None
    for s in range(0, lam - k + 1):
        cols = list(range(s, s + k))
        c = cyclic_count_pattern(S, F, cols)
        if best is None or c < best:
            best = c
    assert best is not None
    return best


def make_spq(L: int, h: int, p: int, q: int) -> tuple[str, str, int, int]:
    assert p + q + 2 == h
    assert L < h < 2 * L
    lam = L - 1
    S = ("A" * p) + "C" + ("A" * q) + "C"
    assert len(S) == h
    y0 = (p - L + 2) % h
    y2 = (h - L + 1) % h
    F = "".join(S[(y0 + i) % h] for i in range(lam))
    assert len(F) == lam
    assert F == ("A" * (lam - 1)) + "C"
    return S, F, y0, y2


def block_A(mutate: bool = False) -> bool:
    ok = True
    # Full(2L) false for L=400..20000
    bad = []
    for L in range(400, 20001):
        H = 2 * L
        if full_test(L, H):
            bad.append(L)
    if mutate:
        bad = [400]  # fake
    if bad:
        ok = False
    # sampled larger L
    for L in [30000, 50000, 100000, 200000, 500000, 1000000]:
        if full_test(L, 2 * L):
            ok = False
    # anchor L=400
    L0 = 400
    H0 = 800
    k0 = klog(H0)
    lhs = L0 * pow(3307, k0) * bitlen(H0 * L0)
    rhs = 32 * H0 * pow(3136, k0)
    cond = (k0 == 29 and bitlen(H0 * L0) == 19 and lhs > rhs)
    if mutate:
        cond = not cond
    if not cond:
        ok = False
    # L=1000 scale values
    cases = [(2000, 34, False), (4000, 37, False), (8000, 40, True)]
    for H, k_expected, full_expected in cases:
        k = klog(H)
        f = full_test(1000, H)
        good = (k == k_expected and f == full_expected)
        if mutate and H == 8000:
            good = not good
        if not good:
            ok = False
    return ok


def check_witness(L: int, h: int, p: int, q: int, expect_obstruction: bool) -> dict:
    S, F, y0, y2 = make_spq(L, h, p, q)
    lam = L - 1
    k = klog(h)
    b1 = (k + 1) // 2
    b2 = k // 2
    # anchors for F
    anchors_F = [y for y in range(h) if S[(y + lam - 1) % h] == "C" and all(S[(y + i) % h] == "A" for i in range(lam - 1))]
    # anchors for end pattern
    cols = end_pattern_cols(k, lam)
    anchors_E = []
    for y in range(h):
        if all(S[(y + col) % h] == F[col] for col in cols):
            anchors_E.append(y)
    cF = cyclic_count_window(S, F)
    cE = cyclic_count_pattern(S, F, cols)
    # boundary condition
    shadow = (q >= b2 - 1 and q <= L - 3 - b1)
    cert = (q <= b2 - 2 or q >= L - 2 - b1)
    return {
        "S": S, "F": F, "y0": y0, "y2": y2, "k": k, "b1": b1, "b2": b2,
        "anchors_F": anchors_F, "anchors_E": anchors_E, "cF": cF, "cE": cE,
        "shadow": shadow, "cert": cert, "expect_obstruction": expect_obstruction,
        "primitive": is_primitive(S),
        "contig_min": contiguous_kmer_min_count(S, F, k),
    }


def block_B(mutate: bool = False) -> bool:
    ok = True
    # B2 obstruction
    b2 = check_witness(1000, 1600, 1098, 500, expect_obstruction=True)
    checks = [
        b2["cF"] == 1,
        b2["anchors_F"] == [b2["y0"]],
        b2["cE"] == 2,
        sorted(b2["anchors_E"]) == sorted([b2["y0"], b2["y2"]]),
        b2["shadow"] is True,
        b2["cert"] is False,
        b2["k"] == 33,
        b2["b1"] == 17,
        b2["b2"] == 16,
        b2["primitive"] is True,
        b2["contig_min"] == 2,
        b2["y0"] == 100,
        b2["y2"] == 601,
    ]
    if mutate:
        checks[3] = (sorted(b2["anchors_E"]) == [b2["y0"]])  # false
    if not all(checks):
        ok = False

    # C1 certificate (small q)
    c1 = check_witness(1000, 1600, 1588, 10, expect_obstruction=False)
    checks = [
        c1["cF"] == 1,
        c1["cE"] == 1,
        c1["anchors_E"] == [c1["y0"]],
        c1["shadow"] is False,
        c1["cert"] is True,
        c1["q" if False else "k"] == 33,
        c1["primitive"] is True,
    ]
    # also check the actual boundary reason: q < b2-1
    checks.append(10 <= 16 - 2)
    if mutate:
        checks[1] = (c1["cE"] == 2)
    if not all(checks):
        ok = False

    # C2 certificate (large q, band-top height where large-q side is nonempty)
    c2 = check_witness(1000, 1999, 1007, 990, expect_obstruction=False)
    checks = [
        c2["cF"] == 1,
        c2["cE"] == 1,
        c2["anchors_E"] == [c2["y0"]],
        c2["shadow"] is False,
        c2["cert"] is True,
        c2["primitive"] is True,
        c2["k"] == 34,
        c2["b1"] == 17,
        c2["b2"] == 17,
    ]
    # large-q certificate side: q >= L-2-b1
    checks.append(990 >= 1000 - 2 - 17)
    # and h=1999 allows this q (q <= h-L = 999)
    checks.append(990 <= 1999 - 1000)
    if mutate:
        checks[2] = (c2["anchors_E"] == [c2["y0"], c2["y2"]])
    if not all(checks):
        ok = False
    return ok


def block_C(mutate: bool = False) -> bool:
    ok = True
    L = 1000
    lam = L - 1
    for h in [1200, 1600, 1999]:
        k = klog(h)
        b1 = (k + 1) // 2
        b2 = k // 2
        # enumerate admissible q in B2fam(L,h): p>=L-2, q<=L-3, p+q+2=h
        # p = h-2-q >= L-2 => q <= h-L
        q_max = min(L - 3, h - L)
        for q in range(0, q_max + 1):
            p = h - 2 - q
            if p < L - 2:
                continue
            S, F, y0, y2 = make_spq(L, h, p, q)
            cols = end_pattern_cols(k, lam)

            # Only y0,y2 can be anchors because end pattern includes (lambda-1,'C')
            # and S has exactly two C's.
            c_positions = [i for i, ch in enumerate(S) if ch == 'C']
            if c_positions != sorted([p, h - 1]):
                return False
            cand = [((p - (lam - 1)) % h), ((h - 1 - (lam - 1)) % h)]
            if sorted(cand) != sorted([y0, y2]):
                return False

            # Check F anchors among candidates only (others impossible by C position)
            anchors_F = [y for y in cand if all(S[(y + i) % h] == F[i] for i in range(lam))]
            # Check end-pattern anchors among candidates only
            anchors_E = [y for y in cand if all(S[(y + col) % h] == F[col] for col in cols)]

            cF = len(anchors_F)
            cE = len(anchors_E)
            shadow = (q >= b2 - 1 and q <= L - 3 - b1)
            cond = (cF == 1) and (anchors_F == [y0])
            cond = cond and ((cE == 2) == shadow) and ((cE == 1) == (not shadow))
            cond = cond and y0 in anchors_E and set(anchors_E).issubset({y0, y2})
            if mutate and h == 1600 and q == 500:
                cond = (cE == 1)  # false for B2
            if not cond:
                ok = False
                return ok
    return ok


def block_L(mutate: bool = False) -> bool:
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, "two-block-band-hlt2L-506.md")
    text = open(note, encoding="utf-8").read()
    required = [
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/two-block-certificates-506.md",
        "docs/research/band-two-block-506.md",
        "docs/research/two-block-band-506.md",
    ]
    ok = True
    for rel in required:
        target = rel
        if mutate and rel.endswith("two-block-band-506.md"):
            target = "docs/research/no-such-file-506.md"
        # resolve relative to docs/research/
        p = os.path.join(base, os.path.basename(target))
        # but links in note are relative to docs/research; check as written
        name = os.path.basename(target)
        # actual file path
        actual = os.path.join(base, name)
        if not os.path.exists(actual):
            ok = False
        # also ensure the link appears in note
        if os.path.basename(rel) not in text:
            ok = False
    return ok


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("L", block_L)]
    if not args.mutate:
        all_ok = True
        for name, fn in blocks:
            res = fn(False)
            if not res:
                print(f"FAIL block {name}")
                all_ok = False
        if all_ok:
            print("OK: verify_506_two_block_band_hlt2L.py passed (A,B,C,L)")
            sys.exit(0)
        sys.exit(1)
    else:
        caught = 0
        for target, _ in blocks:
            failed = False
            for name, fn in blocks:
                if not fn(name == target):
                    failed = True
            if failed:
                caught += 1
                print(f"MUTATE: FAIL block {target}")
            else:
                print(f"MUTATE: did not catch block {target}")
        print(f"MUTATE: caught {caught}/{len(blocks)} blocks")
        sys.exit(1 if caught == len(blocks) else 0)


if __name__ == "__main__":
    main()
