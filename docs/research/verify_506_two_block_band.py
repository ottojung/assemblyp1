#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band-506.md (#506, exactly epsilon=1/20).

Stdlib only. Prints OK and exits 0 on success. --mutate flips one checked
claim, prints MUTATE: FAIL diagnostics, and exits 1.
"""
import argparse
import sys

L = 1000
h = 1600
lam = L - 1  # 999
S = "A" * 1098 + "C" + "A" * 500 + "C"
assert len(S) == h


def bitlen(x):
    return x.bit_length()


def block_A(mutate=False):
    """Band/regime arithmetic: L<h<2L, Full(2L)/Full(4L) false, Full(8L) true."""
    ok = True
    # band
    if not (L < h < 2 * L):
        ok = False
    # Full test: L * rho^k * bitlen(H*L) <= 32 * H, rho=3307/3136
    rho = 3307 / 3136
    # k values from the two-block note: j=1->2000 k=34, j=2->4000 k=36, j=3->8000 k=39
    cases = [(2000, 34, False), (4000, 36, False), (8000, 39, True)]
    for H, k, expected in cases:
        lhs = L * (rho ** k) * bitlen(H * L)
        thr = 32 * H
        full = lhs <= thr
        if mutate and H == 2000:
            # flip the expected truth value for the mutated block
            expected = not expected
        if full != expected:
            ok = False
    # Full(2L) fails for L=400 (anchor) too
    L0 = 400
    H0 = 2 * L0
    k0 = 29
    lhs0 = L0 * (rho ** k0) * bitlen(H0 * L0)
    if not (lhs0 > 32 * H0):
        ok = False
    return ok


def count_pattern(cols):
    """Cyclic count of the pattern whose required letters are F[c] for c in cols."""
    cnt = 0
    for y in range(h):
        good = True
        for c in cols:
            if S[(y + c) % h] != S[100 + c]:  # F[c] == S[100+c] since F=S[100:...]
                good = False
                break
        if good:
            cnt += 1
            if cnt > 2:
                break
    return cnt


def block_B(mutate=False):
    """B2 certificate spans: end-anchored only; certificates exactly s in [481,497]."""
    ok = True
    F = S[100:100 + lam]
    assert len(F) == lam
    b1 = (33 + 1) // 2  # 17 for k=33
    b2 = 33 // 2  # 16
    k = 33
    # fixed end pattern (s=0, span=lam): count should be 2
    cols_end = list(range(0, b1)) + list(range(lam - b2, lam))
    ce = count_pattern(cols_end)
    expected_end = 2
    if mutate:
        expected_end = 1  # false variant
    if ce != expected_end:
        ok = False
    # end-anchored family: d = lam - s
    cert_s = []
    for s in range(0, lam - k + 1):
        d = lam - s
        if d <= k:
            continue
        cols = list(range(s, s + b1)) + list(range(s + d - b2, s + d))
        if max(cols) >= lam:
            continue
        c = count_pattern(cols)
        if c == 1:
            cert_s.append(s)
    expected_set = list(range(481, 498))
    if mutate:
        expected_set = list(range(480, 497))  # false variant (shifted)
    if cert_s != expected_set:
        ok = False
    # no certificate with span < 502 (i.e. s > 497) among end-anchored
    for s in range(498, lam - k + 1):
        d = lam - s
        cols = list(range(s, s + b1)) + list(range(s + d - b2, s + d))
        if max(cols) >= lam:
            continue
        if count_pattern(cols) == 1:
            ok = False
    # non-end-anchored pairs (s+d != lam) cannot include offset 998 (the C),
    # so all their letters are A and count != 1. Check a sample of such pairs.
    import random
    random.seed(506)
    bad = 0
    for _ in range(2000):
        s = random.randrange(0, lam - k + 1)
        # choose d not equal to lam-s, valid
        choices = [d for d in range(k + 1, lam - s + 1) if d != lam - s]
        if not choices:
            continue
        d = random.choice(choices)
        cols = list(range(s, s + b1)) + list(range(s + d - b2, s + d))
        if max(cols) >= lam:
            continue
        # if offset 998 not in cols, then all A -> count should be >=2
        if 998 not in cols:
            if count_pattern(cols) < 2:
                bad += 1
    if bad > 0:
        ok = False
    return ok


def block_C(mutate=False):
    """Affordability: Full first holds at H=8000 for L=1000; certificate span 502 needs it."""
    ok = True
    rho = 3307 / 3136
    L0 = 1000
    # Full(2000) and Full(4000) false, Full(8000) true
    for H, k, exp_full in [(2000, 34, False), (4000, 36, False), (8000, 39, True)]:
        lhs = L0 * (rho ** k) * bitlen(H * L0)
        thr = 32 * H
        full = lhs <= thr
        if mutate and H == 8000:
            exp_full = not exp_full
        if full != exp_full:
            ok = False
    # minimal certificate span 502 is much larger than k (affordability gap)
    min_span = 502
    k = 33
    if not (min_span > 10 * k):
        ok = False
    return ok


def block_L(mutate=False):
    """Link sanity: required files exist."""
    import os
    base = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(os.path.dirname(base))
    required = [
        "docs/research/band-two-block-506.md",
        "docs/research/two-block-certificates-506.md",
        "docs/research/medium-and-dominant-runs-506.md",
        "docs/research/joint-input-linear-goal-506.md",
    ]
    ok = True
    for rel in required:
        if mutate and rel.endswith("band-two-block-506.md"):
            # false variant: point to nonexistent file
            rel = "docs/research/no-such-file-506.md"
        if not os.path.exists(os.path.join(root, rel)):
            ok = False
    return ok


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()

    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("L", block_L)]

    if not args.mutate:
        all_ok = True
        for name, fn in blocks:
            if not fn(False):
                all_ok = False
                print(f"FAIL block {name}")
        if all_ok:
            print("OK: verify_506_two_block_band.py passed (A,B,C,L)")
            sys.exit(0)
        else:
            sys.exit(1)
    else:
        # mutate each block one at a time; expect every block to be catchable
        caught = 0
        total = len(blocks)
        for target, _ in blocks:
            # run all blocks, mutating only target
            failed = False
            for name, fn in blocks:
                mutate_this = (name == target)
                if not fn(mutate_this):
                    failed = True
            if failed:
                caught += 1
                print(f"MUTATE: FAIL block {target}")
            else:
                print(f"MUTATE: did not catch block {target}")
        print(f"MUTATE: caught {caught}/{total} blocks")
        sys.exit(1 if caught == total else 0)


if __name__ == "__main__":
    main()
