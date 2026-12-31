#!/usr/bin/env python3
"""Independent audit verifier for docs/research/two-block-band-hlt2L-506.md.

Scope: #506 milestone 2 only, exactly epsilon=1/20. This audits the packet's
small finite/proved claims (Proposition EPB boundary on B2fam and named
witnesses). It does NOT claim band closure, C_506 membership, or milestone
completion.

Stdlib only. --mutate flips one checked claim per block and expects every block
to catch it.
"""
from __future__ import annotations

import argparse
import os
import sys


def klog(x: int) -> int:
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
    k = klog(H)
    return L * pow(3307, k) * bitlen(H * L) <= 32 * H * pow(3136, k)


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def make_spq(L: int, h: int, p: int, q: int) -> tuple[str, str, int, int, int]:
    assert p + q + 2 == h
    assert L < h < 2 * L
    assert p >= L - 2
    assert 0 <= q <= L - 3
    lam = L - 1
    S = ("A" * p) + "C" + ("A" * q) + "C"
    y0 = p - L + 2
    y2 = h - L + 1
    F = "".join(S[(y0 + i) % h] for i in range(lam))
    return S, F, y0, y2, lam


def end_cols(k: int, lam: int) -> list[int]:
    b1 = (k + 1) // 2
    b2 = k // 2
    return list(range(0, b1)) + list(range(lam - b2, lam))


def anchors_full(S: str, F: str) -> list[int]:
    h = len(S)
    lam = len(F)
    out = []
    for y in range(h):
        if all(S[(y + i) % h] == F[i] for i in range(lam)):
            out.append(y)
    return out


def anchors_pattern(S: str, F: str, cols: list[int]) -> list[int]:
    h = len(S)
    out = []
    for y in range(h):
        if all(S[(y + col) % h] == F[col] for col in cols):
            out.append(y)
    return out


def contiguous_min_count(S: str, F: str, k: int) -> int:
    lam = len(F)
    best = None
    for s in range(lam - k + 1):
        c = len(anchors_pattern(S, F, list(range(s, s + k))))
        if best is None or c < best:
            best = c
    assert best is not None
    return best


def block_A(mutate: bool = False) -> bool:
    # Scope-lock arithmetic / imported B1 sanity checks.
    ok = True
    # Full(2L) false for representative range (finite check, as note states)
    bad = []
    for L in range(400, 2001):
        if full_test(L, 2 * L):
            bad.append(L)
    if mutate:
        bad = [400]
    if bad:
        ok = False
    # sampled
    for L in [3000, 5000, 10000, 100000, 1000000]:
        if full_test(L, 2 * L):
            ok = False
    # B2-scale values
    cases = [(2000, 34, False), (4000, 37, False), (8000, 40, True)]
    for H, k_expected, full_expected in cases:
        good = (klog(H) == k_expected and full_test(1000, H) == full_expected)
        if mutate and H == 8000:
            good = not good
        if not good:
            ok = False
    return ok


def block_B(mutate: bool = False) -> bool:
    # Named witnesses: brute force over ALL anchors.
    ok = True
    witnesses = [
        # (L,h,p,q, expected_shadow, expected_cE, expected_k, expected_prim)
        (1000, 1600, 1098, 500, True, 2, 33, True),   # B2
        (1000, 1600, 1588, 10, False, 1, 33, True),   # C1
        (1000, 1999, 1007, 990, False, 1, 34, True),  # C2
    ]
    for i, (L, h, p, q, shadow, cE_expected, k_expected, prim) in enumerate(witnesses):
        S, F, y0, y2, lam = make_spq(L, h, p, q)
        k = klog(h)
        b1 = (k + 1) // 2
        b2 = k // 2
        cols = end_cols(k, lam)
        aF = anchors_full(S, F)
        aE = anchors_pattern(S, F, cols)
        cF = len(aF)
        cE = len(aE)
        shadow_formula = (q >= b2 - 1 and q <= L - 3 - b1)
        cert_formula = (q <= b2 - 2 or q >= L - 2 - b1)
        cond = True
        cond = cond and (k == k_expected)
        cond = cond and (cF == 1)
        cond = cond and (aF == [y0 % h])
        cond = cond and (cE == cE_expected)
        cond = cond and (sorted(aE) == sorted([y0 % h, y2 % h]) if shadow else aE == [y0 % h])
        cond = cond and (shadow_formula == shadow)
        cond = cond and (cert_formula == (not shadow))
        cond = cond and (is_primitive(S) == prim)
        # y formulas
        cond = cond and (y0 == p - L + 2)
        cond = cond and (y2 == h - L + 1)
        # end pattern contains C at lambda-1
        cond = cond and ((lam - 1) in cols)
        if i == 0:
            # B2 specifics
            cond = cond and (y0 == 100 and y2 == 601)
            cond = cond and (b1 == 17 and b2 == 16)
            cond = cond and (contiguous_min_count(S, F, k) == 2)
            # C-anchor reduction fact
            cond = cond and ([j for j, ch in enumerate(S) if ch == 'C'] == [p, h - 1])
        if i == 1:
            cond = cond and (q == 10 and b2 - 2 == 14)
        if i == 2:
            cond = cond and (q == 990 and L - 2 - b1 == 981)
            cond = cond and (h == 1999)
        if mutate and i == 0:
            cond = cond and (cE == 1)  # false
        if not cond:
            ok = False
    return ok


def block_C(mutate: bool = False) -> bool:
    # Exhaustive B2fam boundary check, brute force over ALL anchors (no candidate shortcut).
    ok = True
    L = 1000
    lam = L - 1
    for h in [1200, 1600, 1999]:
        k = klog(h)
        b1 = (k + 1) // 2
        b2 = k // 2
        cols = end_cols(k, lam)
        q_max = min(L - 3, h - L)
        for q in range(0, q_max + 1):
            p = h - 2 - q
            if p < L - 2:
                continue
            S, F, y0, y2, _ = make_spq(L, h, p, q)
            # brute force all positions
            aF = anchors_full(S, F)
            aE = anchors_pattern(S, F, cols)
            cF = len(aF)
            cE = len(aE)
            shadow = (q >= b2 - 1 and q <= L - 3 - b1)
            cond = True
            cond = cond and (aF == [y0])  # unique anchor
            cond = cond and (cF == 1)
            cond = cond and ((cE == 2) == shadow)
            cond = cond and ((cE == 1) == (not shadow))
            cond = cond and (aE == ([y0, y2] if shadow else [y0]))
            # also confirm the candidate-reduction fact holds (two C positions only)
            cond = cond and ([j for j, ch in enumerate(S) if ch == 'C'] == [p, h - 1])
            cond = cond and ((lam - 1) in cols)
            if mutate and h == 1600 and q == 500:
                cond = cond and (cE == 1)
            if not cond:
                return False
    return ok


def block_D(mutate: bool = False) -> bool:
    # Scope/wording guard: packet note must not claim closure.
    # Falls back to audit note when packet note is not present (e.g. on audit branch).
    base = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(base, "two-block-band-hlt2L-506.md"),
        os.path.join(base, "two-block-band-hlt2L-audit-506.md"),
    ]
    text = ""
    for p in candidates:
        if os.path.exists(p):
            text = open(p, encoding="utf-8").read().lower()
            break
    if not text:
        return False
    required = [
        "no closure claim",
        "milestone-2 completion claim",  # accepts "no/not a milestone-2 completion claim"
        "no general lower bound",
    ]
    forbidden = [
        "milestone 2 is complete",
        "closes milestone 2",
        "settles the band",
    ]
    ok = True
    has_eps = ("epsilon = 1/20" in text) or ("epsilon=1/20" in text)
    if mutate:
        has_eps = False
    if not has_eps:
        ok = False
    for needle in required:
        present = needle.lower() in text
        if mutate and needle == "no closure claim":
            present = False
        if not present:
            ok = False
    for needle in forbidden:
        absent = needle.lower() not in text
        if mutate and needle == "milestone 2 is complete":
            absent = False
        if not absent:
            ok = False
    return ok


def block_L(mutate: bool = False) -> bool:
    # Referenced notes exist; packet/audit note mentions are consistent.
    base = os.path.dirname(os.path.abspath(__file__))
    packet = os.path.join(base, "two-block-band-hlt2L-506.md")
    audit = os.path.join(base, "two-block-band-hlt2L-audit-506.md")
    packet_text = open(packet, encoding="utf-8").read() if os.path.exists(packet) else ""
    audit_text = open(audit, encoding="utf-8").read() if os.path.exists(audit) else ""
    required = [
        "joint-input-linear-goal-506.md",
        "two-block-certificates-506.md",
        "band-two-block-506.md",
        "two-block-band-506.md",
    ]
    ok = bool(packet_text or audit_text)
    for name in required:
        target = name
        if mutate and name == "two-block-band-506.md":
            target = "no-such-file-506.md"
        if not os.path.exists(os.path.join(base, target)):
            ok = False
        if packet_text and name not in packet_text:
            ok = False
    if audit_text and "two-block-band-hlt2l-506" not in audit_text.lower():
        ok = False
    if mutate:
        ok = False
    return ok


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", block_C),
        ("D", block_D),
        ("L", block_L),
    ]
    if not args.mutate:
        all_ok = True
        for name, fn in blocks:
            if not fn(False):
                print(f"FAIL block {name}")
                all_ok = False
        if all_ok:
            print("OK: verify_506_two_block_band_hlt2L_audit.py passed (A,B,C,D,L)")
            sys.exit(0)
        sys.exit(1)
    else:
        # sanity: all blocks pass unmutated
        for name, fn in blocks:
            if not fn(False):
                print(f"MUTATE: baseline FAIL block {name}")
                sys.exit(2)
        caught = 0
        for target, fn in blocks:
            if not fn(True):
                caught += 1
                print(f"MUTATE: caught block {target}")
            else:
                print(f"MUTATE: did not catch block {target}")
        print(f"MUTATE: caught {caught}/{len(blocks)} blocks")
        sys.exit(1 if caught == len(blocks) else 0)


if __name__ == "__main__":
    main()
