#!/usr/bin/env python3
"""Verifier for the Lemma M need-bound arithmetic fact (#506 M2, corrected packet).

Checks the settled arithmetic used in tournament-bgl-506.md Lemma M:
  need(h) = 2*h + h*ceil(log2 h) + 1
  h! <= h^h <= 2^(h*ceil(log2 h))
  4^h * h! < 2^need(h)
for h = 2..20000 and spot-checks larger h.

No M2 closure claim; this is a local arithmetic support fact only.
Run with: python3 -I docs/research/verify_506_lemma_m_need_bound_fix.py
"""
from __future__ import annotations

import math
import sys


def ceil_log2(h: int) -> int:
    # ceil(log2(h)) for integer h >= 2; equals bit_length of h-1.
    assert h >= 2
    return (h - 1).bit_length()


def need(h: int) -> int:
    return 2 * h + h * ceil_log2(h) + 1


def check() -> None:
    # Boundary/representative values.
    assert ceil_log2(2) == 1
    assert need(2) == 2 * 2 + 2 * 1 + 1
    assert ceil_log2(3) == 2
    assert ceil_log2(4) == 2
    assert ceil_log2(5) == 3

    for h in range(2, 20001):
        n = need(h)
        clog = ceil_log2(h)
        # ceil(log2 h) characterization
        assert 2 ** (clog - 1) < h <= 2 ** clog
        # factorial/power bounds
        hf = math.factorial(h)
        assert hf <= h ** h
        assert h ** h <= 2 ** (h * clog)
        # main inequality
        lhs = (4 ** h) * hf
        rhs = 2 ** n
        assert lhs < rhs
        assert rhs - lhs > 0

    # Larger spot checks (asymptotic range, arithmetic only).
    for h in [20001, 50000, 100000, 200000, 10**6]:
        n = need(h)
        clog = ceil_log2(h)
        assert 2 ** (clog - 1) < h <= 2 ** clog
        # exact bound chain in log2 form
        lhs_log2 = 2 * h + math.lgamma(h + 1) / math.log(2)
        rhs_log2 = n
        assert lhs_log2 < rhs_log2
        # symbolic bound: h! <= h^h <= 2^(h*clog), so 4^h*h! <= 2^(2*h+h*clog) < 2^need
        assert 2 * h + h * clog < n

    print("OK")


def mutate() -> None:
    # Missing the 2*h term (dropping the 4^h factor) should fail.
    bad = []
    for h in range(2, 200):
        n_bad = h * ceil_log2(h) + 1  # missing 2*h
        if (4 ** h) * math.factorial(h) < 2 ** n_bad:
            pass
        else:
            bad.append(h)
    if not bad:
        print("MUTATION UNDETECTED: missing 2*h term")
        sys.exit(1)
    print(f"MUTATION FAIL: missing 2*h breaks at h={bad[0]} etc. ({len(bad)} cases)")

    # Wrong clog (floor instead of ceil) should break the key step h <= 2^clog.
    bad2 = []
    for h in range(2, 500):
        clog_floor = h.bit_length() - 1  # floor(log2 h)
        if h <= 2 ** clog_floor:
            pass
        else:
            bad2.append(h)
    if not bad2:
        print("MUTATION UNDETECTED: floor-log step")
        sys.exit(1)
    print(f"MUTATION FAIL: floor-log step breaks at h={bad2[0]} etc. ({len(bad2)} cases)")
    sys.exit(1)


if __name__ == "__main__":
    if "--mutate" in sys.argv:
        mutate()
    check()
