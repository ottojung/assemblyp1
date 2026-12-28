#!/usr/bin/env python3
"""Verifier for km-hygiene-row29-506.md (M2 #506, epsilon=1/20 only).

Checks that the row-29/K_M hygiene note matches the quantified K_M source
(km-quantified-506.md) and makes required dependencies explicit.
No new math: arithmetic checks mirror the cited km-quantified bound.
"""

from __future__ import annotations

import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NOTE = ROOT / "km-hygiene-row29-506.md"
KM = ROOT / "km-quantified-506.md"
MAP = ROOT / "list-completeness-map-v2-506.md"


def read(p: Path) -> str:
    assert p.exists(), f"missing: {p}"
    return p.read_text(encoding="utf-8")


def need(h: int) -> int:
    return 2 * h + h * max(1, (h - 1).bit_length()) + 1


def primes_upto(n: int):
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0:2] = bytearray(b"\x00\x00")
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            step = p
            start = p * p
            sieve[start:n + 1:step] = bytearray(len(range(start, n + 1, step)))
    return [p for p in range(2, n + 1) if sieve[p]]


def xh_and_ph(h: int):
    n = need(h)
    s = 0
    pcount = 0
    x = 2
    # incrementally extend prime search by doubling bound
    bound = 32
    primes = primes_upto(bound)
    idx = 0
    while True:
        while idx < len(primes):
            p = primes[idx]
            idx += 1
            pcount += 1
            s += (p.bit_length() - 1)
            x = p
            if s >= n:
                return x, pcount, n, s
        bound *= 2
        primes = primes_upto(bound)
        # recompute from scratch for simplicity (h <= 20000 is cheap)
        s = 0
        pcount = 0
        x = 2
        idx = 0
        for p in primes:
            pcount += 1
            s += (p.bit_length() - 1)
            x = p
            if s >= n:
                return x, pcount, n, s


def xh_fast(h: int):
    n = need(h)
    # sieve once up to a safe upper bound for h <= 20000
    # X(h) <= 8*(h*log2(h)+2*h)+64 is checked in km-quantified; use that as bound
    bound = int(8 * (h * math.log2(h) + 2 * h) + 64) + 5
    s = 0
    pcount = 0
    x = 2
    for p in primes_upto(bound):
        pcount += 1
        s += (p.bit_length() - 1)
        x = p
        if s >= n:
            return x, pcount, n, s
    raise AssertionError(f"prime bound too small for h={h}")


def check_km_bound() -> None:
    # Sampled arithmetic check matching km-quantified formula/values.
    # Full range h<=20000 is verified by verify_506_km_quantified.py (cited source).
    samples = [2, 3, 4, 5, 10, 100, 1000, 20000]
    ratios = []
    for h in samples:
        x, ph, nneed, sx = xh_fast(h)
        total = x * x.bit_length() + ph * (h ** 3 + 3 * h * h + 4 * h) + h * h + h
        ratio = total / (h ** 4)
        ratios.append((h, total, ratio, x, ph, nneed))
        assert total <= 20 * (h ** 4), (h, total, 20 * h ** 4)
        assert nneed == 2 * h + h * max(1, (h - 1).bit_length()) + 1
        assert sx >= nneed
    # Known max from km-quantified: h=2, total=190, ratio=11.875
    h, total, ratio, x, ph, nneed = ratios[0]
    assert h == 2 and total == 190 and x == 11 and ph == 5 and nneed == 7
    assert abs(ratio - 11.875) < 1e-9, ratio


def check_note() -> None:
    note = read(NOTE)
    km = read(KM)
    v2 = read(MAP)

    # required scope markers
    for s in [
        "epsilon = 1/20",
        "No new mathematical claim",
        "joint-input-linear-goal-506.md",
    ]:
        assert s in note, s
    assert ("No closure claim" in note) or ("no closure claim" in note) or ("No milestone closure claim" in note), "missing no-closure claim"

    # row-29 dependency markers
    for s in [
        "Row 29",
        "monotone lap",
        "R-V2-5",
        "rows 17–24 and 29 exceeds `2^4140`, or",
        "K_M > 2^4123",
        "17500 k K_M",
        "C_LO(k)` is quoted at `K_M = 10^9`",
    ]:
        assert s in note, s

    # explicit quantified K_M formulas/values
    for s in [
        "K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h",
        "K_M^{res}(h) <= 20*h^4",
        "K_M_word(h) <= 20 * C_word(c0) * h^4",
        "K_M^{res} := 20",
        "K_M := 20 * C_word(c0)",
        "max `T/h^4 = 11.875` at `h=2`",
    ]:
        assert s in note, s

    # B-independence and word-RAM dependence explicit
    norm = " ".join(note.split())
    for s in [
        "B-independence (Lemma M / K_M)",
        "B-independence (row 29)",
        "do **not** depend on the ambient upper bound `B`",
        "Guard M condition used by the tournament is",
        "receives neither `h` nor `B`",
        "Word-RAM dependence",
        "R-BG-1",
        "C_word(c0)",
        "residue-arithmetic operations",
        "O(1/c0)",
    ]:
        assert s in note or s in norm, s

    # remaining hygiene obligations listed as checkboxes
    assert note.count("- [x] ") >= 4, "expected completed hygiene checkboxes"
    assert note.count("- [ ] ") >= 3, "expected remaining hygiene checkboxes"
    for s in [
        "Row 29 constant: source explicit via R-MLC-1; v2 map wording still judgement.",
        "R-MLC-1",
        "C_Q(Q)=160000*(8*Q^2*16^Q+2)",
        "monotone-lap-cq-506.md",
        "Rows 17–24 constants still unquantified",
        "K_M asymptotic branch is imported-RS-envelope evidence",
    ]:
        assert s in note, s

    # consistency with km-quantified source
    for s in [
        "K_M^{res}(h) <= 20*h^4",
        "K_M_word(h) <= 20 * C_word(c0) * h^4",
        "20 * C_word(c0)",
        "11.875",
    ]:
        assert s in km, f"km-quantified missing expected value/formula: {s}"

    # consistency with v2 map dependency
    assert "row 29 and `K_M <= 2^4123` in the equality caveats (R-V2-5)" in v2
    assert "judgement: rows 17–24 and 29" in v2
    assert "`K_M` is not quantified; `C_LO(k)` is quoted at `K_M = 10^9`" in v2


def main() -> None:
    check_note()
    check_km_bound()
    print("verify_506_km_hygiene_row29: OK")


if __name__ == "__main__":
    main()
