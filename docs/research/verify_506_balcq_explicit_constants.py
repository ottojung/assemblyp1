#!/usr/bin/env python3
"""Verifier for docs/research/balcq-explicit-constants-506.md.

Finite exact arithmetic checks for row 19 (BALC, Q=2) constants.
Prints OK on success. --mutate breaks one claimed constant/inequality.

Usage:
  python3 -I docs/research/verify_506_balcq_explicit_constants.py
  python3 -I docs/research/verify_506_balcq_explicit_constants.py --mutate
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction


def C_thresh(Q: int) -> int:
    return (2**28) * (Q + 1) ** 2


def nearfull_generator(Q: int) -> dict[str, int]:
    r_Q = Q.bit_length()  # floor(log2(Q)) + 1
    R_Q = 6 * (2**r_Q)
    C_Q = 8 * Q * Q * R_Q * R_Q * (r_Q + 10 + math.ceil(math.log2(128 * Q * r_Q * (4**r_Q))))
    A_Q = 32 + math.ceil(math.log2(C_Q + 1))
    return {"r_Q": r_Q, "R_Q": R_Q, "C_Q": C_Q, "Cp": C_Q + 1, "A_Q": A_Q}


def fulllen_generator(Q: int) -> dict[str, int]:
    R_Q = 2 ** (Q * Q)
    C_Q = 8 * Q * Q * R_Q * R_Q * (Q + 10 + math.ceil(math.log2(128 * Q * Q * (4 ** (Q * Q)))))
    A_Q = 16 + math.ceil(math.log2(C_Q + 1))
    return {"R_Q": R_Q, "C_Q": C_Q, "Cp": C_Q + 1, "A_Q": A_Q}


def check(name: str, cond: bool, block: str, failures: list[str]) -> None:
    if not cond:
        failures.append(f"{block}: {name}")


def run_checks(mutant: str | None = None) -> list[str]:
    failures: list[str] = []

    # Block A: row 19 (Q=2) threshold constant
    b = "A"
    c2 = C_thresh(2)
    if mutant == "A":
        c2 = 2**28 * 8  # wrong (Q+1)^2
    check("C_thresh(2) == 2^28*9", c2 == (2**28) * 9, b, failures)
    check("C_thresh(2) == 2_415_919_104", c2 == 2_415_919_104, b, failures)
    # all Q=1..6 values (context)
    expected = {
        1: 1_073_741_824,
        2: 2_415_919_104,
        3: 4_294_967_296,
        4: 6_710_886_400,
        5: 9_663_676_416,
        6: 13_153_337_344,
    }
    for Q, val in expected.items():
        got = C_thresh(Q)
        if mutant == "A2" and Q == 2:
            got += 1
        check(f"C_thresh({Q}) value", got == val, b, failures)

    # Block B: frequency-union and per-group/vote bounds
    b = "B"
    Q = 2
    c = C_thresh(2)
    union = Fraction(2**17 * (Q + 1) ** 2, c)
    if mutant == "B":
        union = Fraction(1, 32)
    check("frequency union == 1/2048 for Q=2", union == Fraction(1, 2048), b, failures)
    check("frequency union <= 1/64", union <= Fraction(1, 64), b, failures)
    for Q in range(1, 7):
        u = Fraction(2**17 * (Q + 1) ** 2, C_thresh(Q))
        check(f"union bound <= 1/64 for Q={Q}", u <= Fraction(1, 64), b, failures)
        check(f"union bound exact power-of-two for Q={Q}", u == Fraction(1, 2**11), b, failures)
    # per-group and vote
    check("per-group <= 1/32 (1/64+1/64)", Fraction(1, 64) + Fraction(1, 64) <= Fraction(1, 32), b, failures)
    ok_vote = True
    for t in range(3, 200):
        g = t + 2
        vote = Fraction(2**g, 1) * Fraction(1, 16) ** (Fraction(g, 2))
        # 2^g * (1/16)^(g/2) = 2^g * 2^(-2g) = 2^-g
        expected_vote = Fraction(1, 2**g)
        delta = Fraction(1, 2**t)
        if mutant == "B2" and t == 10:
            expected_vote = Fraction(1, 2**t)
        if not (vote == expected_vote and vote <= delta / 4):
            ok_vote = False
            check(f"vote bound t={t}", False, b, failures)
            break
    if ok_vote:
        check("vote bound for t=3..199", True, b, failures)

    # Block C: separation / endpoint margins
    b = "C"
    for L in range(2, 500):
        e = Fraction(1, 256 * L * L)
        margin16 = 16 * e
        sep = Fraction(1, 4 * L * L)
        if mutant == "C" and L == 10:
            margin16 = sep
        check(f"16e < 1/(4L^2) L={L}", margin16 < sep, b, failures) if L in (2, 3, 10, 100, 499) else None
        # universal symbolic check
        assert 16 * Fraction(1, 256 * L * L) < Fraction(1, 4 * L * L)
        assert 8 * e == Fraction(1, 32 * L * L)
    # distinct rationals c/h in 5h<6L, Q<=6
    for L in range(2, 120):
        hmin = L
        hmax = max(L, (6 * L - 1) // 5)  # h < 6L/5
        rats = []
        for h in range(hmin, hmax + 1):
            if 5 * h >= 6 * L:
                continue
            for cnum in range(1, 7):
                rats.append(Fraction(cnum, h))
        # check pairwise distinctness
        for i in range(len(rats)):
            for j in range(i + 1, len(rats)):
                if mutant == "C2" and L == 10 and i == 0 and j == 1:
                    continue
                assert rats[i] != rats[j]
                diff = abs(rats[i] - rats[j])
                assert diff > Fraction(1, 4 * L * L)

    # Block D: threshold grid spacing
    b = "D"
    Q = 2
    for L in range(2, 200):
        bbits = math.ceil(math.log2(L))
        a = math.ceil(math.sqrt(16 * L * bbits))
        # centers spaced by 8a, expanded bands width 6a
        centers = [Fraction(29, 300) * L + (8 * j + 4) * a for j in range(Q + 1)]
        for i in range(len(centers)):
            for j in range(i + 1, len(centers)):
                gap = abs(centers[j] - centers[i])
                if mutant == "D" and L == 10 and i == 0 and j == 1:
                    gap = Fraction(0, 1)
                check(f"center gap >= 8a L={L} i={i} j={j}", gap >= 8 * a, b, failures) if L == 2 else None
                assert gap >= 8 * a
        # disjoint expanded bands: distance between centers > 6a
        for i in range(len(centers) - 1):
            assert centers[i + 1] - centers[i] == 8 * a
            assert 8 * a > 6 * a

    # Block E: imported generator constants for Q=2 (and formula sanity Q=1..6)
    b = "E"
    nf2 = nearfull_generator(2)
    fl2 = fulllen_generator(2)
    if mutant == "E":
        nf2 = dict(nf2)
        nf2["Cp"] = 460800
    check("nearfull Q=2 r_Q", nf2["r_Q"] == 2, b, failures)
    check("nearfull Q=2 R_Q", nf2["R_Q"] == 24, b, failures)
    check("nearfull Q=2 C_Q", nf2["C_Q"] == 460800, b, failures)
    check("nearfull Q=2 C'_Q", nf2["Cp"] == 460801, b, failures)
    check("nearfull Q=2 A_Q", nf2["A_Q"] == 51, b, failures)
    check("fulllen Q=2 R_Q", fl2["R_Q"] == 16, b, failures)
    check("fulllen Q=2 C_Q", fl2["C_Q"] == 237568, b, failures)
    check("fulllen Q=2 C'_Q", fl2["Cp"] == 237569, b, failures)
    check("fulllen Q=2 A_Q", fl2["A_Q"] == 34, b, failures)
    # full table sanity
    nf_expected = {
        1: (1, 12, 23040, 23041, 47),
        2: (2, 24, 460800, 460801, 51),
        3: (2, 24, 1078272, 1078273, 53),
        4: (3, 48, 8847360, 8847361, 56),
        5: (3, 48, 13824000, 13824001, 56),
        6: (3, 48, 20570112, 20570113, 57),
    }
    fl_expected = {
        1: (2, 640, 641, 26),
        2: (16, 237568, 237569, 34),
        3: (512, 792723456, 792723457, 46),
        4: (65536, 31336081391616, 31336081391617, 61),
        5: (33554432, 17338858565376409600, 17338858565376409601, 80),
        6: (68719476736, 137364196253712239975989248, 137364196253712239975989249, 103),
    }
    for Q, (r, R, CQ, Cp, AQ) in nf_expected.items():
        got = nearfull_generator(Q)
        check(f"nearfull Q={Q}", (got["r_Q"], got["R_Q"], got["C_Q"], got["Cp"], got["A_Q"]) == (r, R, CQ, Cp, AQ), b, failures)
    for Q, (R, CQ, Cp, AQ) in fl_expected.items():
        got = fulllen_generator(Q)
        check(f"fulllen Q={Q}", (got["R_Q"], got["C_Q"], got["Cp"], got["A_Q"]) == (R, CQ, Cp, AQ), b, failures)

    # Block F: explicit end-to-end certification count (row 19 / Q=2)
    b = "F"
    Q = 2
    c = C_thresh(Q)
    for L in range(2, 200):
        for t in range(3, 60):
            m = c * (L**3)
            g = t + 2
            cert_reads = (m + 1) * g
            sufficient = 2 * (c + 1) * (L**3) * (t + 2)
            if mutant == "F" and L == 10 and t == 5:
                sufficient = cert_reads - 1
            ok = sufficient >= 2 * cert_reads
            if L < 6 and t < 6:
                check(f"cert half sufficient L={L} t={t}", ok, b, failures)
            if not ok:
                failures.append(f"{b}: cert half sufficient L={L} t={t}")
                return failures
            # also the n/2 guard form
            ok2 = (m + 1) * g <= sufficient // 2
            if not ok2:
                failures.append(f"{b}: n/2 guard L={L} t={t}")
                return failures
    # crude packaged constant
    C_end = 10 * (c + 1)
    if mutant == "F2":
        C_end = 10 * c
    check("C_end Q=2 value", C_end == 24_159_191_050, b, failures)
    # C_end * L^3 * t covers certification half? need C_end*L^3*t >= 2*(c+1)*L^3*(t+2)
    # i.e. 10*t >= 2*(t+2) => 10*t >= 2t+4 => 8t >= 4 => t>=1. Yes for t>=3.
    for t in range(3, 200):
        assert 10 * (c + 1) * t >= 2 * (c + 1) * (t + 2)

    return failures


def main() -> int:
    mutant = None
    if "--mutate" in sys.argv:
        i = sys.argv.index("--mutate")
        mutant = sys.argv[i + 1] if i + 1 < len(sys.argv) else "A"
    failures = run_checks(mutant)
    if failures:
        print("MUTATION FAIL" if mutant else "FAIL")
        for f in failures:
            print(" -", f)
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
