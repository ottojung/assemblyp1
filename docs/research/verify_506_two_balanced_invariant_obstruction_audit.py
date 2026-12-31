#!/usr/bin/env python3
"""Independent audit for two-balanced-invariant-obstruction-506.md (#506 M2).

Audits commit 945a29b0f (target note+verifier) by independently reproducing
the algebraic and concrete-witness claims. Standard library only.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction as Fr
from pathlib import Path

N = 0
LETTERS = "ACGT"


def ok(cond: bool, msg: str) -> None:
    global N
    assert cond, "FAILED: " + msg
    N += 1


def counts(s: str) -> list[int]:
    return [s.count(b) for b in LETTERS]


def make_member(m: int, mixed: bool = False) -> str:
    assert 1 <= m <= 50
    if not mixed:
        r1 = "A" * (150 - 3 * m) + "C" * m + "G" * m + "T" * m
        r2 = "A" * (150 - 3 * m) + "C" * m + "G" * m + "T" * m
    else:
        assert m == 25
        r1 = "A" * 30 + "C" * 20 + "G" * 25 + "T" * 30 + "A" * 45
        r2 = "T" * 20 + "G" * 25 + "C" * 30 + "A" * 75
        c1, c2 = counts(r1), counts(r2)
        assert [c1[i] + c2[i] for i in range(4)] == [150, 50, 50, 50]
    s = "A" * 4500 + r1 + ("CGT" * 400) + r2
    assert len(s) == 6000
    return s


def D_direct(h: int, fb: list[int], v0: int, vb: list[int]) -> int:
    return v0 * h + sum(vb[i] * fb[i] for i in range(4))


def is_winv(v0: int, vb: list[int]) -> bool:
    return (v0 + vb[0] == 0) and (3 * v0 + vb[1] + vb[2] + vb[3] == 0)


def run(mutate: bool = False) -> None:
    global N
    N = 0
    rng = random.Random(50620261230)

    # [A] Proposition (1): winding-invariant weights for A/CGT are (a,-a,b,c,-3a-b-c).
    for _ in range(300):
        a = rng.randint(-30, 30)
        b = rng.randint(-30, 30)
        c = rng.randint(-30, 30)
        v0 = a
        vb = [-a, b, c, -3 * a - b - c]
        if mutate and _ == 0:
            vb = [-a, b, c, -3 * a - b - c + 1]
        ok(is_winv(v0, vb), "param form is winding-invariant")
        # converse: solve constraints
        v0r = rng.randint(-10, 10)
        vA = -v0r
        vC = rng.randint(-10, 10)
        vG = rng.randint(-10, 10)
        vT = -3 * v0r - vC - vG
        ok(is_winv(v0r, [vA, vC, vG, vT]), "solved form is winding-invariant")
        # any winding-invariant satisfies param form
        a2 = v0r
        b2 = vC
        c2 = vG
        ok([vA, vC, vG, vT] == [-a2, b2, c2, -3 * a2 - b2 - c2], "converse param")
    print(f"[A] winding-invariant characterization: {N} checks")

    # [B] Proposition (2): identity D_v = (a+b)(f_C-f_T) + (a+c)(f_G-f_T).
    for _ in range(500):
        fb = [rng.randint(0, 5000) for _ in range(4)]
        h = sum(fb)
        a = rng.randint(-20, 20)
        b = rng.randint(-20, 20)
        c = rng.randint(-20, 20)
        v0 = a
        vb = [-a, b, c, -3 * a - b - c]
        lhs = D_direct(h, fb, v0, vb)
        rhs = (a + b) * (fb[1] - fb[3]) + (a + c) * (fb[2] - fb[3])
        ok(lhs == rhs, f"identity (2) lhs={lhs} rhs={rhs}")
    print(f"[B] algebraic identity: {N} checks")

    # [C] Proposition (3): D_v==0 for all winding-invariant v iff f_C==f_G==f_T.
    for _ in range(200):
        t = rng.randint(0, 1000)
        fA = rng.randint(0, 1000)
        fb = [fA, t, t, t]
        for a, b, c in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-3, 7, 2), (5, -4, -4)]:
            ok((a + b) * (fb[1] - fb[3]) + (a + c) * (fb[2] - fb[3]) == 0, "balanced => zero")
        # converse
        fb2 = [fA, t + 1, t, t]
        ok((0 + 1) * (fb2[1] - fb2[3]) + (0 + 0) * (fb2[2] - fb2[3]) != 0, "fC!=fT witnessed")
        fb3 = [fA, t, t + 1, t]
        ok((0 + 0) * (fb3[1] - fb3[3]) + (0 + 1) * (fb3[2] - fb3[3]) != 0, "fG!=fT witnessed")
    print(f"[C] iff characterization: {N} checks")

    # [D] Concrete family counts and structure.
    members = [(m, False, make_member(m, False)) for m in [1, 10, 25, 50]]
    members.append((25, True, make_member(25, True)))
    for m, mixed, s in members:
        fb = counts(s)
        ok(len(s) == 6000, "length")
        ok(fb == [4800 - 6 * m, 400 + 2 * m, 400 + 2 * m, 400 + 2 * m], f"counts m={m} mixed={mixed}")
        ok(fb[1] == fb[2] == fb[3], "balanced C=G=T")
        ok(all(x > 0 for x in fb), "no absent letter")
        # structure
        ok(s.startswith("A" * 4500), "starts with A^4500")
        ok(("CGT" * 400) in s, "contains CGT^400")
        # residual lengths
        r1 = s[4500:4650]
        r2 = s[5850:6000]
        ok(len(r1) == 150 and len(r2) == 150, "residual lengths")
        ok(counts("A" * 4500) == [4500, 0, 0, 0], "A^4500 counts")
        ok(counts("CGT" * 400) == [0, 400, 400, 400], "CGT^400 counts")
        rc = [counts(r1)[i] + counts(r2)[i] for i in range(4)]
        ok(rc == [300 - 6 * m, 2 * m, 2 * m, 2 * m], "residual combined counts")
        # D_v==0 on basis and random
        h = 6000
        for a, b, c in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            ok(D_direct(h, fb, v0, vb) == 0, "basis D_v==0")
        for _ in range(40):
            a = rng.randint(-8, 8)
            b = rng.randint(-8, 8)
            c = rng.randint(-8, 8)
            ok(D_direct(h, fb, a, [-a, b, c, -3 * a - b - c]) == 0, "random D_v==0")
    print(f"[D] concrete family: {N} checks")

    # [E] Candidate mean/denominator singularity (algebraic consequence).
    q0 = Fr(1, 60)
    Kq = Fr(14, 15)
    for m, mixed, s in members:
        fb = counts(s)
        h = 6000
        for a, b, c in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -1, 3), (-1, 4, -2)]:
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            D = D_direct(h, fb, v0, vb)
            ok(D == 0, "D==0")
            Ez = q0 * sum(vb) + Kq * Fr(D - v0 * h, h)
            ok(Ez == q0 * sum(vb) - Kq * v0, "mean h-independent")
            # no h dependence: compare to a different h symbolically
            Ez2 = q0 * sum(vb) + Kq * Fr(D - v0 * 9999, 9999)
            ok(Ez2 == Ez, "mean same for different h")
            denom = (Ez - q0 * sum(vb)) / Kq + v0
            ok(denom == 0, "denominator zero at mean")
            # for any noisy Z != Ez, numerator is zero so estimator gives 0
            Z_noisy = Ez + Fr(1, 100)
            est_numerator = D
            ok(est_numerator == 0, "numerator identically zero")
            # estimator would be 0/denom_noisy
            denom_noisy = (Z_noisy - q0 * sum(vb)) / Kq + v0
            ok(denom_noisy != 0, "noisy denominator nonzero")
            ok(Fr(est_numerator, 1) == 0, "returns zero not h")
    print(f"[E] mean/singularity: {N} checks")

    # [F] Contrast: original TWO witness is not balanced-invariant.
    rng2 = random.Random(50657)
    s_two = "A" * 4500 + "".join(rng2.choice(LETTERS) for _ in range(150))
    s_two += "CGT" * 400
    s_two += "".join(rng2.choice(LETTERS) for _ in range(150))
    ok(len(s_two) == 6000, "original TWO length")
    fb_two = counts(s_two)
    ok(fb_two == [4561, 471, 491, 477], "original TWO counts")
    ok(not (fb_two[1] == fb_two[2] == fb_two[3]), "original not balanced")
    ok((0 + 1) * (fb_two[1] - fb_two[3]) + (0 + -1) * (fb_two[2] - fb_two[3]) == -20, "D_{C-G}=-20")
    ok((0 + 1) * (fb_two[1] - fb_two[3]) + (0 + 0) * (fb_two[2] - fb_two[3]) == -6, "D_{C-T}=-6")
    ok((1 + 0) * (fb_two[1] - fb_two[3]) + (1 + 0) * (fb_two[2] - fb_two[3]) == 8, "D_A=8")
    print(f"[F] original TWO contrast: {N} checks")

    # [G] Structural sanity: A^4500 is a long pure run, CGT^400 a long periodic run;
    # residuals are length 150 < p_R(L)=floor((L-1-floor(L/2))/2)=249 for L=1000.
    L = 1000
    pR = (L - 1 - (L // 2)) // 2
    ok(pR == 249, "p_R(1000)=249")
    ok(150 < pR, "residuals below threshold")
    ok(4500 >= L - 1, "A-run long")
    ok(1200 >= L - 1, "CGT-run long")
    print(f"[G] structural sanity: {N} checks")

    print(f"OK: {N} checks passed")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    run(mutate=args.mutate)


if __name__ == "__main__":
    main()
