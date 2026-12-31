#!/usr/bin/env python3
"""Finite checks for two-balanced-invariant-obstruction-506.md (#506 M2).

Standard library only. Exact integers and Fractions throughout.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction as Fr
from pathlib import Path

N = 0
LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}


def ok(cond: bool, msg: str) -> None:
    global N
    assert cond, "FAILED: " + msg
    N += 1


def letter_counts(s: str) -> list[int]:
    return [s.count(b) for b in LETTERS]


def make_member(m: int, mixed: bool = False) -> str:
    assert 1 <= m <= 100
    if not mixed:
        r1 = "A" * (150 - 3 * m) + "C" * m + "G" * m + "T" * m
        r2 = "A" * (150 - 3 * m) + "C" * m + "G" * m + "T" * m
    else:
        # m==25 mixed instance with same combined residual counts (150,50,50,50)
        assert m == 25
        r1 = "A" * 30 + "C" * 20 + "G" * 25 + "T" * 30 + "A" * 45
        r2 = "T" * 20 + "G" * 25 + "C" * 30 + "A" * 75
        c1 = letter_counts(r1)
        c2 = letter_counts(r2)
        assert [c1[i] + c2[i] for i in range(4)] == [150, 50, 50, 50]
    s = "A" * 4500 + r1 + ("CGT" * 400) + r2
    assert len(s) == 6000
    return s


def D_v_A_CGT(fb: list[int], a: int, b: int, c: int) -> int:
    # h = sum fb; winding-invariant v=(a,-a,b,c,-3a-b-c)
    h = sum(fb)
    return (a + b) * (fb[1] - fb[3]) + (a + c) * (fb[2] - fb[3])


def D_v_direct(h: int, fb: list[int], v0: int, vb: list[int]) -> int:
    return v0 * h + sum(vb[i] * fb[i] for i in range(4))


def is_winding_invariant_A_CGT(v0: int, vb: list[int]) -> bool:
    # A_{v,1}=v0+vA==0, A_{v,2}=3*v0+vC+vG+vT==0
    return (v0 + vb[0] == 0) and (3 * v0 + vb[1] + vb[2] + vb[3] == 0)


def run_checks(mutate: bool = False) -> None:
    global N
    N = 0
    rng = random.Random(50620261230)

    # [A] algebraic identity (2): D_v = (a+b)(f_C-f_T) + (a+c)(f_G-f_T)
    # for random count vectors and random integer a,b,c.
    for _ in range(400):
        fb = [rng.randint(0, 2000) for _ in range(4)]
        a = rng.randint(-20, 20)
        b = rng.randint(-20, 20)
        c = rng.randint(-20, 20)
        h = sum(fb)
        v0 = a
        vb = [-a, b, c, -3 * a - b - c]
        if mutate and _ == 0:
            vb = [-a, b, c, -3 * a - b - c + 1]
        ok(is_winding_invariant_A_CGT(v0, vb), "winding-invariant form")
        lhs = D_v_direct(h, fb, v0, vb)
        rhs = D_v_A_CGT(fb, a, b, c)
        ok(lhs == rhs, f"identity (2): {lhs} != {rhs}")
    print(f"[A] algebraic identity: {N} checks")

    # [B] characterization (3): D_v==0 for all winding-invariant v iff f_C==f_G==f_T.
    for _ in range(200):
        # balanced case
        t = rng.randint(0, 500)
        fA = rng.randint(0, 500)
        fb = [fA, t, t, t]
        for a, b, c in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-2, 5, -7), (3, 3, -4)]:
            val = D_v_A_CGT(fb, a, b, c)
            if mutate and _ == 0 and (a, b, c) == (1, 0, 0):
                val += 1
            ok(val == 0, "balanced => D_v==0")
        # unbalanced case: construct explicitly
        fb2 = [fA, t + rng.randint(1, 5), t, t]
        ok(D_v_A_CGT(fb2, 0, 1, 0) != 0, "f_C!=f_T => some D_v!=0")
        fb3 = [fA, t, t + rng.randint(1, 5), t]
        ok(D_v_A_CGT(fb3, 0, 0, 1) != 0, "f_G!=f_T => some D_v!=0")
        # converse: if both basis D_v zero then balanced
        for _k in range(20):
            fC = rng.randint(0, 100)
            fG = rng.randint(0, 100)
            fT = rng.randint(0, 100)
            fA2 = rng.randint(0, 100)
            fb4 = [fA2, fC, fG, fT]
            d_cg = D_v_A_CGT(fb4, 0, 1, 0)  # f_C-f_T
            d_ct = D_v_A_CGT(fb4, 0, 0, 1)  # f_G-f_T
            if d_cg == 0 and d_ct == 0:
                ok(fC == fG == fT, "basis zero => balanced")
    print(f"[B] characterization: {N} checks")

    # [C] concrete family members.
    members = []
    for m in [1, 10, 25, 50]:
        members.append((m, False, make_member(m, mixed=False)))
    members.append((25, True, make_member(25, mixed=True)))
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for m, mixed, s in members:
        h = 6000
        fb = letter_counts(s)
        ok(len(s) == h, "length 6000")
        ok(fb[1] == 400 + 2 * m and fb[2] == 400 + 2 * m and fb[3] == 400 + 2 * m, f"balanced counts m={m}")
        ok(fb[0] == 4800 - 6 * m, f"f_A m={m}")
        # no absent letter
        ok(all(x > 0 for x in fb), "no absent letter")
        # J=2 structure sanity: has long A-run and CGT-run
        ok("A" * 100 in s, "contains long A run")
        ok("CGT" * 100 in s, "contains long CGT run")
        # winding-invariant basis gives D_v==0
        for a, b, c in basis:
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            ok(is_winding_invariant_A_CGT(v0, vb), "basis winding-invariant")
            dv = D_v_direct(h, fb, v0, vb)
            if mutate and m == 1 and not mixed and (a, b, c) == (1, 0, 0):
                dv += 1
            ok(dv == 0, f"D_v==0 on basis m={m} a={a} b={b} c={c}")
        # random winding-invariant weights also zero
        for _ in range(50):
            a = rng.randint(-5, 5)
            b = rng.randint(-5, 5)
            c = rng.randint(-5, 5)
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            ok(D_v_A_CGT(fb, a, b, c) == 0, "random winding-invariant D_v==0")
    print(f"[C] concrete witnesses: {N} checks")

    # [D] candidate mean is length/winding-blind and estimator singular.
    q0 = Fr(1, 60)
    Kq = Fr(14, 15)
    for m, mixed, s in members:
        h = 6000
        fb = letter_counts(s)
        # try a few winding-invariant weights
        for a, b, c in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -1, 3)]:
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            D = D_v_direct(h, fb, v0, vb)
            ok(D == 0, "D==0")
            Ez = q0 * sum(vb) + Kq * Fr(D - v0 * h, h)
            Ez_expected = q0 * sum(vb) - Kq * v0
            if mutate and m == 10 and not mixed and (a, b, c) == (1, 0, 0):
                Ez_expected += Fr(1, 1000)
            ok(Ez == Ez_expected, "mean independent of h/layout")
            # numerator of candidate is D == 0
            ok(D == 0, "candidate numerator zero")
            # denominator is ((Ez - q0*sum_vb)/Kq + v0) == 0 but numerator also 0
            denom = (Ez - q0 * sum(vb)) / Kq + v0
            ok(denom == 0, "denominator also zero at exact mean (singular 0/0)")
    # contrast: original TWO witness is NOT balanced-invariant
    s_two = make_two_original()
    fb_two = letter_counts(s_two)
    ok(fb_two == [4561, 471, 491, 477], "original TWO counts")
    ok(not (fb_two[1] == fb_two[2] == fb_two[3]), "original TWO not balanced")
    # v^{C-G} = (0,0,1,-1,0) corresponds to a=0,b=1,c=-1
    ok(D_v_A_CGT(fb_two, 0, 1, -1) == -20, "original TWO D_{C-G}=-20")
    # v^{C-T} = (0,0,1,0,-1) corresponds to a=0,b=1,c=0
    ok(D_v_A_CGT(fb_two, 0, 1, 0) == -6, "original TWO D_{C-T}=-6")
    # v^{A} = (1,-1,0,0,-3) corresponds to a=1,b=0,c=0
    ok(D_v_A_CGT(fb_two, 1, 0, 0) == 8, "original TWO D_A=8")
    print(f"[D] singularity / contrast: {N} checks")

    # [L] local links exist.
    root = Path(__file__).resolve().parents[2]
    targets = [
        "docs/research/two-balanced-invariant-obstruction-506.md",
        "docs/research/verify_506_two_balanced_invariant_obstruction.py",
        "docs/research/two-meter-506.md",
        "docs/research/medium-and-dominant-runs-506.md",
        "docs/research/joint-input-linear-goal-506.md",
    ]
    for rel in targets:
        p = root / rel
        if mutate and rel.endswith("joint-input-linear-goal-506.md"):
            p = root / "docs/research/nope.md"
        ok(p.exists(), f"missing {rel}")
    print(f"[L] links: {N} checks")

    print(f"OK: {N} checks passed")


def make_two_original() -> str:
    rng = random.Random(50657)
    s = "A" * 4500 + "".join(rng.choice(LETTERS) for _ in range(150))
    s += "CGT" * 400
    s += "".join(rng.choice(LETTERS) for _ in range(150))
    assert len(s) == 6000
    return s


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    run_checks(mutate=args.mutate)


if __name__ == "__main__":
    main()
