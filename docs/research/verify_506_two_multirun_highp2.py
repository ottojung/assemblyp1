#!/usr/bin/env python3
"""Finite checks for two-multirun-highp2-506.md (#506 M2).

Concrete TWO multi-run meter boundary case: O-TWO-BAL realized on a no-absent-
letter J=2 decomposition. Standard library only. Exact integers and Fractions.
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


def make_residual(seed: int, counts: dict[str, int]) -> str:
    rng = random.Random(seed)
    arr: list[str] = []
    for b, c in counts.items():
        arr.extend([b] * c)
    rng.shuffle(arr)
    return "".join(arr)


def make_case() -> tuple[str, str, str, dict]:
    # Two-class decomposition (TWO-style: J=2, no absent letter).
    # P1 = ACG, p1=3, n1=(1,1,1,0), w1=1200
    # P2 = T,   p2=1, n2=(0,0,0,1), w2=1800
    # residual total (100,100,100,300) split into R1,R2
    R1 = make_residual(50620261, {"A": 50, "C": 50, "G": 50, "T": 150})
    R2 = make_residual(50620262, {"A": 50, "C": 50, "G": 50, "T": 150})
    S = ("ACG" * 1200) + R1 + ("T" * 1800) + R2
    meta = {
        "L": 1000,
        "h": 6000,
        "p1": 3,
        "p2": 1,
        "n1": [1, 1, 1, 0],
        "n2": [0, 0, 0, 1],
        "w1": 1200,
        "w2": 1800,
        "R1": 300,
        "R2": 300,
        "C_res": 600,
        "F_res": [100, 100, 100, 300],
        "f": [1300, 1300, 1300, 2100],
        "lcm": 3,
        "Lp": 999,
    }
    return S, R1, R2, meta


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


def A_coeff(v0: int, vb: list[int], p: int, nvec: list[int]) -> int:
    return v0 * p + sum(vb[i] * nvec[i] for i in range(4))


def D_coeff(v0: int, vb: list[int], C_res: int, F_res: list[int]) -> int:
    return v0 * C_res + sum(vb[i] * F_res[i] for i in range(4))


def run_checks(mutate: bool = False) -> None:
    global N
    N = 0
    S, R1, R2, m = make_case()
    h = m["h"]
    fb = letter_counts(S)
    if mutate:
        fb = fb[:]
        fb[0] += 1

    # [A] concrete decomposition / totals
    ok(len(S) == h, f"length {len(S)}")
    ok(len(R1) == 300 and len(R2) == 300, "residual lengths")
    ok(letter_counts(R1) == [50, 50, 50, 150], f"R1 counts {letter_counts(R1)}")
    ok(letter_counts(R2) == [50, 50, 50, 150], f"R2 counts {letter_counts(R2)}")
    ok(fb == m["f"], f"totals {fb}")
    ok(is_primitive(S), "primitive")
    # decomposition identity
    h_dec = m["C_res"] + m["p1"] * m["w1"] + m["p2"] * m["w2"]
    ok(h_dec == h, f"h decomposition {h_dec}")
    for i in range(4):
        fi = m["F_res"][i] + m["n1"][i] * m["w1"] + m["n2"][i] * m["w2"]
        ok(fi == fb[i], f"f_b decomposition b={i}")
    print(f"[A] decomposition: {N} checks")

    # [B] winding-invariant basis and D_v=0 (O-TWO-BAL realized)
    basis = [
        (1, [0, 0, -3, -1]),
        (0, [1, 0, -1, 0]),
        (0, [0, 1, -1, 0]),
    ]
    for v0, vb in basis:
        A1 = A_coeff(v0, vb, m["p1"], m["n1"])
        A2 = A_coeff(v0, vb, m["p2"], m["n2"])
        Dv = D_coeff(v0, vb, m["C_res"], m["F_res"])
        Dv_h = v0 * h + sum(vb[i] * fb[i] for i in range(4))
        bad = mutate and v0 == 1 and vb == [0, 0, -3, -1]
        ok(A1 == 0 and A2 == 0, f"A_vj=0 for basis {v0, vb}")
        ok(Dv == 0, f"D_v=0 for basis {v0, vb}")
        ok(Dv_h == (1 if bad else 0), f"D_v via totals for basis {v0, vb}")
    # random invariant vectors are in span and have D_v=0
    rng = random.Random(50620263)
    for _ in range(200):
        a = rng.randint(-7, 7)
        b = rng.randint(-7, 7)
        c = rng.randint(-7, 7)
        v0 = a
        vb = [b, c, -3 * a - b - c, -a]
        ok(A_coeff(v0, vb, m["p1"], m["n1"]) == 0, "random invariant A1")
        ok(A_coeff(v0, vb, m["p2"], m["n2"]) == 0, "random invariant A2")
        Dv = v0 * h + sum(vb[i] * fb[i] for i in range(4))
        ok(Dv == 0, "random invariant D_v=0")
    # row-space certificate: (h,f) = 1300*(3,1,1,1,0) + 2100*(1,0,0,0,1)
    row1 = [3, 1, 1, 1, 0]
    row2 = [1, 0, 0, 0, 1]
    combo = [1300 * row1[i] + 2100 * row2[i] for i in range(5)]
    ok(combo == [h] + fb, f"row-space combo {combo}")
    print(f"[B] O-TWO-BAL invariant/D_v=0: {N} checks")

    # [C] fail-closed WM mean: independent of h and windings.
    q0 = Fr(1, 60)
    Kq = Fr(14, 15)  # K-q0
    for v0, vb in basis:
        Ez = q0 * sum(vb) + Kq * Fr(D_coeff(v0, vb, m["C_res"], m["F_res"]) - v0 * h, h)
        Ez_closed = q0 * sum(vb) - Kq * v0
        ok(Ez == Ez_closed, f"fail-closed mean {v0,vb}")
        # changing windings/totals consistently in row space keeps D_v=0
        for alpha, beta in [(1, 1), (5, 2), (100, 3)]:
            hh = 3 * alpha + beta
            ff = [alpha, alpha, alpha, beta]
            Dv2 = v0 * hh + sum(vb[i] * ff[i] for i in range(4))
            ok(Dv2 == 0, "row-space family D_v=0")
    # contrast: a non-invariant weight is not forced to D_v=0 in this way
    v_bad = (0, [1, 0, 0, 0])  # vA only
    ok(A_coeff(0, v_bad[1], m["p1"], m["n1"]) != 0, "contrast non-invariant")
    print(f"[C] fail-closed mean: {N} checks")

    # [D] TWO signature: J=2, no absent letter, multi-run, lcm admissible.
    ok(all(x > 0 for x in fb), "no absent letter")
    ok(m["p1"] != m["p2"] or m["n1"] != m["n2"], "two classes")
    ok(m["lcm"] == 3, "lcm")
    ok(m["Lp"] == 999 and m["Lp"] % m["lcm"] == 0 and m["Lp"] <= m["L"], "admissible L'")
    # both classes present in decomposition
    ok(m["w1"] > 0 and m["w2"] > 0, "positive windings")
    # no single-letter absent-from-all-run-words route (the TWO obstruction shape)
    ok(not any((m["n1"][i] == 0 and m["n2"][i] == 0) for i in range(4)), "no letter absent from all run words")
    print(f"[D] TWO signature: {N} checks")

    # [L] local links
    root = Path(__file__).resolve().parents[2]
    targets = [
        "docs/research/two-multirun-highp2-506.md",
        "docs/research/two-meter-506.md",
        "docs/research/two-weighted-multirun-meter-candidate-506.md",
        "docs/research/two-multirun-meter-cert-506.md",
        "docs/research/xreprm-remaining-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/verify_506_two_multirun_highp2.py",
    ]
    for rel in targets:
        p = root / rel
        if mutate and rel.endswith("joint-input-linear-goal-506.md"):
            p = root / "docs/research/nope.md"
        ok(p.exists(), f"missing {rel}")
    print(f"[L] links: {N} checks")

    print(f"OK: {N} checks passed")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    run_checks(mutate=args.mutate)


if __name__ == "__main__":
    main()
