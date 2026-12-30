#!/usr/bin/env python3
"""Finite checks for two-weighted-multirun-meter-candidate-506.md (#506 M2).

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


def make_two() -> str:
    rng = random.Random(50657)
    s = "A" * 4500 + "".join(rng.choice(LETTERS) for _ in range(150))
    s += "CGT" * 400
    s += "".join(rng.choice(LETTERS) for _ in range(150))
    assert len(s) == 6000
    return s


def is_cgt_periodic_window(w: str) -> bool:
    for phi in range(3):
        good = True
        for i, c in enumerate(w):
            if c != "CGT"[(phi + i) % 3]:
                good = False
                break
        if good:
            return True
    return False


def nbad_pattern(s: str, lp: int) -> int:
    h = len(s)
    ext = s + s[:lp]
    bad = 0
    for st in range(h):
        w = ext[st:st + lp]
        if (not all(c == "A" for c in w)) and (not is_cgt_periodic_window(w)):
            bad += 1
    return bad


def maximal_a_blocks(s: str) -> list[tuple[int, int]]:
    blocks = []
    i = 0
    h = len(s)
    while i < h:
        if s[i] == "A":
            j = i
            while j < h and s[j] == "A":
                j += 1
            blocks.append((i, j - i))
            i = j
        else:
            i += 1
    return blocks


def maximal_cgt_blocks(s: str) -> list[tuple[int, int]]:
    h = len(s)
    phase = []
    for i, c in enumerate(s):
        if c == "C":
            p0 = 0
        elif c == "G":
            p0 = 1
        elif c == "T":
            p0 = 2
        else:
            p0 = None
        phase.append(None if p0 is None else (p0 - i) % 3)
    blocks = []
    i = 0
    while i < h:
        if phase[i] is None:
            i += 1
            continue
        j = i
        while j < h and phase[j] == phase[i]:
            j += 1
        blocks.append((i, j - i))
        i = j
    return blocks


def nbad_geom(s: str, lp: int) -> int:
    h = len(s)
    good = 0
    for _st, l in maximal_a_blocks(s):
        if l >= lp:
            good += l - lp + 1
    for _st, l in maximal_cgt_blocks(s):
        if l >= lp:
            good += l - lp + 1
    return h - good


def vsp(s: str, lp: int, vb: list[int]) -> Fr:
    h = len(s)
    ext = s + s[:lp]
    c = [0, 0, 0, 0]
    for i in range(lp):
        c[IDX[ext[i]]] += 1
    fb = letter_counts(s)
    mu = Fr(sum(vb[i] * fb[i] for i in range(4)), h)
    total = Fr(0, 1)
    for st in range(h):
        sv = Fr(sum(vb[i] * c[i] for i in range(4)), lp)
        total += (sv - mu) * (sv - mu)
        if st + 1 < h:
            c[IDX[ext[st]]] -= 1
            c[IDX[ext[st + lp]]] += 1
    return total / h


def run_checks(mutate: bool = False) -> None:
    global N
    N = 0
    rng = random.Random(5067711)

    # [A] WM(1) winding identity on random decompositions.
    for _ in range(300):
        J = rng.randint(1, 4)
        Cc = rng.randint(1, 80)
        Fb = [rng.randint(0, 60) for _ in range(4)]
        classes = []
        for _j in range(J):
            p = rng.randint(1, 8)
            n = [0, 0, 0, 0]
            for _k in range(p):
                n[rng.randrange(4)] += 1
            w = rng.randint(0, 40)
            classes.append((p, n, w))
        h = Cc + sum(p * w for p, n, w in classes)
        f = [Fb[b] + sum(n[b] * w for p, n, w in classes) for b in range(4)]
        v0 = rng.randint(-3, 3)
        vb = [rng.randint(-3, 3) for _ in range(4)]
        D = v0 * Cc + sum(vb[b] * Fb[b] for b in range(4))
        Av = [v0 * p + sum(vb[b] * n[b] for b in range(4)) for p, n, w in classes]
        lhs = v0 * h + sum(vb[b] * f[b] for b in range(4))
        rhs = D + sum(Av[j] * classes[j][2] for j in range(J))
        if mutate and _ == 0:
            rhs += 1
        ok(lhs == rhs, "WM(1) winding identity")
        if all(a == 0 for a in Av):
            ok(lhs == D, "WM(1) invariant form")
    print(f"[A] WM(1) identity: {N} checks")

    # [B] TWO witness for candidate v*=(0,0,1,-1,0).
    S = make_two()
    h = 6000
    lp = 999
    fb = letter_counts(S)
    if mutate:
        fb = fb[:]
        fb[2] += 1
    ok(fb == [4561, 471, 491, 477], f"TWO f_b {fb}")
    v0 = 0
    vb = [0, 1, -1, 0]  # A,C,G,T
    # winding coefficients for classes (A,p=1,n=(1,0,0,0)) and (CGT,p=3,n=(0,1,1,1))
    A1 = v0 * 1 + sum(vb[i] * [1, 0, 0, 0][i] for i in range(4))
    A2 = v0 * 3 + sum(vb[i] * [0, 1, 1, 1][i] for i in range(4))
    ok(A1 == 0 and A2 == 0, "v* winding invariant on TWO")
    D = v0 * h + sum(vb[i] * fb[i] for i in range(4))
    ok(D == -20, f"D_v* {D}")
    Vsig = sum(abs(x) for x in vb) ** 2
    ok(Vsig == 4, f"Vsig {Vsig}")
    nbg = nbad_geom(S, lp)
    nbp = nbad_pattern(S, lp)
    ok(nbg == 2295, f"Nbad_geom {nbg}")
    ok(nbp == 2295, f"Nbad pattern {nbp}")
    V = vsp(S, lp, vb)
    lhs_wm5 = lp * V
    rhs_wm5 = (D * D) * Vsig
    ok(lhs_wm5 == Fr(963223, 29970000), f"L'*Vsp {lhs_wm5}")
    ok(lhs_wm5 <= rhs_wm5, "WM(5) passes for v*")
    print(f"[B] TWO candidate witness: {N} checks")

    # [C] candidate reciprocal estimator behavior.
    q0 = Fr(1, 60)
    Kq = Fr(14, 15)  # K-q0
    # exact-mean event for v*: E Z_v = q0*sum_vb + (K-q0)*(D_v - v0*h)/h
    Ez = q0 * sum(vb) + Kq * Fr(D - v0 * h, h)
    h_hat = D / ((Ez - q0 * sum(vb)) / Kq + v0)
    ok(h_hat == h, f"exact-mean recovery {h_hat}")
    # a nonzero-v0 invariant weight example (from two-meter note): v=(1,-1,0,0,-3)
    v0b = 1
    vbb = [-1, 0, 0, -3]
    A1b = v0b * 1 + sum(vbb[i] * [1, 0, 0, 0][i] for i in range(4))
    A2b = v0b * 3 + sum(vbb[i] * [0, 1, 1, 1][i] for i in range(4))
    ok(A1b == 0 and A2b == 0, "v^(A) winding invariant")
    Db = v0b * h + sum(vbb[i] * fb[i] for i in range(4))
    ok(Db == 8, f"D_v^(A) {Db}")
    Ezb = q0 * sum(vbb) + Kq * Fr(Db - v0b * h, h)
    h_hat_b = Db / ((Ezb - q0 * sum(vbb)) / Kq + v0b)
    ok(h_hat_b == h, f"exact-mean recovery v^(A) {h_hat_b}")
    # D_v == 0 obstruction: estimator undefined/useless.
    vbad = [0, 0, 0, 0]
    Dbad = 0 * h + sum(vbad[i] * fb[i] for i in range(4))
    ok(Dbad == 0, "D_v==0 case")
    print(f"[C] estimator / obstruction: {N} checks")

    # [L] local links exist.
    root = Path(__file__).resolve().parents[2]
    targets = [
        "docs/research/two-weighted-multirun-meter-candidate-506.md",
        "docs/research/two-meter-506.md",
        "docs/research/two-multirun-meter-cert-506.md",
        "docs/research/medium-and-dominant-runs-506.md",
        "docs/research/xreprm-remaining-506.md",
        "docs/research/bl-balanced-meters-bal-two-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/verify_506_two_weighted_multirun_meter_candidate.py",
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
