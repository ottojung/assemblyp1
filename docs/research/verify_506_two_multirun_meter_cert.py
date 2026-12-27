#!/usr/bin/env python3
"""Finite exact checks for two-multirun-meter-cert-506.md (#506, M2).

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
    A = "A" * 4500
    R1 = "".join(rng.choice(LETTERS) for _ in range(150))
    CGT = "CGT" * 400
    R2 = "".join(rng.choice(LETTERS) for _ in range(150))
    S = A + R1 + CGT + R2
    assert len(S) == 6000
    return S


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


def nbad_pattern(s: str, Lp: int) -> int:
    h = len(s)
    ext = s + s[:Lp]
    bad = 0
    for st in range(h):
        w = ext[st:st + Lp]
        if (not all(c == "A" for c in w)) and (not is_cgt_periodic_window(w)):
            bad += 1
    return bad


def nbad_geom_blocks(h: int, Lp: int, blocks: list[tuple[int, int]]) -> int:
    # blocks are (start,length) for maximal run blocks, separated.
    good = 0
    for _start, length in blocks:
        good += max(0, length - Lp + 1)
    return h - good


def vsp(s: str, Lp: int, vb: list[int]) -> Fr:
    h = len(s)
    ext = s + s[:Lp]
    idx = IDX
    c = [0, 0, 0, 0]
    for i in range(Lp):
        c[idx[ext[i]]] += 1
    fb = letter_counts(s)
    mu = Fr(sum(vb[i] * fb[i] for i in range(4)), h)
    total = Fr(0, 1)
    for st in range(h):
        Sv = Fr(sum(vb[i] * c[i] for i in range(4)), Lp)
        total += (Sv - mu) * (Sv - mu)
        if st + 1 < h:
            c[idx[ext[st]]] -= 1
            c[idx[ext[st + Lp]]] += 1
    return total / h


def Dv(v0: int, vb: list[int], h: int, fb: list[int]) -> int:
    # For winding-invariant weights this is v0*h + sum vb*fb, but by WM(1)
    # also equals D_v. Here we use the invariant form directly for the
    # two-class decomposition check.
    return v0 * h + sum(vb[i] * fb[i] for i in range(4))


def run_checks(mutate: bool = False) -> None:
    global N
    N = 0
    rng = random.Random(5067002)

    # [A] WM(1) identity on random small multi-run decompositions.
    for _ in range(250):
        J = rng.randint(1, 4)
        Cc = rng.randint(1, 60)
        Fb = [rng.randint(0, 50) for _ in range(4)]
        classes = []
        for _j in range(J):
            p = rng.randint(1, 7)
            n = [0, 0, 0, 0]
            for _k in range(p):
                n[rng.randrange(4)] += 1
            w = rng.randint(0, 30)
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
        ok(lhs == rhs, "WM(1) identity")
        if all(a == 0 for a in Av):
            ok(lhs == D, "WM(1) invariant")
    print(f"[A] WM(1) identity: {N} checks")

    # [B] TWO witness.
    S = make_two()
    h = 6000
    Lp = 999
    fb = letter_counts(S)
    if mutate:
        fb = fb[:]
        fb[1] += 1
    ok(fb == [4561, 471, 491, 477], "TWO f_b")
    ok(h == len(S), "TWO h")
    # run blocks (interval containment)
    nbg = nbad_geom_blocks(h, Lp, [(0, 4500), (4650, 1200)])
    ok(nbg == 2296, f"TWO Nbad_geom {nbg}")
    nbp = nbad_pattern(S, Lp)
    ok(nbp == 2295, f"TWO pattern bad count {nbp}")  # pattern-based differs by 1 accidental? see [B2]
    # The note states Nbad_geom = 2296 and Nbad=Nbad_geom (no accidental window outside blocks).
    # Nbad in the geometric sense is 2296. Pattern-based gives 2295 because one window is CGT-periodic
    # but not inside the CGT run block interval? Let's verify.
    # find the difference
    ext = S + S[:Lp]
    diff = []
    for st in range(h):
        w = ext[st:st + Lp]
        inA = (st >= 0 and st + Lp <= 4500)
        inCGT = (st >= 4650 and st + Lp <= 5850)
        geom_good = inA or inCGT
        pat_good = all(c == "A" for c in w) or is_cgt_periodic_window(w)
        if geom_good != pat_good:
            diff.append((st, geom_good, pat_good))
    # record the difference explicitly
    ok(len(diff) == 1, f"exactly one geometric/pattern difference {diff}")
    ok(diff[0][1] is False and diff[0][2] is True, "difference is accidental periodic outside block")
    # the accidental one is CGT-periodic but outside the CGT block
    st = diff[0][0]
    w = ext[st:st + Lp]
    ok(is_cgt_periodic_window(w), "accidental window is CGT-periodic")
    ok(not (st >= 4650 and st + Lp <= 5850), "accidental window not in CGT block")
    # weights (letter coefficients in A,C,G,T order)
    v_cg = [0, 1, -1, 0]   # v^(C-G) = (v0,vA,vC,vG,vT)=(0,0,1,-1,0)
    v_a = [-1, 0, 0, -3]   # v^(A)   = (v0,vA,vC,vG,vT)=(1,-1,0,0,-3)
    # A_{v,j}
    # class 1: p=1, n=(1,0,0,0)
    # class 2: p=3, n=(0,1,1,1)
    A1_cg = 0 * 1 + sum(v_cg[i] * [1, 0, 0, 0][i] for i in range(4))
    A2_cg = 0 * 3 + sum(v_cg[i] * [0, 1, 1, 1][i] for i in range(4))
    ok(A1_cg == 0 and A2_cg == 0, "v^(C-G) winding invariant")
    A1_a = 1 * 1 + sum(v_a[i] * [1, 0, 0, 0][i] for i in range(4))
    A2_a = 1 * 3 + sum(v_a[i] * [0, 1, 1, 1][i] for i in range(4))
    ok(A1_a == 0 and A2_a == 0, "v^(A) winding invariant")
    # D_v values (winding-invariant combination)
    D_cg = 0 * h + sum(v_cg[i] * fb[i] for i in range(4))
    D_a = 1 * h + sum(v_a[i] * fb[i] for i in range(4))
    ok(D_cg == -20, f"D_C-G {D_cg}")
    ok(D_a == 8, f"D_A {D_a}")
    # Vsig
    ok(sum(abs(x) for x in v_cg) ** 2 == 4, "Vsig C-G")
    ok(sum(abs(x) for x in v_a) ** 2 == 16, "Vsig A")
    # Vsp
    Vcg = vsp(S, Lp, v_cg)
    Va = vsp(S, Lp, v_a)
    ok(Lp * Vcg == Fr(963223, 29970000), f"L'*Vsp C-G {Lp*Vcg}")
    ok(Lp * Va == Fr(5457541, 374625000), f"L'*Vsp A {Lp*Va}")
    # WM(5)
    ok(Lp * Vcg <= (D_cg * D_cg) * 4, "WM(5) C-G")
    ok(Lp * Va <= (D_a * D_a) * 16, "WM(5) A")
    print(f"[B] TWO witness: {N} checks (accidental pattern window at start {st})")

    # [C] layout reorderings preserve Nbad_geom.
    S2 = "A" * 4500 + S[4500:4650] + S[5850:6000] + "CGT" * 400
    S3 = "A" * 4500 + "CGT" * 400 + S[4500:4650] + S[5850:6000]
    for Sx, name in [(S2, "S2"), (S3, "S3")]:
        ok(len(Sx) == 6000, f"{name} length")
        ok(letter_counts(Sx) == fb, f"{name} same f_b")
        D_cg_x = 0 * h + sum(v_cg[i] * letter_counts(Sx)[i] for i in range(4))
        D_a_x = 1 * h + sum(v_a[i] * letter_counts(Sx)[i] for i in range(4))
        ok(D_cg_x == D_cg and D_a_x == D_a, f"{name} same D_v")
    nbg2 = nbad_geom_blocks(h, Lp, [(0, 4500), (4800, 1200)])
    nbg3 = nbad_geom_blocks(h, Lp, [(0, 4500), (4500, 1200)])
    if mutate:
        nbg2 = 0
    ok(nbg2 == 2296 and nbg3 == 2296, f"reorder Nbad_geom {nbg2} {nbg3}")
    print(f"[C] layout reorderings: {N} checks")

    # [D] layout-sensitivity obstruction.
    sfrag = list(S)
    # swap s[500]='A' with s[4500]='C' (first residual char)
    ok(sfrag[500] == "A", "swap source is A")
    ok(sfrag[4500] == "C", "swap target is C")
    sfrag[500], sfrag[4500] = sfrag[4500], sfrag[500]
    Sfrag = "".join(sfrag)
    ok(letter_counts(Sfrag) == fb, "frag same f_b")
    D_cg_frag = 0 * h + sum(v_cg[i] * letter_counts(Sfrag)[i] for i in range(4))
    D_a_frag = 1 * h + sum(v_a[i] * letter_counts(Sfrag)[i] for i in range(4))
    ok(D_cg_frag == -20 and D_a_frag == 8, "frag same D_v")
    # fragmented A-run: blocks become [0,500), [501,4500) in A, plus CGT block unchanged
    nbg_frag = nbad_geom_blocks(h, Lp, [(0, 500), (501, 3999), (4650, 1200)])
    ok(nbg_frag == 2797, f"frag Nbad_geom {nbg_frag}")
    ok(nbg_frag > nbg, "frag increases Nbad_geom")
    Vcg_frag = vsp(Sfrag, Lp, v_cg)
    ok(Lp * Vcg_frag == Fr(1097443, 29970000), f"frag L'*Vsp {Lp*Vcg_frag}")
    # the condition still passes for this single swap but margin worsened
    ok(Lp * Vcg_frag <= (D_cg * D_cg) * 4, "frag still passes WM(5) for C-G")
    ok(Lp * Vcg_frag > Lp * Vcg, "frag worsens Vsp")
    if mutate:
        ok(False, "mutate D")
    print(f"[D] layout-sensitivity obstruction: {N} checks")

    # [L] local link targets
    base = Path(__file__).resolve().parent
    for rel in [
        "two-multirun-meter-cert-506.md",
        "two-meter-506.md",
        "xreprm-remaining-506.md",
        "medium-and-dominant-runs-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_two_multirun_meter_cert.py",
    ]:
        ok((base / rel).exists(), f"missing link target {rel}")
    print(f"[L] link targets: {N} checks")
    print(f"OK: {N} checks passed (5 blocks: A B C D L)")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        try:
            run_checks(mutate=True)
        except AssertionError as e:
            print("MUTATION:", e)
            raise SystemExit(1)
        print("ERROR: mutation not caught")
        raise SystemExit(2)
    run_checks(mutate=False)
