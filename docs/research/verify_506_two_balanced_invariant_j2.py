#!/usr/bin/env python3
"""Finite exact checks for two-balanced-invariant-j2-506.md (#506, M2).

Standard library only. Exact integers and Fractions throughout.
"""
from __future__ import annotations

import argparse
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
    ext = s + s[: Lp]
    bad = 0
    for st in range(h):
        w = ext[st : st + Lp]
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


def nbad_geom(h: int, Lp: int, blocks: list[tuple[int, int]]) -> int:
    return h - sum(max(0, l - Lp + 1) for _, l in blocks)


def window_sum(vb: list[int], window: str) -> int:
    return sum(vb[IDX[c]] for c in window)


def spatial_vsp(s: str, Lp: int, vb: list[int]) -> Fr:
    h = len(s)
    f = letter_counts(s)
    mean = Fr(sum(vb[i] * f[i] for i in range(4)), h)
    ext = s + s[: Lp]
    total = Fr(0, 1)
    for st in range(h):
        w = ext[st : st + Lp]
        sv = Fr(window_sum(vb, w), Lp)
        total += (sv - mean) * (sv - mean)
    return Fr(total, h)


# WM constants (epsilon=1/20 symmetric substitution, raw indicator)
K = Fr(19, 20)
q0 = Fr(1, 60)
Kmq0 = K - q0

# (A,CGT) J=2 basis weights v = (v0,vA,vC,vG,vT)
# invariant basis: e1=(0,0,1,-1,0) [C-G], e2=(0,0,1,0,-1) [C-T], e3=(1,-1,0,0,-3) [A]
BASIS = [
    ((0, 0, 1, -1, 0), "C-G"),
    ((0, 0, 1, 0, -1), "C-T"),
    ((1, -1, 0, 0, -3), "A"),
]


def Dv(v: tuple[int, int, int, int, int], h: int, f: list[int]) -> int:
    v0, vA, vC, vG, vT = v
    vb = [vA, vC, vG, vT]
    # D_v = v0*h + sum v_b f_b  for invariant weights (A_{v,j}=0)
    return v0 * h + sum(vb[i] * f[i] for i in range(4))


def Av(v: tuple[int, int, int, int, int], p: int, n: list[int]) -> int:
    v0, vA, vC, vG, vT = v
    vb = [vA, vC, vG, vT]
    return v0 * p + sum(vb[i] * n[i] for i in range(4))


def make_balanced_invariant() -> str:
    # Balanced-invariant J=2 (A,CGT) witness: f_C==f_G==f_T.
    R1 = "CTGA" * 15  # 60: 15 each, starts C ends A
    R2 = "GACT" * 15  # 60: 15 each, starts G ends T
    S = ("A" * 300) + R1 + ("CGT" * 60) + R2
    assert len(S) == 600
    return S


def make_informative_sibling() -> str:
    # Same shape, but residual breaks C/G/T balance (one-letter mutation).
    R1 = "CTGA" * 15
    R2 = "GACT" * 15
    S = ("A" * 300) + R1 + ("CGT" * 60) + R2
    S = list(S)
    # R1 starts at 300: "CTGA..." index 0 is C (global 300). Flip C -> A.
    assert S[300] == "C"
    S[300] = "A"
    S = "".join(S)
    assert len(S) == 600
    return S


def check_A() -> None:
    # [A] algebraic characterization on the balanced-invariant witness.
    S = make_balanced_invariant()
    h = len(S)
    f = letter_counts(S)
    ok(h == 600, "A h")
    ok(f == [330, 90, 90, 90], f"A counts {f}")
    # invariant equations
    nA = [1, 0, 0, 0]
    nCGT = [0, 1, 1, 1]
    for v, name in BASIS:
        ok(Av(v, 1, nA) == 0, f"A Av1 {name}")
        ok(Av(v, 3, nCGT) == 0, f"A Av2 {name}")
        ok(Dv(v, h, f) == 0, f"A Dv zero {name}")
    # equivalence: D_{C-G}=f_C-f_G etc.
    ok(Dv(BASIS[0][0], h, f) == f[1] - f[2], "A Dcg=fc-fg")
    ok(Dv(BASIS[1][0], h, f) == f[1] - f[3], "A Dct=fc-ft")
    ok(Dv(BASIS[2][0], h, f) == h - f[0] - 3 * f[3], "A Da=h-fa-3ft")
    ok(h - f[0] - 3 * f[3] == f[1] + f[2] - 2 * f[3], "A Da identity")
    # WM mean is h-independent in the balanced case: E[Z_v] = q0*sum v_b - (K-q0)*v0
    for v, name in BASIS:
        v0, vA, vC, vG, vT = v
        vb = [vA, vC, vG, vT]
        mean_z = q0 * sum(vb) + Kmq0 * Fr(sum(vb[i] * f[i] for i in range(4)), h)
        mean_z_closed = q0 * sum(vb) + Kmq0 * Fr(Dv(v, h, f) - v0 * h, h)
        ok(mean_z == mean_z_closed, f"A mean closed {name}")
        ok(mean_z == q0 * sum(vb) - Kmq0 * Fr(v0, 1), f"A mean h-independent {name}")


def check_B() -> None:
    # [B] explicit balanced-invariant witness structure.
    S = make_balanced_invariant()
    h = len(S)
    Lp = 99
    Ablocks = [(st, l) for st, l in maximal_a_blocks(S) if l >= Lp]
    CGTblocks = [(st, l) for st, l in maximal_cgt_blocks(S) if l >= Lp]
    ok(Ablocks == [(0, 300)], f"B A blocks {Ablocks}")
    ok(CGTblocks == [(360, 180)], f"B CGT blocks {CGTblocks}")
    ng = nbad_geom(h, Lp, Ablocks + CGTblocks)
    npat = nbad_pattern(S, Lp)
    ok(ng == 316, f"B nbad_geom {ng}")
    ok(npat == ng, f"B nbad_pattern {npat} == geom {ng}")
    # boundary sanity
    ok(S[299] == "A" and S[300] == "C", "B left A boundary")
    ok(S[359] == "A" and S[360] == "C", "B left CGT boundary")
    ok(S[539] == "T" and S[540] == "G", "B right CGT boundary")
    ok(S[599] == "T" and S[0] == "A", "B circular boundary")


def check_C() -> None:
    # [C] certified informative sibling: same shape, one-letter mutation breaks balance.
    S = make_informative_sibling()
    h = len(S)
    f = letter_counts(S)
    ok(h == 600, "C h")
    ok(f == [331, 89, 90, 90], f"C counts {f}")
    # D values
    ok(Dv(BASIS[0][0], h, f) == -1, "C Dcg")
    ok(Dv(BASIS[1][0], h, f) == -1, "C Dct")
    ok(Dv(BASIS[2][0], h, f) == -1, "C Da")
    # so this sibling is NOT balanced-invariant; WM mean carries h info via D_v!=0.
    for v, name in BASIS:
        v0, vA, vC, vG, vT = v
        vb = [vA, vC, vG, vT]
        mean_z = q0 * sum(vb) + Kmq0 * Fr(sum(vb[i] * f[i] for i in range(4)), h)
        mean_bal = q0 * sum(vb) - Kmq0 * Fr(v0, 1)
        ok(mean_z != mean_bal, f"C mean differs from balanced {name}")
    # spatial/WM5 check for the nonzero-D_v sibling (sanity, not closure).
    Lp = 99
    v_cg = BASIS[0][0]
    vb_cg = [0, 1, -1, 0]
    vsp = spatial_vsp(S, Lp, vb_cg)
    D = Dv(v_cg, h, f)
    Vsig = (sum(abs(x) for x in vb_cg)) ** 2
    ok(D == -1, "C D")
    ok(Vsig == 4, "C Vsig")
    lhs = Fr(Lp, 1) * vsp
    rhs = Fr(D * D * Vsig, 1)
    ok(lhs >= 0, "C vsp nonnegative")
    ok(rhs == Fr(4, 1), "C rhs")
    # This mutated sibling is informative (D_v!=0) and also passes WM(5) here.
    ok(lhs == Fr(36533, 11880000), f"C lhs {lhs}")
    ok(lhs <= rhs, f"C WM5 passes {lhs} <= {rhs}")


def check_D() -> None:
    # [D] a nonzero-D_v informative witness where WM(5) holds (certified subclass member).
    # Use the existing TWO witness shape from the note family: it is (A,CGT), J=2, and
    # non-balanced on C/G/T, with WM(5) passing for C-G and A.
    # Reconstruct TWO.
    import random

    rng = random.Random(50657)
    R1 = "".join(rng.choice(LETTERS) for _ in range(150))
    R2 = "".join(rng.choice(LETTERS) for _ in range(150))
    S = ("A" * 4500) + R1 + ("CGT" * 400) + R2
    assert len(S) == 6000
    h = len(S)
    f = letter_counts(S)
    ok(f == [4561, 471, 491, 477], f"D TWO counts {f}")
    ok(Dv(BASIS[0][0], h, f) == -20, "D Dcg")
    ok(Dv(BASIS[1][0], h, f) == -6, "D Dct")
    ok(Dv(BASIS[2][0], h, f) == 8, "D Da")
    Lp = 999
    # C-G
    vb = [0, 1, -1, 0]
    vsp = spatial_vsp(S, Lp, vb)
    ok(Fr(Lp, 1) * vsp == Fr(963223, 29970000), f"D Vsp C-G {Fr(Lp,1)*vsp}")
    ok(Fr(Lp, 1) * vsp <= Fr(1600, 1), "D WM5 C-G")
    # A
    vbA = [-1, 0, 0, -3]
    vspA = spatial_vsp(S, Lp, vbA)
    ok(Fr(Lp, 1) * vspA == Fr(5457541, 374625000), f"D Vsp A {Fr(Lp,1)*vspA}")
    ok(Fr(Lp, 1) * vspA <= Fr(1024, 1), "D WM5 A")


def check_E() -> None:
    # [E] equivalence: for (A,CGT) J=2, balanced-invariant <=> f_C==f_G==f_T.
    # Exhaustive small integer check over many (C,F) combos represented by f,w.
    import random

    rng = random.Random(5065702)
    nA = [1, 0, 0, 0]
    nCGT = [0, 1, 1, 1]
    for _ in range(300):
        Cg = rng.randint(0, 40)
        F = [rng.randint(0, 40) for _ in range(4)]
        w1 = rng.randint(0, 20)
        w2 = rng.randint(0, 20)
        h = Cg + 1 * w1 + 3 * w2
        f = [F[i] + nA[i] * w1 + nCGT[i] * w2 for i in range(4)]
        Dcg = f[1] - f[2]
        Dct = f[1] - f[3]
        Da = h - f[0] - 3 * f[3]
        # all D_v zero for invariant basis iff f_C==f_G==f_T
        bal = (Dcg == 0 and Dct == 0 and Da == 0)
        eq = (f[1] == f[2] == f[3])
        ok(bal == eq, "E equivalence")
        # and also equivalent to graph-side conditions
        ok(Dcg == F[1] - F[2], "E Dcg graph")
        ok(Dct == F[1] - F[3], "E Dct graph")
        ok(Da == Cg - F[0] - 3 * F[3], "E Da graph")


def check_F() -> None:
    # [F] local links exist.
    root = Path(__file__).resolve().parent
    for name in [
        "two-balanced-invariant-j2-506.md",
        "two-multirun-meter-cert-506.md",
        "two-meter-506.md",
        "bl-twometer-balTWO-506.md",
        "verify_506_two_balanced_invariant_j2.py",
    ]:
        ok((root / name).exists(), f"F exists {name}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    global N
    if args.mutate:
        # Inject a wrong count to confirm the checker catches it.
        S = make_balanced_invariant()
        f = letter_counts(S)
        ok(f[1] == f[2] + 1, "MUTATION injected")
    print(f"two-balanced-invariant-j2-506: OK ({N} checks)")


if __name__ == "__main__":
    main()
