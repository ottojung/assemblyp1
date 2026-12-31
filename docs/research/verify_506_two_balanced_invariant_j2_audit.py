#!/usr/bin/env python3
"""Independent audit checks for two-balanced-invariant-j2-506.md (#506 M2).

Standard library only. Exact integers and Fractions throughout.
Does NOT import the audited verifier. Recomputes claims from definitions.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Fr
from itertools import product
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
    # any phase of CGT repeating
    for phi in range(3):
        if all(w[i] == "CGT"[(phi + i) % 3] for i in range(len(w))):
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
        p0 = {"C": 0, "G": 1, "T": 2}.get(c)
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


K = Fr(19, 20)
q0 = Fr(1, 60)
Kmq0 = K - q0

# (v0, vA, vC, vG, vT)
BASIS = [
    ((0, 0, 1, -1, 0), "C-G"),
    ((0, 0, 1, 0, -1), "C-T"),
    ((1, -1, 0, 0, -3), "A"),
]
nA = [1, 0, 0, 0]
nCGT = [0, 1, 1, 1]


def Av(v: tuple[int, int, int, int, int], p: int, n: list[int]) -> int:
    v0, vA, vC, vG, vT = v
    vb = [vA, vC, vG, vT]
    return v0 * p + sum(vb[i] * n[i] for i in range(4))


def Dv(v: tuple[int, int, int, int, int], h: int, f: list[int]) -> int:
    v0, vA, vC, vG, vT = v
    vb = [vA, vC, vG, vT]
    return v0 * h + sum(vb[i] * f[i] for i in range(4))


def make_balanced_invariant() -> str:
    R1 = "CTGA" * 15
    R2 = "GACT" * 15
    S = ("A" * 300) + R1 + ("CGT" * 60) + R2
    assert len(S) == 600
    return S


def make_informative_sibling() -> str:
    R1 = "CTGA" * 15
    R2 = "GACT" * 15
    S = ("A" * 300) + R1 + ("CGT" * 60) + R2
    S = list(S)
    assert S[300] == "C"
    S[300] = "A"
    return "".join(S)


def check_basis() -> None:
    # Independent basis/invariance/span check.
    for v, name in BASIS:
        ok(Av(v, 1, nA) == 0, f"A1 basis Av1 {name}")
        ok(Av(v, 3, nCGT) == 0, f"A1 basis Av2 {name}")
    # General solution is (a,-a,b,c,-3a-b-c). Show basis spans it over Z.
    # a*vA + p*vCG + q*vCT = (a,-a,p+q,-p,-q-3a) == (a,-a,b,c,-3a-b-c)
    # iff p=-c, q=b+c.
    samples = [(0, 0, 0), (1, 2, 3), (-2, 5, -1), (7, 0, -4), (3, -2, 1)]
    for a, b, c in samples:
        v = (a, -a, b, c, -3 * a - b - c)
        ok(Av(v, 1, nA) == 0, f"A1 span sample Av1 {a,b,c}")
        ok(Av(v, 3, nCGT) == 0, f"A1 span sample Av2 {a,b,c}")
        p = -c
        q = b + c
        combo = (
            a * BASIS[2][0][0] + p * BASIS[0][0][0] + q * BASIS[1][0][0],
            a * BASIS[2][0][1] + p * BASIS[0][0][1] + q * BASIS[1][0][1],
            a * BASIS[2][0][2] + p * BASIS[0][0][2] + q * BASIS[1][0][2],
            a * BASIS[2][0][3] + p * BASIS[0][0][3] + q * BASIS[1][0][3],
            a * BASIS[2][0][4] + p * BASIS[0][0][4] + q * BASIS[1][0][4],
        )
        ok(combo == v, f"A1 span combo {a,b,c}")
    # Linear independence (quick): matrix rank 3 by inspection of columns.
    # (C-G has G=-1 unique, C-T has T=-1 unique after C-G removed, A has v0=1)
    ok(BASIS[0][0][3] == -1 and BASIS[1][0][3] == 0 and BASIS[2][0][3] == 0, "A1 indep col G")
    ok(BASIS[1][0][4] == -1 and BASIS[2][0][4] == -3 and BASIS[0][0][4] == 0, "A1 indep col T")
    ok(BASIS[2][0][0] == 1 and BASIS[0][0][0] == 0 and BASIS[1][0][0] == 0, "A1 indep col v0")


def check_algebra() -> None:
    S = make_balanced_invariant()
    h = len(S)
    f = letter_counts(S)
    ok(h == 600, "A2 h")
    ok(f == [330, 90, 90, 90], f"A2 counts {f}")
    # decomposition used by note: J=2 classes A,CGT with residual CTGA+GACT
    C_res = h - 300 * 1 - 60 * 3
    F_res = [f[i] - 300 * nA[i] - 60 * nCGT[i] for i in range(4)]
    ok(C_res == 120, f"A2 C_res {C_res}")
    ok(F_res == [30, 30, 30, 30], f"A2 F_res {F_res}")
    # D_v identities
    v_cg, v_ct, v_a = BASIS[0][0], BASIS[1][0], BASIS[2][0]
    ok(Dv(v_cg, h, f) == f[1] - f[2], "A2 Dcg formula")
    ok(Dv(v_ct, h, f) == f[1] - f[3], "A2 Dct formula")
    ok(Dv(v_a, h, f) == h - f[0] - 3 * f[3], "A2 Da formula")
    ok(h - f[0] - 3 * f[3] == f[1] + f[2] - 2 * f[3], "A2 Da identity")
    # graph-side WM(1)
    for v, name in BASIS:
        v0 = v[0]
        vb = list(v[1:])
        D_direct = Dv(v, h, f)
        D_graph = v0 * C_res + sum(vb[i] * F_res[i] for i in range(4))
        ok(D_direct == D_graph, f"A2 WM1 graph/direct {name}")
        ok(D_direct == 0, f"A2 D zero {name}")
    # equivalence (b)<=>(c): f_C==f_G==f_T iff Dcg==Dct==Da==0
    ok((f[1] == f[2] == f[3]) == (Dv(v_cg, h, f) == 0 and Dv(v_ct, h, f) == 0 and Dv(v_a, h, f) == 0), "A2 equiv b c")


def check_mean_collapse() -> None:
    S = make_balanced_invariant()
    h = len(S)
    f = letter_counts(S)
    for v, name in BASIS:
        v0, vA, vC, vG, vT = v
        vb = [vA, vC, vG, vT]
        mean_z = q0 * sum(vb) + Kmq0 * Fr(sum(vb[i] * f[i] for i in range(4)), h)
        mean_closed = q0 * sum(vb) + Kmq0 * Fr(Dv(v, h, f) - v0 * h, h)
        mean_collapsed = q0 * sum(vb) - Kmq0 * Fr(v0, 1)
        ok(mean_z == mean_closed, f"A3 mean closed {name}")
        ok(mean_z == mean_collapsed, f"A3 mean collapsed {name}")


def check_witness() -> None:
    S = make_balanced_invariant()
    h = len(S)
    Lp = 99
    Ablocks = [(st, l) for st, l in maximal_a_blocks(S) if l >= Lp]
    CGTblocks = [(st, l) for st, l in maximal_cgt_blocks(S) if l >= Lp]
    ok(Ablocks == [(0, 300)], f"B A blocks {Ablocks}")
    ok(CGTblocks == [(360, 180)], f"B CGT blocks {CGTblocks}")
    ng = nbad_geom(h, Lp, Ablocks + CGTblocks)
    npat = nbad_pattern(S, Lp)
    ok(ng == 316, f"B nbad geom {ng}")
    ok(npat == 316, f"B nbad pattern {npat}")
    ok(npat == ng, "B geom==pattern")
    ok(S[299] == "A" and S[300] == "C", "B boundary 299/300")
    ok(S[359] == "A" and S[360] == "C", "B boundary 359/360")
    ok(S[539] == "T" and S[540] == "G", "B boundary 539/540")
    ok(S[599] == "T" and S[0] == "A", "B wrap boundary")


def check_informative() -> None:
    S = make_informative_sibling()
    h = len(S)
    f = letter_counts(S)
    ok(h == 600, "C h")
    ok(f == [331, 89, 90, 90], f"C counts {f}")
    ok(Dv(BASIS[0][0], h, f) == -1, "C Dcg")
    ok(Dv(BASIS[1][0], h, f) == -1, "C Dct")
    ok(Dv(BASIS[2][0], h, f) == -1, "C Da")
    # means differ from balanced-collapsed
    for v, name in BASIS:
        v0, vA, vC, vG, vT = v
        vb = [vA, vC, vG, vT]
        mean_z = q0 * sum(vb) + Kmq0 * Fr(sum(vb[i] * f[i] for i in range(4)), h)
        mean_bal = q0 * sum(vb) - Kmq0 * Fr(v0, 1)
        ok(mean_z != mean_bal, f"C informative mean differs {name}")
    # WM5 sanity (exact)
    Lp = 99
    v_cg = BASIS[0][0]
    vb_cg = [0, 1, -1, 0]
    vsp = spatial_vsp(S, Lp, vb_cg)
    D = Dv(v_cg, h, f)
    Vsig = (sum(abs(x) for x in vb_cg)) ** 2
    lhs = Fr(Lp, 1) * vsp
    rhs = Fr(D * D * Vsig, 1)
    ok(D == -1 and Vsig == 4 and rhs == 4, "C WM5 params")
    ok(lhs == Fr(36533, 11880000), f"C WM5 lhs {lhs}")
    ok(lhs <= rhs, "C WM5 passes")


def check_two_witness_values() -> None:
    # Imported TWO witness (Random(50657)) values cited in note.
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
    # WM5 for C-G and A
    Lp = 999
    vb = [0, 1, -1, 0]
    vsp = spatial_vsp(S, Lp, vb)
    ok(Fr(Lp, 1) * vsp == Fr(963223, 29970000), f"D Vsp C-G {Fr(Lp,1)*vsp}")
    ok(Fr(Lp, 1) * vsp <= Fr((-20) * (-20) * 4, 1), "D WM5 C-G")
    vbA = [-1, 0, 0, -3]
    vspA = spatial_vsp(S, Lp, vbA)
    ok(Fr(Lp, 1) * vspA == Fr(5457541, 374625000), f"D Vsp A {Fr(Lp,1)*vspA}")
    ok(Fr(Lp, 1) * vspA <= Fr(8 * 8 * 16, 1), "D WM5 A")


def check_equivalence_exhaustive_small() -> None:
    # Truly exhaustive small check (bounded ranges), strengthening the original's
    # "exhaustive" comment which was actually random.  Enumerate only consistent
    # decompositions: sum F_b == C_res (residual letter total == residual length).
    for Cg in range(0, 7):
        for w1 in range(0, 7):
            for w2 in range(0, 7):
                h = Cg + w1 + 3 * w2
                if h == 0:
                    continue
                for FA in range(0, 6):
                    for FC in range(0, 6):
                        for FG in range(0, 6):
                            for FT in range(0, 6):
                                F = [FA, FC, FG, FT]
                                if sum(F) != Cg:
                                    continue
                                f = [F[i] + nA[i] * w1 + nCGT[i] * w2 for i in range(4)]
                                assert sum(f) == h
                                Dcg = f[1] - f[2]
                                Dct = f[1] - f[3]
                                Da = h - f[0] - 3 * f[3]
                                bal = (Dcg == 0 and Dct == 0 and Da == 0)
                                eq = (f[1] == f[2] == f[3])
                                ok(bal == eq, "E equiv")
                                ok(Dcg == F[1] - F[2], "E Dcg graph")
                                ok(Dct == F[1] - F[3], "E Dct graph")
                                ok(Da == Cg - F[0] - 3 * F[3], "E Da graph")


def check_sources() -> None:
    root = Path(__file__).resolve().parent
    # Local links when present (audit may run in a worktree without the target note).
    local_targets = [
        "two-multirun-meter-cert-506.md",
        "two-meter-506.md",
        "bl-twometer-balTWO-506.md",
    ]
    for name in local_targets:
        ok((root / name).exists(), f"F exists local {name}")
    # The audited note/verifier exist either locally or in the source worktree.
    src = Path("/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_fam3_506/docs/research")
    for name in [
        "two-balanced-invariant-j2-506.md",
        "verify_506_two_balanced_invariant_j2.py",
    ]:
        ok((root / name).exists() or (src / name).exists(), f"F exists source {name}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    check_basis()
    check_algebra()
    check_mean_collapse()
    check_witness()
    check_informative()
    check_two_witness_values()
    check_equivalence_exhaustive_small()
    check_sources()
    global N
    if args.mutate:
        S = make_balanced_invariant()
        f = letter_counts(S)
        ok(f[1] == f[2] + 1, "MUTATION injected")
    print(f"two-balanced-invariant-j2-506-audit: OK ({N} checks)")


if __name__ == "__main__":
    main()
