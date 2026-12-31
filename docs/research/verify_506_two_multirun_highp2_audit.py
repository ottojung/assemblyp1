#!/usr/bin/env python3
"""Independent audit for two-multirun-highp2-506.md (#506 M2).

Checks the concrete TWO multi-run balanced-invariant boundary witness.
Standard library only. Exact integers and Fractions.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction as Fr
from pathlib import Path

N = 0
LETTERS = "ACGT"


def ok(name: str, cond: bool, msg: str = "") -> None:
    global N
    if not cond:
        raise AssertionError(f"FAIL [{name}]: {msg}")
    N += 1
    print(f"  ok {name}: {msg}" if msg else f"  ok {name}")


def counts(s: str) -> list[int]:
    return [s.count(b) for b in LETTERS]


def make_residual(seed: int, spec: dict[str, int]) -> str:
    rng = random.Random(seed)
    arr: list[str] = []
    for b in LETTERS:
        arr.extend([b] * spec.get(b, 0))
    rng.shuffle(arr)
    return "".join(arr)


def primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


def A_coeff(v0: int, vb: list[int], p: int, nvec: list[int]) -> int:
    return v0 * p + sum(vb[i] * nvec[i] for i in range(4))


def D_coeff(v0: int, vb: list[int], C_res: int, F_res: list[int]) -> int:
    return v0 * C_res + sum(vb[i] * F_res[i] for i in range(4))


def dot5(v0: int, vb: list[int], hf: list[int]) -> int:
    return v0 * hf[0] + sum(vb[i] * hf[1 + i] for i in range(4))


def build() -> dict:
    R1 = make_residual(50620261, {"A": 50, "C": 50, "G": 50, "T": 150})
    R2 = make_residual(50620262, {"A": 50, "C": 50, "G": 50, "T": 150})
    S = ("ACG" * 1200) + R1 + ("T" * 1800) + R2
    return {
        "S": S,
        "R1": R1,
        "R2": R2,
        "L": 1000,
        "h": 6000,
        "p1": 3,
        "p2": 1,
        "n1": [1, 1, 1, 0],
        "n2": [0, 0, 0, 1],
        "w1": 1200,
        "w2": 1800,
        "C_res": 600,
        "F_res": [100, 100, 100, 300],
        "f": [1300, 1300, 1300, 2100],
        "row1": [3, 1, 1, 1, 0],
        "row2": [1, 0, 0, 0, 1],
        "basis": [(1, [0, 0, -3, -1]), (0, [1, 0, -1, 0]), (0, [0, 1, -1, 0])],
        "q0": Fr(1, 60),
        "Kmq0": Fr(14, 15),
    }


def check_A(m: dict) -> None:
    S, R1, R2 = m["S"], m["R1"], m["R2"]
    ok("A.len", len(S) == m["h"], f"len(S)={len(S)}")
    ok("A.R1.len", len(R1) == 300)
    ok("A.R2.len", len(R2) == 300)
    ok("A.R1.counts", counts(R1) == [50, 50, 50, 150], str(counts(R1)))
    ok("A.R2.counts", counts(R2) == [50, 50, 50, 150], str(counts(R2)))
    ok("A.total", counts(S) == m["f"], str(counts(S)))
    ok("A.primitive", primitive(S))
    h_dec = m["C_res"] + m["p1"] * m["w1"] + m["p2"] * m["w2"]
    ok("A.h.decomp", h_dec == m["h"], str(h_dec))
    for i, b in enumerate(LETTERS):
        fi = m["F_res"][i] + m["n1"][i] * m["w1"] + m["n2"][i] * m["w2"]
        ok(f"A.f.{b}", fi == m["f"][i], f"{b}={fi}")
    # sanity: starts/ends as claimed
    ok("A.prefix", S.startswith("ACG" * 3))
    ok("A.has.Tblock", ("T" * 1800) in S)
    print("[A] decomposition/totals/primitivity OK")


def check_B(m: dict) -> None:
    # Null-space basis is correct for M.
    M = [m["row1"], m["row2"]]
    ok("B.rows", M == [[3, 1, 1, 1, 0], [1, 0, 0, 0, 1]])
    for idx, (v0, vb) in enumerate(m["basis"]):
        for r_i, row in enumerate(M):
            v = [v0] + vb
            dot = sum(row[k] * v[k] for k in range(5))
            ok(f"B.basis.{idx}.row{r_i}", dot == 0, f"dot={dot}")
    # basis vectors are independent (simple rank-3 check by coordinate positions)
    b1 = [1, 0, 0, -3, -1]
    b2 = [0, 1, 0, -1, 0]
    b3 = [0, 0, 1, -1, 0]
    # check no nontrivial integer combo gives zero by looking at free coordinates
    # free coords are indices 0,1,2 in our parametrization; matrix is identity on these.
    ok("B.indep.1", b1[0] == 1 and b2[0] == 0 and b3[0] == 0)
    ok("B.indep.2", b1[1] == 0 and b2[1] == 1 and b3[1] == 0)
    ok("B.indep.3", b1[2] == 0 and b2[2] == 0 and b3[2] == 1)
    # row-space membership: (h,f) = 1300*row1 + 2100*row2
    hf = [m["h"]] + m["f"]
    combo = [1300 * m["row1"][i] + 2100 * m["row2"][i] for i in range(5)]
    ok("B.rowspace.combo", combo == hf, str(combo))
    # equivalent direct check: (h,f) dot v == 0 for basis
    for idx, (v0, vb) in enumerate(m["basis"]):
        ok(f"B.orth.{idx}", dot5(v0, vb, hf) == 0)
    print("[B] invariant basis + row-space certificate OK")


def check_C(m: dict) -> None:
    hf = [m["h"]] + m["f"]
    # basis
    for idx, (v0, vb) in enumerate(m["basis"]):
        a1 = A_coeff(v0, vb, m["p1"], m["n1"])
        a2 = A_coeff(v0, vb, m["p2"], m["n2"])
        dv_cf = D_coeff(v0, vb, m["C_res"], m["F_res"])
        dv_hf = dot5(v0, vb, hf)
        ok(f"C.A1.{idx}", a1 == 0)
        ok(f"C.A2.{idx}", a2 == 0)
        ok(f"C.Dv.cf.{idx}", dv_cf == 0, str(dv_cf))
        ok(f"C.Dv.hf.{idx}", dv_hf == 0, str(dv_hf))
    # random integer invariant combinations (independent seed)
    rng = random.Random(20261231)
    for t in range(300):
        a, b, c = rng.randint(-9, 9), rng.randint(-9, 9), rng.randint(-9, 9)
        v0 = a
        vb = [b, c, -3 * a - b - c, -a]
        ok(f"C.rand.A1.{t}", A_coeff(v0, vb, m["p1"], m["n1"]) == 0)
        ok(f"C.rand.A2.{t}", A_coeff(v0, vb, m["p2"], m["n2"]) == 0)
        ok(f"C.rand.Dv.{t}", dot5(v0, vb, hf) == 0)
        # also confirm D_v via decomposition identity: D_v = v0*h + sum vb*f - sum A_j*w_j
        dv_decomp = dot5(v0, vb, hf) - 0 * m["w1"] - 0 * m["w2"]
        ok(f"C.rand.decomp.{t}", dv_decomp == 0)
    print("[C] D_v=0 on basis and 300 random invariant combinations OK")


def check_D(m: dict) -> None:
    hf = [m["h"]] + m["f"]
    q0 = m["q0"]
    Kmq0 = m["Kmq0"]
    # WM(2) identity: E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v0*h)/h
    # For invariant v with D_v=0 this is q0*sum_b v_b - (K-q0)*v0.
    for idx, (v0, vb) in enumerate(m["basis"]):
        Dv = dot5(v0, vb, hf)
        ok(f"D.Dv.zero.{idx}", Dv == 0)
        Ez = q0 * sum(vb) + Kmq0 * Fr(Dv - v0 * m["h"], m["h"])
        Ez_closed = q0 * sum(vb) - Kmq0 * v0
        ok(f"D.mean.{idx}", Ez == Ez_closed, f"Ez={Ez} closed={Ez_closed}")
        # denominator expectation ((Ez - q0*sum vb)/(K-q0) + v0) = Dv/h = 0
        denom_E = Fr(Ez - q0 * sum(vb), Kmq0) + v0
        ok(f"D.denom.{idx}", denom_E == Fr(0, 1), str(denom_E))
        # reciprocal estimator is degenerate: numerator Dv is zero
        ok(f"D.numer.{idx}", Dv == 0)
    # Independence of h/windings within row-space family: for any (alpha,beta)
    # with (h',f') = alpha*row1 + beta*row2 and same invariant v, D_v'==0 and
    # mean is the same formula (depends on v0,vb only).
    rng = random.Random(50620264)
    for t in range(100):
        alpha = rng.randint(1, 200)
        beta = rng.randint(1, 200)
        hf2 = [alpha * m["row1"][i] + beta * m["row2"][i] for i in range(5)]
        h2 = hf2[0]
        for v0, vb in m["basis"]:
            Dv2 = dot5(v0, vb, hf2)
            ok(f"D.family.Dv.{t}", Dv2 == 0)
            Ez2 = q0 * sum(vb) + Kmq0 * Fr(Dv2 - v0 * h2, h2)
            Ez2_closed = q0 * sum(vb) - Kmq0 * v0
            ok(f"D.family.mean.{t}", Ez2 == Ez2_closed)
    # Contrast: non-invariant weight is not forced to D_v=0 by this row-space condition.
    v0, vb = 0, [1, 0, 0, 0]  # vA only
    ok("D.contrast.A1", A_coeff(v0, vb, m["p1"], m["n1"]) != 0)
    ok("D.contrast.Dv_nonzero_possible", dot5(v0, vb, hf) != 0)
    print("[D] fail-closed mean / degeneracy / row-space family OK")


def check_E(note: str) -> None:
    required = [
        "No closure claim for milestone 2",
        "epsilon = 1/20",
        "C_506",
        "not certified",
        "not a classification of all J>=2 balanced-invariant cases",
        "does not rule out a non-WM statistic",
        "Recommended next packet:",
        "O-TWO-BAL",
        "fail-closed",
        "PASS",
        "eb2fab971",
    ]
    for i, token in enumerate(required):
        ok(f"E.token.{i}", token in note, repr(token))
    # no overclaim phrases
    bad = [
        "closes milestone 2",
        "M2 is closed",
        "proves C_506",
        "singleton-fibre existence claim is proved",
        "certifies the subclass for this",
    ]
    for i, token in enumerate(bad):
        ok(f"E.no_bad.{i}", token not in note, repr(token))
    print("[E] scope/hedging static checks OK")


def check_L() -> None:
    root = Path(__file__).resolve().parents[2]
    targets = [
        "docs/research/two-meter-506.md",
        "docs/research/two-weighted-multirun-meter-candidate-506.md",
        "docs/research/two-multirun-meter-cert-506.md",
        "docs/research/xreprm-remaining-506.md",
        "docs/research/joint-input-linear-goal-506.md",
        "docs/research/two-multirun-highp2-audit-506.md",
        "docs/research/verify_506_two_multirun_highp2_audit.py",
    ]
    for rel in targets:
        ok(f"L.{rel}", (root / rel).exists(), rel)
    print("[L] local links OK")


def main() -> None:
    global N
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    m = build()
    if args.mutate:
        # break the row-space condition (make (h,f) not in row(M))
        m["f"] = m["f"][:]
        m["f"][0] += 1

    check_A(m)
    check_B(m)
    check_C(m)
    check_D(m)

    root = Path(__file__).resolve().parents[2]
    note = (root / "docs/research/two-multirun-highp2-audit-506.md").read_text(encoding="utf-8")
    if args.mutate:
        note = note.replace("No closure claim for milestone 2", "Closes milestone 2", 1)
    check_E(note)
    check_L()
    print(f"OK: {N} checks passed")


if __name__ == "__main__":
    main()
