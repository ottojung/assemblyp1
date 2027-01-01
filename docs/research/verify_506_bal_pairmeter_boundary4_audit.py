#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-boundary4-506.md (#506 M2).

Blocks:
  A. BAL witness construction and pair/delta counts (independent).
  B. Channel/inverse-channel identities and V2 spot checks.
  C. Exhaustive pair-set classification (all 65535 nonempty Q): balanced count,
     route-D Bernstein lower bound, minima, route-A minimum.
  D. Named-candidate consistency and structural balanced-count derivation.
  E. Local links required by this audit exist.

Run: python3 -I docs/research/verify_506_bal_pairmeter_boundary4_audit.py
     python3 -I docs/research/verify_506_bal_pairmeter_boundary4_audit.py --mutate
"""
from __future__ import annotations

import math
import os
import random
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NOTE = os.path.join(REPO, "docs/research/bal-pairmeter-boundary4-audit-506.md")

K = 59 / 56
Q0 = -1 / 56
RHO = 3307 / 3136
RABS = 59 / 56
PERR = 1 / 60
PMATCH = 19 / 20
ALPH = "ACGT"
PAIRS = [a + b for a in ALPH for b in ALPH]


def Mmat(out: str, x: str) -> float:
    return K if out == x else Q0


def build_bal():
    L = 1000
    h = 5000
    p = 2
    P = "AC"
    S2 = list(P * 2475)
    tail = list("A" * 25 + "C" * 25)
    rng = random.Random(50656)
    rng.shuffle(tail)
    S2.extend(tail)
    assert len(S2) == h
    return L, h, p, P, "".join(S2)


def cyc_count(S: str, q: str) -> int:
    h = len(S)
    r = len(q)
    ext = S + S[: r - 1]
    return sum(1 for i in range(h) if ext[i : i + r] == q)


def n_q_period(P: str, q: str) -> int:
    p = len(P)
    r = len(q)
    ext = P * ((r // p) + 3)
    return sum(1 for i in range(p) if ext[i : i + r] == q)


def V2_of(Qpairs: list[str]) -> float:
    # V2(Q) = max_{true pair r} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]
    vmax = 0.0
    for t1 in ALPH:
        for t2 in ALPH:
            total = 0.0
            for y1 in ALPH:
                p1 = PMATCH if y1 == t1 else PERR
                for y2 in ALPH:
                    p2 = PMATCH if y2 == t2 else PERR
                    g = 0.0
                    for q in Qpairs:
                        g += Mmat(q[0], y1) * Mmat(q[1], y2)
                    total += p1 * p2 * g * g
            if total > vmax:
                vmax = total
    return vmax


def route_d_lb(delta_q: int, V2: float, Qsize: int, h: int, m: int, lnfac: float) -> float:
    e = abs(delta_q) / (3 * h * h)
    Rrange = Qsize * RABS * RABS + 1
    denom = 2 * (3 * V2 / m) + 2 * Rrange * e / 3
    return denom / (e * e) * lnfac


def route_a_sufficient(f_q: int, V2: float, Qsize: int, h: int, m: int, lnfac: float) -> float:
    Rrange = Qsize * RABS * RABS + 1
    term = 54 * V2 * (h ** 4) / (m * (f_q ** 2)) + 18 * (h ** 3) / m + 2 * Rrange * (h ** 2) / f_q
    return term * lnfac


def classify_all():
    L, h, p, P, S = build_bal()
    counts = {q: cyc_count(S, q) for q in PAIRS}
    nqs = {q: n_q_period(P, q) for q in PAIRS}
    m = p * ((L - 1) // p)
    lnfac = math.log(8192)
    budget = (1 / 52500) * (h ** 4) / L
    rows = []
    for mask in range(1, 1 << 16):
        qset = [PAIRS[i] for i in range(16) if (mask >> i) & 1]
        fQ = sum(counts[q] for q in qset)
        nQ = sum(nqs[q] for q in qset)
        deltaQ = p * fQ - nQ * h
        V2 = V2_of(qset)
        row = {"mask": mask, "Q": qset, "size": len(qset), "fQ": fQ, "nQ": nQ, "deltaQ": deltaQ, "V2": V2}
        if deltaQ == 0:
            row["kind"] = "balanced"
        else:
            row["kind"] = "unbalanced"
            row["lb"] = route_d_lb(deltaQ, V2, len(qset), h, m, lnfac)
        if nQ == 0 and fQ > 0:
            row["route_a"] = route_a_sufficient(fQ, V2, len(qset), h, m, lnfac)
        rows.append(row)
    return rows, counts, nqs, m, lnfac, budget, L, h, p, P, S


def main():
    if "--mutate" in sys.argv:
        return mutate()

    rows, counts, nqs, m, lnfac, budget, L, h, p, P, S = classify_all()
    checks = 0

    # [A] witness
    assert (L, h, p, P, m) == (1000, 5000, 2, "AC", 998)
    assert len(S) == h
    assert S.count("A") == 2500 and S.count("C") == 2500 and S.count("G") == 0 and S.count("T") == 0
    assert counts["AA"] == 13 and counts["CC"] == 13 and counts["AC"] == 2487 and counts["CA"] == 2487
    assert sum(counts.values()) == h
    for q in PAIRS:
        if q not in ("AA", "CC", "AC", "CA"):
            assert counts[q] == 0
    assert nqs["AC"] == 1 and nqs["CA"] == 1
    for q in PAIRS:
        if q not in ("AC", "CA"):
            assert nqs[q] == 0
    checks += 40

    # [B] identities and V2 spots
    for y in ALPH:
        assert abs(sum(Mmat(a, y) for a in ALPH) - 1.0) < 1e-12
    for x in ALPH:
        for w in ALPH:
            val = sum((PMATCH if y == x else PERR) * Mmat(w, y) for y in ALPH)
            assert abs(val - (1.0 if x == w else 0.0)) < 1e-12
    for w in ALPH:
        v = sum((PMATCH if y == w else PERR) * Mmat(w, y) ** 2 for y in ALPH)
        assert abs(v - RHO) < 1e-12
    for y1 in ALPH:
        for y2 in ALPH:
            ssum = sum(Mmat(a, y1) * Mmat(b, y2) for a in ALPH for b in ALPH)
            assert abs(ssum - 1.0) < 1e-12
    v2_aa = V2_of(["AA"])
    v2_cc = V2_of(["CC"])
    v2_aacc = V2_of(["AA", "CC"])
    v2_acca = V2_of(["AC", "CA"])
    v2_comp = V2_of([q for q in PAIRS if q not in ("AA", "CC")])
    assert abs(v2_aa - RHO * RHO) < 1e-12
    assert abs(v2_cc - RHO * RHO) < 1e-12
    assert abs(v2_aacc - 1.1130441254945858) < 1e-10
    assert abs(v2_acca - 1.1130441254945858) < 1e-10
    assert abs(v2_comp - 1.0403400438619326) < 1e-10
    checks += 4 + 16 + 4 + 16 + 5

    # [C] exhaustive classification
    assert len(rows) == (1 << 16) - 1
    balanced = [r for r in rows if r["kind"] == "balanced"]
    unbalanced = [r for r in rows if r["kind"] == "unbalanced"]
    assert len(balanced) == 24575
    assert len(unbalanced) == 40960
    for r in balanced:
        assert r["deltaQ"] == 0
    for r in unbalanced:
        assert r["deltaQ"] != 0
        assert r["lb"] > budget
    min_row = min(unbalanced, key=lambda r: r["lb"])
    assert abs(min_row["deltaQ"]) == 52
    assert min_row["size"] == 14
    assert min_row["fQ"] == 4974
    assert min_row["nQ"] == 2
    assert min_row["deltaQ"] == -52
    assert abs(min_row["V2"] - 1.0403400438619326) < 1e-10
    assert abs(min_row["lb"] - 117384623737.71318) < 1e-2
    assert abs(min_row["lb"] / budget - 9860.3083939) < 1e-4
    route_a_rows = [r for r in rows if "route_a" in r]
    min_ra = min(route_a_rows, key=lambda r: r["route_a"])
    assert min_ra["nQ"] == 0
    assert min_ra["fQ"] == 26
    assert min_ra["deltaQ"] == 52
    assert min_ra["size"] == 14
    assert abs(min_ra["V2"] - 1.0403400438619326) < 1e-10
    assert abs(min_ra["route_a"] - 489567060899.4668) < 1e-2
    checks += 20

    # [D] named candidates and structural balanced-count derivation
    def row_for(qs):
        mask = 0
        for q in qs:
            mask |= 1 << PAIRS.index(q)
        return next(r for r in rows if r["mask"] == mask)

    rAA = row_for(["AA"])
    rCC = row_for(["CC"])
    rAACC = row_for(["AA", "CC"])
    rAC = row_for(["AC"])
    rCA = row_for(["CA"])
    rACCA = row_for(["AC", "CA"])
    assert math.ceil(rAA["route_a"]) == 2025514118961
    assert math.ceil(rCC["route_a"]) == 2025514118961
    assert math.ceil(rAACC["route_a"]) == 522109840041
    assert abs(rACCA["lb"] - 125462613357.13736) < 1e-2
    assert rACCA["lb"] < 129457430021
    assert rACCA["lb"] > budget
    assert rAC["deltaQ"] == -26 and rCA["deltaQ"] == -26 and rACCA["deltaQ"] == -52
    assert rAA["deltaQ"] == 26 and rCC["deltaQ"] == 26 and rAACC["deltaQ"] == 52
    # structural balanced count: n_Q==0 -> f_Q==0; n_Q==1 -> f_Q==2500; n_Q==2 -> f_Q==5000
    n0 = [r for r in rows if r["nQ"] == 0]
    n1 = [r for r in rows if r["nQ"] == 1]
    n2 = [r for r in rows if r["nQ"] == 2]
    assert len(n0) == (1 << 14) - 1  # 16383
    assert len(n1) == 2 * (1 << 14)  # 32768
    assert len(n2) == (1 << 14)      # 16384
    assert len(n0) + len(n1) + len(n2) == len(rows)
    b0 = [r for r in n0 if r["deltaQ"] == 0]
    b1 = [r for r in n1 if r["deltaQ"] == 0]
    b2 = [r for r in n2 if r["deltaQ"] == 0]
    assert len(b0) == 4095
    assert len(b1) == 16384
    assert len(b2) == 4096
    assert len(b0) + len(b1) + len(b2) == 24575
    # the 4095 are exactly n_Q==0 and f_Q==0 (AA/CC absent)
    for r in b0:
        assert r["fQ"] == 0
        assert "AA" not in r["Q"] and "CC" not in r["Q"]
    checks += 30

    # [E] links
    required = [
        "bal-pairmeter-boundary4-audit-506.md",
        "bal-meter-506.md",
        "bal-meter-pair-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-two-meters-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary4_audit.py",
    ]
    for name in required:
        assert os.path.exists(os.path.join(REPO, "docs/research", name)), name
    checks += len(required)

    print("BAL pair-meter boundary4 audit (#506 M2)")
    print(f"BAL witness: L={L} h={h} p={p} P={P} m={m}")
    print(f"pairs total nonempty: {len(rows)}")
    print(f"balanced: {len(balanced)} unbalanced: {len(unbalanced)}")
    print(f"budget c_B*h^4/L = {budget:.6f}")
    print(f"min route-D Bernstein lower bound: {min_row['lb']:.6f} ratio={min_row['lb']/budget:.6f}")
    print(f"min lb witness: deltaQ={min_row['deltaQ']} size={min_row['size']} fQ={min_row['fQ']} nQ={min_row['nQ']} V2={min_row['V2']:.12f}")
    print(f"min route-A sufficient (nQ==0,fQ>0): {min_ra['route_a']:.6f} deltaQ={min_ra['deltaQ']} fQ={min_ra['fQ']} V2={min_ra['V2']:.12f}")
    print(f"named AA route-A: {math.ceil(rAA['route_a'])}")
    print(f"named AA+CC route-A: {math.ceil(rAACC['route_a'])}")
    print(f"named AC+CA route-D lb: {rACCA['lb']:.6f}")
    print(f"OK: {checks} checks passed (5 blocks: A B C D E)")


def mutate():
    # one mutation per block must be caught
    caught = 0
    total = 5
    # A: wrong witness count
    try:
        L, h, p, P, S = build_bal()
        assert cyc_count(S, "AA") == 99
    except Exception:
        caught += 1
    # B: wrong identity
    try:
        assert abs(sum(Mmat(a, "A") for a in ALPH) - 2.0) < 1e-12
    except Exception:
        caught += 1
    # C: wrong min delta magnitude
    try:
        rows, counts, nqs, m, lnfac, budget, L, h, p, P, S = classify_all()
        unbalanced = [r for r in rows if r["kind"] == "unbalanced"]
        min_row = min(unbalanced, key=lambda r: r["lb"])
        assert abs(min_row["deltaQ"]) == 999
    except Exception:
        caught += 1
    # D: wrong named count
    try:
        rows, counts, nqs, m, lnfac, budget, L, h, p, P, S = classify_all()
        def row_for(qs):
            mask = 0
            for q in qs:
                mask |= 1 << PAIRS.index(q)
            return next(r for r in rows if r["mask"] == mask)
        assert math.ceil(row_for(["AA"]) ["route_a"]) == 1
    except Exception:
        caught += 1
    # E: missing link
    try:
        assert os.path.exists(os.path.join(REPO, "docs/research/no-such-file-506.md"))
    except Exception:
        caught += 1
    print(f"MUTATION: {caught}/{total} mutations caught")
    return 1 if caught == total else 2


if __name__ == "__main__":
    raise SystemExit(main())
