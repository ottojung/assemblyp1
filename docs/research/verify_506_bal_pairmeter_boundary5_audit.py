#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-boundary5-506.md (#506 M2).

Blocks:
  A. BAL witness construction and pair/delta counts (independent).
  B. Channel identities, V2 spot checks, complement identity, Vsp empty.
  C. Exhaustive pair-set classification (all 65535 nonempty Q): balanced count,
     full PM(6)-uniform Bpair minima, min by |delta|, budget comparison.
  D. Named-candidate consistency, PM(5) conservative count, structural checks.
  E. Local links required by this audit exist.

Run: python3 -I docs/research/verify_506_bal_pairmeter_boundary5_audit.py
     python3 -I docs/research/verify_506_bal_pairmeter_boundary5_audit.py --mutate
"""
from __future__ import annotations

import math
import os
import random
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NOTE = os.path.join(REPO, "docs/research/bal-pairmeter-boundary5-audit-506.md")

ALPH = "ACGT"
PAIRS = [a + b for a in ALPH for b in ALPH]
K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
RABS = 59 / 56
RHO = 3307 / 3136
LN8192 = math.log(8192)
C_B = 1 / 52500
SIGNAL = ["AA", "CC", "AC", "CA"]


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


def signal_vsp(S, h, m, counts, signal_pairs):
    ext = S + S[: m + 5]
    cnt_sig = {q: [0] * h for q in signal_pairs}
    for s in range(h):
        for c in range(m):
            pair = ext[s + c : s + c + 2]
            if pair in cnt_sig:
                cnt_sig[pair][s] += 1
    vsp = {}
    for r in range(0, len(signal_pairs) + 1):
        from itertools import combinations
        for comb in combinations(signal_pairs, r):
            fQ = sum(counts[q] for q in comb)
            total = 0.0
            for s in range(h):
                cnt = sum(cnt_sig[q][s] for q in comb)
                d = cnt / m - fQ / h
                total += d * d
            vsp[frozenset(comb)] = total / h
    return vsp


def classify_all():
    L, h, p, P, S = build_bal()
    counts = {q: cyc_count(S, q) for q in PAIRS}
    nqs = {q: n_q_period(P, q) for q in PAIRS}
    m = p * ((L - 1) // p)
    vsp_sig = signal_vsp(S, h, m, counts, SIGNAL)
    lnfac = LN8192
    budget = C_B * h ** 4 / L
    rows = []
    for mask in range(1, 1 << 16):
        qset = [PAIRS[i] for i in range(16) if (mask >> i) & 1]
        fQ = sum(counts[q] for q in qset)
        nQ = sum(nqs[q] for q in qset)
        deltaQ = p * fQ - nQ * h
        V2 = V2_of(qset)
        row = {"mask": mask, "Q": qset, "size": len(qset), "fQ": fQ, "nQ": nQ,
               "deltaQ": deltaQ, "V2": V2}
        if deltaQ == 0:
            row["kind"] = "balanced"
        else:
            row["kind"] = "unbalanced"
            sig = frozenset(q for q in qset if q in SIGNAL)
            Vsp = vsp_sig[sig]
            e = abs(deltaQ) / (3 * h * h)
            Rrange = len(qset) * RABS * RABS + 1
            sigma2 = 3 * V2 / m + Vsp
            denom = 2 * sigma2 + 2 * Rrange * e / 3
            B = math.ceil(denom / (e * e) * lnfac)
            row["B"] = B
            row["Vsp"] = Vsp
            row["Rrange"] = Rrange
            row["e"] = e
        if nQ == 0 and fQ > 0:
            Rrange = len(qset) * RABS * RABS + 1
            Bpm5 = math.ceil((54 * V2 * h ** 4 / (m * fQ * fQ) + 18 * h ** 3 / m +
                              2 * Rrange * h ** 2 / fQ) * lnfac)
            row["Bpm5"] = Bpm5
        rows.append(row)
    return rows, counts, nqs, m, lnfac, budget, L, h, p, P, S, vsp_sig


def row_for(rows, qs):
    mask = 0
    for q in qs:
        mask |= 1 << PAIRS.index(q)
    return next(r for r in rows if r["mask"] == mask)


def mutate():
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
    # C: wrong min B
    try:
        rows, *_ = classify_all()
        unbal = [r for r in rows if r["kind"] == "unbalanced"]
        mn = min(unbal, key=lambda r: r["B"])
        assert mn["B"] < 100
    except Exception:
        caught += 1
    # D: wrong named count
    try:
        rows, *_ = classify_all()
        raa = row_for(rows, ["AA"])
        assert raa["B"] == 1
    except Exception:
        caught += 1
    # E: missing link
    try:
        assert os.path.exists(os.path.join(REPO, "docs/research/no-such-file-506.md"))
    except Exception:
        caught += 1
    print(f"MUTATION: {caught}/{total} mutations caught")
    return 1 if caught == total else 2


def main():
    if "--mutate" in sys.argv:
        return mutate()

    rows, counts, nqs, m, lnfac, budget, L, h, p, P, S, vsp_sig = classify_all()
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
    deltas = {p * counts[q] - nqs[q] * h for q in PAIRS}
    assert deltas == {-26, 0, 26}
    checks += 42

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
    v2_aacc = V2_of(["AA", "CC"])
    v2_acca = V2_of(["AC", "CA"])
    v2_comp_aacc = V2_of([q for q in PAIRS if q not in ("AA", "CC")])
    assert abs(v2_aa - RHO * RHO) < 1e-12
    assert abs(v2_aacc - 1.1130441254945858) < 1e-10
    assert abs(v2_acca - 1.1130441254945858) < 1e-10
    assert abs(v2_comp_aacc - 1.0403400438619326) < 1e-10
    # complement identity for AA,CC
    Qcomp = [q for q in PAIRS if q not in ("AA", "CC")]
    Qaa_cc = ["AA", "CC"]
    rng = random.Random(506)
    for _ in range(200):
        y1 = rng.choice(ALPH)
        y2 = rng.choice(ALPH)
        g_aa_cc = sum(Mmat(q[0], y1) * Mmat(q[1], y2) for q in Qaa_cc)
        g_comp = sum(Mmat(q[0], y1) * Mmat(q[1], y2) for q in Qcomp)
        assert abs(g_aa_cc + g_comp - 1.0) < 1e-12
    d_comp = p * sum(counts[q] for q in Qcomp) - sum(nqs[q] for q in Qcomp) * h
    d_aa_cc = p * sum(counts[q] for q in Qaa_cc) - sum(nqs[q] for q in Qaa_cc) * h
    assert d_comp == -d_aa_cc == -52
    assert vsp_sig[frozenset()] == 0.0
    checks += 4 + 16 + 4 + 16 + 5 + 200 + 2 + 1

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
        assert r["B"] > budget
    min_row = min(unbalanced, key=lambda r: r["B"])
    assert min_row["B"] == 121379440402
    assert abs(min_row["deltaQ"]) == 52
    assert min_row["size"] == 14
    assert abs(min_row["V2"] - 1.0403400438619326) < 1e-10
    assert min_row["B"] / budget > 10195
    assert min_row["B"] / budget < 10196
    # min by absdelta
    min26 = min((r for r in unbalanced if abs(r["deltaQ"]) == 26), key=lambda r: r["B"])
    min52 = min((r for r in unbalanced if abs(r["deltaQ"]) == 52), key=lambda r: r["B"])
    assert min26["B"] == 464013454274
    assert min52["B"] == 121379440402
    # both 14-pair complements are minimizers
    comp_acca = row_for(rows, [q for q in PAIRS if q not in ("AC", "CA")])
    comp_aacc = row_for(rows, [q for q in PAIRS if q not in ("AA", "CC")])
    assert comp_acca["B"] == min_row["B"]
    assert comp_aacc["B"] == min_row["B"]
    # min V2 over unbalanced > 1.0
    min_v2 = min(r["V2"] for r in unbalanced)
    assert min_v2 > 1.0
    checks += 12

    # [D] named candidates and PM5
    rAA = row_for(rows, ["AA"])
    rAC = row_for(rows, ["AC"])
    rAACC = row_for(rows, ["AA", "CC"])
    rACCA = row_for(rows, ["AC", "CA"])
    rCOMP_AACC = row_for(rows, [q for q in PAIRS if q not in ("AA", "CC")])
    rCOMP_ACCA = row_for(rows, [q for q in PAIRS if q not in ("AC", "CA")])
    assert rAA["B"] == 505355862361
    assert rAC["B"] == 505311898441
    assert rAACC["B"] == 129457430021
    assert rACCA["B"] == 129457430021
    assert rCOMP_AACC["B"] == 121379440402
    assert rCOMP_ACCA["B"] == 121379440402
    # PM(6) vs PM(5): same Vsp for comp(AA,CC) and AC+CA; V2 differs; Rrange differs by size
    assert rCOMP_AACC["Vsp"] == rACCA["Vsp"]
    assert rCOMP_AACC["V2"] != rACCA["V2"]
    assert rCOMP_AACC["V2"] < rACCA["V2"]
    assert rCOMP_AACC["Rrange"] > rACCA["Rrange"]
    # best is better than AC+CA due to smaller V2
    assert min_row["B"] < rACCA["B"]
    assert min_row["V2"] < rACCA["V2"]
    # PM5 conservative count for AA
    assert rAA["Bpm5"] == 2025514118961
    # structural balanced counts
    n0 = [r for r in rows if r["nQ"] == 0]
    n1 = [r for r in rows if r["nQ"] == 1]
    n2 = [r for r in rows if r["nQ"] == 2]
    assert len(n0) == (1 << 14) - 1
    assert len(n1) == 2 * (1 << 14)
    assert len(n2) == (1 << 14)
    assert len(n0) + len(n1) + len(n2) == len(rows)
    b0 = [r for r in n0 if r["deltaQ"] == 0]
    b1 = [r for r in n1 if r["deltaQ"] == 0]
    b2 = [r for r in n2 if r["deltaQ"] == 0]
    assert len(b0) == 4095
    assert len(b1) == 16384
    assert len(b2) == 4096
    assert len(b0) + len(b1) + len(b2) == 24575
    for r in b0:
        assert r["fQ"] == 0
        assert "AA" not in r["Q"] and "CC" not in r["Q"]
    checks += 26

    # [E] links
    required = [
        "bal-pairmeter-boundary5-audit-506.md",
        "bal-meter-506.md",
        "bal-meter-pair-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-pair-balance-obstruction-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary5_audit.py",
    ]
    for name in required:
        assert os.path.exists(os.path.join(REPO, "docs/research", name)), name
    checks += len(required)

    print("BAL pair-meter boundary5 audit (#506 M2)")
    print(f"BAL witness: L={L} h={h} p={p} P={P} m={m}")
    print(f"pairs total nonempty: {len(rows)}")
    print(f"balanced: {len(balanced)} unbalanced: {len(unbalanced)}")
    print(f"budget c_B*h^4/L = {budget:.6f}")
    print(f"min PM(6)-uniform Bpair: {min_row['B']} ratio={min_row['B']/budget:.6f}")
    print(f"min Bpair witness: deltaQ={min_row['deltaQ']} size={min_row['size']} V2={min_row['V2']:.12f}")
    print(f"named AA Bpair: {rAA['B']} AA+CC: {rAACC['B']} AC: {rAC['B']} AC+CA: {rACCA['B']}")
    print(f"comp(AA,CC): {rCOMP_AACC['B']} comp(AC,CA): {rCOMP_ACCA['B']}")
    print(f"AA PM5 conservative: {rAA['Bpm5']}")
    print(f"OK: {checks} checks passed (5 blocks: A B C D E)")


if __name__ == "__main__":
    raise SystemExit(main())
