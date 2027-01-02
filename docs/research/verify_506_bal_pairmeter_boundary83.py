#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary83-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary83-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K_CH if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> float:
    worst = -1.0
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for q in Qpairs:
                        g += M(q[0], y1) * M(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
    return worst


def word_W(h: int, r: int) -> str:
    w = h // 2
    t = w - r
    T = t + 1
    gaps = [1] * (2 * r)
    gaps[0] = T
    gaps[1] = T
    s: list[str] = []
    for i, g in enumerate(gaps):
        if i % 2 == 0:
            s.append("A")
            s.extend(["C"] * (g - 1))
        else:
            s.append("C")
            s.extend(["A"] * (g - 1))
    out = "".join(s)
    assert len(out) == h
    return out


def word_from_gaps(gaps: list[int]) -> str:
    s: list[str] = []
    for i, g in enumerate(gaps):
        assert g >= 1
        if i % 2 == 0:
            s.append("A")
            s.extend(["C"] * (g - 1))
        else:
            s.append("C")
            s.extend(["A"] * (g - 1))
    return "".join(s)


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def window_counts(s: str, m: int, Q: set[str]) -> list[int]:
    h = len(s)
    ss = s + s + s[:1]
    pref = [0] * (2 * h + 1)
    for i in range(2 * h):
        q = ss[i] + ss[i + 1]
        pref[i + 1] = pref[i] + (1 if q in Q else 0)
    return [pref[start + m] - pref[start] for start in range(h)]


def variance_from_counts(counts: list[int], m: int) -> float:
    mean = sum(counts) / len(counts)
    return sum((v - mean) ** 2 for v in counts) / len(counts) / (m * m)


def n_q(q: str) -> int:
    # in P=AC run word
    return 1 if q in ("AC", "CA") else 0


def delta_of(Q: set[str], pc: dict[str, int], p: int, h: int) -> int:
    fQ = sum(pc[q] for q in Q)
    nQ = sum(n_q(q) for q in Q)
    return p * fQ - nQ * h


def check_A() -> dict:
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    h = 2_133_096
    w = h // 2
    r = 1_064_973
    t = w - r
    c = {
        "rho": 3307 / 3136,
        "R": 59 / 56,
        "c_B": 1 / 52500,
        "ln8192": math.log(8192),
        "L": L,
        "p": p,
        "m": m,
        "h": h,
        "w": w,
        "r": r,
        "t": t,
    }
    assert c["h"] == 2 * c["w"]
    assert c["t"] == c["w"] - c["r"]
    assert c["m"] == 998
    print("A OK")
    return c


ALL4 = {"AA", "AC", "CA", "CC"}
THREE = {
    "AA_AC_CC": {"AA", "AC", "CC"},  # complement of CA
    "AA_CA_CC": {"AA", "CA", "CC"},  # complement of AC
    "AA_AC_CA": {"AA", "AC", "CA"},  # complement of CC
    "AC_CA_CC": {"AC", "CA", "CC"},  # complement of AA
}
COMP = {
    "AA_AC_CC": "CA",
    "AA_CA_CC": "AC",
    "AA_AC_CA": "CC",
    "AC_CA_CC": "AA",
}


def check_B(c: dict) -> None:
    # whole-class identities on representative BAL A/C words
    p = 2
    for h, r in [(c["h"], c["r"]), (c["h"], 1_064_972), (c["h"], 33), (100, 40), (100, 1)]:
        w = h // 2
        t = w - r
        W = word_W(h, r)
        pc = pair_counts(W)
        assert pc["AA"] == t and pc["CC"] == t and pc["AC"] == r and pc["CA"] == r
        # 4-pair total degeneracy
        assert sum(pc[q] for q in ALL4) == h
        assert delta_of(ALL4, pc, p, h) == p * h - 2 * h == 0
        # 3-pair complement identities
        for name, Q in THREE.items():
            q0 = COMP[name]
            Qcomp = {q0}
            fQ = sum(pc[q] for q in Q)
            f0 = pc[q0]
            assert fQ == h - f0
            assert delta_of(Q, pc, p, h) == -delta_of(Qcomp, pc, p, h)
            assert sum(n_q(q) for q in Q) == 2 - n_q(q0)
            # explicit delta values
            if q0 in ("AC", "CA"):
                assert delta_of(Q, pc, p, h) == 2 * t
                assert fQ == w + t
            else:
                assert delta_of(Q, pc, p, h) == -2 * t
                assert fQ == w + r
        # pointwise window complement on a sample
        m = min(98, h - 2)
        m = 2 * (m // 2)
        if m < 2:
            m = 2
        all_cnt = window_counts(W, m, ALL4)
        assert all(v == m for v in all_cnt)
        for name, Q in THREE.items():
            q0 = COMP[name]
            cntQ = window_counts(W, m, Q)
            cnt0 = window_counts(W, m, {q0})
            assert all(cntQ[i] + cnt0[i] == m for i in range(h))
    print("B OK")


def check_C(c: dict) -> dict:
    # explicit witness W
    W = word_W(c["h"], c["r"])
    pc = pair_counts(W)
    assert pc == {"AA": c["t"], "CC": c["t"], "AC": c["r"], "CA": c["r"]}

    # direct window variances
    vars_out: dict[str, float] = {}
    for q in ["AA", "CC", "AC", "CA"]:
        vars_out[q] = variance_from_counts(window_counts(W, c["m"], {q}), c["m"])
    for name, Q in THREE.items():
        vars_out[name] = variance_from_counts(window_counts(W, c["m"], Q), c["m"])
    vars_out["AACC"] = variance_from_counts(window_counts(W, c["m"], {"AA", "CC"}), c["m"])
    vars_out["ACCA"] = variance_from_counts(window_counts(W, c["m"], {"AC", "CA"}), c["m"])
    vars_out["ALL4"] = variance_from_counts(window_counts(W, c["m"], ALL4), c["m"])

    # complement variance identity
    for name, q0 in COMP.items():
        assert abs(vars_out[name] - vars_out[q0]) < 1e-18

    # 4-pair degenerate
    assert vars_out["ALL4"] == 0.0

    # V2 values
    v2 = {
        "AA": v2_for_set(["AA"]),
        "CC": v2_for_set(["CC"]),
        "AC": v2_for_set(["AC"]),
        "CA": v2_for_set(["CA"]),
        "AACC": v2_for_set(["AA", "CC"]),
        "ACCA": v2_for_set(["AC", "CA"]),
        "AA_AC_CC": v2_for_set(["AA", "AC", "CC"]),
        "AA_CA_CC": v2_for_set(["AA", "CA", "CC"]),
        "AA_AC_CA": v2_for_set(["AA", "AC", "CA"]),
        "AC_CA_CC": v2_for_set(["AC", "CA", "CC"]),
    }

    # certificate ratios
    B = c["c_B"] * c["h"] ** 4 / c["L"]
    ratios: dict[str, dict[str, float]] = {}

    def cert(name: str, Q: list[str], V: float) -> dict[str, float]:
        Qs = set(Q)
        fQ = sum(pc[q] for q in Qs)
        dQ = delta_of(Qs, pc, c["p"], c["h"])
        nQ = len(Qs)
        epsA = fQ / (3 * c["h"] * c["h"])
        epsD = abs(dQ) / (3 * c["h"] * c["h"])
        v2v = v2[name]
        NA = c["ln8192"] * (2 * (3 * v2v / c["m"] + V) / (epsA * epsA) + 2 * (nQ * c["R"] * c["R"] + 1) / (3 * epsA))
        ND = c["ln8192"] * (2 * (3 * v2v / c["m"] + V) / (epsD * epsD) + 2 * (nQ * c["R"] * c["R"] + 1) / (3 * epsD)) if epsD > 0 else float("inf")
        return {"fQ": fQ, "delta": dQ, "v2": v2v, "V": V, "epsA": epsA, "epsD": epsD, "NA_over_B": NA / B, "ND_over_B": ND / B}

    # reference singletons/pairs
    for name, Q in [("AA", ["AA"]), ("CC", ["CC"]), ("AC", ["AC"]), ("CA", ["CA"]),
                    ("AACC", ["AA", "CC"]), ("ACCA", ["AC", "CA"])]:
        ratios[name] = cert(name, Q, vars_out[name])

    # three-pair sets
    for name, Q in THREE.items():
        ratios[name] = cert(name, list(Q), vars_out[name])

    # checks: delta-precision fails for all 4 three-pair sets on W
    for name in THREE:
        assert ratios[name]["ND_over_B"] > 3.0
        assert ratios[name]["ND_over_B"] < 3.5
    # route-A passes for all 4 three-pair sets on W
    for name in THREE:
        assert ratios[name]["NA_over_B"] < 1e-4

    # specific expected structure
    assert ratios["AA_AC_CC"]["delta"] == 2 * c["t"]
    assert ratios["AA_CA_CC"]["delta"] == 2 * c["t"]
    assert ratios["AA_AC_CA"]["delta"] == -2 * c["t"]
    assert ratios["AC_CA_CC"]["delta"] == -2 * c["t"]
    assert ratios["AA_AC_CC"]["fQ"] == c["w"] + c["t"]
    assert ratios["AA_AC_CA"]["fQ"] == c["w"] + c["r"]

    # sanity: singletons/combined match boundary81 direction
    assert ratios["AA"]["NA_over_B"] > 13
    assert ratios["AA"]["ND_over_B"] > 3.3
    assert ratios["AACC"]["ND_over_B"] > 1.0

    print("C OK")
    for k in ["AA_AC_CC", "AA_CA_CC", "AA_AC_CA", "AC_CA_CC"]:
        r = ratios[k]
        print(f"  {k}: fQ={r['fQ']} delta={r['delta']} v2={r['v2']:.12f} V={r['V']:.15e} NA/B={r['NA_over_B']:.12e} ND/B={r['ND_over_B']:.12f}")
    return ratios


def check_D() -> None:
    # small exhaustive balanced A/C gap-vector family
    def compositions(total: int, parts: int):
        if parts == 1:
            yield [total]
            return
        for first in range(1, total - (parts - 1) + 1):
            for rest in compositions(total - first, parts - 1):
                yield [first] + rest

    p = 2
    for w, r in [(6, 2), (6, 3), (7, 2), (8, 3)]:
        h = 2 * w
        t = w - r
        m = 4
        for gapsA in compositions(w, r):
            for gapsC in compositions(w, r):
                gaps = []
                for i in range(r):
                    gaps.append(gapsA[i])
                    gaps.append(gapsC[i])
                s = word_from_gaps(gaps)
                assert len(s) == h
                pc = pair_counts(s)
                assert pc["AA"] == t and pc["CC"] == t and pc["AC"] == r and pc["CA"] == r
                all_cnt = window_counts(s, m, ALL4)
                assert all(v == m for v in all_cnt)
                for name, Q in THREE.items():
                    q0 = COMP[name]
                    cntQ = window_counts(s, m, Q)
                    cnt0 = window_counts(s, m, {q0})
                    assert all(cntQ[i] + cnt0[i] == m for i in range(h))
                    fQ = sum(pc[q] for q in Q)
                    f0 = pc[q0]
                    assert fQ == h - f0
                    assert delta_of(Q, pc, p, h) == -delta_of({q0}, pc, p, h)
    print("D OK")


def check_E(c: dict, ratios: dict[str, dict[str, float]]) -> None:
    # split boundary: route-A certified on W, delta-precision fail-closed on W
    for name in THREE:
        r = ratios[name]
        assert r["NA_over_B"] < 1e-4, (name, r["NA_over_B"])
        assert r["ND_over_B"] > 3.0, (name, r["ND_over_B"])
    # reason: fQ is huge (w+t or w+r) but delta magnitude is only 2t
    for name in ["AA_AC_CC", "AA_CA_CC"]:
        r = ratios[name]
        assert r["fQ"] == c["w"] + c["t"]
        assert abs(r["delta"]) == 2 * c["t"]
        assert r["epsA"] / r["epsD"] == r["fQ"] / abs(r["delta"])
        assert r["epsA"] / r["epsD"] > 300
    for name in ["AA_AC_CA", "AC_CA_CC"]:
        r = ratios[name]
        assert r["fQ"] == c["w"] + c["r"]
        assert abs(r["delta"]) == 2 * c["t"]
        assert r["epsA"] / r["epsD"] > 300
    print("E OK")


def check_L() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for needle in [
        "bal-pairmeter-boundary82-506.md",
        "bal-pairmeter-boundary81-506.md",
        "bal-pairmeter-boundary80-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "No closure claim",
        "verify_506_bal_pairmeter_boundary83.py",
    ]:
        assert needle in text, needle
    print("L OK")


def main() -> None:
    c = check_A()
    check_B(c)
    ratios = check_C(c)
    check_D()
    check_E(c, ratios)
    check_L()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
