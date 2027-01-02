#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary81-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary81-506.md"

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


def constants() -> dict:
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    h = 2_133_096
    w = h // 2
    r = 1_064_973
    t = w - r
    return {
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
        "v2_aa": v2_for_set(["AA"]),
        "v2_cc": v2_for_set(["CC"]),
        "v2_aacc": v2_for_set(["AA", "CC"]),
        "v2_ac": v2_for_set(["AC"]),
        "v2_ca": v2_for_set(["CA"]),
        "v2_acca": v2_for_set(["AC", "CA"]),
    }


def budget(h: int, L: int, c_B: float) -> float:
    return c_B * h**4 / L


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


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def variances_selected(s: str, m: int) -> dict[str, float]:
    h = len(s)
    ss = s + s
    keys = ["AA", "CC", "AC", "CA", "AACC", "ACCA"]
    prefs = {k: [0] * (2 * h + 1) for k in keys}
    for i in range(2 * h):
        q = ss[i] + ss[(i + 1) % (2 * h)]
        aa = 1 if q == "AA" else 0
        cc = 1 if q == "CC" else 0
        ac = 1 if q == "AC" else 0
        ca = 1 if q == "CA" else 0
        prefs["AA"][i + 1] = prefs["AA"][i] + aa
        prefs["CC"][i + 1] = prefs["CC"][i] + cc
        prefs["AC"][i + 1] = prefs["AC"][i] + ac
        prefs["CA"][i + 1] = prefs["CA"][i] + ca
        prefs["AACC"][i + 1] = prefs["AACC"][i] + aa + cc
        prefs["ACCA"][i + 1] = prefs["ACCA"][i] + ac + ca

    def var(pref: list[int]) -> float:
        total = 0
        for st in range(h):
            total += pref[st + m] - pref[st]
        mean = total / (h * m)
        vv = 0.0
        for st in range(h):
            d = (pref[st + m] - pref[st]) / m - mean
            vv += d * d
        return vv / h

    return {k: var(prefs[k]) for k in keys}


def N_routeA(c: dict, fQ: int, V2: float, Vsp: float, Qsize: int) -> float:
    h, m = c["h"], c["m"]
    eps = fQ / (3 * h * h)
    R = c["R"]
    return c["ln8192"] * (2 * (3 * V2 / m + Vsp) / (eps * eps) + 2 * (Qsize * R * R + 1) / (3 * eps))


def N_delta(c: dict, delta_abs: int, V2: float, Vsp: float, Qsize: int) -> float:
    h, m = c["h"], c["m"]
    eps = delta_abs / (3 * h * h)
    R = c["R"]
    return c["ln8192"] * (2 * (3 * V2 / m + Vsp) / (eps * eps) + 2 * (Qsize * R * R + 1) / (3 * eps))


def check_A(c: dict) -> None:
    rho = c["rho"]
    assert abs(c["v2_aa"] - rho * rho) < 1e-12
    assert abs(c["v2_cc"] - rho * rho) < 1e-12
    assert abs(c["v2_ac"] - rho * rho) < 1e-12
    assert abs(c["v2_ca"] - rho * rho) < 1e-12
    assert abs(c["v2_aacc"] - c["v2_acca"]) < 1e-12
    assert abs(c["v2_aacc"] - 1.1130441254945858) < 1e-10
    assert c["L"] == 1000 and c["p"] == 2 and c["m"] == 998
    assert c["h"] == 2_133_096 and c["w"] == 1_066_548
    assert c["r"] == 1_064_973 and c["t"] == 1575
    print("A OK")


def check_B(c: dict) -> None:
    h, r, t = c["h"], c["r"], c["t"]
    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc["AA"] == t
    assert pc["CC"] == t
    assert pc["AC"] == r
    assert pc["CA"] == r
    assert sum(pc.values()) == h
    # deltas for P=AC, p=2
    assert c["p"] * t - 0 * h == 2 * t  # AA
    assert c["p"] * t - 0 * h == 2 * t  # CC
    assert c["p"] * r - 1 * h == -2 * t  # AC
    assert c["p"] * r - 1 * h == -2 * t  # CA
    print("B OK")


def check_C(c: dict) -> None:
    h, r, t = c["h"], c["r"], c["t"]
    B = budget(h, c["L"], c["c_B"])
    W = word_W(h, r)
    vv = variances_selected(W, c["m"])

    # complement identity on A/C-only word: V_AACC == V_ACCA
    assert abs(vv["AACC"] - vv["ACCA"]) < 1e-12
    # cross-check with boundary80 formula value
    assert abs(vv["ACCA"] - 0.001318123038045682) < 1e-12

    # route-A (Lemma CMB precision f_Q/(3*h^2))
    r_aa_a = N_routeA(c, t, c["v2_aa"], vv["AA"], 1) / B
    r_cc_a = N_routeA(c, t, c["v2_cc"], vv["CC"], 1) / B
    r_aacc_a = N_routeA(c, 2 * t, c["v2_aacc"], vv["AACC"], 2) / B
    assert r_aa_a > 13.47
    assert r_cc_a > 13.47
    assert abs(r_aa_a - 13.472216351758576) < 1e-9
    assert abs(r_cc_a - 13.472216351758513) < 1e-9
    assert abs(r_aacc_a - 4.002516673094611) < 1e-9

    # delta-precision (same Bernstein shape, precision |delta|/(3*h^2))
    r_aa_d = N_delta(c, 2 * t, c["v2_aa"], vv["AA"], 1) / B
    r_cc_d = N_delta(c, 2 * t, c["v2_cc"], vv["CC"], 1) / B
    r_aacc_d = N_delta(c, 4 * t, c["v2_aacc"], vv["AACC"], 2) / B
    assert abs(r_aa_d - 3.3680541575833445) < 1e-9
    assert abs(r_cc_d - 3.368054157583329) < 1e-9
    # AACC delta-precision is identical to ACCA delta-precision on A/C-only word
    r_acca_d = N_delta(c, 4 * t, c["v2_acca"], vv["ACCA"], 2) / B
    assert abs(r_aacc_d - r_acca_d) < 1e-12
    # direct window-count gives 1.0006292214142067; formula V_balmax gives 1.0006292214523622
    assert abs(r_aacc_d - 1.0006292214142067) < 1e-9
    assert abs(r_acca_d - 1.0006292214142067) < 1e-9
    V_balmax_formula = 0.001318123038045682  # boundary79 formula
    r_aacc_d_formula = N_delta(c, 4 * t, c["v2_aacc"], V_balmax_formula, 2) / B
    r_acca_d_formula = N_delta(c, 4 * t, c["v2_acca"], V_balmax_formula, 2) / B
    assert abs(r_aacc_d_formula - 1.0006292214523622) < 1e-12
    assert abs(r_acca_d_formula - 1.0006292214523622) < 1e-12

    # reference: known boundary80 values
    r_ac_d = N_delta(c, 2 * t, c["v2_ac"], vv["AC"], 1) / B
    r_ca_d = N_delta(c, 2 * t, c["v2_ca"], vv["CA"], 1) / B
    assert abs(r_ac_d - 3.1516072483630873) < 1e-9
    assert abs(r_ca_d - 3.1514064926494423) < 1e-9

    # all fail
    for name, ratio in [
        ("AA-routeA", r_aa_a), ("CC-routeA", r_cc_a), ("AACC-routeA", r_aacc_a),
        ("AA-delta", r_aa_d), ("CC-delta", r_cc_d), ("AACC-delta", r_aacc_d),
        ("AC-delta", r_ac_d), ("CA-delta", r_ca_d), ("ACCA-delta", r_acca_d),
    ]:
        assert ratio > 1.0, (name, ratio)

    # store for D
    c["_vv"] = vv
    c["_ratios"] = {
        "r_aa_a": r_aa_a, "r_cc_a": r_cc_a, "r_aacc_a": r_aacc_a,
        "r_aa_d": r_aa_d, "r_cc_d": r_cc_d, "r_aacc_d": r_aacc_d,
        "r_ac_d": r_ac_d, "r_ca_d": r_ca_d, "r_acca_d": r_acca_d,
    }
    print("C OK")


def check_D(c: dict) -> None:
    # sanity: at a combined-certified point r=1,064,972 (t=1576) the AA/CC route-A
    # certificates still fail badly (their epsilon is even smaller relative to budget).
    h, w = c["h"], c["w"]
    B = budget(h, c["L"], c["c_B"])
    r = 1_064_972
    t = w - r
    W = word_W(h, r)
    vv = variances_selected(W, c["m"])
    assert N_routeA(c, t, c["v2_aa"], vv["AA"], 1) / B > 13.0
    assert N_routeA(c, t, c["v2_cc"], vv["CC"], 1) / B > 13.0
    assert N_routeA(c, 2 * t, c["v2_aacc"], vv["AACC"], 2) / B > 3.9
    # but the combined AC+CA delta-precision passes at this point (boundary79)
    assert N_delta(c, 4 * t, c["v2_acca"], vv["ACCA"], 2) / B < 1.0
    print("D OK")


def check_L() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary80-506.md",
        "bal-pairmeter-boundary79-506.md",
        "bal-pairmeter-boundary78-506.md",
        "bal-pairmeter-boundary76-506.md",
        "bal-pairmeter-boundary73-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary81.py",
    ]:
        assert ref in text, ref
        assert (base / ref).exists(), ref
    lower = text.lower()
    assert "no closure" in lower
    assert "fail-closed" in lower
    print("L OK")


def main() -> None:
    c = constants()
    check_A(c)
    check_B(c)
    check_C(c)
    check_D(c)
    check_L()
    print("verify_506_bal_pairmeter_boundary81: OK")


if __name__ == "__main__":
    main()
