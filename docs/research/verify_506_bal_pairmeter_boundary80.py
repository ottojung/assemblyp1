#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary80-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary80-506.md"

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
        "v2_ac": v2_for_set(["AC"]),
        "v2_comb": v2_for_set(["AC", "CA"]),
        "v2_aacc": v2_for_set(["AA", "CC"]),
    }


def budget(h: int, L: int, c_B: float) -> float:
    return c_B * h**4 / L


def S_max(h: int, m: int, r: int) -> int:
    # O(1) closed sum: S_max = r*A(K)-Bsum(K), K=min(r-1,m/2-1), m even here.
    K = min(r - 1, m // 2 - 1)
    if K <= 0:
        return 0
    A = K * m - K * (K + 1)
    Bsum = m * K * (K + 1) // 2 - K * (K + 1) * (2 * K + 1) // 3
    # Bsum must be integer
    assert m * K * (K + 1) % 2 == 0
    assert K * (K + 1) * (2 * K + 1) % 3 == 0
    return r * A - Bsum


def V_max(h: int, m: int, r: int) -> float:
    S = S_max(h, m, r)
    return r / (h * m) + 2 * S / (h * m * m) - r * r / (h * h)


def S_adj_formula(h: int, m: int, r: int) -> int:
    w = h // 2
    t = w - r
    T = t + 1
    Lr = 2 * r - 2
    H = 0
    kmax = min(Lr, m - 1)
    for k in range(1, kmax + 1):
        H += (Lr - k + 1) * (m - k)
    term1 = 0
    jmax = min(Lr, m - T)
    for j in range(0, jmax + 1):
        term1 += (m - T - j)
    term1 *= 2
    term2 = 0
    jmax2 = min(Lr - 1, m - 2 * T)
    for j in range(0, jmax2 + 1):
        term2 += (j + 1) * (m - 2 * T - j)
    return H + term1 + term2


def V_balmax(h: int, m: int, r: int) -> float:
    S = S_adj_formula(h, m, r)
    n = 2 * r
    return n / (h * m) + 2 * S / (h * m * m) - n * n / (h * h)


def N_uniform(c: dict, r: int) -> float:
    h, L, m, w = c["h"], c["L"], c["m"], c["w"]
    t = w - r
    eps = 2 * t / (3 * h * h)
    V = V_max(h, m, r)
    return c["ln8192"] * (2 * (3 * c["rho"] ** 2 / m + V) / (eps * eps) + 2 * (c["R"] ** 2 + 1) / (3 * eps))


def N_comb_bal(c: dict, r: int) -> float:
    h, L, m, w = c["h"], c["L"], c["m"], c["w"]
    t = w - r
    eps = 4 * t / (3 * h * h)
    V = V_balmax(h, m, r)
    return c["ln8192"] * (2 * (3 * c["v2_comb"] / m + V) / (eps * eps) + 2 * (2 * c["R"] ** 2 + 1) / (3 * eps))


def N_singleton_actual(c: dict, r: int, V: float) -> float:
    h, w, m = c["h"], c["w"], c["m"]
    t = w - r
    eps = 2 * t / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["rho"] ** 2 / m + V) / (eps * eps) + 2 * (c["R"] ** 2 + 1) / (3 * eps))


def word_W(h: int, r: int) -> str:
    w = h // 2
    t = w - r
    T = t + 1
    # gap vector (T,T,1,...,1)
    gaps = [1] * (2 * r)
    gaps[0] = T
    gaps[1] = T
    # direct construction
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


def variances_ac_ca_trans(s: str, m: int) -> dict[str, float]:
    h = len(s)
    ss = s + s
    pref_ac = [0] * (2 * h + 1)
    pref_ca = [0] * (2 * h + 1)
    pref_tr = [0] * (2 * h + 1)
    for i in range(2 * h):
        q = ss[i] + ss[(i + 1) % (2 * h)]
        a = 1 if q == "AC" else 0
        b = 1 if q == "CA" else 0
        pref_ac[i + 1] = pref_ac[i] + a
        pref_ca[i + 1] = pref_ca[i] + b
        pref_tr[i + 1] = pref_tr[i] + a + b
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
    return {"V_AC": var(pref_ac), "V_CA": var(pref_ca), "V_trans": var(pref_tr)}


def check_A(c: dict) -> None:
    rho = c["rho"]
    assert abs(c["v2_ac"] - rho * rho) < 1e-12
    assert abs(c["v2_comb"] - c["v2_aacc"]) < 1e-12
    assert abs(c["v2_comb"] - 1.1130441254945858) < 1e-10
    assert c["L"] == 1000 and c["p"] == 2 and c["m"] == 998
    assert c["h"] == 2_133_096 and c["w"] == 1_066_548
    print("A OK")


def check_B(c: dict) -> None:
    h, L, m, w = c["h"], c["L"], c["m"], c["w"]
    B = budget(h, L, c["c_B"])

    # boundary78 singleton boundary
    r = 1_063_635
    ratio_s = N_uniform(c, r) / B
    assert abs(ratio_s - 0.9996746294715355) < 1e-12
    r = 1_063_636
    ratio_s2 = N_uniform(c, r) / B
    assert abs(ratio_s2 - 1.0003028123700946) < 1e-12

    # boundary79 combined boundary
    r = 1_064_972
    ratio_c = N_comb_bal(c, r) / B
    assert abs(ratio_c - 0.9995601004414018) < 1e-12
    assert S_adj_formula(h, m, r) == 1_059_487_363_830
    assert abs(V_balmax(h, m, r) - 0.0013190578723042412) < 1e-15
    r = 1_064_973
    ratio_c2 = N_comb_bal(c, r) / B
    assert abs(ratio_c2 - 1.0006292214523622) < 1e-12
    assert S_adj_formula(h, m, r) == 1_059_488_358_836
    assert abs(V_balmax(h, m, r) - 0.001318123038045682) < 1e-15

    # union map sampled points
    checks = [
        (1, True, True),
        (100000, True, True),
        (500000, True, True),
        (1_063_635, True, True),
        (1_063_636, False, True),
        (1_064_972, False, True),
        (1_064_973, False, False),
        (w - 1, False, False),
    ]
    for r, sing_pass, comb_pass in checks:
        rs = N_uniform(c, r) / B
        rc = N_comb_bal(c, r) / B
        assert (rs <= 1.0) == sing_pass, (r, rs, sing_pass)
        assert (rc <= 1.0) == comb_pass, (r, rc, comb_pass)

    # explicit sampled ratios (stable references)
    assert abs(N_uniform(c, 1_064_973) / B - 3.1516072484012643) < 1e-9
    assert abs(N_comb_bal(c, 1_064_972) / B - 0.9995601004414018) < 1e-12
    print("B OK")


def check_C(c: dict) -> None:
    h, L, m, w = c["h"], c["L"], c["m"], c["w"]
    B = budget(h, L, c["c_B"])
    r = 1_064_973
    t = w - r
    T = t + 1
    assert t == 1575
    assert T == 1576

    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc["AA"] == t
    assert pc["CC"] == t
    assert pc["AC"] == r
    assert pc["CA"] == r
    assert sum(pc.values()) == h

    vv = variances_ac_ca_trans(W, m)
    # exact combined
    assert abs(vv["V_trans"] - V_balmax(h, m, r)) < 1e-12
    assert abs(V_balmax(h, m, r) - 0.001318123038045682) < 1e-15
    comb_ratio = N_comb_bal(c, r) / B
    assert abs(comb_ratio - 1.0006292214523622) < 1e-12
    assert comb_ratio > 1.0

    # singleton actual on W
    assert abs(vv["V_AC"] - 0.00032964796000551467) < 1e-15
    assert abs(vv["V_CA"] - 0.00032941402867002847) < 1e-15
    r_ac = N_singleton_actual(c, r, vv["V_AC"]) / B
    r_ca = N_singleton_actual(c, r, vv["V_CA"]) / B
    assert abs(r_ac - 3.1516072483630873) < 1e-9
    assert abs(r_ca - 3.1514064926494423) < 1e-9
    assert r_ac > 1.0 and r_ca > 1.0

    # singleton uniform class ratio (context)
    r_u = N_uniform(c, r) / B
    assert abs(r_u - 3.1516072484012643) < 1e-9
    assert r_u > 1.0
    print("C OK")


def check_D(c: dict) -> None:
    h, L, m, w = c["h"], c["L"], c["m"], c["w"]
    B = budget(h, L, c["c_B"])
    # sanity: W is a common fail witness in union-fail region (sampled),
    # and combined passes for sampled combined-certified-only points while singleton fails.
    for r in [1_064_973, 1_065_000, w - 2]:
        W = word_W(h, r)
        vv = variances_ac_ca_trans(W, m)
        assert N_comb_bal(c, r) / B > 1.0
        assert N_singleton_actual(c, r, vv["V_AC"]) / B > 1.0
        assert N_singleton_actual(c, r, vv["V_CA"]) / B > 1.0
    for r in [1_063_636, 1_064_000, 1_064_972]:
        W = word_W(h, r)
        vv = variances_ac_ca_trans(W, m)
        assert N_comb_bal(c, r) / B <= 1.0
        # singleton class fails here
        assert N_uniform(c, r) / B > 1.0
        # the word W itself also fails singleton cert in this sampled range
        assert N_singleton_actual(c, r, vv["V_AC"]) / B > 1.0
        assert N_singleton_actual(c, r, vv["V_CA"]) / B > 1.0
    print("D OK")


def check_L() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary79-506.md",
        "bal-pairmeter-boundary78-506.md",
        "bal-pairmeter-boundary76-506.md",
        "bal-pairmeter-boundary73-506.md",
        "bal-pairmeter-boundary30-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary80.py",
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
    print("verify_506_bal_pairmeter_boundary80: OK")


if __name__ == "__main__":
    main()
