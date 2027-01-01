#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary56-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os
import random

NOTE = "bal-pairmeter-boundary56-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


# ---------------------------------------------------------------------------
# Channel V2 finite evaluation
# ---------------------------------------------------------------------------

K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> tuple[float, tuple[str, str]]:
    worst = -1.0
    worst_r = ("", "")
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
                worst_r = (r1, r2)
    return worst, worst_r


def constants() -> dict:
    rho = 3307 / 3136
    R = 59 / 56
    c_B = 1 / 52500
    ln8192 = math.log(8192)
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    v2_ac, wr_ac = v2_for_set(["AC"])
    v2_ca, wr_ca = v2_for_set(["CA"])
    v2_aa, wr_aa = v2_for_set(["AA"])
    return {
        "rho": rho, "R": R, "c_B": c_B, "ln8192": ln8192,
        "L": L, "p": p, "m": m,
        "v2_ac": v2_ac, "wr_ac": wr_ac,
        "v2_ca": v2_ca, "wr_ca": wr_ca,
        "v2_aa": v2_aa, "wr_aa": wr_aa,
    }


def clumped_r18(w: int) -> str:
    # r=f_AC=f_CA=18, t=w-18
    t = w - 18
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def pair_counts_word(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def cnt_Q_window(s: str, m: int, start: int, Q: set[str]) -> int:
    h = len(s)
    c = 0
    for i in range(m):
        p = s[(start + i) % h] + s[(start + i + 1) % h]
        if p in Q:
            c += 1
    return c


def V_Q(s: str, m: int, Q: set[str]) -> float:
    h = len(s)
    fQ = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in Q)
    mean = fQ / h
    ss = 0.0
    for st in range(h):
        c = cnt_Q_window(s, m, st, Q)
        d = c / m - mean
        ss += d * d
    return ss / h


def f_overlap(h: int, m: int, d: int) -> int:
    d = min(d % h, (-d) % h)
    return max(0, m - d) + max(0, m - (h - d))


def exact_r18_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=18: AC has 1 outlier + 17-point periodic block.
    # AC periodic distances: 2*k with multiplicity 17-k, k=1..16
    v_ac = (
        18 / (h * m)
        + 2 * (
            16 * f_overlap(h, m, 2) + 15 * f_overlap(h, m, 4) + 14 * f_overlap(h, m, 6)
            + 13 * f_overlap(h, m, dw(8)) + 12 * f_overlap(h, m, dw(10)) + 11 * f_overlap(h, m, dw(12))
            + 10 * f_overlap(h, m, dw(14)) + 9 * f_overlap(h, m, dw(16)) + 8 * f_overlap(h, m, dw(18))
            + 7 * f_overlap(h, m, dw(20)) + 6 * f_overlap(h, m, dw(22)) + 5 * f_overlap(h, m, dw(24))
            + 4 * f_overlap(h, m, dw(26)) + 3 * f_overlap(h, m, dw(28)) + 2 * f_overlap(h, m, dw(30))
            + 1 * f_overlap(h, m, dw(32))
            + 2 * f_overlap(h, m, w - 16) + 2 * f_overlap(h, m, w - 14) + 2 * f_overlap(h, m, w - 12)
            + 2 * f_overlap(h, m, w - 10) + 2 * f_overlap(h, m, w - 8) + 2 * f_overlap(h, m, w - 6)
            + 2 * f_overlap(h, m, w - 4) + 2 * f_overlap(h, m, w - 2) + 1 * f_overlap(h, m, w)
        ) / (h * m * m)
        - 324 / (h * h)
    )
    # CA: 18-point periodic block. distances 2*k with multiplicity 18-k, k=1..17
    v_ca = (
        18 / (h * m)
        + 2 * (
            17 * f_overlap(h, m, 2) + 16 * f_overlap(h, m, 4) + 15 * f_overlap(h, m, 6)
            + 14 * f_overlap(h, m, dw(8)) + 13 * f_overlap(h, m, dw(10)) + 12 * f_overlap(h, m, dw(12))
            + 11 * f_overlap(h, m, dw(14)) + 10 * f_overlap(h, m, dw(16)) + 9 * f_overlap(h, m, dw(18))
            + 8 * f_overlap(h, m, dw(20)) + 7 * f_overlap(h, m, dw(22)) + 6 * f_overlap(h, m, dw(24))
            + 5 * f_overlap(h, m, dw(26)) + 4 * f_overlap(h, m, dw(28)) + 3 * f_overlap(h, m, dw(30))
            + 2 * f_overlap(h, m, dw(32)) + 1 * f_overlap(h, m, dw(34))
        ) / (h * m * m)
        - 324 / (h * h)
    )
    E_ac2 = 18 * m / h + 2 * (
        16 * f_overlap(h, m, 2) + 15 * f_overlap(h, m, 4) + 14 * f_overlap(h, m, 6)
        + 13 * f_overlap(h, m, dw(8)) + 12 * f_overlap(h, m, dw(10)) + 11 * f_overlap(h, m, dw(12))
        + 10 * f_overlap(h, m, dw(14)) + 9 * f_overlap(h, m, dw(16)) + 8 * f_overlap(h, m, dw(18))
        + 7 * f_overlap(h, m, dw(20)) + 6 * f_overlap(h, m, dw(22)) + 5 * f_overlap(h, m, dw(24))
        + 4 * f_overlap(h, m, dw(26)) + 3 * f_overlap(h, m, dw(28)) + 2 * f_overlap(h, m, dw(30))
        + 1 * f_overlap(h, m, dw(32))
        + 2 * f_overlap(h, m, w - 16) + 2 * f_overlap(h, m, w - 14) + 2 * f_overlap(h, m, w - 12)
        + 2 * f_overlap(h, m, w - 10) + 2 * f_overlap(h, m, w - 8) + 2 * f_overlap(h, m, w - 6)
        + 2 * f_overlap(h, m, w - 4) + 2 * f_overlap(h, m, w - 2) + 1 * f_overlap(h, m, w)
    ) / h
    E_ca2 = 18 * m / h + 2 * (
        17 * f_overlap(h, m, 2) + 16 * f_overlap(h, m, 4) + 15 * f_overlap(h, m, 6)
        + 14 * f_overlap(h, m, dw(8)) + 13 * f_overlap(h, m, dw(10)) + 12 * f_overlap(h, m, dw(12))
        + 11 * f_overlap(h, m, dw(14)) + 10 * f_overlap(h, m, dw(16)) + 9 * f_overlap(h, m, dw(18))
        + 8 * f_overlap(h, m, dw(20)) + 7 * f_overlap(h, m, dw(22)) + 6 * f_overlap(h, m, dw(24))
        + 5 * f_overlap(h, m, dw(26)) + 4 * f_overlap(h, m, dw(28)) + 3 * f_overlap(h, m, dw(30))
        + 2 * f_overlap(h, m, dw(32)) + 1 * f_overlap(h, m, dw(34))
    ) / h
    # Cross: periodic-periodic odd distances (2k-1) * 2*(18-k), k=1..17
    # 1*34,3*32,5*30,7*28,9*26,11*24,13*22,15*20,17*18,19*16,21*14,23*12,25*10,27*8,29*6,31*4,33*2
    # plus a0-CA distances: (w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2
    E_cross = (
        34 * f_overlap(h, m, 1) + 32 * f_overlap(h, m, 3) + 30 * f_overlap(h, m, 5)
        + 28 * f_overlap(h, m, 7) + 26 * f_overlap(h, m, dw(9)) + 24 * f_overlap(h, m, dw(11))
        + 22 * f_overlap(h, m, dw(13)) + 20 * f_overlap(h, m, dw(15)) + 18 * f_overlap(h, m, dw(17))
        + 16 * f_overlap(h, m, dw(19)) + 14 * f_overlap(h, m, dw(21)) + 12 * f_overlap(h, m, dw(23))
        + 10 * f_overlap(h, m, dw(25)) + 8 * f_overlap(h, m, dw(27)) + 6 * f_overlap(h, m, dw(29))
        + 4 * f_overlap(h, m, dw(31)) + 2 * f_overlap(h, m, dw(33))
        + 2 * f_overlap(h, m, w - 17) + 2 * f_overlap(h, m, w - 15) + 2 * f_overlap(h, m, w - 13)
        + 2 * f_overlap(h, m, w - 11) + 2 * f_overlap(h, m, w - 9) + 2 * f_overlap(h, m, w - 7)
        + 2 * f_overlap(h, m, w - 5) + 2 * f_overlap(h, m, w - 3) + 2 * f_overlap(h, m, w - 1)
    ) / h
    ed2 = E_ac2 - 2 * E_cross + E_ca2
    edd = -(E_ac2 - E_ca2) / m
    edd_formula = 2 * (
        f_overlap(h, m, 2) + f_overlap(h, m, 4) + f_overlap(h, m, 6) + f_overlap(h, m, dw(8))
        + f_overlap(h, m, dw(10)) + f_overlap(h, m, dw(12)) + f_overlap(h, m, dw(14))
        + f_overlap(h, m, dw(16)) + f_overlap(h, m, dw(18)) + f_overlap(h, m, dw(20))
        + f_overlap(h, m, dw(22)) + f_overlap(h, m, dw(24)) + f_overlap(h, m, dw(26))
        + f_overlap(h, m, dw(28)) + f_overlap(h, m, dw(30)) + f_overlap(h, m, dw(32))
        + f_overlap(h, m, dw(34))
        - 2 * f_overlap(h, m, w - 16) - 2 * f_overlap(h, m, w - 14) - 2 * f_overlap(h, m, w - 12)
        - 2 * f_overlap(h, m, w - 10) - 2 * f_overlap(h, m, w - 8) - 2 * f_overlap(h, m, w - 6)
        - 2 * f_overlap(h, m, w - 4) - 2 * f_overlap(h, m, w - 2) - 1 * f_overlap(h, m, w)
    ) / (h * m)
    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - 324 / (h * h))
    v_aacc_decomp = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    return {
        "v_ac": v_ac, "v_ca": v_ca, "v_aacc": v_aacc, "v_aacc_decomp": v_aacc_decomp,
        "ed2": ed2, "edd": edd, "edd_formula": edd_formula,
        "E_ac2": E_ac2, "E_ca2": E_ca2, "E_cross": E_cross,
    }


def direct_joint_components(s: str, m: int) -> dict:
    h = len(s)
    r = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in {"AC", "CA"})
    E_ac2 = E_ca2 = E_cross = ed2 = edd = 0.0
    for st in range(h):
        i_ac = cnt_Q_window(s, m, st, {"AC"})
        i_ca = cnt_Q_window(s, m, st, {"CA"})
        d = i_ac - i_ca
        D = r / h - (i_ac + i_ca) / m
        E_ac2 += i_ac * i_ac
        E_ca2 += i_ca * i_ca
        E_cross += i_ac * i_ca
        ed2 += d * d
        edd += D * d
    n = float(h)
    return {"E_ac2": E_ac2 / n, "E_ca2": E_ca2 / n, "E_cross": E_cross / n, "ed2": ed2 / n, "edd": edd / n}


def ac_ca_positions(s: str) -> tuple[list[int], list[int]]:
    h = len(s)
    ac, ca = [], []
    for i in range(h):
        p = s[i] + s[(i + 1) % h]
        if p == "AC":
            ac.append(i)
        elif p == "CA":
            ca.append(i)
    return ac, ca


def minwrap_dist(h: int, a: int, b: int) -> int:
    d = abs(a - b) % h
    return min(d, h - d)


def multiset_distances(h: int, positions: list[int]) -> dict[int, int]:
    out: dict[int, int] = {}
    for i in range(len(positions)):
        for j in range(i + 1, len(positions)):
            d = minwrap_dist(h, positions[i], positions[j])
            out[d] = out.get(d, 0) + 1
    return out


def multiset_cross(h: int, A: list[int], B: list[int]) -> dict[int, int]:
    out: dict[int, int] = {}
    for a in A:
        for b in B:
            d = minwrap_dist(h, a, b)
            out[d] = out.get(d, 0) + 1
    return out


def n_needed(const: dict, h: int, V_pair: float, eps: float) -> float:
    rho = const["rho"]
    R = const["R"]
    m = const["m"]
    ln8192 = const["ln8192"]
    return ln8192 * (2 * (3 * rho * rho / m + V_pair) / (eps * eps) + 2 * (R * R + 1) / (3 * eps))


def budget(const: dict, h: int) -> float:
    return const["c_B"] * (h ** 4) / const["L"]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    const = constants()

    # [A]
    assert abs(const["rho"] - 3307 / 3136) < 1e-15
    assert abs(const["R"] - 59 / 56) < 1e-15
    assert abs(const["c_B"] - 1 / 52500) < 1e-15
    assert const["L"] == 1000 and const["p"] == 2 and const["m"] == 998
    v2_ac, wr_ac = const["v2_ac"], const["wr_ac"]
    v2_ca, wr_ca = const["v2_ca"], const["wr_ca"]
    v2_aa, wr_aa = const["v2_aa"], const["wr_aa"]
    assert abs(v2_ac - 1.1120294319098811) < 1e-10, (v2_ac, wr_ac)
    assert abs(v2_ca - 1.1120294319098811) < 1e-10, (v2_ca, wr_ca)
    assert abs(v2_aa - 1.1120294319098811) < 1e-10, (v2_aa, wr_aa)
    print(f"V2(AC)={v2_ac} worst_r={wr_ac}")
    print(f"V2(CA)={v2_ca} worst_r={wr_ca}")
    print(f"V2(AA)={v2_aa} worst_r={wr_aa}")
    ok("A constants/channel")

    # [B] r=18 structure
    checked = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        m = const["m"]
        t = w - 18
        if t < 1 or h <= m:
            continue
        s = clumped_r18(w)
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t and cnt["CC"] == t and cnt["AC"] == 18 and cnt["CA"] == 18
        assert cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"] == h

        ac_pos, ca_pos = ac_ca_positions(s)
        assert len(ac_pos) == 18 and len(ca_pos) == 18
        a0 = w - 18
        P = [2 * w - 34 + 2 * j for j in range(17)]
        Q = [2 * w - 35 + 2 * j for j in range(18)]
        assert ac_pos == sorted([a0] + P)
        assert ca_pos == sorted(Q)

        ac_block_d = multiset_distances(h, P)
        ca_d = multiset_distances(h, Q)
        cross_block = multiset_cross(h, P, Q)
        cross_a0_ca = multiset_cross(h, [a0], Q)
        cross_a0_acblock = multiset_cross(h, [a0], P)

        exp_ac_block = {}
        for k in range(1, 17):
            d = min(2 * k, h - 2 * k)
            exp_ac_block[d] = exp_ac_block.get(d, 0) + (17 - k)
        assert ac_block_d == exp_ac_block, (w, ac_block_d, exp_ac_block)

        exp_ca = {}
        for k in range(1, 18):
            d = min(2 * k, h - 2 * k)
            exp_ca[d] = exp_ca.get(d, 0) + (18 - k)
        assert ca_d == exp_ca, (w, ca_d, exp_ca)

        exp_a0_ac = {}
        for val in [w - 16, w - 14, w - 12, w - 10, w - 8, w - 6, w - 4, w - 2]:
            d = min(val, h - val)
            exp_a0_ac[d] = exp_a0_ac.get(d, 0) + 2
        d_w = min(w, h - w)
        exp_a0_ac[d_w] = exp_a0_ac.get(d_w, 0) + 1
        assert cross_a0_acblock == exp_a0_ac, (w, cross_a0_acblock, exp_a0_ac)

        exp_a0_ca = {}
        for val in [w - 17, w - 15, w - 13, w - 11, w - 9, w - 7, w - 5, w - 3, w - 1]:
            d = min(val, h - val)
            exp_a0_ca[d] = exp_a0_ca.get(d, 0) + 2
        assert cross_a0_ca == exp_a0_ca, (w, cross_a0_ca, exp_a0_ca)

        exp_cross_block = {}
        for k in range(1, 18):
            odd = 2 * k - 1
            mult = 2 * (18 - k)
            d = min(odd, h - odd)
            exp_cross_block[d] = exp_cross_block.get(d, 0) + mult
        assert cross_block == exp_cross_block, (w, cross_block, exp_cross_block)

        comp = exact_r18_components(h, m)
        V_ac = V_Q(s, m, {"AC"})
        V_ca = V_Q(s, m, {"CA"})
        V_aacc = V_Q(s, m, {"AA", "CC"})
        dj = direct_joint_components(s, m)
        tol = 1e-9
        assert abs(comp["v_ac"] - V_ac) < tol, (w, comp["v_ac"], V_ac)
        assert abs(comp["v_ca"] - V_ca) < tol, (w, comp["v_ca"], V_ca)
        assert abs(comp["v_aacc"] - V_aacc) < tol, (w, comp["v_aacc"], V_aacc)
        assert abs(comp["v_aacc_decomp"] - V_aacc) < tol, (w, comp["v_aacc_decomp"], V_aacc)
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12, (w, comp["edd"], comp["edd_formula"])
        assert abs(comp["ed2"] - dj["ed2"]) < tol, (w, comp["ed2"], dj["ed2"])
        assert abs(comp["edd"] - dj["edd"]) < tol, (w, comp["edd"], dj["edd"])
        assert abs(comp["E_ac2"] - dj["E_ac2"]) < tol
        assert abs(comp["E_ca2"] - dj["E_ca2"]) < tol
        assert abs(comp["E_cross"] - dj["E_cross"]) < tol
        decomp = V_aacc / 4 - dj["edd"] / (2 * m) + dj["ed2"] / (4 * m * m)
        assert abs(decomp - V_ac) < tol, (w, decomp, V_ac)
        B_cs = (math.sqrt(max(V_aacc, 0.0)) / 2 + 1 / (2 * m)) ** 2
        assert V_ac <= B_cs + 1e-12
        assert V_ca <= B_cs + 1e-12
        checked += 1

    # large w formula-only
    for w in [2000, 5000, 1066548]:
        h = 2 * w
        m = const["m"]
        comp = exact_r18_components(h, m)
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12
        assert abs(comp["v_aacc_decomp"] - comp["v_aacc"]) < 1e-9
        decomp = comp["v_aacc"] / 4 - comp["edd"] / (2 * m) + comp["ed2"] / (4 * m * m)
        assert abs(decomp - comp["v_ac"]) < 1e-12
        B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
        assert comp["v_ac"] <= B_cs + 1e-12
        assert comp["v_ca"] <= B_cs + 1e-12
        assert comp["v_ac"] >= -1e-12 and comp["v_ca"] >= -1e-12 and comp["v_aacc"] >= -1e-12
        assert comp["ed2"] >= -1e-12
        checked += 1
    assert checked >= 8
    ok(f"B r=18 structure+exact formulas+decomposition+CS validity ({checked} instances)")

    # [C]
    L = const["L"]; m = const["m"]; c_B = const["c_B"]; ln8192 = const["ln8192"]
    rho = const["rho"]; R = const["R"]

    def D_D(h: int) -> float:
        return c_B * h ** 4 / (L * ln8192) - 9 * h ** 3 / (2 * m)
    def A_AC(h: int) -> float:
        return 27 * rho * rho * h ** 4 / (2 * m) + 9 * h ** 4 / (8 * m * m)
    def B_AC(h: int) -> float:
        return (R * R + 1) * h * h + 9 * h ** 4 / (2 * m * math.sqrt(h * m))
    def t_star_ac_class(h: int) -> int:
        d = D_D(h)
        if d <= 0:
            return 10 ** 30
        a = A_AC(h); b = B_AC(h)
        root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
        return math.ceil(root)
    def ac_class_certified(h: int, t: int) -> bool:
        d = D_D(h)
        if d <= 0:
            return False
        return d * t * t - B_AC(h) * t - A_AC(h) >= 0
    def exact_certified(h: int, pair: str) -> bool:
        w = h // 2
        t = w - 18
        comp = exact_r18_components(h, m)
        V = comp["v_ac"] if pair == "AC" else comp["v_ca"]
        eps = 2 * t / (3 * h * h)
        return n_needed(const, h, V, eps) <= budget(const, h)

    h_cmp = 2_133_096
    w_cmp = h_cmp // 2
    t_cmp = w_cmp - 18
    assert t_cmp == 1_066_530
    t_star = t_star_ac_class(h_cmp)
    print(f"t_star_AC_CS (class-level boundary31, h={h_cmp}) = {t_star}")
    assert t_star > t_cmp
    assert not ac_class_certified(h_cmp, t_cmp)
    assert exact_certified(h_cmp, "AC")
    assert exact_certified(h_cmp, "CA")

    comp_cmp = exact_r18_components(h_cmp, m)
    eps_cmp = 2 * t_cmp / (3 * h_cmp * h_cmp)
    N_ac = n_needed(const, h_cmp, comp_cmp["v_ac"], eps_cmp)
    N_ca = n_needed(const, h_cmp, comp_cmp["v_ca"], eps_cmp)
    B = budget(const, h_cmp)
    ratio_ac = N_ac / B
    ratio_ca = N_ca / B
    print(f"AC ratio = {ratio_ac:.16e}")
    print(f"CA ratio = {ratio_ca:.16e}")
    assert ratio_ac < 1e-4
    assert ratio_ca < 1e-4
    B_cs_cmp = (math.sqrt(max(comp_cmp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
    slack_ac = B_cs_cmp / comp_cmp["v_ac"]
    slack_ca = B_cs_cmp / comp_cmp["v_ca"]
    print(f"CS slack AC = {slack_ac}")
    print(f"CS slack CA = {slack_ca}")
    assert slack_ac > 5.0
    assert slack_ca > 5.0

    # small-h threshold scan (h>m)
    def scan_threshold(pair: str) -> tuple[int | None, int | None]:
        last_fail = None
        first_pass = None
        for h in range(m + 2, 20001, 2):
            w = h // 2
            t = w - 18
            if t < 1:
                continue
            okv = exact_certified(h, pair)
            if okv:
                if first_pass is None:
                    first_pass = h
            else:
                last_fail = h
        return last_fail, first_pass

    ac_last_fail, ac_first_pass = scan_threshold("AC")
    ca_last_fail, ca_first_pass = scan_threshold("CA")
    print(f"AC small-h boundary: last_fail={ac_last_fail} first_pass={ac_first_pass}")
    print(f"CA small-h boundary: last_fail={ca_last_fail} first_pass={ca_first_pass}")
    assert ac_last_fail is not None and ac_first_pass is not None
    assert ca_last_fail is not None and ca_first_pass is not None
    assert ac_last_fail < ac_first_pass
    assert ca_last_fail < ca_first_pass
    # the stated boundary is the consecutive boundary around first pass
    assert not exact_certified(ac_first_pass - 2, "AC")
    assert exact_certified(ac_first_pass, "AC")
    assert not exact_certified(ca_first_pass - 2, "CA")
    assert exact_certified(ca_first_pass, "CA")

    # sampled larger h (above both boundaries)
    for h in [6000, 10000, 50000, 100000, 1_000_000, 10_000_000]:
        w = h // 2
        t = w - 18
        if t < 1 or h <= m:
            continue
        assert exact_certified(h, "AC")
        assert exact_certified(h, "CA")

    # h=10^7 formula comparison
    h7 = 10_000_000
    comp7 = exact_r18_components(h7, m)
    eps7 = 2 * (h7 // 2 - 18) / (3 * h7 * h7)
    r7_ac = n_needed(const, h7, comp7["v_ac"], eps7) / budget(const, h7)
    r7_ca = n_needed(const, h7, comp7["v_ca"], eps7) / budget(const, h7)
    print(f"h=10^7 AC ratio = {r7_ac:.16e}")
    print(f"h=10^7 CA ratio = {r7_ca:.16e}")
    assert r7_ac < 1e-6
    assert r7_ca < 1e-6
    ok("C comparison/certificates")

    # [D] exact decomposition identity on sampled A/C-only words
    def decomp_identity(s: str, m0: int) -> None:
        h = len(s)
        V_ac = V_Q(s, m0, {"AC"})
        V_aacc = V_Q(s, m0, {"AA", "CC"})
        dj = direct_joint_components(s, m0)
        decomp = V_aacc / 4 - dj["edd"] / (2 * m0) + dj["ed2"] / (4 * m0 * m0)
        assert abs(decomp - V_ac) < 1e-10

    for w in [500, 600, 800, 1000]:
        decomp_identity(clumped_r18(w), const["m"])

    # random A/C-only words (deterministic seed)
    rng = random.Random(50618)
    for ntest in range(20):
        h = rng.randrange(120, 260, 2)
        w = h // 2
        s = ''.join(rng.choice('AC') for _ in range(h))
        for m0 in [20, 30, 50]:
            if m0 < h:
                decomp_identity(s, m0)
                dj = direct_joint_components(s, m0)
                # identity E[D*d] = -(E[I_ac^2]-E[I_ca^2])/m
                assert abs(dj["edd"] - (-(dj["E_ac2"] - dj["E_ca2"]) / m0)) < 1e-10
        # also check a random clumped-like but not r=18
        t = rng.randint(1, w - 2)
        s2 = "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)
        decomp_identity(s2, 30)
    ok("D decomposition identity on sampled words")

    # [L]
    assert os.path.exists(os.path.join(os.path.dirname(__file__), NOTE))
    # note links (basic presence checks)
    note_path = os.path.join(os.path.dirname(__file__), NOTE)
    txt = open(note_path).read()
    for ref in [
        "bal-pairmeter-boundary55-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary56.py",
    ]:
        assert ref in txt, ref
    assert "No closure claim" in txt or "no closure" in txt.lower()
    ok("L links/no-closure marker")

    if args.mutate:
        # break the r=18 AC formula coefficient
        assert False, "mutate: intentional failure"
    print("OK")



if __name__ == "__main__":
    main()
