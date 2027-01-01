#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary58-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary58-506.md"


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
        "rho": rho,
        "R": R,
        "c_B": c_B,
        "ln8192": ln8192,
        "L": L,
        "p": p,
        "m": m,
        "v2_ac": v2_ac,
        "wr_ac": wr_ac,
        "v2_ca": v2_ca,
        "wr_ca": wr_ca,
        "v2_aa": v2_aa,
        "wr_aa": wr_aa,
    }


def clumped_r20(w: int) -> str:
    # r=f_AC=f_CA=20, t=w-20
    t = w - 20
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


def exact_r20_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=20: AC has 1 outlier + 19-point periodic block.
    # AC periodic distances: 2*k with multiplicity 19-k, k=1..18
    v_ac = (
        20 / (h * m)
        + 2
        * (
            18 * f_overlap(h, m, 2)
            + 17 * f_overlap(h, m, 4)
            + 16 * f_overlap(h, m, 6)
            + 15 * f_overlap(h, m, dw(8))
            + 14 * f_overlap(h, m, dw(10))
            + 13 * f_overlap(h, m, dw(12))
            + 12 * f_overlap(h, m, dw(14))
            + 11 * f_overlap(h, m, dw(16))
            + 10 * f_overlap(h, m, dw(18))
            + 9 * f_overlap(h, m, dw(20))
            + 8 * f_overlap(h, m, dw(22))
            + 7 * f_overlap(h, m, dw(24))
            + 6 * f_overlap(h, m, dw(26))
            + 5 * f_overlap(h, m, dw(28))
            + 4 * f_overlap(h, m, dw(30))
            + 3 * f_overlap(h, m, dw(32))
            + 2 * f_overlap(h, m, dw(34))
            + 1 * f_overlap(h, m, dw(36))
            + 2 * f_overlap(h, m, w - 18)
            + 2 * f_overlap(h, m, w - 16)
            + 2 * f_overlap(h, m, w - 14)
            + 2 * f_overlap(h, m, w - 12)
            + 2 * f_overlap(h, m, w - 10)
            + 2 * f_overlap(h, m, w - 8)
            + 2 * f_overlap(h, m, w - 6)
            + 2 * f_overlap(h, m, w - 4)
            + 2 * f_overlap(h, m, w - 2)
            + 1 * f_overlap(h, m, w)
        )
        / (h * m * m)
        - 400 / (h * h)
    )
    # CA: 20-point periodic block. distances 2*k with multiplicity 20-k, k=1..19
    v_ca = (
        20 / (h * m)
        + 2
        * (
            19 * f_overlap(h, m, 2)
            + 18 * f_overlap(h, m, 4)
            + 17 * f_overlap(h, m, 6)
            + 16 * f_overlap(h, m, dw(8))
            + 15 * f_overlap(h, m, dw(10))
            + 14 * f_overlap(h, m, dw(12))
            + 13 * f_overlap(h, m, dw(14))
            + 12 * f_overlap(h, m, dw(16))
            + 11 * f_overlap(h, m, dw(18))
            + 10 * f_overlap(h, m, dw(20))
            + 9 * f_overlap(h, m, dw(22))
            + 8 * f_overlap(h, m, dw(24))
            + 7 * f_overlap(h, m, dw(26))
            + 6 * f_overlap(h, m, dw(28))
            + 5 * f_overlap(h, m, dw(30))
            + 4 * f_overlap(h, m, dw(32))
            + 3 * f_overlap(h, m, dw(34))
            + 2 * f_overlap(h, m, dw(36))
            + 1 * f_overlap(h, m, dw(38))
        )
        / (h * m * m)
        - 400 / (h * h)
    )
    E_ac2 = 20 * m / h + 2 * (
        18 * f_overlap(h, m, 2)
        + 17 * f_overlap(h, m, 4)
        + 16 * f_overlap(h, m, 6)
        + 15 * f_overlap(h, m, dw(8))
        + 14 * f_overlap(h, m, dw(10))
        + 13 * f_overlap(h, m, dw(12))
        + 12 * f_overlap(h, m, dw(14))
        + 11 * f_overlap(h, m, dw(16))
        + 10 * f_overlap(h, m, dw(18))
        + 9 * f_overlap(h, m, dw(20))
        + 8 * f_overlap(h, m, dw(22))
        + 7 * f_overlap(h, m, dw(24))
        + 6 * f_overlap(h, m, dw(26))
        + 5 * f_overlap(h, m, dw(28))
        + 4 * f_overlap(h, m, dw(30))
        + 3 * f_overlap(h, m, dw(32))
        + 2 * f_overlap(h, m, dw(34))
        + 1 * f_overlap(h, m, dw(36))
        + 2 * f_overlap(h, m, w - 18)
        + 2 * f_overlap(h, m, w - 16)
        + 2 * f_overlap(h, m, w - 14)
        + 2 * f_overlap(h, m, w - 12)
        + 2 * f_overlap(h, m, w - 10)
        + 2 * f_overlap(h, m, w - 8)
        + 2 * f_overlap(h, m, w - 6)
        + 2 * f_overlap(h, m, w - 4)
        + 2 * f_overlap(h, m, w - 2)
        + 1 * f_overlap(h, m, w)
    ) / h
    E_ca2 = 20 * m / h + 2 * (
        19 * f_overlap(h, m, 2)
        + 18 * f_overlap(h, m, 4)
        + 17 * f_overlap(h, m, 6)
        + 16 * f_overlap(h, m, dw(8))
        + 15 * f_overlap(h, m, dw(10))
        + 14 * f_overlap(h, m, dw(12))
        + 13 * f_overlap(h, m, dw(14))
        + 12 * f_overlap(h, m, dw(16))
        + 11 * f_overlap(h, m, dw(18))
        + 10 * f_overlap(h, m, dw(20))
        + 9 * f_overlap(h, m, dw(22))
        + 8 * f_overlap(h, m, dw(24))
        + 7 * f_overlap(h, m, dw(26))
        + 6 * f_overlap(h, m, dw(28))
        + 5 * f_overlap(h, m, dw(30))
        + 4 * f_overlap(h, m, dw(32))
        + 3 * f_overlap(h, m, dw(34))
        + 2 * f_overlap(h, m, dw(36))
        + 1 * f_overlap(h, m, dw(38))
    ) / h
    # Cross: periodic-periodic odd distances (2k-1) * 2*(20-k), k=1..19 (19 vs 20 points)
    # 1*38,3*36,5*34,7*32,9*30,11*28,13*26,15*24,17*22,19*20,21*18,23*16,25*14,27*12,29*10,31*8,33*6,35*4,37*2
    # plus a0-CA distances: (w-19)*2,(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2
    E_cross = (
        38 * f_overlap(h, m, 1)
        + 36 * f_overlap(h, m, 3)
        + 34 * f_overlap(h, m, 5)
        + 32 * f_overlap(h, m, 7)
        + 30 * f_overlap(h, m, dw(9))
        + 28 * f_overlap(h, m, dw(11))
        + 26 * f_overlap(h, m, dw(13))
        + 24 * f_overlap(h, m, dw(15))
        + 22 * f_overlap(h, m, dw(17))
        + 20 * f_overlap(h, m, dw(19))
        + 18 * f_overlap(h, m, dw(21))
        + 16 * f_overlap(h, m, dw(23))
        + 14 * f_overlap(h, m, dw(25))
        + 12 * f_overlap(h, m, dw(27))
        + 10 * f_overlap(h, m, dw(29))
        + 8 * f_overlap(h, m, dw(31))
        + 6 * f_overlap(h, m, dw(33))
        + 4 * f_overlap(h, m, dw(35))
        + 2 * f_overlap(h, m, dw(37))
        + 2 * f_overlap(h, m, w - 19)
        + 2 * f_overlap(h, m, w - 17)
        + 2 * f_overlap(h, m, w - 15)
        + 2 * f_overlap(h, m, w - 13)
        + 2 * f_overlap(h, m, w - 11)
        + 2 * f_overlap(h, m, w - 9)
        + 2 * f_overlap(h, m, w - 7)
        + 2 * f_overlap(h, m, w - 5)
        + 2 * f_overlap(h, m, w - 3)
        + 2 * f_overlap(h, m, w - 1)
    ) / h
    ed2 = E_ac2 - 2 * E_cross + E_ca2
    edd = -(E_ac2 - E_ca2) / m
    edd_formula = 2 * (
        (
            f_overlap(h, m, 2)
            + f_overlap(h, m, 4)
            + f_overlap(h, m, 6)
            + f_overlap(h, m, dw(8))
            + f_overlap(h, m, dw(10))
            + f_overlap(h, m, dw(12))
            + f_overlap(h, m, dw(14))
            + f_overlap(h, m, dw(16))
            + f_overlap(h, m, dw(18))
            + f_overlap(h, m, dw(20))
            + f_overlap(h, m, dw(22))
            + f_overlap(h, m, dw(24))
            + f_overlap(h, m, dw(26))
            + f_overlap(h, m, dw(28))
            + f_overlap(h, m, dw(30))
            + f_overlap(h, m, dw(32))
            + f_overlap(h, m, dw(34))
            + f_overlap(h, m, dw(36))
            + f_overlap(h, m, dw(38))
        )
        - (
            2 * f_overlap(h, m, w - 18)
            + 2 * f_overlap(h, m, w - 16)
            + 2 * f_overlap(h, m, w - 14)
            + 2 * f_overlap(h, m, w - 12)
            + 2 * f_overlap(h, m, w - 10)
            + 2 * f_overlap(h, m, w - 8)
            + 2 * f_overlap(h, m, w - 6)
            + 2 * f_overlap(h, m, w - 4)
            + 2 * f_overlap(h, m, w - 2)
            + 1 * f_overlap(h, m, w)
        )
    ) / (h * m)
    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - 400 / (h * h))
    v_aacc_decomp = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    return {
        "v_ac": v_ac,
        "v_ca": v_ca,
        "v_aacc": v_aacc,
        "v_aacc_decomp": v_aacc_decomp,
        "ed2": ed2,
        "edd": edd,
        "edd_formula": edd_formula,
        "E_ac2": E_ac2,
        "E_ca2": E_ca2,
        "E_cross": E_cross,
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
    return {
        "E_ac2": E_ac2 / n,
        "E_ca2": E_ca2 / n,
        "E_cross": E_cross / n,
        "ed2": ed2 / n,
        "edd": edd / n,
    }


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
    return ln8192 * (
        2 * (3 * rho * rho / m + V_pair) / (eps * eps) + 2 * (R * R + 1) / (3 * eps)
    )


def budget(const: dict, h: int) -> float:
    return const["c_B"] * (h**4) / const["L"]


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

    # [B] r=20 structure
    checked = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        m = const["m"]
        t = w - 20
        if t < 1 or h <= m:
            continue
        s = clumped_r20(w)
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t and cnt["CC"] == t and cnt["AC"] == 20 and cnt["CA"] == 20
        assert cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"] == h

        ac_pos, ca_pos = ac_ca_positions(s)
        assert len(ac_pos) == 20 and len(ca_pos) == 20
        a0 = w - 20
        P = [2 * w - 38 + 2 * j for j in range(19)]
        Q = [2 * w - 39 + 2 * j for j in range(20)]
        assert ac_pos == sorted([a0] + P)
        assert ca_pos == sorted(Q)

        ac_block_d = multiset_distances(h, P)
        ca_d = multiset_distances(h, Q)
        cross_block = multiset_cross(h, P, Q)
        cross_a0_ca = multiset_cross(h, [a0], Q)
        cross_a0_acblock = multiset_cross(h, [a0], P)

        exp_ac_block = {}
        for k in range(1, 19):
            d = min(2 * k, h - 2 * k)
            exp_ac_block[d] = exp_ac_block.get(d, 0) + (19 - k)
        assert ac_block_d == exp_ac_block, (w, ac_block_d, exp_ac_block)

        exp_ca = {}
        for k in range(1, 20):
            d = min(2 * k, h - 2 * k)
            exp_ca[d] = exp_ca.get(d, 0) + (20 - k)
        assert ca_d == exp_ca, (w, ca_d, exp_ca)

        exp_a0_ac = {}
        for val in [w - 18, w - 16, w - 14, w - 12, w - 10, w - 8, w - 6, w - 4, w - 2]:
            d = min(val, h - val)
            exp_a0_ac[d] = exp_a0_ac.get(d, 0) + 2
        d_w = min(w, h - w)
        exp_a0_ac[d_w] = exp_a0_ac.get(d_w, 0) + 1
        assert cross_a0_acblock == exp_a0_ac, (w, cross_a0_acblock, exp_a0_ac)

        exp_a0_ca = {}
        for val in [w - 19, w - 17, w - 15, w - 13, w - 11, w - 9, w - 7, w - 5, w - 3, w - 1]:
            d = min(val, h - val)
            exp_a0_ca[d] = exp_a0_ca.get(d, 0) + 2
        assert cross_a0_ca == exp_a0_ca, (w, cross_a0_ca, exp_a0_ca)

        exp_cross_block = {}
        for k in range(1, 20):
            odd = 2 * k - 1
            mult = 2 * (20 - k)
            d = min(odd, h - odd)
            exp_cross_block[d] = exp_cross_block.get(d, 0) + mult
        assert cross_block == exp_cross_block, (w, cross_block, exp_cross_block)

        comp = exact_r20_components(h, m)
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
        comp = exact_r20_components(h, m)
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
    ok(f"B r=20 structure+exact formulas+decomposition+CS validity ({checked} instances)")

    # [C]
    L = const["L"]
    m = const["m"]
    c_B = const["c_B"]
    ln8192 = const["ln8192"]
    rho = const["rho"]
    R = const["R"]

    def D_D(hv: int) -> float:
        return c_B * hv**4 / (L * ln8192) - 9 * hv**3 / (2 * m)

    def A_AC(hv: int) -> float:
        return 27 * rho * rho * hv**4 / (2 * m) + 9 * hv**4 / (8 * m * m)

    def B_AC(hv: int) -> float:
        return (R * R + 1) * hv * hv + 9 * hv**4 / (2 * m * math.sqrt(hv * m))

    def t_star_ac_class(hv: int) -> int:
        d = D_D(hv)
        if d <= 0:
            return 10**30
        a = A_AC(hv)
        b = B_AC(hv)
        root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
        return math.ceil(root)

    def ac_class_certified(hv: int, t: int) -> bool:
        d = D_D(hv)
        if d <= 0:
            return False
        return d * t * t - B_AC(hv) * t - A_AC(hv) >= 0

    def exact_certified(hv: int, pair: str) -> bool:
        w = hv // 2
        t = w - 20
        comp = exact_r20_components(hv, m)
        V = comp["v_ac"] if pair == "AC" else comp["v_ca"]
        eps = 2 * t / (3 * hv * hv)
        return n_needed(const, hv, V, eps) <= budget(const, hv)

    h_cmp = 2_133_096
    w_cmp = h_cmp // 2
    t_cmp = w_cmp - 20
    assert t_cmp == 1_066_528
    t_star = t_star_ac_class(h_cmp)
    print(f"t_star_AC_CS (class-level boundary31, h={h_cmp}) = {t_star}")
    assert t_star > t_cmp
    assert not ac_class_certified(h_cmp, t_cmp)
    assert exact_certified(h_cmp, "AC")
    assert exact_certified(h_cmp, "CA")

    comp_cmp = exact_r20_components(h_cmp, m)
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
    assert slack_ca > 4.5

    # small-h threshold scan (h>m)
    def scan_threshold(pair: str) -> tuple[int | None, int | None]:
        last_fail = None
        first_pass = None
        for hv in range(m + 2, 20001, 2):
            wv = hv // 2
            tv = wv - 20
            if tv < 1:
                continue
            okv = exact_certified(hv, pair)
            if okv:
                if first_pass is None:
                    first_pass = hv
            else:
                last_fail = hv
        return last_fail, first_pass

    ac_last_fail, ac_first_pass = scan_threshold("AC")
    ca_last_fail, ca_first_pass = scan_threshold("CA")
    print(f"AC small-h boundary: last_fail={ac_last_fail} first_pass={ac_first_pass}")
    print(f"CA small-h boundary: last_fail={ca_last_fail} first_pass={ca_first_pass}")
    assert ac_last_fail is not None and ac_first_pass is not None
    assert ca_last_fail is not None and ca_first_pass is not None
    assert ac_last_fail < ac_first_pass
    assert ca_last_fail < ca_first_pass
    assert not exact_certified(ac_first_pass - 2, "AC")
    assert exact_certified(ac_first_pass, "AC")
    assert not exact_certified(ca_first_pass - 2, "CA")
    assert exact_certified(ca_first_pass, "CA")

    for hv in [6000, 10000, 50000, 100000, 1_000_000, 10_000_000]:
        wv = hv // 2
        tv = wv - 20
        if tv < 1 or hv <= m:
            continue
        assert exact_certified(hv, "AC")
        assert exact_certified(hv, "CA")
    ok("C comparison+thresholds")

    # [D] exact AC decomposition identity on sampled A/C-only words
    import random

    rng = random.Random(5065820)
    for _ in range(80):
        h = rng.randrange(20, 120, 2)
        w = h // 2
        t = rng.randrange(1, w)
        s = ["A"] * h
        # random A/C word with exact t AA/CC-like balance in clumped form? no, just random A/C
        for i in range(h):
            s[i] = "A" if rng.random() < 0.5 else "C"
        s = "".join(s)
        # ensure it is A/C-only
        assert set(s) <= {"A", "C"}
        mloc = 10 if h > 20 else 6
        mloc = min(mloc, h - 2)
        if mloc < 2:
            continue
        V_ac = V_Q(s, mloc, {"AC"})
        V_aacc = V_Q(s, mloc, {"AA", "CC"})
        dj = direct_joint_components(s, mloc)
        decomp = V_aacc / 4 - dj["edd"] / (2 * mloc) + dj["ed2"] / (4 * mloc * mloc)
        assert abs(decomp - V_ac) < 1e-10

    # also check r=20 formula agreement by direct formula from positions
    for w in [30, 55, 101]:
        h = 2 * w
        mloc = 20
        s = clumped_r20(w)
        comp = exact_r20_components(h, mloc)
        dj = direct_joint_components(s, mloc)
        V_ac = V_Q(s, mloc, {"AC"})
        V_ca = V_Q(s, mloc, {"CA"})
        V_aacc = V_Q(s, mloc, {"AA", "CC"})
        assert abs(comp["v_ac"] - V_ac) < 1e-9
        assert abs(comp["v_ca"] - V_ca) < 1e-9
        assert abs(comp["v_aacc"] - V_aacc) < 1e-9
        assert abs(comp["ed2"] - dj["ed2"]) < 1e-9
        assert abs(comp["edd"] - dj["edd"]) < 1e-9
    ok("D decomposition identity + formula agreement")

    # [L]
    for path in [
        NOTE,
        "bal-pairmeter-boundary57-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        assert os.path.exists(os.path.join("docs/research", path)), path
    with open(os.path.join("docs/research", NOTE), "r", encoding="utf-8") as f:
        text = f.read()
    for marker in [
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2.",
        "No whole-BAL-class replacement of the boundary31/32 CS bound",
        "No bounded-r-family theorem",
    ]:
        assert marker in text, marker
    ok("L links+scope markers")

    if args.mutate:
        # break the E[D*d] formula sign
        h = 2000
        mloc = const["m"]
        comp = exact_r20_components(h, mloc)
        bad = -comp["edd_formula"]
        assert abs(bad - comp["edd"]) < 1e-12
    print("verify_506_bal_pairmeter_boundary58: PASS")


if __name__ == "__main__":
    main()
