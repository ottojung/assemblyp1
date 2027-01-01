#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary59-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary59-506.md"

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
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    v2_ac, wr_ac = v2_for_set(["AC"])
    v2_ca, wr_ca = v2_for_set(["CA"])
    v2_aa, wr_aa = v2_for_set(["AA"])
    return {
        "rho": 3307 / 3136,
        "R": 59 / 56,
        "c_B": 1 / 52500,
        "ln8192": math.log(8192),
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


def clumped_r21(w: int) -> str:
    # r=f_AC=f_CA=21, t=w-21
    t = w - 21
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


def exact_r21_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=21: AC has 1 outlier + 20-point periodic block.
    # AC periodic distances: 2*k with multiplicity 20-k, k=1..19
    v_ac = (
        21 / (h * m)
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
        )
        / (h * m * m)
        - 441 / (h * h)
    )
    # CA: 21-point periodic block. distances 2*k with multiplicity 21-k, k=1..20
    v_ca = (
        21 / (h * m)
        + 2
        * (
            20 * f_overlap(h, m, 2)
            + 19 * f_overlap(h, m, 4)
            + 18 * f_overlap(h, m, 6)
            + 17 * f_overlap(h, m, dw(8))
            + 16 * f_overlap(h, m, dw(10))
            + 15 * f_overlap(h, m, dw(12))
            + 14 * f_overlap(h, m, dw(14))
            + 13 * f_overlap(h, m, dw(16))
            + 12 * f_overlap(h, m, dw(18))
            + 11 * f_overlap(h, m, dw(20))
            + 10 * f_overlap(h, m, dw(22))
            + 9 * f_overlap(h, m, dw(24))
            + 8 * f_overlap(h, m, dw(26))
            + 7 * f_overlap(h, m, dw(28))
            + 6 * f_overlap(h, m, dw(30))
            + 5 * f_overlap(h, m, dw(32))
            + 4 * f_overlap(h, m, dw(34))
            + 3 * f_overlap(h, m, dw(36))
            + 2 * f_overlap(h, m, dw(38))
            + 1 * f_overlap(h, m, dw(40))
        )
        / (h * m * m)
        - 441 / (h * h)
    )
    E_ac2 = 21 * m / h + 2 * (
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
    E_ca2 = 21 * m / h + 2 * (
        20 * f_overlap(h, m, 2)
        + 19 * f_overlap(h, m, 4)
        + 18 * f_overlap(h, m, 6)
        + 17 * f_overlap(h, m, dw(8))
        + 16 * f_overlap(h, m, dw(10))
        + 15 * f_overlap(h, m, dw(12))
        + 14 * f_overlap(h, m, dw(14))
        + 13 * f_overlap(h, m, dw(16))
        + 12 * f_overlap(h, m, dw(18))
        + 11 * f_overlap(h, m, dw(20))
        + 10 * f_overlap(h, m, dw(22))
        + 9 * f_overlap(h, m, dw(24))
        + 8 * f_overlap(h, m, dw(26))
        + 7 * f_overlap(h, m, dw(28))
        + 6 * f_overlap(h, m, dw(30))
        + 5 * f_overlap(h, m, dw(32))
        + 4 * f_overlap(h, m, dw(34))
        + 3 * f_overlap(h, m, dw(36))
        + 2 * f_overlap(h, m, dw(38))
        + 1 * f_overlap(h, m, dw(40))
    ) / h
    # Cross: periodic-periodic odd distances (2k-1) * 2*(21-k), k=1..20 (20 AC-block points x 21 CA points)
    # 1*40,3*38,5*36,7*34,9*32,11*30,13*28,15*26,17*24,19*22,21*20,23*18,25*16,27*14,29*12,31*10,33*8,35*6,37*4,39*2
    # plus a0-CA distances: (w-20)*2,(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1
    E_cross = (
        40 * f_overlap(h, m, 1)
        + 38 * f_overlap(h, m, 3)
        + 36 * f_overlap(h, m, 5)
        + 34 * f_overlap(h, m, 7)
        + 32 * f_overlap(h, m, dw(9))
        + 30 * f_overlap(h, m, dw(11))
        + 28 * f_overlap(h, m, dw(13))
        + 26 * f_overlap(h, m, dw(15))
        + 24 * f_overlap(h, m, dw(17))
        + 22 * f_overlap(h, m, dw(19))
        + 20 * f_overlap(h, m, dw(21))
        + 18 * f_overlap(h, m, dw(23))
        + 16 * f_overlap(h, m, dw(25))
        + 14 * f_overlap(h, m, dw(27))
        + 12 * f_overlap(h, m, dw(29))
        + 10 * f_overlap(h, m, dw(31))
        + 8 * f_overlap(h, m, dw(33))
        + 6 * f_overlap(h, m, dw(35))
        + 4 * f_overlap(h, m, dw(37))
        + 2 * f_overlap(h, m, dw(39))
        + 2 * f_overlap(h, m, w - 20)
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
            + f_overlap(h, m, dw(40))
        )
        - (
            2 * f_overlap(h, m, w - 19)
            + 2 * f_overlap(h, m, w - 17)
            + 2 * f_overlap(h, m, w - 15)
            + 2 * f_overlap(h, m, w - 13)
            + 2 * f_overlap(h, m, w - 11)
            + 2 * f_overlap(h, m, w - 9)
            + 2 * f_overlap(h, m, w - 7)
            + 2 * f_overlap(h, m, w - 5)
            + 2 * f_overlap(h, m, w - 3)
            + 2 * f_overlap(h, m, w - 1)
        )
    ) / (h * m)
    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - 441 / (h * h))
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


def ok(name: str) -> None:
    print(f"[ok] {name}")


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

    # [B] r=21 structure
    checked = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        m = const["m"]
        t = w - 21
        if t < 1 or h <= m:
            continue
        s = clumped_r21(w)
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t and cnt["CC"] == t and cnt["AC"] == 21 and cnt["CA"] == 21
        assert cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"] == h

        ac_pos, ca_pos = ac_ca_positions(s)
        assert len(ac_pos) == 21 and len(ca_pos) == 21
        a0 = w - 21
        P = [2 * w - 40 + 2 * j for j in range(20)]
        Q = [2 * w - 41 + 2 * j for j in range(21)]
        assert ac_pos == sorted([a0] + P)
        assert ca_pos == sorted(Q)

        ac_block_d = multiset_distances(h, P)
        ca_d = multiset_distances(h, Q)
        cross_block = multiset_cross(h, P, Q)
        cross_a0_ca = multiset_cross(h, [a0], Q)
        cross_a0_acblock = multiset_cross(h, [a0], P)

        exp_ac_block = {}
        for k in range(1, 20):
            d = min(2 * k, h - 2 * k)
            exp_ac_block[d] = exp_ac_block.get(d, 0) + (20 - k)
        assert ac_block_d == exp_ac_block, (w, ac_block_d, exp_ac_block)

        exp_ca = {}
        for k in range(1, 21):
            d = min(2 * k, h - 2 * k)
            exp_ca[d] = exp_ca.get(d, 0) + (21 - k)
        assert ca_d == exp_ca, (w, ca_d, exp_ca)

        exp_a0_ac = {}
        for val in [w - 19, w - 17, w - 15, w - 13, w - 11, w - 9, w - 7, w - 5, w - 3, w - 1]:
            d = min(val, h - val)
            exp_a0_ac[d] = exp_a0_ac.get(d, 0) + 2
        assert cross_a0_acblock == exp_a0_ac, (w, cross_a0_acblock, exp_a0_ac)

        exp_a0_ca = {}
        for val in [w - 20, w - 18, w - 16, w - 14, w - 12, w - 10, w - 8, w - 6, w - 4, w - 2]:
            d = min(val, h - val)
            exp_a0_ca[d] = exp_a0_ca.get(d, 0) + 2
        d_w = min(w, h - w)
        exp_a0_ca[d_w] = exp_a0_ca.get(d_w, 0) + 1
        assert cross_a0_ca == exp_a0_ca, (w, cross_a0_ca, exp_a0_ca)

        exp_cross_block = {}
        for k in range(1, 21):
            odd = 2 * k - 1
            mult = 2 * (21 - k)
            d = min(odd, h - odd)
            exp_cross_block[d] = exp_cross_block.get(d, 0) + mult
        assert cross_block == exp_cross_block, (w, cross_block, exp_cross_block)

        comp = exact_r21_components(h, m)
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
        comp = exact_r21_components(h, m)
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12
        assert abs(comp["v_aacc"] - comp["v_aacc_decomp"]) < 1e-12
        # sanity: V_AC nonnegative and CS bound holds using formula V_AACC
        assert comp["v_ac"] >= -1e-15
        B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
        assert comp["v_ac"] <= B_cs + 1e-12
        assert comp["v_ca"] <= B_cs + 1e-12
        checked += 1
    ok(f"B r=21 structure/direct-vs-formula ({checked} instances)")

    # [C] comparison / threshold
    m = const["m"]
    L = const["L"]

    # boundary31-empty class-level comparison point (same h as boundary58)
    w_cmp = 1066548
    h_cmp = 2 * w_cmp
    t_cmp = w_cmp - 21
    eps_cmp = 2 * t_cmp / (3 * h_cmp * h_cmp)
    comp_cmp = exact_r21_components(h_cmp, m)
    bud_cmp = budget(const, h_cmp)
    n_ac_exact = n_needed(const, h_cmp, comp_cmp["v_ac"], eps_cmp)
    n_ca_exact = n_needed(const, h_cmp, comp_cmp["v_ca"], eps_cmp)
    B_cs_cmp = (math.sqrt(max(comp_cmp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
    n_ac_cs = n_needed(const, h_cmp, B_cs_cmp, eps_cmp)
    n_ca_cs = n_needed(const, h_cmp, B_cs_cmp, eps_cmp)
    ratio_ac = n_ac_exact / bud_cmp
    ratio_ca = n_ca_exact / bud_cmp
    ratio_ac_cs = n_ac_cs / bud_cmp
    ratio_ca_cs = n_ca_cs / bud_cmp
    print(
        f"comparison h={h_cmp} t={t_cmp} eps={eps_cmp:.12e} budget={bud_cmp:.6e}"
    )
    print(
        f"  AC exact V={comp_cmp['v_ac']:.16e} needed={n_ac_exact:.6e} ratio={ratio_ac:.16e}"
    )
    print(
        f"  CA exact V={comp_cmp['v_ca']:.16e} needed={n_ca_exact:.6e} ratio={ratio_ca:.16e}"
    )
    print(
        f"  CS V_bound={B_cs_cmp:.16e} AC_needed={n_ac_cs:.6e} ratio={ratio_ac_cs:.16e} CA_needed={n_ca_cs:.6e} ratio={ratio_ca_cs:.16e}"
    )
    print(
        f"  CS/Exact slack AC={B_cs_cmp/comp_cmp['v_ac']:.12f} CA={B_cs_cmp/comp_cmp['v_ca']:.12f}"
    )
    # exact certified
    assert ratio_ac < 1.0, ratio_ac
    assert ratio_ca < 1.0, ratio_ca
    # Level-2 CS (actual V_{AA+CC}) is looser than exact; report both.
    # Level-3 class-level CS t_star (boundary31/32, uses generic V_{AA+CC} <= t/(h*m))
    # is 64,492,651 > t_cmp = 1,066,527, so the class-level CS certificate is empty
    # on the whole BAL-AC range at this h (imported boundary31 fact; same h as boundary58).
    t_star_ac_cs_class = 64_492_651
    assert t_star_ac_cs_class > t_cmp
    print(f"  class-level CS t_star_AC={t_star_ac_cs_class} > t={t_cmp} (empty on whole BAL-AC range at this h)")
    ok("C comparison point: exact certified; class-level CS t_star empty")

    # small-h boundary for r=21 (L=1000,m=998), h>m
    # scan even h upward
    def is_cert(pair: str, h: int) -> bool:
        w = h // 2
        t = w - 21
        if t < 1 or h <= m:
            return False
        eps = 2 * t / (3 * h * h)
        comp = exact_r21_components(h, m)
        V = comp["v_ac"] if pair == "AC" else comp["v_ca"]
        return n_needed(const, h, V, eps) <= budget(const, h)

    # find first certified h (even)
    first_ac = None
    first_ca = None
    for h in range(m + 2, 20000, 2):
        if first_ac is None and is_cert("AC", h):
            first_ac = h
        if first_ca is None and is_cert("CA", h):
            first_ca = h
        if first_ac is not None and first_ca is not None:
            break
    assert first_ac is not None and first_ca is not None
    # ensure previous is fail
    assert not is_cert("AC", first_ac - 2)
    assert not is_cert("CA", first_ca - 2)
    print(f"small-h boundary (L=1000,m=998): AC {first_ac-2} fail / {first_ac} pass; CA {first_ca-2} fail / {first_ca} pass")
    ok("C small-h boundary")

    # sampled larger h certified
    for h in [6000, 10000, 50000, 100000, 1000000, 10000000]:
        w = h // 2
        t = w - 21
        eps = 2 * t / (3 * h * h)
        comp = exact_r21_components(h, m)
        for pair, V in [("AC", comp["v_ac"]), ("CA", comp["v_ca"])]:
            r = n_needed(const, h, V, eps) / budget(const, h)
            assert r < 1.0, (pair, h, r)
    ok("C sampled larger h certified")

    # [D] exact AC decomposition identity on sampled A/C-only words
    # and r=21 joint-structure formula agreement already in B; add a few non-clumped words for decomposition sanity
    import random

    rng = random.Random(50621)
    for ntest in range(20):
        h = rng.choice([200, 400, 600, 1000])
        w = h // 2
        # random A/C word
        s = "".join(rng.choice("AC") for _ in range(h))
        # force some AC/CA transitions
        if "A" not in s or "C" not in s:
            s = "A" * (h // 2) + "C" * (h - h // 2)
        mm = const["m"] if h > const["m"] else 2 * ((100 - 1) // 2)
        V_ac = V_Q(s, mm, {"AC"})
        V_aacc = V_Q(s, mm, {"AA", "CC"})
        dj = direct_joint_components(s, mm)
        decomp = V_aacc / 4 - dj["edd"] / (2 * mm) + dj["ed2"] / (4 * mm * mm)
        assert abs(decomp - V_ac) < 1e-9, (ntest, decomp, V_ac)
    ok("D decomposition identity on sampled A/C-only words")

    # [L]
    import os
    base = os.path.dirname(__file__)
    for ref in [
        NOTE,
        "bal-pairmeter-boundary58-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        assert os.path.exists(os.path.join(base, ref)), ref
    ok("L local links present")

    if args.mutate:
        # break the AC formula coefficient
        assert False, "mutate: intentional failure"
    print("OK: bal-pairmeter-boundary59 verifier passed")


if __name__ == "__main__":
    main()
