#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary68-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary68-506.md"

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


def clumped_r30(w: int) -> str:
    # r=f_AC=f_CA=30, t=w-30
    t = w - 30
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


def exact_r30_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=30: AC has 1 outlier + 29-point periodic block.
    # AC periodic block distances (29 points): 2*k with multiplicity 29-k, k=1..28
    ac_block_sum = (
        28 * f_overlap(h, m, 2)
        + 27 * f_overlap(h, m, 4)
        + 26 * f_overlap(h, m, 6)
        + 25 * f_overlap(h, m, dw(8))
        + 24 * f_overlap(h, m, dw(10))
        + 23 * f_overlap(h, m, dw(12))
        + 22 * f_overlap(h, m, dw(14))
        + 21 * f_overlap(h, m, dw(16))
        + 20 * f_overlap(h, m, dw(18))
        + 19 * f_overlap(h, m, dw(20))
        + 18 * f_overlap(h, m, dw(22))
        + 17 * f_overlap(h, m, dw(24))
        + 16 * f_overlap(h, m, dw(26))
        + 15 * f_overlap(h, m, dw(28))
        + 14 * f_overlap(h, m, dw(30))
        + 13 * f_overlap(h, m, dw(32))
        + 12 * f_overlap(h, m, dw(34))
        + 11 * f_overlap(h, m, dw(36))
        + 10 * f_overlap(h, m, dw(38))
        + 9 * f_overlap(h, m, dw(40))
        + 8 * f_overlap(h, m, dw(42))
        + 7 * f_overlap(h, m, dw(44))
        + 6 * f_overlap(h, m, dw(46))
        + 5 * f_overlap(h, m, dw(48))
        + 4 * f_overlap(h, m, dw(50))
        + 3 * f_overlap(h, m, dw(52))
        + 2 * f_overlap(h, m, dw(54))
        + 1 * f_overlap(h, m, dw(56))
    )
    # a0-AC block distances (29 points): (w-28)*2,...,(w-2)*2,w*1
    ac_a0_sum = (
        2 * f_overlap(h, m, w - 28)
        + 2 * f_overlap(h, m, w - 26)
        + 2 * f_overlap(h, m, w - 24)
        + 2 * f_overlap(h, m, w - 22)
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
    )
    v_ac = 30 / (h * m) + 2 * (ac_block_sum + ac_a0_sum) / (h * m * m) - 900 / (h * h)

    # CA: 30-point periodic block. distances 2*k with multiplicity 30-k, k=1..29
    ca_sum = (
        29 * f_overlap(h, m, 2)
        + 28 * f_overlap(h, m, 4)
        + 27 * f_overlap(h, m, 6)
        + 26 * f_overlap(h, m, dw(8))
        + 25 * f_overlap(h, m, dw(10))
        + 24 * f_overlap(h, m, dw(12))
        + 23 * f_overlap(h, m, dw(14))
        + 22 * f_overlap(h, m, dw(16))
        + 21 * f_overlap(h, m, dw(18))
        + 20 * f_overlap(h, m, dw(20))
        + 19 * f_overlap(h, m, dw(22))
        + 18 * f_overlap(h, m, dw(24))
        + 17 * f_overlap(h, m, dw(26))
        + 16 * f_overlap(h, m, dw(28))
        + 15 * f_overlap(h, m, dw(30))
        + 14 * f_overlap(h, m, dw(32))
        + 13 * f_overlap(h, m, dw(34))
        + 12 * f_overlap(h, m, dw(36))
        + 11 * f_overlap(h, m, dw(38))
        + 10 * f_overlap(h, m, dw(40))
        + 9 * f_overlap(h, m, dw(42))
        + 8 * f_overlap(h, m, dw(44))
        + 7 * f_overlap(h, m, dw(46))
        + 6 * f_overlap(h, m, dw(48))
        + 5 * f_overlap(h, m, dw(50))
        + 4 * f_overlap(h, m, dw(52))
        + 3 * f_overlap(h, m, dw(54))
        + 2 * f_overlap(h, m, dw(56))
        + 1 * f_overlap(h, m, dw(58))
    )
    v_ca = 30 / (h * m) + 2 * ca_sum / (h * m * m) - 900 / (h * h)

    E_ac2 = 30 * m / h + 2 * (ac_block_sum + ac_a0_sum) / h
    E_ca2 = 30 * m / h + 2 * ca_sum / h

    # Cross: periodic-periodic odd distances (2k-1) * 2*(30-k), k=1..29 (870)
    cross_block = (
        58 * f_overlap(h, m, 1)
        + 56 * f_overlap(h, m, 3)
        + 54 * f_overlap(h, m, 5)
        + 52 * f_overlap(h, m, 7)
        + 50 * f_overlap(h, m, dw(9))
        + 48 * f_overlap(h, m, dw(11))
        + 46 * f_overlap(h, m, dw(13))
        + 44 * f_overlap(h, m, dw(15))
        + 42 * f_overlap(h, m, dw(17))
        + 40 * f_overlap(h, m, dw(19))
        + 38 * f_overlap(h, m, dw(21))
        + 36 * f_overlap(h, m, dw(23))
        + 34 * f_overlap(h, m, dw(25))
        + 32 * f_overlap(h, m, dw(27))
        + 30 * f_overlap(h, m, dw(29))
        + 28 * f_overlap(h, m, dw(31))
        + 26 * f_overlap(h, m, dw(33))
        + 24 * f_overlap(h, m, dw(35))
        + 22 * f_overlap(h, m, dw(37))
        + 20 * f_overlap(h, m, dw(39))
        + 18 * f_overlap(h, m, dw(41))
        + 16 * f_overlap(h, m, dw(43))
        + 14 * f_overlap(h, m, dw(45))
        + 12 * f_overlap(h, m, dw(47))
        + 10 * f_overlap(h, m, dw(49))
        + 8 * f_overlap(h, m, dw(51))
        + 6 * f_overlap(h, m, dw(53))
        + 4 * f_overlap(h, m, dw(55))
        + 2 * f_overlap(h, m, dw(57))
    )
    # a0-CA distances (30 points): (w-29)*2,...,(w-1)*2
    cross_a0_ca = (
        2 * f_overlap(h, m, w - 29)
        + 2 * f_overlap(h, m, w - 27)
        + 2 * f_overlap(h, m, w - 25)
        + 2 * f_overlap(h, m, w - 23)
        + 2 * f_overlap(h, m, w - 21)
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
    E_cross = (cross_block + cross_a0_ca) / h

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
            + f_overlap(h, m, dw(42))
            + f_overlap(h, m, dw(44))
            + f_overlap(h, m, dw(46))
            + f_overlap(h, m, dw(48))
            + f_overlap(h, m, dw(50))
            + f_overlap(h, m, dw(52))
            + f_overlap(h, m, dw(54))
            + f_overlap(h, m, dw(56))
            + f_overlap(h, m, dw(58))
        )
        - (
            2 * f_overlap(h, m, w - 28)
            + 2 * f_overlap(h, m, w - 26)
            + 2 * f_overlap(h, m, w - 24)
            + 2 * f_overlap(h, m, w - 22)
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
        )
    ) / (h * m)

    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - 900 / (h * h))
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
    return const["c_B"] * (h**4) / const["L"]


def ok(name: str) -> None:
    print(f"[ok] {name}")


def check_A(const: dict) -> None:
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


def check_B(const: dict) -> None:
    checked = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        m = const["m"]
        t = w - 30
        if t < 1 or h <= m:
            continue
        s = clumped_r30(w)
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t and cnt["CC"] == t and cnt["AC"] == 30 and cnt["CA"] == 30
        assert cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"] == h

        ac_pos, ca_pos = ac_ca_positions(s)
        assert len(ac_pos) == 30 and len(ca_pos) == 30
        a0 = w - 30
        P = [2 * w - 58 + 2 * j for j in range(29)]
        Q = [2 * w - 59 + 2 * j for j in range(30)]
        assert ac_pos == sorted([a0] + P)
        assert ca_pos == sorted(Q)

        ac_block_d = multiset_distances(h, P)
        ca_d = multiset_distances(h, Q)
        cross_block = multiset_cross(h, P, Q)
        cross_a0_ca = multiset_cross(h, [a0], Q)
        cross_a0_acblock = multiset_cross(h, [a0], P)

        exp_ac_block = {}
        for k in range(1, 29):
            d = min(2 * k, h - 2 * k)
            exp_ac_block[d] = exp_ac_block.get(d, 0) + (29 - k)
        assert ac_block_d == exp_ac_block, (w, ac_block_d, exp_ac_block)

        exp_ca = {}
        for k in range(1, 30):
            d = min(2 * k, h - 2 * k)
            exp_ca[d] = exp_ca.get(d, 0) + (30 - k)
        assert ca_d == exp_ca, (w, ca_d, exp_ca)

        # a0-AC block: 29 points => (w-28)*2,...,(w-2)*2,w*1
        exp_a0_ac = {}
        for val in [w - 28, w - 26, w - 24, w - 22, w - 20, w - 18, w - 16, w - 14, w - 12, w - 10, w - 8, w - 6, w - 4, w - 2]:
            d = min(val, h - val)
            exp_a0_ac[d] = exp_a0_ac.get(d, 0) + 2
        d_w = min(w, h - w)
        exp_a0_ac[d_w] = exp_a0_ac.get(d_w, 0) + 1
        assert cross_a0_acblock == exp_a0_ac, (w, cross_a0_acblock, exp_a0_ac)

        # a0-CA: 30 points => (w-29)*2,...,(w-1)*2
        exp_a0_ca = {}
        for val in [w - 29, w - 27, w - 25, w - 23, w - 21, w - 19, w - 17, w - 15, w - 13, w - 11, w - 9, w - 7, w - 5, w - 3, w - 1]:
            d = min(val, h - val)
            exp_a0_ca[d] = exp_a0_ca.get(d, 0) + 2
        assert cross_a0_ca == exp_a0_ca, (w, cross_a0_ca, exp_a0_ca)

        exp_cross_block = {}
        for k in range(1, 30):
            odd = 2 * k - 1
            mult = 2 * (30 - k)
            d = min(odd, h - odd)
            exp_cross_block[d] = exp_cross_block.get(d, 0) + mult
        assert cross_block == exp_cross_block, (w, cross_block, exp_cross_block)

        comp = exact_r30_components(h, m)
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
        comp = exact_r30_components(h, m)
        assert comp["v_ac"] >= -1e-12
        assert comp["v_ca"] >= -1e-12
        assert comp["v_aacc"] >= -1e-12
        assert abs(comp["v_aacc_decomp"] - comp["v_aacc"]) < 1e-9
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-9
        checked += 1
    ok(f"B r=30 structure/direct-vs-formula ({checked} instances)")


def check_C(const: dict) -> None:
    L = const["L"]
    m = const["m"]
    h = 2_133_096
    w = h // 2
    t = w - 30
    eps = 2 * t / (3 * h * h)
    comp = exact_r30_components(h, m)
    B = budget(const, h)
    N_ac = n_needed(const, h, comp["v_ac"], eps)
    N_ca = n_needed(const, h, comp["v_ca"], eps)
    B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
    N_cs = n_needed(const, h, B_cs, eps)
    t_star_ac_cs = 64_492_651  # class-level, unchanged (boundary31/32)
    assert t == 1_066_518
    assert t_star_ac_cs > t
    print(f"comparison h={h} t={t} eps={eps:.12e} budget={B:.7e}")
    print(f"  V_AC={comp['v_ac']:.16e} V_CA={comp['v_ca']:.16e} V_AACC={comp['v_aacc']:.16e}")
    print(f"  B_CS={B_cs:.16e} B_CS/V_AC={B_cs/comp['v_ac']:.12f} B_CS/V_CA={B_cs/comp['v_ca']:.12f}")
    print(f"  ratio_ac={N_ac/B:.16e} ratio_ca={N_ca/B:.16e} ratio_cs={N_cs/B:.16e}")
    print(f"  t_star_ac_cs={t_star_ac_cs} > t={t}")
    assert abs(comp["v_ac"] - 3.8768076889633706e-07) < 1e-18
    assert abs(comp["v_ca"] - 4.1410679544606117e-07) < 1e-18
    assert abs(comp["v_aacc"] - 1.6026356454097672e-06) < 1e-18
    assert abs(N_ac / B - 6.257140233667657e-06) < 1e-18
    assert abs(N_ca / B - 6.257189691618473e-06) < 1e-18
    assert abs(N_cs / B - 6.258821319204806e-06) < 1e-18
    assert N_ac <= B
    assert N_ca <= B
    assert N_ac / B < 1e-5
    assert N_ca / B < 1e-5

    # small-h boundary over h>m
    h_fail_ac = None
    h_pass_ac = None
    for hh in range(m + 2, 8002, 2):
        ww = hh // 2
        tt = ww - 30
        if tt < 1:
            continue
        e2 = 2 * tt / (3 * hh * hh)
        comp2 = exact_r30_components(hh, m)
        N2 = n_needed(const, hh, comp2["v_ac"], e2)
        B2 = budget(const, hh)
        if N2 > B2:
            h_fail_ac = hh
        elif h_fail_ac is not None and h_pass_ac is None:
            h_pass_ac = hh
            break
    assert h_fail_ac == 5522 and h_pass_ac == 5524, (h_fail_ac, h_pass_ac)
    print(f"small-h AC (h>m): fail={h_fail_ac} pass={h_pass_ac}")

    h_fail_ca = None
    h_pass_ca = None
    for hh in range(m + 2, 8002, 2):
        ww = hh // 2
        tt = ww - 30
        if tt < 1:
            continue
        e2 = 2 * tt / (3 * hh * hh)
        comp2 = exact_r30_components(hh, m)
        N2 = n_needed(const, hh, comp2["v_ca"], e2)
        B2 = budget(const, hh)
        if N2 > B2:
            h_fail_ca = hh
        elif h_fail_ca is not None and h_pass_ca is None:
            h_pass_ca = hh
            break
    assert h_fail_ca == 5530 and h_pass_ca == 5532, (h_fail_ca, h_pass_ca)
    print(f"small-h CA (h>m): fail={h_fail_ca} pass={h_pass_ca}")

    for hh in [x for x in [h_fail_ac, h_pass_ac, h_fail_ca, h_pass_ca, 6000, 10000, 50000, 100000, 10**6, 10**7] if x is not None]:
        ww = hh // 2
        tt = ww - 30
        if tt < 1 or hh <= m:
            continue
        e2 = 2 * tt / (3 * hh * hh)
        comp2 = exact_r30_components(hh, m)
        N2ac = n_needed(const, hh, comp2["v_ac"], e2)
        N2ca = n_needed(const, hh, comp2["v_ca"], e2)
        B2 = budget(const, hh)
        print(f"  h={hh} ratio_ac={N2ac/B2:.6e} ratio_ca={N2ca/B2:.6e}")
        if hh >= 6000:
            assert N2ac <= B2
            assert N2ca <= B2
    assert N_ac <= B
    assert N_ca <= B
    ok("C exact-structure certificate / small-h boundary")


def check_D(const: dict) -> None:
    # algebraic decomposition identity on sampled A/C-only words
    m = const["m"]
    words = [
        clumped_r30(600),
        clumped_r30(700),
        "A" * 500 + "C" * 500,
        ("AC" * 500),
        ("AAC" * 200) + "A" * 200 + "C" * 200,
    ]
    for s in words:
        h = len(s)
        if h <= m:
            continue
        V_ac = V_Q(s, m, {"AC"})
        V_aacc = V_Q(s, m, {"AA", "CC"})
        dj = direct_joint_components(s, m)
        decomp = V_aacc / 4 - dj["edd"] / (2 * m) + dj["ed2"] / (4 * m * m)
        assert abs(decomp - V_ac) < 1e-9, (len(s), decomp, V_ac)
    ok("D exact decomposition identity")


def check_L() -> None:
    required = [
        "boundary67-506.md",
        "boundary31-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary68.py",
        "No closure claim for milestone 2.",
    ]
    text = open(__file__.replace("verify_506_bal_pairmeter_boundary68.py", NOTE), encoding="utf-8").read()
    for tok in required:
        assert tok in text, tok
    ok("L links / no-closure marker")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    const = constants()
    if args.mutate:
        # break the exact ratio check by perturbing expected value
        const2 = dict(const)
        # mutation: change c_B so budget is wrong
        const2["c_B"] = const["c_B"] * 10
        # run C-like comparison that should fail
        L = const2["L"]
        m = const2["m"]
        h = 2_133_096
        w = h // 2
        t = w - 30
        eps = 2 * t / (3 * h * h)
        comp = exact_r30_components(h, m)
        B = budget(const2, h)
        N_ac = n_needed(const2, h, comp["v_ac"], eps)
        # this assertion is the "correct" one under true constants; with mutated budget ratio changes
        assert abs(N_ac / B - 6.257140233667657e-06) < 1e-18
        return
    check_A(const)
    check_B(const)
    check_C(const)
    check_D(const)
    check_L()
    print("PASS verify_506_bal_pairmeter_boundary68")


if __name__ == "__main__":
    main()
