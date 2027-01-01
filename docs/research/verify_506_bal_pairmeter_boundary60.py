#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary60-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary60-506.md"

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


def clumped_r22(w: int) -> str:
    # r=f_AC=f_CA=22, t=w-22
    t = w - 22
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


def exact_r22_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=22: AC has 1 outlier + 21-point periodic block.
    # AC periodic block distances (21 points): 2*k with multiplicity 21-k, k=1..20
    ac_block_sum = (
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
    # a0-AC block distances: (w-20)*2,(w-18)*2,(w-16)*2,(w-14)*2,(w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1
    ac_a0_sum = (
        2 * f_overlap(h, m, w - 20)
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
    v_ac = 22 / (h * m) + 2 * (ac_block_sum + ac_a0_sum) / (h * m * m) - 484 / (h * h)

    # CA: 22-point periodic block. distances 2*k with multiplicity 22-k, k=1..21
    ca_sum = (
        21 * f_overlap(h, m, 2)
        + 20 * f_overlap(h, m, 4)
        + 19 * f_overlap(h, m, 6)
        + 18 * f_overlap(h, m, dw(8))
        + 17 * f_overlap(h, m, dw(10))
        + 16 * f_overlap(h, m, dw(12))
        + 15 * f_overlap(h, m, dw(14))
        + 14 * f_overlap(h, m, dw(16))
        + 13 * f_overlap(h, m, dw(18))
        + 12 * f_overlap(h, m, dw(20))
        + 11 * f_overlap(h, m, dw(22))
        + 10 * f_overlap(h, m, dw(24))
        + 9 * f_overlap(h, m, dw(26))
        + 8 * f_overlap(h, m, dw(28))
        + 7 * f_overlap(h, m, dw(30))
        + 6 * f_overlap(h, m, dw(32))
        + 5 * f_overlap(h, m, dw(34))
        + 4 * f_overlap(h, m, dw(36))
        + 3 * f_overlap(h, m, dw(38))
        + 2 * f_overlap(h, m, dw(40))
        + 1 * f_overlap(h, m, dw(42))
    )
    v_ca = 22 / (h * m) + 2 * ca_sum / (h * m * m) - 484 / (h * h)

    E_ac2 = 22 * m / h + 2 * (ac_block_sum + ac_a0_sum) / h
    E_ca2 = 22 * m / h + 2 * ca_sum / h

    # Cross: periodic-periodic odd distances (2k-1) * 2*(22-k), k=1..21 (21 AC-block points x 22 CA points)
    # 1*42,3*40,5*38,7*36,9*34,11*32,13*30,15*28,17*26,19*24,21*22,23*20,25*18,27*16,29*14,31*12,33*10,35*8,37*6,39*4,41*2
    cross_block = (
        42 * f_overlap(h, m, 1)
        + 40 * f_overlap(h, m, 3)
        + 38 * f_overlap(h, m, 5)
        + 36 * f_overlap(h, m, 7)
        + 34 * f_overlap(h, m, dw(9))
        + 32 * f_overlap(h, m, dw(11))
        + 30 * f_overlap(h, m, dw(13))
        + 28 * f_overlap(h, m, dw(15))
        + 26 * f_overlap(h, m, dw(17))
        + 24 * f_overlap(h, m, dw(19))
        + 22 * f_overlap(h, m, dw(21))
        + 20 * f_overlap(h, m, dw(23))
        + 18 * f_overlap(h, m, dw(25))
        + 16 * f_overlap(h, m, dw(27))
        + 14 * f_overlap(h, m, dw(29))
        + 12 * f_overlap(h, m, dw(31))
        + 10 * f_overlap(h, m, dw(33))
        + 8 * f_overlap(h, m, dw(35))
        + 6 * f_overlap(h, m, dw(37))
        + 4 * f_overlap(h, m, dw(39))
        + 2 * f_overlap(h, m, dw(41))
    )
    # a0-CA distances: (w-21)*2,(w-19)*2,(w-17)*2,(w-15)*2,(w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2
    cross_a0_ca = (
        2 * f_overlap(h, m, w - 21)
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
        )
        - (
            2 * f_overlap(h, m, w - 20)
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

    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - 484 / (h * h))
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

    # [B] r=22 structure
    checked = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        m = const["m"]
        t = w - 22
        if t < 1 or h <= m:
            continue
        s = clumped_r22(w)
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t and cnt["CC"] == t and cnt["AC"] == 22 and cnt["CA"] == 22
        assert cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"] == h

        ac_pos, ca_pos = ac_ca_positions(s)
        assert len(ac_pos) == 22 and len(ca_pos) == 22
        a0 = w - 22
        P = [2 * w - 42 + 2 * j for j in range(21)]
        Q = [2 * w - 43 + 2 * j for j in range(22)]
        assert ac_pos == sorted([a0] + P)
        assert ca_pos == sorted(Q)

        ac_block_d = multiset_distances(h, P)
        ca_d = multiset_distances(h, Q)
        cross_block = multiset_cross(h, P, Q)
        cross_a0_ca = multiset_cross(h, [a0], Q)
        cross_a0_acblock = multiset_cross(h, [a0], P)

        exp_ac_block = {}
        for k in range(1, 21):
            d = min(2 * k, h - 2 * k)
            exp_ac_block[d] = exp_ac_block.get(d, 0) + (21 - k)
        assert ac_block_d == exp_ac_block, (w, ac_block_d, exp_ac_block)

        exp_ca = {}
        for k in range(1, 22):
            d = min(2 * k, h - 2 * k)
            exp_ca[d] = exp_ca.get(d, 0) + (22 - k)
        assert ca_d == exp_ca, (w, ca_d, exp_ca)

        exp_a0_ac = {}
        for val in [w - 20, w - 18, w - 16, w - 14, w - 12, w - 10, w - 8, w - 6, w - 4, w - 2]:
            d = min(val, h - val)
            exp_a0_ac[d] = exp_a0_ac.get(d, 0) + 2
        d_w = min(w, h - w)
        exp_a0_ac[d_w] = exp_a0_ac.get(d_w, 0) + 1
        assert cross_a0_acblock == exp_a0_ac, (w, cross_a0_acblock, exp_a0_ac)

        exp_a0_ca = {}
        for val in [w - 21, w - 19, w - 17, w - 15, w - 13, w - 11, w - 9, w - 7, w - 5, w - 3, w - 1]:
            d = min(val, h - val)
            exp_a0_ca[d] = exp_a0_ca.get(d, 0) + 2
        assert cross_a0_ca == exp_a0_ca, (w, cross_a0_ca, exp_a0_ca)

        exp_cross_block = {}
        for k in range(1, 22):
            odd = 2 * k - 1
            mult = 2 * (22 - k)
            d = min(odd, h - odd)
            exp_cross_block[d] = exp_cross_block.get(d, 0) + mult
        assert cross_block == exp_cross_block, (w, cross_block, exp_cross_block)

        comp = exact_r22_components(h, m)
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
        comp = exact_r22_components(h, m)
        # sanity: non-negative variances
        assert comp["v_ac"] >= -1e-12
        assert comp["v_ca"] >= -1e-12
        assert comp["v_aacc"] >= -1e-12
        assert abs(comp["v_aacc_decomp"] - comp["v_aacc"]) < 1e-9
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-9
        checked += 1
    ok(f"B r=22 structure/direct-vs-formula ({checked} instances)")

    # [C] comparison point and small-h boundary
    L = const["L"]
    m = const["m"]
    h = 2_133_096
    w = h // 2
    t = w - 22
    eps = 2 * t / (3 * h * h)
    comp = exact_r22_components(h, m)
    B = budget(const, h)
    N_ac = n_needed(const, h, comp["v_ac"], eps)
    N_ca = n_needed(const, h, comp["v_ca"], eps)
    B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
    N_cs = n_needed(const, h, B_cs, eps)
    t_star_ac_cs = 64_492_651  # class-level boundary31 t_star for same h (h-dependent, not r-dependent)
    print(f"comparison h={h} t={t} eps={eps:.12e} budget={B:.7e}")
    print(f"  AC exact V={comp['v_ac']:.16e} needed={N_ac:.7e} ratio={N_ac/B:.16e}")
    print(f"  CA exact V={comp['v_ca']:.16e} needed={N_ca:.7e} ratio={N_ca/B:.16e}")
    print(f"  CS V_bound={B_cs:.16e} AC_needed={N_cs:.7e} ratio={N_cs/B:.16e}")
    print(f"  CS/Exact slack AC={B_cs/comp['v_ac']:.12f} CA={B_cs/comp['v_ca']:.12f}")
    print(f"  class-level CS t_star_AC={t_star_ac_cs} > t={t} (empty on whole BAL-AC range at this h)")
    assert t_star_ac_cs > t
    assert N_ac <= B
    assert N_ca <= B
    assert N_cs <= B  # actual-V_AACC CS is also certified at this point (slack vs exact)
    ok("C comparison point: exact certified; class-level CS t_star empty")

    # small-h boundary
    def boundary_for(pair: str) -> tuple[int, int]:
        last_fail = None
        first_pass = None
        for hh in range(m + 2, 20000, 2):
            ww = hh // 2
            tt = ww - 22
            if tt < 1:
                continue
            epss = 2 * tt / (3 * hh * hh)
            c = exact_r22_components(hh, m)
            V = c["v_ac"] if pair == "AC" else c["v_ca"]
            ratio = n_needed(const, hh, V, epss) / budget(const, hh)
            if ratio > 1:
                last_fail = hh
            elif ratio <= 1 and first_pass is None and last_fail is not None:
                first_pass = hh
                break
        assert last_fail is not None and first_pass is not None
        assert first_pass == last_fail + 2
        return last_fail, first_pass

    ac_fail, ac_pass = boundary_for("AC")
    ca_fail, ca_pass = boundary_for("CA")
    print(f"small-h boundary (L=1000,m=998): AC {ac_fail} fail / {ac_pass} pass; CA {ca_fail} fail / {ca_pass} pass")
    assert (ac_fail, ac_pass) == (5462, 5464)
    assert (ca_fail, ca_pass) == (5468, 5470)
    ok("C small-h boundary")

    # sampled larger h
    for hh in [6000, 10000, 50000, 100000, 10**6, 10**7]:
        ww = hh // 2
        tt = ww - 22
        epss = 2 * tt / (3 * hh * hh)
        c = exact_r22_components(hh, m)
        assert n_needed(const, hh, c["v_ac"], epss) <= budget(const, hh)
        assert n_needed(const, hh, c["v_ca"], epss) <= budget(const, hh)
    ok("C sampled larger h certified")

    # [D] decomposition identity on sampled A/C-only words
    import random

    rng = random.Random(50622)
    for hh in [44, 80, 120, 200]:
        mm = 20
        # random A/C word
        s = "".join(rng.choice("AC") for _ in range(hh))
        V_ac = V_Q(s, mm, {"AC"})
        V_aacc = V_Q(s, mm, {"AA", "CC"})
        dj = direct_joint_components(s, mm)
        decomp = V_aacc / 4 - dj["edd"] / (2 * mm) + dj["ed2"] / (4 * mm * mm)
        assert abs(decomp - V_ac) < 1e-10, (hh, decomp, V_ac)
    # also some structured words
    for s in [clumped_r22(30), clumped_r22(50), "A" * 30 + "C" * 30 + ("AC") * 5]:
        hh = len(s)
        mm = 20
        V_ac = V_Q(s, mm, {"AC"})
        V_aacc = V_Q(s, mm, {"AA", "CC"})
        dj = direct_joint_components(s, mm)
        decomp = V_aacc / 4 - dj["edd"] / (2 * mm) + dj["ed2"] / (4 * mm * mm)
        assert abs(decomp - V_ac) < 1e-10
    ok("D decomposition identity on sampled A/C-only words")

    # [L] local links
    from pathlib import Path

    base = Path(__file__).resolve().parent
    for name in [
        NOTE,
        "bal-pairmeter-boundary59-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        assert (base / name).exists(), name
    text = (base / NOTE).read_text(encoding="utf-8")
    for needle in [
        "No closure claim for milestone 2",
        "r=22 clumped BAL P=AC subclass",
        "N_needed_exact/budget = 6.256703761662475e-06",
        "5462 fail / 5464 pass",
        "5468 fail / 5470 pass",
    ]:
        assert needle in text, needle
    ok("L local links present")

    if args.mutate:
        # break the exact formula by dropping the w term in ac_a0_sum
        w0 = 600
        h0 = 2 * w0
        m0 = const["m"]
        s0 = clumped_r22(w0)
        comp0 = exact_r22_components(h0, m0)
        V_ac0 = V_Q(s0, m0, {"AC"})
        # mutated: remove 1*f(w) contribution
        bad = comp0["v_ac"] - 2 * (1 * f_overlap(h0, m0, w0)) / (h0 * m0 * m0)
        assert abs(bad - V_ac0) > 1e-6
        print("[mutate] broke AC formula by dropping w-term; check would fail")
        raise SystemExit(1)

    print("OK: bal-pairmeter-boundary60 verifier passed")


if __name__ == "__main__":
    main()
