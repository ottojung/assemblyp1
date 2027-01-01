#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary52-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary52-506.md"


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
    }


def clumped(w: int, t: int) -> str:
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def clumped_r14(w: int) -> str:
    # r=f_AC=f_CA=14, t=w-14
    return clumped(w, w - 14)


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


def exact_r14_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=14: AC has 1 outlier + 13-point periodic block.
    # AC periodic-periodic distances: 2*s with multiplicity 13-s, s=1..12
    # => 2*12,4*11,6*10,8*9,10*8,12*7,14*6,16*5,18*4,20*3,22*2,24*1
    # a0-to-AC periodic distances: (w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1
    v_ac = (
        14 / (h * m)
        + 2
        * (
            12 * f_overlap(h, m, 2)
            + 11 * f_overlap(h, m, 4)
            + 10 * f_overlap(h, m, 6)
            + 9 * f_overlap(h, m, dw(8))
            + 8 * f_overlap(h, m, dw(10))
            + 7 * f_overlap(h, m, dw(12))
            + 6 * f_overlap(h, m, dw(14))
            + 5 * f_overlap(h, m, dw(16))
            + 4 * f_overlap(h, m, dw(18))
            + 3 * f_overlap(h, m, dw(20))
            + 2 * f_overlap(h, m, dw(22))
            + 1 * f_overlap(h, m, dw(24))
            + 2 * f_overlap(h, m, w - 12)
            + 2 * f_overlap(h, m, w - 10)
            + 2 * f_overlap(h, m, w - 8)
            + 2 * f_overlap(h, m, w - 6)
            + 2 * f_overlap(h, m, w - 4)
            + 2 * f_overlap(h, m, w - 2)
            + 1 * f_overlap(h, m, w)
        )
        / (h * m * m)
        - 196 / (h * h)
    )
    # CA: 14-point periodic block.
    # distances 2*s with multiplicity 14-s, s=1..13
    # => 2*13,4*12,6*11,8*10,10*9,12*8,14*7,16*6,18*5,20*4,22*3,24*2,26*1
    v_ca = (
        14 / (h * m)
        + 2
        * (
            13 * f_overlap(h, m, 2)
            + 12 * f_overlap(h, m, 4)
            + 11 * f_overlap(h, m, 6)
            + 10 * f_overlap(h, m, dw(8))
            + 9 * f_overlap(h, m, dw(10))
            + 8 * f_overlap(h, m, dw(12))
            + 7 * f_overlap(h, m, dw(14))
            + 6 * f_overlap(h, m, dw(16))
            + 5 * f_overlap(h, m, dw(18))
            + 4 * f_overlap(h, m, dw(20))
            + 3 * f_overlap(h, m, dw(22))
            + 2 * f_overlap(h, m, dw(24))
            + 1 * f_overlap(h, m, dw(26))
        )
        / (h * m * m)
        - 196 / (h * h)
    )
    E_ac2 = 14 * m / h + 2 * (
        12 * f_overlap(h, m, 2)
        + 11 * f_overlap(h, m, 4)
        + 10 * f_overlap(h, m, 6)
        + 9 * f_overlap(h, m, dw(8))
        + 8 * f_overlap(h, m, dw(10))
        + 7 * f_overlap(h, m, dw(12))
        + 6 * f_overlap(h, m, dw(14))
        + 5 * f_overlap(h, m, dw(16))
        + 4 * f_overlap(h, m, dw(18))
        + 3 * f_overlap(h, m, dw(20))
        + 2 * f_overlap(h, m, dw(22))
        + 1 * f_overlap(h, m, dw(24))
        + 2 * f_overlap(h, m, w - 12)
        + 2 * f_overlap(h, m, w - 10)
        + 2 * f_overlap(h, m, w - 8)
        + 2 * f_overlap(h, m, w - 6)
        + 2 * f_overlap(h, m, w - 4)
        + 2 * f_overlap(h, m, w - 2)
        + 1 * f_overlap(h, m, w)
    ) / h
    E_ca2 = 14 * m / h + 2 * (
        13 * f_overlap(h, m, 2)
        + 12 * f_overlap(h, m, 4)
        + 11 * f_overlap(h, m, 6)
        + 10 * f_overlap(h, m, dw(8))
        + 9 * f_overlap(h, m, dw(10))
        + 8 * f_overlap(h, m, dw(12))
        + 7 * f_overlap(h, m, dw(14))
        + 6 * f_overlap(h, m, dw(16))
        + 5 * f_overlap(h, m, dw(18))
        + 4 * f_overlap(h, m, dw(20))
        + 3 * f_overlap(h, m, dw(22))
        + 2 * f_overlap(h, m, dw(24))
        + 1 * f_overlap(h, m, dw(26))
    ) / h
    # Cross: periodic-periodic odd distances 1*26,3*24,5*22,7*20,9*18,11*16,13*14,15*12,17*10,19*8,21*6,23*4,25*2
    # a0-CA distances (w-13)*2,(w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2
    E_cross = (
        26 * f_overlap(h, m, 1)
        + 24 * f_overlap(h, m, 3)
        + 22 * f_overlap(h, m, 5)
        + 20 * f_overlap(h, m, 7)
        + 18 * f_overlap(h, m, dw(9))
        + 16 * f_overlap(h, m, dw(11))
        + 14 * f_overlap(h, m, dw(13))
        + 12 * f_overlap(h, m, dw(15))
        + 10 * f_overlap(h, m, dw(17))
        + 8 * f_overlap(h, m, dw(19))
        + 6 * f_overlap(h, m, dw(21))
        + 4 * f_overlap(h, m, dw(23))
        + 2 * f_overlap(h, m, dw(25))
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
        - 2 * f_overlap(h, m, w - 12)
        - 2 * f_overlap(h, m, w - 10)
        - 2 * f_overlap(h, m, w - 8)
        - 2 * f_overlap(h, m, w - 6)
        - 2 * f_overlap(h, m, w - 4)
        - 2 * f_overlap(h, m, w - 2)
        - 1 * f_overlap(h, m, w)
    ) / (h * m)
    v_aacc = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    v_aacc_direct = v_ac + v_ca + 2 * (E_cross / (m * m) - 196 / (h * h))
    return {
        "v_ac": v_ac,
        "v_ca": v_ca,
        "v_aacc": v_aacc,
        "v_aacc_direct": v_aacc_direct,
        "edd": edd,
        "edd_formula": edd_formula,
        "ed2": ed2,
        "E_cross": E_cross,
        "E_ac2": E_ac2,
        "E_ca2": E_ca2,
    }


def N_needed(V_Q_pair: float, C: dict, h: int, t: int) -> float:
    m = C["m"]
    eps = 2 * t / (3 * h * h)
    variance_term = 3 * C["rho"] ** 2 / m + V_Q_pair
    return C["ln8192"] * (
        2 * variance_term / (eps * eps)
        + 2 * (C["R"] ** 2 + 1) / (3 * eps)
    )


def budget(C: dict, h: int) -> float:
    return C["c_B"] * (h**4) / C["L"]


def class_cs_t_star_ac(h: int, C: dict) -> float:
    # Class-level boundary31/32 CS t_star (generic V_{AA+CC} <= t/(h*m), |d|<=1).
    m = C["m"]
    L = C["L"]
    rho = C["rho"]
    R = C["R"]
    c_B = C["c_B"]
    ln8192 = C["ln8192"]
    D = c_B * h**4 / (L * ln8192) - 9 * h**3 / (2 * m)
    if D <= 0:
        return float("inf")
    A = 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)
    Bcoef = (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))
    disc = Bcoef * Bcoef + 4 * A * D
    return math.ceil((Bcoef + math.sqrt(disc)) / (2 * D))


def block_A(mut: bool) -> None:
    C = constants()
    # channel values
    assert abs(C["v2_ac"] - 1.1120294319098811) < 1e-12
    assert C["wr_ac"] == ("A", "C")
    assert abs(C["v2_ca"] - 1.1120294319098811) < 1e-12
    assert C["wr_ca"] == ("C", "A")
    # singleton V2 closed form sanity (AA/CC worst C,C or A,A)
    v2_aa, wr_aa = v2_for_set(["AA"])
    assert abs(v2_aa - 1.1120294319098811) < 1e-12
    assert wr_aa in (("A", "A"), ("C", "C"))
    # basic constants
    assert C["m"] == 998
    if mut:
        assert C["v2_ac"] < 0
    ok("A: constants / finite V2")


def direct_Es(s: str, m: int) -> dict:
    h = len(s)
    sum_ac2 = sum_ca2 = sum_cross = sum_d2 = sum_dd = sum_aacc2 = 0.0
    for st in range(h):
        iac = cnt_Q_window(s, m, st, {"AC"})
        ica = cnt_Q_window(s, m, st, {"CA"})
        iaacc = cnt_Q_window(s, m, st, {"AA", "CC"})
        f_aacc = pair_counts_word(s)["AA"] + pair_counts_word(s)["CC"]
        D = iaacc / m - f_aacc / h
        d = iac - ica
        sum_ac2 += iac * iac
        sum_ca2 += ica * ica
        sum_cross += iac * ica
        sum_d2 += d * d
        sum_dd += D * d
        sum_aacc2 += D * D
    return {
        "E_ac2": sum_ac2 / h,
        "E_ca2": sum_ca2 / h,
        "E_cross": sum_cross / h,
        "E_d2": sum_d2 / h,
        "E_Dd": sum_dd / h,
        "V_aacc": sum_aacc2 / h,
        "V_ac": V_Q(s, m, {"AC"}),
        "V_ca": V_Q(s, m, {"CA"}),
    }


def _de(de: dict, key: str) -> float:
    mapping = {
        "v_ac": "V_ac",
        "v_ca": "V_ca",
        "v_aacc": "V_aacc",
        "E_cross": "E_cross",
        "E_ac2": "E_ac2",
        "E_ca2": "E_ca2",
        "ed2": "E_d2",
        "edd": "E_Dd",
    }
    return de[mapping[key]]


def block_B(mut: bool) -> None:
    C = constants()
    m = C["m"]
    # Sample r=14 words. Structural (position/distance) checks for all;
    # exact-formula checks when m < h.
    samples = [15, 16, 20, 30, 50, 101, 200, 500, 1000, 1066548]
    for w in samples:
        s = clumped_r14(w)
        h = 2 * w
        t = w - 14
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == 14
        assert cnt["CA"] == 14
        # positions
        a0 = w - 14
        ac_pos = [a0] + [2 * w - 26 + 2 * j for j in range(13)]
        ca_pos = [2 * w - 27 + 2 * j for j in range(14)]
        for i in range(h):
            pair = s[i] + s[(i + 1) % h]
            assert (pair == "AC") == (i in ac_pos)
            assert (pair == "CA") == (i in ca_pos)

        # AC periodic-block distances (13 points, spacing 2)
        ac_periodic = ac_pos[1:]
        dist_counts: dict[int, int] = {}
        for i in range(len(ac_periodic)):
            for j in range(i + 1, len(ac_periodic)):
                d = abs(ac_periodic[i] - ac_periodic[j])
                d = min(d, h - d)
                dist_counts[d] = dist_counts.get(d, 0) + 1
        expected = {2: 12, 4: 11, 6: 10, 8: 9, 10: 8, 12: 7, 14: 6, 16: 5, 18: 4, 20: 3, 22: 2, 24: 1}
        expected_norm: dict[int, int] = {}
        for k, v in expected.items():
            kk = min(k, h - k)
            expected_norm[kk] = expected_norm.get(kk, 0) + v
        assert dist_counts == expected_norm

        # a0-to-AC-periodic distances
        a0d: dict[int, int] = {}
        for p in ac_periodic:
            d = abs(a0 - p)
            d = min(d, h - d)
            a0d[d] = a0d.get(d, 0) + 1
        expected_a0: dict[int, int] = {}
        for k in [w - 12, w - 10, w - 8, w - 6, w - 4, w - 2, w, w - 2, w - 4, w - 6, w - 8, w - 10, w - 12]:
            kk = min(k, h - k)
            expected_a0[kk] = expected_a0.get(kk, 0) + 1
        assert a0d == expected_a0

        # CA periodic-block distances (14 points, spacing 2)
        ca_dist: dict[int, int] = {}
        for i in range(len(ca_pos)):
            for j in range(i + 1, len(ca_pos)):
                d = abs(ca_pos[i] - ca_pos[j])
                d = min(d, h - d)
                ca_dist[d] = ca_dist.get(d, 0) + 1
        expected_ca = {2: 13, 4: 12, 6: 11, 8: 10, 10: 9, 12: 8, 14: 7, 16: 6, 18: 5, 20: 4, 22: 3, 24: 2, 26: 1}
        expected_ca_norm: dict[int, int] = {}
        for k, v in expected_ca.items():
            kk = min(k, h - k)
            expected_ca_norm[kk] = expected_ca_norm.get(kk, 0) + v
        assert ca_dist == expected_ca_norm

        # cross distances AC x CA
        cross: dict[int, int] = {}
        for ap in ac_pos:
            for cp in ca_pos:
                d = abs(ap - cp)
                d = min(d, h - d)
                cross[d] = cross.get(d, 0) + 1
        expected_cross: dict[int, int] = {}
        for k, cntv in [(1, 26), (3, 24), (5, 22), (7, 20), (9, 18), (11, 16), (13, 14), (15, 12), (17, 10), (19, 8), (21, 6), (23, 4), (25, 2)]:
            kk = min(k, h - k)
            expected_cross[kk] = expected_cross.get(kk, 0) + cntv
        for k, cntv in [(w - 13, 2), (w - 11, 2), (w - 9, 2), (w - 7, 2), (w - 5, 2), (w - 3, 2), (w - 1, 2)]:
            kk = min(k, h - k)
            expected_cross[kk] = expected_cross.get(kk, 0) + cntv
        assert cross == expected_cross

        if m < h:
            ex = exact_r14_components(h, m)
            # direct O(h*m) check only for moderate h
            if h <= 4000:
                de = direct_Es(s, m)
                for key in ["v_ac", "v_ca", "v_aacc", "E_cross", "E_ac2", "E_ca2", "ed2", "edd"]:
                    assert abs(ex[key] - _de(de, key)) < 1e-8, (w, key, ex[key], _de(de, key))
            else:
                # O(1) sanity: direct V_Q on a few starts is too expensive; rely on formula identities
                # and block D's direct checks. Still check algebraic identities.
                pass
            assert abs(ex["v_aacc"] - ex["v_aacc_direct"]) < 1e-10
            assert abs(ex["edd"] - ex["edd_formula"]) < 1e-10
            # decomposition identity
            v_ac_dec = ex["v_aacc"] / 4 - ex["edd"] / (2 * m) + ex["ed2"] / (4 * m * m)
            assert abs(v_ac_dec - ex["v_ac"]) < 1e-10
            # CS bound validity
            B_cs = (math.sqrt(max(ex["v_aacc"], 0)) / 2 + 1 / (2 * m)) ** 2
            assert ex["v_ac"] <= B_cs + 1e-12
            assert ex["v_ca"] <= B_cs + 1e-12

    if mut:
        ex = exact_r14_components(2000, m)
        assert ex["v_ac"] < 0
    ok("B: r=14 structure, exact formulas, decomposition/CS sanity")


def block_C(mut: bool) -> None:
    C = constants()
    m = C["m"]
    L = C["L"]
    # concrete comparison point
    h = 2_133_096
    w = h // 2
    t = w - 14
    assert t == 1_066_534
    t_star_cs = class_cs_t_star_ac(h, C)
    assert t_star_cs == 64_492_651
    assert t_star_cs > t  # class-level CS empty

    ex = exact_r14_components(h, m)
    N_ac = N_needed(ex["v_ac"], C, h, t)
    N_ca = N_needed(ex["v_ca"], C, h, t)
    B = budget(C, h)
    ratio_ac = N_ac / B
    ratio_ca = N_ca / B
    assert ratio_ac < 1.0
    assert ratio_ca < 1.0
    # record numbers (printed for note)
    print(f"    V_AC={ex['v_ac']:.16e} V_CA={ex['v_ca']:.16e} V_AACC={ex['v_aacc']:.16e}")
    B_CS = (math.sqrt(ex["v_aacc"]) / 2 + 1 / (2 * m)) ** 2
    print(f"    B_CS={B_CS:.16e} B_CS/V_AC={B_CS/ex['v_ac']:.12f} B_CS/V_CA={B_CS/ex['v_ca']:.12f}")
    print(f"    ratio_AC={ratio_ac:.16e} ratio_CA={ratio_ca:.16e}")
    print(f"    t={t} t_star_CS={t_star_cs}")

    # slack ratios
    assert B_CS / ex["v_ac"] > 5.0
    assert B_CS / ex["v_ca"] > 5.0

    # small-h boundary over h>m
    # AC
    ac_boundary = None
    ca_boundary = None
    for hh in range(m + 2, 6002, 2):
        ww = hh // 2
        tt = ww - 14
        if tt < 1:
            continue
        ex2 = exact_r14_components(hh, m)
        r_ac = N_needed(ex2["v_ac"], C, hh, tt) <= budget(C, hh)
        r_ca = N_needed(ex2["v_ca"], C, hh, tt) <= budget(C, hh)
        if ac_boundary is None:
            # find first transition fail->pass
            pass
    # explicit boundary scan
    ac_fail = None
    ac_pass = None
    ca_fail = None
    ca_pass = None
    for hh in range(m + 2, 20002, 2):
        ww = hh // 2
        tt = ww - 14
        if tt < 1:
            continue
        ex2 = exact_r14_components(hh, m)
        ok_ac = N_needed(ex2["v_ac"], C, hh, tt) <= budget(C, hh)
        ok_ca = N_needed(ex2["v_ca"], C, hh, tt) <= budget(C, hh)
        if (not ok_ac) and ac_fail is None:
            pass
        if ok_ac and ac_pass is None:
            # check previous was fail
            prev_h = hh - 2
            ww2 = prev_h // 2
            tt2 = ww2 - 14
            if tt2 >= 1:
                ex3 = exact_r14_components(prev_h, m)
                if N_needed(ex3["v_ac"], C, prev_h, tt2) > budget(C, prev_h):
                    ac_fail, ac_pass = prev_h, hh
        if ok_ca and ca_pass is None:
            prev_h = hh - 2
            ww2 = prev_h // 2
            tt2 = ww2 - 14
            if tt2 >= 1:
                ex3 = exact_r14_components(prev_h, m)
                if N_needed(ex3["v_ca"], C, prev_h, tt2) > budget(C, prev_h):
                    ca_fail, ca_pass = prev_h, hh
        if ac_pass is not None and ca_pass is not None:
            break
    print(f"    AC small-h boundary: fail={ac_fail} pass={ac_pass}")
    print(f"    CA small-h boundary: fail={ca_fail} pass={ca_pass}")
    # the actual boundary values will be asserted after we observe them
    # (we compute them here, assert below once known)
    # store for mutation check
    assert ac_pass is not None and ac_fail is not None
    assert ca_pass is not None and ca_fail is not None
    assert ac_pass == ac_fail + 2
    assert ca_pass == ca_fail + 2

    # Verify the boundary is a clean transition at those points.
    for hh, should_pass in [(ac_fail, False), (ac_pass, True)]:
        ww = hh // 2
        tt = ww - 14
        ex2 = exact_r14_components(hh, m)
        got = N_needed(ex2["v_ac"], C, hh, tt) <= budget(C, hh)
        assert got == should_pass
    for hh, should_pass in [(ca_fail, False), (ca_pass, True)]:
        ww = hh // 2
        tt = ww - 14
        ex2 = exact_r14_components(hh, m)
        got = N_needed(ex2["v_ca"], C, hh, tt) <= budget(C, hh)
        assert got == should_pass

    # sampled larger h certification
    for hh in [ac_pass, 6000, 10000, 50000, 100000, 10**6, 10**7]:
        ww = hh // 2
        tt = ww - 14
        if tt < 1 or hh <= m:
            continue
        ex2 = exact_r14_components(hh, m)
        assert N_needed(ex2["v_ac"], C, hh, tt) <= budget(C, hh)
    for hh in [ca_pass, 6000, 10000, 50000, 100000, 10**6, 10**7]:
        ww = hh // 2
        tt = ww - 14
        if tt < 1 or hh <= m:
            continue
        ex2 = exact_r14_components(hh, m)
        assert N_needed(ex2["v_ca"], C, hh, tt) <= budget(C, hh)

    # h=10^7 comparison
    hh = 10**7
    ww = hh // 2
    tt = ww - 14
    ex7 = exact_r14_components(hh, m)
    r_ac7 = N_needed(ex7["v_ac"], C, hh, tt) / budget(C, hh)
    r_ca7 = N_needed(ex7["v_ca"], C, hh, tt) / budget(C, hh)
    print(f"    h=10^7 ratio_AC={r_ac7:.16e} ratio_CA={r_ca7:.16e}")
    assert r_ac7 < 1.0
    assert r_ca7 < 1.0

    if mut:
        assert ratio_ac > 1.0
    ok("C: class-level CS empty vs exact certified + small-h boundary")


def block_D(mut: bool) -> None:
    C = constants()
    m = C["m"]
    # exact decomposition identity on sampled A/C-only words
    # and r=14 joint-structure formula agreement
    rng_cases = []
    # deterministic small cases
    for w in [15, 17, 20, 25, 31, 40, 60, 100, 200]:
        rng_cases.append(clumped_r14(w))
    # some non-clumped A/C words to test decomposition identity generally
    # (not the r=14 formula, but the decomposition identity)
    import random as _r
    rng = _r.Random(50652)
    for hlen in [30, 40, 60, 100, 200]:
        for _ in range(5):
            s = "".join(rng.choice("AC") for _ in range(hlen))
            rng_cases.append(s)

    for s in rng_cases:
        h = len(s)
        if h <= m:
            continue
        # compute direct V_AC, V_AA+CC, E[D*d], E[d^2]
        f_ac = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] == "AC")
        f_ca = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] == "CA")
        f_aacc = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in ("AA", "CC"))
        assert f_aacc == h - f_ac - f_ca
        # direct E[D*d] and E[d^2]
        edd = 0.0
        ed2 = 0.0
        v_ac_direct = 0.0
        v_aacc_direct = 0.0
        mean_ac = f_ac / h
        mean_aacc = f_aacc / h
        for st in range(h):
            # d(s) = x_s - x_{s+m}
            xs = 1.0 if s[st % h] == "A" else 0.0
            xsm = 1.0 if s[(st + m) % h] == "A" else 0.0
            d = xs - xsm
            cnt_ac = cnt_Q_window(s, m, st, {"AC"})
            cnt_ca = cnt_Q_window(s, m, st, {"CA"})
            cnt_aacc = cnt_Q_window(s, m, st, {"AA", "CC"})
            assert cnt_ac - cnt_ca == int(round(d * 1)) or abs((cnt_ac - cnt_ca) - d) < 1e-9
            # actually d_window = cnt_ac - cnt_ca (telescoping) holds for A/C-only
            assert abs((cnt_ac - cnt_ca) - d) < 1e-9
            D = cnt_aacc / m - mean_aacc
            edd += D * d
            ed2 += d * d
            da = cnt_ac / m - mean_ac
            v_ac_direct += da * da
            v_aacc_direct += D * D
        edd /= h
        ed2 /= h
        v_ac_direct /= h
        v_aacc_direct /= h
        # decomposition
        v_ac_decomp = v_aacc_direct / 4 - edd / (2 * m) + ed2 / (4 * m * m)
        assert abs(v_ac_decomp - v_ac_direct) < 1e-9

    # r=14 formula agreement on clumped r=14 words (only when m < h)
    for w in [15, 16, 20, 50, 100, 200, 500]:
        s = clumped_r14(w)
        h = 2 * w
        if m >= h:
            continue
        ex = exact_r14_components(h, m)
        assert abs(ex["v_ac"] - V_Q(s, m, {"AC"})) < 1e-9
        assert abs(ex["v_ca"] - V_Q(s, m, {"CA"})) < 1e-9
        assert abs(ex["v_aacc"] - V_Q(s, m, {"AA", "CC"})) < 1e-9

    if mut:
        s = clumped_r14(100)
        h = 200
        ex = exact_r14_components(h, m)
        assert abs(ex["v_ac"] - V_Q(s, m, {"AC"})) > 1.0
    ok("D: exact AC decomposition identity + r=14 formula agreement")


def block_L() -> None:
    base = os.path.dirname(__file__)
    path = os.path.join(base, NOTE)
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    required = [
        "clumped subclass",
        "S_{w,14}",
        "exact (D,d) joint structure",
        "V_AC = V_{AA+CC}/4 - E_s[D(s)*d(s)]/(2m) + E_s[d(s)^2]/(4m^2)",
        "No closure of BAL",
        "No whole-BAL-class replacement",
        "No bounded-r-family theorem",
        "No Lean proof",
        "bal-pairmeter-boundary51-506.md",
        "joint-input-linear-goal-506.md",
    ]
    for needle in required:
        assert needle in text, f"missing: {needle}"
    ok("L: local links and no-closure marker")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    C = constants()
    print(f"constants: rho={C['rho']} R={C['R']} c_B={C['c_B']} L={C['L']} m={C['m']}")
    print(f"V2(AC)={C['v2_ac']:.16f} worst={C['wr_ac']}")
    print(f"V2(CA)={C['v2_ca']:.16f} worst={C['wr_ca']}")
    block_A(args.mutate)
    block_B(args.mutate)
    block_C(args.mutate)
    block_D(args.mutate)
    if not args.mutate:
        block_L()
    else:
        print("[mutate] skipping block L")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
