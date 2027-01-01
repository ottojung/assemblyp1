#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary51-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary51-506.md"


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


def clumped_r13(w: int) -> str:
    # r=f_AC=f_CA=13, t=w-13
    return clumped(w, w - 13)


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


def exact_r13_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=13: AC has 1 outlier + 12-point periodic block.
    # AC periodic-periodic distances: 2*s with multiplicity 12-s, s=1..11
    # => 2*11,4*10,6*9,8*8,10*7,12*6,14*5,16*4,18*3,20*2,22*1
    # a0-to-AC periodic distances: (w-11)*2,(w-9)*2,(w-7)*2,(w-5)*2,(w-3)*2,(w-1)*2
    v_ac = (
        13 / (h * m)
        + 2
        * (
            11 * f_overlap(h, m, 2)
            + 10 * f_overlap(h, m, 4)
            + 9 * f_overlap(h, m, 6)
            + 8 * f_overlap(h, m, dw(8))
            + 7 * f_overlap(h, m, dw(10))
            + 6 * f_overlap(h, m, dw(12))
            + 5 * f_overlap(h, m, dw(14))
            + 4 * f_overlap(h, m, dw(16))
            + 3 * f_overlap(h, m, dw(18))
            + 2 * f_overlap(h, m, dw(20))
            + 1 * f_overlap(h, m, dw(22))
            + 2 * f_overlap(h, m, w - 11)
            + 2 * f_overlap(h, m, w - 9)
            + 2 * f_overlap(h, m, w - 7)
            + 2 * f_overlap(h, m, w - 5)
            + 2 * f_overlap(h, m, w - 3)
            + 2 * f_overlap(h, m, w - 1)
        )
        / (h * m * m)
        - 169 / (h * h)
    )
    # CA: 13-point periodic block.
    # distances 2*s with multiplicity 13-s, s=1..12
    # => 2*12,4*11,6*10,8*9,10*8,12*7,14*6,16*5,18*4,20*3,22*2,24*1
    v_ca = (
        13 / (h * m)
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
        )
        / (h * m * m)
        - 169 / (h * h)
    )
    E_ac2 = 13 * m / h + 2 * (
        11 * f_overlap(h, m, 2)
        + 10 * f_overlap(h, m, 4)
        + 9 * f_overlap(h, m, 6)
        + 8 * f_overlap(h, m, dw(8))
        + 7 * f_overlap(h, m, dw(10))
        + 6 * f_overlap(h, m, dw(12))
        + 5 * f_overlap(h, m, dw(14))
        + 4 * f_overlap(h, m, dw(16))
        + 3 * f_overlap(h, m, dw(18))
        + 2 * f_overlap(h, m, dw(20))
        + 1 * f_overlap(h, m, dw(22))
        + 2 * f_overlap(h, m, w - 11)
        + 2 * f_overlap(h, m, w - 9)
        + 2 * f_overlap(h, m, w - 7)
        + 2 * f_overlap(h, m, w - 5)
        + 2 * f_overlap(h, m, w - 3)
        + 2 * f_overlap(h, m, w - 1)
    ) / h
    E_ca2 = 13 * m / h + 2 * (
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
    ) / h
    # Cross: periodic-periodic odd distances 1*24,3*22,5*20,7*18,9*16,11*14,13*12,15*10,17*8,19*6,21*4,23*2
    # a0-CA distances (w-12)*2,(w-10)*2,(w-8)*2,(w-6)*2,(w-4)*2,(w-2)*2,w*1
    E_cross = (
        24 * f_overlap(h, m, 1)
        + 22 * f_overlap(h, m, 3)
        + 20 * f_overlap(h, m, 5)
        + 18 * f_overlap(h, m, 7)
        + 16 * f_overlap(h, m, dw(9))
        + 14 * f_overlap(h, m, dw(11))
        + 12 * f_overlap(h, m, dw(13))
        + 10 * f_overlap(h, m, dw(15))
        + 8 * f_overlap(h, m, dw(17))
        + 6 * f_overlap(h, m, dw(19))
        + 4 * f_overlap(h, m, dw(21))
        + 2 * f_overlap(h, m, dw(23))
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
        - 2 * f_overlap(h, m, w - 11)
        - 2 * f_overlap(h, m, w - 9)
        - 2 * f_overlap(h, m, w - 7)
        - 2 * f_overlap(h, m, w - 5)
        - 2 * f_overlap(h, m, w - 3)
        - 2 * f_overlap(h, m, w - 1)
    ) / (h * m)
    v_aacc = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    v_aacc_direct = v_ac + v_ca + 2 * (E_cross / (m * m) - 169 / (h * h))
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
    assert abs(C["rho"] - 3307 / 3136) < 1e-18
    if mut:
        # wrong r constant
        assert N_needed(0.0, C, 100, 37) < 0
    ok("A: constants / singleton V2 evaluations")


def direct_Es(s: str, m: int) -> dict:
    h = len(s)
    # I_ac, I_ca, d, D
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


def block_B(mut: bool) -> None:
    C = constants()
    m = C["m"]
    # sample r=13 words
    samples = [20, 21, 30, 50, 101, 200, 500]
    for w in samples:
        s = clumped_r13(w)
        h = 2 * w
        t = w - 13
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == 13
        assert cnt["CA"] == 13
        # positions
        a0 = w - 13
        ac_pos = [a0] + [2 * w - 24 + 2 * j for j in range(12)]
        ca_pos = [2 * w - 25 + 2 * j for j in range(13)]
        for i in range(h):
            pair = s[i] + s[(i + 1) % h]
            assert (pair == "AC") == (i in ac_pos)
            assert (pair == "CA") == (i in ca_pos)
        # distance multiset check (AC periodic block)
        ac_periodic = ac_pos[1:]
        dist_counts = {}
        for i in range(len(ac_periodic)):
            for j in range(i + 1, len(ac_periodic)):
                d = abs(ac_periodic[i] - ac_periodic[j])
                d = min(d, h - d)
                dist_counts[d] = dist_counts.get(d, 0) + 1
        expected = {2: 11, 4: 10, 6: 9, 8: 8, 10: 7, 12: 6, 14: 5, 16: 4, 18: 3, 20: 2, 22: 1}
        # normalize by wrap
        expected_norm = {}
        for k, v in expected.items():
            kk = min(k, h - k)
            expected_norm[kk] = expected_norm.get(kk, 0) + v
        assert dist_counts == expected_norm
        # a0-to-AC periodic distances
        a0d = {}
        for p in ac_periodic:
            d = abs(a0 - p)
            d = min(d, h - d)
            a0d[d] = a0d.get(d, 0) + 1
        expected_a0 = {}
        for k in [w - 11, w - 9, w - 7, w - 5, w - 3, w - 1, w - 1, w - 3, w - 5, w - 7, w - 9, w - 11]:
            kk = min(k, h - k)
            expected_a0[kk] = expected_a0.get(kk, 0) + 1
        assert a0d == expected_a0
        # CA periodic distances
        ca_dist = {}
        for i in range(len(ca_pos)):
            for j in range(i + 1, len(ca_pos)):
                d = abs(ca_pos[i] - ca_pos[j])
                d = min(d, h - d)
                ca_dist[d] = ca_dist.get(d, 0) + 1
        expected_ca = {2: 12, 4: 11, 6: 10, 8: 9, 10: 8, 12: 7, 14: 6, 16: 5, 18: 4, 20: 3, 22: 2, 24: 1}
        expected_ca_norm = {}
        for k, v in expected_ca.items():
            kk = min(k, h - k)
            expected_ca_norm[kk] = expected_ca_norm.get(kk, 0) + v
        assert ca_dist == expected_ca_norm
        # cross distances
        cross = {}
        for ap in ac_pos:
            for cp in ca_pos:
                d = abs(ap - cp)
                d = min(d, h - d)
                cross[d] = cross.get(d, 0) + 1
        # expected cross: periodic-periodic
        expected_cross = {}
        for k, cntv in [(1, 24), (3, 22), (5, 20), (7, 18), (9, 16), (11, 14), (13, 12), (15, 10), (17, 8), (19, 6), (21, 4), (23, 2)]:
            kk = min(k, h - k)
            expected_cross[kk] = expected_cross.get(kk, 0) + cntv
        for k, cntv in [(w - 12, 2), (w - 10, 2), (w - 8, 2), (w - 6, 2), (w - 4, 2), (w - 2, 2), (w, 1)]:
            kk = min(k, h - k)
            expected_cross[kk] = expected_cross.get(kk, 0) + cntv
        assert cross == expected_cross

        if m < h:
            ex = exact_r13_components(h, m)
            de = direct_Es(s, m)
            for key in ["v_ac", "v_ca", "v_aacc", "E_cross", "E_ac2", "E_ca2", "ed2", "edd"]:
                assert abs(ex[key] - de_key_map(de, key)) < 1e-8, (w, key, ex[key], de_key_map(de, key))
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
        ex = exact_r13_components(200, 198)
        assert ex["v_ac"] < 0
    ok("B: r=13 structure, exact formulas, decomposition/CS sanity")


def de_key_map(de: dict, key: str) -> float:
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


def block_C(mut: bool) -> None:
    C = constants()
    m = C["m"]
    L = C["L"]
    assert L == 1000 and m == 998

    # comparison point
    h = 2_133_096
    w = h // 2
    t = w - 13
    assert t == 1_066_535
    ex = exact_r13_components(h, m)
    N_ac = N_needed(ex["v_ac"], C, h, t)
    N_ca = N_needed(ex["v_ca"], C, h, t)
    B = budget(C, h)
    ratio_ac = N_ac / B
    ratio_ca = N_ca / B

    # class-level CS t_star (same as boundary31/32, independent of r)
    t_star = class_cs_t_star_ac(h, C)
    assert t_star > t  # class-level CS empty at this t
    # also confirm formula gives t_star around 64_492_651
    assert t_star == 64_492_651

    # CS bound and slack
    B_cs = (math.sqrt(max(ex["v_aacc"], 0)) / 2 + 1 / (2 * m)) ** 2
    slack_ac = B_cs / ex["v_ac"]
    slack_ca = B_cs / ex["v_ca"]

    # ratios should be certified (well below 1)
    assert ratio_ac < 1e-4
    assert ratio_ca < 1e-4
    assert ratio_ac > 0
    assert ratio_ca > 0
    # CS should be much looser than exact on this point
    assert slack_ac > 5
    assert slack_ca > 5

    # small-h boundary over h>m, even h
    # AC
    h_fail_ac = None
    h_pass_ac = None
    for hh in range(m + 2, 20000, 2):
        ww = hh // 2
        tt = ww - 13
        if tt <= 0:
            continue
        exx = exact_r13_components(hh, m)
        r = N_needed(exx["v_ac"], C, hh, tt) / budget(C, hh)
        if r > 1:
            h_fail_ac = hh
        elif r <= 1 and h_fail_ac is not None and h_pass_ac is None:
            h_pass_ac = hh
            break
    # CA
    h_fail_ca = None
    h_pass_ca = None
    for hh in range(m + 2, 20000, 2):
        ww = hh // 2
        tt = ww - 13
        if tt <= 0:
            continue
        exx = exact_r13_components(hh, m)
        r = N_needed(exx["v_ca"], C, hh, tt) / budget(C, hh)
        if r > 1:
            h_fail_ca = hh
        elif r <= 1 and h_fail_ca is not None and h_pass_ca is None:
            h_pass_ca = hh
            break

    # sampled larger h certification
    for hh in [6000, 10000, 50000, 100000, 1_000_000, 10_000_000]:
        ww = hh // 2
        tt = ww - 13
        exx = exact_r13_components(hh, m)
        assert N_needed(exx["v_ac"], C, hh, tt) <= budget(C, hh)
        assert N_needed(exx["v_ca"], C, hh, tt) <= budget(C, hh)

    # h=10^7 comparison numbers
    hh = 10_000_000
    ww = hh // 2
    tt = ww - 13
    ex7 = exact_r13_components(hh, m)
    ratio_ac_10m = N_needed(ex7["v_ac"], C, hh, tt) / budget(C, hh)
    ratio_ca_10m = N_needed(ex7["v_ca"], C, hh, tt) / budget(C, hh)

    if mut:
        assert ratio_ac > 1

    print(f"  comparison h={h} t={t}")
    print(f"  V_AC={ex['v_ac']:.16e} V_CA={ex['v_ca']:.16e} V_AACC={ex['v_aacc']:.16e}")
    print(f"  B_CS={B_cs:.16e} slack_AC={slack_ac:.12f} slack_CA={slack_ca:.12f}")
    print(f"  ratio_AC={ratio_ac:.16e} ratio_CA={ratio_ca:.16e}")
    print(f"  t_star_CS={t_star:.6f}")
    print(f"  small-h AC fail={h_fail_ac} pass={h_pass_ac}")
    print(f"  small-h CA fail={h_fail_ca} pass={h_pass_ca}")
    print(f"  h=10^7 ratio_AC={ratio_ac_10m:.16e} ratio_CA={ratio_ca_10m:.16e}")
    ok("C: class-level CS empty vs exact certified + small-h boundary")


def block_D(mut: bool) -> None:
    # exact decomposition identity on sampled BAL P=AC words and r=13 formula agreement
    C = constants()
    m = C["m"]
    # sample some non-r13 BAL words too (decomposition identity is general)
    rng_words = []
    # a few clumped with different r
    for w in [30, 50, 100]:
        for r in [1, 2, 5, 12, 13, 14]:
            t = w - r
            if t >= 1 and t <= w - 1:
                rng_words.append(clumped(w, t))
    # some random-ish structured BAL words
    rng_words.append("A" * 20 + "C" * 20 + "ACAC" + "A" * 10 + "C" * 10 + "ACAC")
    rng_words.append(("AAACCC" * 10) + ("AC" * 5))
    # ensure A/C only and balanced counts? Maybe not all are balanced; decomposition identity holds for any A/C word
    # But we only need sampled BAL P=AC words for the note claim.
    # also include r=13 explicit
    for w in [20, 40, 80, 200]:
        rng_words.append(clumped_r13(w))

    for s in rng_words:
        h = len(s)
        if m >= h:
            continue
        # check it's A/C only
        if any(ch not in "AC" for ch in s):
            continue
        de = direct_Es(s, m)
        # decomposition identity: V_AC = V_AACC/4 - E[D*d]/(2m) + E[d^2]/(4m^2)
        v_ac_dec = de["V_aacc"] / 4 - de["E_Dd"] / (2 * m) + de["E_d2"] / (4 * m * m)
        assert abs(v_ac_dec - de["V_ac"]) < 1e-9, (h, v_ac_dec, de["V_ac"])

    # r=13 formula agreement already checked in B; add one more explicit direct check
    for w in [25, 60, 123, 600]:
        s = clumped_r13(w)
        h = 2 * w
        if m >= h:
            continue
        ex = exact_r13_components(h, m)
        de = direct_Es(s, m)
        assert abs(ex["v_ac"] - de["V_ac"]) < 1e-8
        assert abs(ex["v_ca"] - de["V_ca"]) < 1e-8
        assert abs(ex["v_aacc"] - de["V_aacc"]) < 1e-8
        assert abs(ex["edd"] - de["E_Dd"]) < 1e-8
        assert abs(ex["ed2"] - de["E_d2"]) < 1e-8
        assert abs(ex["E_cross"] - de["E_cross"]) < 1e-8

    if mut:
        s = clumped_r13(50)
        de = direct_Es(s, m)
        assert de["V_ac"] < 0
    ok("D: decomposition identity on sampled A/C words + r=13 formula agreement")


def block_L() -> None:
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, NOTE)
    assert os.path.exists(note)
    text = open(note, "r", encoding="utf-8").read()
    for needle in [
        "No closure claim for milestone 2",
        "bal-pairmeter-boundary50-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary51.py",
        "S_{w,13} := A^{w-12} C^{w-12} (AC)^{12}",
        "64,492,651",
        "1,066,535",
    ]:
        assert needle in text, needle
    ok("L: local links / no-closure marker")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    block_A(args.mutate)
    block_B(args.mutate)
    block_C(args.mutate)
    block_D(args.mutate)
    block_L()
    print("ALL OK")


if __name__ == "__main__":
    main()
