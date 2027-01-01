#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary50-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary50-506.md"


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


def clumped_r12(w: int) -> str:
    # r=f_AC=f_CA=12, t=w-12
    return clumped(w, w - 12)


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


def exact_r12_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # AC: 11 periodic points (spacing 2) plus outlier a0=w-12.
    # Periodic-periodic: 2*10,4*9,6*8,8*7,10*6,12*5,14*4,16*3,18*2,20*1
    # a0-periodic: w-10*2,w-8*2,w-6*2,w-4*2,w-2*2,w*1
    v_ac = (
        12 / (h * m)
        + 2
        * (
            10 * f_overlap(h, m, 2)
            + 9 * f_overlap(h, m, 4)
            + 8 * f_overlap(h, m, 6)
            + 7 * f_overlap(h, m, dw(8))
            + 6 * f_overlap(h, m, dw(10))
            + 5 * f_overlap(h, m, dw(12))
            + 4 * f_overlap(h, m, dw(14))
            + 3 * f_overlap(h, m, dw(16))
            + 2 * f_overlap(h, m, dw(18))
            + 1 * f_overlap(h, m, dw(20))
            + 2 * f_overlap(h, m, w - 10)
            + 2 * f_overlap(h, m, w - 8)
            + 2 * f_overlap(h, m, w - 6)
            + 2 * f_overlap(h, m, w - 4)
            + 2 * f_overlap(h, m, w - 2)
            + 1 * f_overlap(h, m, w)
        )
        / (h * m * m)
        - 144 / (h * h)
    )
    # CA: 12 periodic points (spacing 2).
    # 2*11,4*10,6*9,8*8,10*7,12*6,14*5,16*4,18*3,20*2,22*1
    v_ca = (
        12 / (h * m)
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
        )
        / (h * m * m)
        - 144 / (h * h)
    )
    E_ac2 = 12 * m / h + 2 * (
        10 * f_overlap(h, m, 2)
        + 9 * f_overlap(h, m, 4)
        + 8 * f_overlap(h, m, 6)
        + 7 * f_overlap(h, m, dw(8))
        + 6 * f_overlap(h, m, dw(10))
        + 5 * f_overlap(h, m, dw(12))
        + 4 * f_overlap(h, m, dw(14))
        + 3 * f_overlap(h, m, dw(16))
        + 2 * f_overlap(h, m, dw(18))
        + 1 * f_overlap(h, m, dw(20))
        + 2 * f_overlap(h, m, w - 10)
        + 2 * f_overlap(h, m, w - 8)
        + 2 * f_overlap(h, m, w - 6)
        + 2 * f_overlap(h, m, w - 4)
        + 2 * f_overlap(h, m, w - 2)
        + 1 * f_overlap(h, m, w)
    ) / h
    E_ca2 = 12 * m / h + 2 * (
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
    ) / h
    # Cross: periodic AC (11) x periodic CA (12) gives odd distances
    # 1*22,3*20,5*18,7*16,9*14,11*12,13*10,15*8,17*6,19*4,21*2.
    # a0 x CA gives w-11,w-9,w-7,w-5,w-3,w-1 each twice.
    E_cross = (
        22 * f_overlap(h, m, 1)
        + 20 * f_overlap(h, m, 3)
        + 18 * f_overlap(h, m, 5)
        + 16 * f_overlap(h, m, 7)
        + 14 * f_overlap(h, m, dw(9))
        + 12 * f_overlap(h, m, dw(11))
        + 10 * f_overlap(h, m, dw(13))
        + 8 * f_overlap(h, m, dw(15))
        + 6 * f_overlap(h, m, dw(17))
        + 4 * f_overlap(h, m, dw(19))
        + 2 * f_overlap(h, m, dw(21))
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
        - 2 * f_overlap(h, m, w - 10)
        - 2 * f_overlap(h, m, w - 8)
        - 2 * f_overlap(h, m, w - 6)
        - 2 * f_overlap(h, m, w - 4)
        - 2 * f_overlap(h, m, w - 2)
        - 1 * f_overlap(h, m, w)
    ) / (h * m)
    v_aacc = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    v_aacc_direct = v_ac + v_ca + 2 * (E_cross / (m * m) - 144 / (h * h))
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


def N_needed(V: float, m: int, h: int, *, rho: float, R: float, ln8192: float) -> float:
    t = h // 2 - 12
    eps = 2 * t / (3 * h * h)
    V2 = 3 * rho**2 / m + V
    return ln8192 * (2 * V2 / (eps * eps) + 2 * (R * R + 1) / (3 * eps))


def budget(h: int, L: int, c_B: float) -> float:
    return c_B * h**4 / L


def t_star_cs_ac(h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float):
    # Class-level boundary31/32 CS t_star (uses generic V_{AA+CC} <= t/(h*m)).
    D = c_B * h**4 / (L * ln8192) - 9 * h**3 / (2 * m)
    if D <= 0:
        return None, D
    A = 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)
    Bcoef = (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))
    disc = Bcoef * Bcoef + 4 * A * D
    return math.ceil((Bcoef + math.sqrt(disc)) / (2 * D)), D


def block_A(c: dict) -> None:
    assert abs(c["rho"] - 3307 / 3136) < 1e-15
    assert abs(c["R"] - 59 / 56) < 1e-15
    assert abs(c["c_B"] - 1 / 52500) < 1e-15
    assert c["L"] == 1000
    assert c["p"] == 2
    assert c["m"] == 998
    assert abs(c["v2_ac"] - 1.1120294319098811) < 1e-12
    assert c["wr_ac"] == ("A", "C")
    assert abs(c["v2_ca"] - 1.1120294319098811) < 1e-12
    assert c["wr_ca"] == ("C", "A")
    ok("A constants/V2")


def block_B(c: dict) -> None:
    # r=12 subclass identity
    for w in [13, 14, 20, 50, 100]:
        s = clumped_r12(w)
        h = 2 * w
        assert len(s) == h
        cnt = pair_counts_word(s)
        t = w - 12
        assert cnt == {"AA": t, "CC": t, "AC": 12, "CA": 12}
        ac_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "AC"]
        ca_pos = [i for i in range(h) if s[i] + s[(i + 1) % h] == "CA"]
        assert ac_pos == [w - 12] + [2 * w - 22 + 2 * j for j in range(11)]
        assert ca_pos == [2 * w - 23 + 2 * j for j in range(12)]
    ok("B1 r=12 identity/positions")

    # exact formulas vs direct computation
    for w in [13, 14, 15, 20, 37, 100, 600]:
        h = 2 * w
        s = clumped_r12(w)
        for m in [2, 3, 5, 7, 11, 50, 99, 100, 500, 997, h - 1]:
            if m <= 0 or m >= h:
                continue
            comp = exact_r12_components(h, m)
            v_ac_direct = V_Q(s, m, {"AC"})
            v_ca_direct = V_Q(s, m, {"CA"})
            v_aacc_direct = V_Q(s, m, {"AA", "CC"})
            assert abs(comp["v_ac"] - v_ac_direct) < 1e-10, (w, m, comp["v_ac"], v_ac_direct)
            assert abs(comp["v_ca"] - v_ca_direct) < 1e-10, (w, m, comp["v_ca"], v_ca_direct)
            assert abs(comp["v_aacc_direct"] - v_aacc_direct) < 1e-10
            assert abs(comp["v_aacc"] - v_aacc_direct) < 1e-10
            assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12
            decomp = comp["v_aacc"] / 4 - comp["edd"] / (2 * m) + comp["ed2"] / (4 * m * m)
            assert abs(decomp - comp["v_ac"]) < 1e-12
            Bcs = (math.sqrt(comp["v_aacc"]) / 2 + 1 / (2 * m)) ** 2
            assert comp["v_ac"] <= Bcs + 1e-12
            assert comp["v_ca"] <= Bcs + 1e-12
    ok("B2 exact formulas + decomposition + CS validity")


def block_C(c: dict) -> None:
    L, m = c["L"], c["m"]
    rho, R, c_B, ln8192 = c["rho"], c["R"], c["c_B"], c["ln8192"]
    # reference point
    h = 2_133_096
    w = h // 2
    t = w - 12
    assert t == 1_066_536
    comp = exact_r12_components(h, m)
    N_ac = N_needed(comp["v_ac"], m, h, rho=rho, R=R, ln8192=ln8192)
    N_ca = N_needed(comp["v_ca"], m, h, rho=rho, R=R, ln8192=ln8192)
    B = budget(h, L, c_B)
    ratio_ac = N_ac / B
    ratio_ca = N_ca / B
    tstar, D = t_star_cs_ac(h, L, m, rho, R, c_B, ln8192)
    print(f"  tstar_cs={tstar} D={D:.6e}")
    print(f"  t={t} h={h}")
    print(f"  V_AC={comp['v_ac']:.16e} V_CA={comp['v_ca']:.16e} V_AACC={comp['v_aacc']:.16e}")
    Bcs = (math.sqrt(comp["v_aacc"]) / 2 + 1 / (2 * m)) ** 2
    print(f"  B_CS={Bcs:.16e}")
    print(f"  B_CS/V_AC={Bcs/comp['v_ac']:.12f} B_CS/V_CA={Bcs/comp['v_ca']:.12f}")
    print(f"  ratio_ac={ratio_ac:.16e} ratio_ca={ratio_ca:.16e}")
    assert tstar == 64_492_651
    assert tstar > t
    assert abs(ratio_ac - 6.2563099087623799e-06) < 1e-12
    assert abs(ratio_ca - 6.2563290168711099e-06) < 1e-12
    assert ratio_ac < 1e-4
    assert ratio_ca < 1e-4
    assert Bcs / comp["v_ac"] > 9
    assert Bcs / comp["v_ca"] > 8
    ok("C1 reference point certified / CS empty")

    # small-h boundary over h>m
    ac_fail = ac_pass = None
    for h2 in range(m + 2, 20000, 2):
        w2 = h2 // 2
        if w2 < 13:
            continue
        comp2 = exact_r12_components(h2, m)
        N2 = N_needed(comp2["v_ac"], m, h2, rho=rho, R=R, ln8192=ln8192)
        if N2 <= budget(h2, L, c_B):
            ac_pass = h2
            for h3 in range(h2 - 2, m, -2):
                w3 = h3 // 2
                if w3 < 13:
                    break
                comp3 = exact_r12_components(h3, m)
                N3 = N_needed(comp3["v_ac"], m, h3, rho=rho, R=R, ln8192=ln8192)
                if N3 > budget(h3, L, c_B):
                    ac_fail = h3
                    break
            break
    print(f"  AC small-h boundary: fail={ac_fail} pass={ac_pass}")
    assert ac_fail == 5406
    assert ac_pass == 5408

    ca_fail = ca_pass = None
    for h2 in range(m + 2, 20000, 2):
        w2 = h2 // 2
        if w2 < 13:
            continue
        comp2 = exact_r12_components(h2, m)
        N2 = N_needed(comp2["v_ca"], m, h2, rho=rho, R=R, ln8192=ln8192)
        if N2 <= budget(h2, L, c_B):
            ca_pass = h2
            for h3 in range(h2 - 2, m, -2):
                w3 = h3 // 2
                if w3 < 13:
                    break
                comp3 = exact_r12_components(h3, m)
                N3 = N_needed(comp3["v_ca"], m, h3, rho=rho, R=R, ln8192=ln8192)
                if N3 > budget(h3, L, c_B):
                    ca_fail = h3
                    break
            break
    print(f"  CA small-h boundary: fail={ca_fail} pass={ca_pass}")
    assert ca_fail == 5410
    assert ca_pass == 5412
    ok("C2 small-h boundaries")

    # sampled larger h
    for h2 in [6000, 10000, 50000, 100000, 10**6, 10**7]:
        comp2 = exact_r12_components(h2, m)
        for name, V in [("AC", comp2["v_ac"]), ("CA", comp2["v_ca"])]:
            N2 = N_needed(V, m, h2, rho=rho, R=R, ln8192=ln8192)
            assert N2 <= budget(h2, L, c_B), (name, h2, N2, budget(h2, L, c_B))
    ok("C3 sampled larger h certified")

    # h=10^7 comparison
    h2 = 10**7
    comp2 = exact_r12_components(h2, m)
    N_ac2 = N_needed(comp2["v_ac"], m, h2, rho=rho, R=R, ln8192=ln8192)
    N_ca2 = N_needed(comp2["v_ca"], m, h2, rho=rho, R=R, ln8192=ln8192)
    B2 = budget(h2, L, c_B)
    Bcs2 = (math.sqrt(comp2["v_aacc"]) / 2 + 1 / (2 * m)) ** 2
    print(
        f"  h=10^7 ratio_ac={N_ac2/B2:.16e} ratio_ca={N_ca2/B2:.16e} "
        f"Bcs/V_AC={Bcs2/comp2['v_ac']:.12f} Bcs/V_CA={Bcs2/comp2['v_ca']:.12f}"
    )
    ok("C4 h=10^7 comparison")


def block_D(c: dict) -> None:
    # exact decomposition identity on sampled BAL P=AC words and r=12 formula agreement
    rng_vals = [
        "AC" * 10,
        "A" * 10 + "C" * 10,
        "A" * 9 + "C" * 9 + "AC",
        "A" * 5 + "C" * 5 + ("AC") * 5,
        "AAACCCACACAC",
        "A" * 20 + "C" * 20 + ("AC") * 3,
    ]
    for s in rng_vals:
        h = len(s)
        for m in [2, 3, 5, 7, h - 1]:
            if m <= 0 or m >= h:
                continue
            cnt = pair_counts_word(s)
            v_ac = V_Q(s, m, {"AC"})
            v_aacc = V_Q(s, m, {"AA", "CC"})
            f_aacc = cnt["AA"] + cnt["CC"]
            mean_D = f_aacc / h
            Ed2_int = 0.0
            EDd_int = 0.0
            for st in range(h):
                Iac = cnt_Q_window(s, m, st, {"AC"})
                Ica = cnt_Q_window(s, m, st, {"CA"})
                Iaacc = cnt_Q_window(s, m, st, {"AA", "CC"})
                d_int = Iac - Ica
                D = Iaacc / m - mean_D
                Ed2_int += d_int * d_int
                EDd_int += D * d_int
            Ed2_int /= h
            EDd_int /= h
            decomp = v_aacc / 4 - EDd_int / (2 * m) + Ed2_int / (4 * m * m)
            assert abs(decomp - v_ac) < 1e-10, (s[:20], m, decomp, v_ac)

    # r=12 formula agreement on sampled instances
    for w in [13, 15, 30, 100]:
        h = 2 * w
        s = clumped_r12(w)
        for m in [2, 5, 11, 50, 99, h - 1]:
            if m <= 0 or m >= h:
                continue
            comp = exact_r12_components(h, m)
            Ed2_int = 0.0
            EDd_int = 0.0
            E_ac2 = 0.0
            E_ca2 = 0.0
            E_cross = 0.0
            f_aacc = pair_counts_word(s)["AA"] + pair_counts_word(s)["CC"]
            for st in range(h):
                Iac = cnt_Q_window(s, m, st, {"AC"})
                Ica = cnt_Q_window(s, m, st, {"CA"})
                Iaacc = cnt_Q_window(s, m, st, {"AA", "CC"})
                d_int = Iac - Ica
                D = Iaacc / m - f_aacc / h
                Ed2_int += d_int * d_int
                EDd_int += D * d_int
                E_ac2 += Iac * Iac
                E_ca2 += Ica * Ica
                E_cross += Iac * Ica
            n = h
            Ed2_int /= n
            EDd_int /= n
            E_ac2 /= n
            E_ca2 /= n
            E_cross /= n
            assert abs(comp["E_ac2"] - E_ac2) < 1e-8, (w, m, comp["E_ac2"], E_ac2)
            assert abs(comp["E_ca2"] - E_ca2) < 1e-8
            assert abs(comp["E_cross"] - E_cross) < 1e-8
            assert abs(comp["ed2"] - Ed2_int) < 1e-8
            assert abs(comp["edd"] - EDd_int) < 1e-8
    ok("D decomposition identity + r=12 formula agreement")


def block_L() -> None:
    base = os.path.dirname(__file__)
    for name in [
        "bal-pairmeter-boundary49-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        assert os.path.exists(os.path.join(base, name)), name
    ok("L local links present")
    ok("L no-closure marker: certified subclass only, no BAL/R_BAL/XREP-RM/#506 closure")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    c = constants()
    block_A(c)
    block_B(c)
    block_C(c)
    block_D(c)
    block_L()

    if args.mutate:
        s = clumped_r12(20)
        cnt = pair_counts_word(s)
        assert cnt["AC"] == 11  # should fail (actual 12)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
