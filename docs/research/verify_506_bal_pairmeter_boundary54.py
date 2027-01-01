#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary54-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math
import os

NOTE = "bal-pairmeter-boundary54-506.md"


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


def clumped(w: int, t: int) -> str:
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (w - t - 1)


def clumped_r16(w: int) -> str:
    # r=f_AC=f_CA=16, t=w-16
    return clumped(w, w - 16)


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


def exact_r16_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w

    def dw(k: int) -> int:
        return min(k, h - k)

    # r=16: AC has 1 outlier + 15-point periodic block.
    # AC periodic distances: 2*k with multiplicity 15-k, k=1..14
    # => 2*14,4*13,6*12,8*11,10*10,12*9,14*8,16*7,18*6,20*5,22*4,24*3,26*2,28*1
    # a0-to-AC periodic distances: {w} union 2*{w-14,w-12,w-10,w-8,w-6,w-4,w-2}
    v_ac = (
        16 / (h * m)
        + 2
        * (
            14 * f_overlap(h, m, 2)
            + 13 * f_overlap(h, m, 4)
            + 12 * f_overlap(h, m, 6)
            + 11 * f_overlap(h, m, dw(8))
            + 10 * f_overlap(h, m, dw(10))
            + 9 * f_overlap(h, m, dw(12))
            + 8 * f_overlap(h, m, dw(14))
            + 7 * f_overlap(h, m, dw(16))
            + 6 * f_overlap(h, m, dw(18))
            + 5 * f_overlap(h, m, dw(20))
            + 4 * f_overlap(h, m, dw(22))
            + 3 * f_overlap(h, m, dw(24))
            + 2 * f_overlap(h, m, dw(26))
            + 1 * f_overlap(h, m, dw(28))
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
        - 256 / (h * h)
    )
    # CA: 16-point periodic block.
    # distances 2*k with multiplicity 16-k, k=1..15
    # => 2*15,4*14,6*13,8*12,10*11,12*10,14*9,16*8,18*7,20*6,22*5,24*4,26*3,28*2,30*1
    v_ca = (
        16 / (h * m)
        + 2
        * (
            15 * f_overlap(h, m, 2)
            + 14 * f_overlap(h, m, 4)
            + 13 * f_overlap(h, m, 6)
            + 12 * f_overlap(h, m, dw(8))
            + 11 * f_overlap(h, m, dw(10))
            + 10 * f_overlap(h, m, dw(12))
            + 9 * f_overlap(h, m, dw(14))
            + 8 * f_overlap(h, m, dw(16))
            + 7 * f_overlap(h, m, dw(18))
            + 6 * f_overlap(h, m, dw(20))
            + 5 * f_overlap(h, m, dw(22))
            + 4 * f_overlap(h, m, dw(24))
            + 3 * f_overlap(h, m, dw(26))
            + 2 * f_overlap(h, m, dw(28))
            + 1 * f_overlap(h, m, dw(30))
        )
        / (h * m * m)
        - 256 / (h * h)
    )
    E_ac2 = 16 * m / h + 2 * (
        14 * f_overlap(h, m, 2)
        + 13 * f_overlap(h, m, 4)
        + 12 * f_overlap(h, m, 6)
        + 11 * f_overlap(h, m, dw(8))
        + 10 * f_overlap(h, m, dw(10))
        + 9 * f_overlap(h, m, dw(12))
        + 8 * f_overlap(h, m, dw(14))
        + 7 * f_overlap(h, m, dw(16))
        + 6 * f_overlap(h, m, dw(18))
        + 5 * f_overlap(h, m, dw(20))
        + 4 * f_overlap(h, m, dw(22))
        + 3 * f_overlap(h, m, dw(24))
        + 2 * f_overlap(h, m, dw(26))
        + 1 * f_overlap(h, m, dw(28))
        + 2 * f_overlap(h, m, w - 14)
        + 2 * f_overlap(h, m, w - 12)
        + 2 * f_overlap(h, m, w - 10)
        + 2 * f_overlap(h, m, w - 8)
        + 2 * f_overlap(h, m, w - 6)
        + 2 * f_overlap(h, m, w - 4)
        + 2 * f_overlap(h, m, w - 2)
        + 1 * f_overlap(h, m, w)
    ) / h
    E_ca2 = 16 * m / h + 2 * (
        15 * f_overlap(h, m, 2)
        + 14 * f_overlap(h, m, 4)
        + 13 * f_overlap(h, m, 6)
        + 12 * f_overlap(h, m, dw(8))
        + 11 * f_overlap(h, m, dw(10))
        + 10 * f_overlap(h, m, dw(12))
        + 9 * f_overlap(h, m, dw(14))
        + 8 * f_overlap(h, m, dw(16))
        + 7 * f_overlap(h, m, dw(18))
        + 6 * f_overlap(h, m, dw(20))
        + 5 * f_overlap(h, m, dw(22))
        + 4 * f_overlap(h, m, dw(24))
        + 3 * f_overlap(h, m, dw(26))
        + 2 * f_overlap(h, m, dw(28))
        + 1 * f_overlap(h, m, dw(30))
    ) / h
    # Cross: periodic-periodic odd distances
    # 1*30,3*28,5*26,7*24,9*22,11*20,13*18,15*16,17*14,19*12,21*10,23*8,25*6,27*4,29*2
    # plus a0-CA distances 2*{w-15,w-13,w-11,w-9,w-7,w-5,w-3,w-1}
    E_cross = (
        30 * f_overlap(h, m, 1)
        + 28 * f_overlap(h, m, 3)
        + 26 * f_overlap(h, m, 5)
        + 24 * f_overlap(h, m, 7)
        + 22 * f_overlap(h, m, dw(9))
        + 20 * f_overlap(h, m, dw(11))
        + 18 * f_overlap(h, m, dw(13))
        + 16 * f_overlap(h, m, dw(15))
        + 14 * f_overlap(h, m, dw(17))
        + 12 * f_overlap(h, m, dw(19))
        + 10 * f_overlap(h, m, dw(21))
        + 8 * f_overlap(h, m, dw(23))
        + 6 * f_overlap(h, m, dw(25))
        + 4 * f_overlap(h, m, dw(27))
        + 2 * f_overlap(h, m, dw(29))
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
    # E[D*d] closed form: 2*(sum periodic self-overlap diffs + outlier terms)/(h*m)
    # From identity: E[D*d] = -(E[I_ac^2]-E[I_ca^2])/m
    # E[I_ac^2]-E[I_ca^2] = 2*( (14-15)f2 + (13-14)f4 + ... + (1-2)f28 - 1*f30
    #   + 2*f(w-14)+2*f(w-12)+2*f(w-10)+2*f(w-8)+2*f(w-6)+2*f(w-4)+2*f(w-2)+1*f(w) )/h
    # = 2*( - (f2+f4+f6+f8+f10+f12+f14+f16+f18+f20+f22+f24+f26+f28+f30)
    #   + 2*f(w-14)+2*f(w-12)+2*f(w-10)+2*f(w-8)+2*f(w-6)+2*f(w-4)+2*f(w-2)+1*f(w) )/h
    # So E[D*d] = 2*(f2+f4+f6+f8+f10+f12+f14+f16+f18+f20+f22+f24+f26+f28+f30
    #   -2*f(w-14)-2*f(w-12)-2*f(w-10)-2*f(w-8)-2*f(w-6)-2*f(w-4)-2*f(w-2)-1*f(w))/(h*m)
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
        + f_overlap(h, m, dw(28))
        + f_overlap(h, m, dw(30))
        - 2 * f_overlap(h, m, w - 14)
        - 2 * f_overlap(h, m, w - 12)
        - 2 * f_overlap(h, m, w - 10)
        - 2 * f_overlap(h, m, w - 8)
        - 2 * f_overlap(h, m, w - 6)
        - 2 * f_overlap(h, m, w - 4)
        - 2 * f_overlap(h, m, w - 2)
        - 1 * f_overlap(h, m, w)
    ) / (h * m)
    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - 256 / (h * h))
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
    # r should be 32 for r=16 case (16 AC + 16 CA)
    E_ac2 = 0.0
    E_ca2 = 0.0
    E_cross = 0.0
    ed2 = 0.0
    edd = 0.0
    for st in range(h):
        i_ac = cnt_Q_window(s, m, st, {"AC"})
        i_ca = cnt_Q_window(s, m, st, {"CA"})
        d = i_ac - i_ca
        D = r / h - (i_ac + i_ca) / m  # since f_{AA+CC}=h-r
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
    ac = []
    ca = []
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


def t_star_cs(const: dict, V_aacc: float) -> float:
    # class-level boundary31-style CS sufficient condition for singleton AC:
    # N_needed_cs <= c_B*h^4/L where V_AC bounded by B_CS=(sqrt(V_aacc)/2 + 1/(2m))^2
    rho = const["rho"]
    R = const["R"]
    m = const["m"]
    c_B = const["c_B"]
    ln8192 = const["ln8192"]
    L = const["L"]
    # eps = 2*t/(3*h^2), so N_needed = ln8192 * (2*(3*rho^2/m + V)/eps^2 + 2*(R^2+1)/(3*eps))
    # = ln8192 * (2*(3*rho^2/m + V) * 9*h^4/(4*t^2) + (R^2+1)*h^2/t)
    # need <= c_B*h^4/L
    # => ln8192*(18*h^4*(3*rho^2/m + V)/(4*t^2) + (R^2+1)*h^2/t) <= c_B*h^4/L
    # multiply through: define as function
    # We'll just return a numeric threshold finder by evaluating
    return 0.0


def n_needed(const: dict, h: int, V_pair: float, eps: float) -> float:
    rho = const["rho"]
    R = const["R"]
    m = const["m"]
    ln8192 = const["ln8192"]
    return ln8192 * (
        2 * (3 * rho * rho / m + V_pair) / (eps * eps)
        + 2 * (R * R + 1) / (3 * eps)
    )


def budget(const: dict, h: int) -> float:
    return const["c_B"] * (h**4) / const["L"]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    const = constants()

    # [A] constants and channel
    assert abs(const["rho"] - 3307 / 3136) < 1e-15
    assert abs(const["R"] - 59 / 56) < 1e-15
    assert abs(const["c_B"] - 1 / 52500) < 1e-15
    assert const["L"] == 1000
    assert const["p"] == 2
    assert const["m"] == 998
    # V2({AC}) and V2({CA}) are the same by symmetry but compute both
    v2_ac, wr_ac = const["v2_ac"], const["wr_ac"]
    v2_ca, wr_ca = const["v2_ca"], const["wr_ca"]
    v2_aa, wr_aa = const["v2_aa"], const["wr_aa"]
    # singleton-pair channel constant (same for any singleton pair by symmetry)
    assert abs(v2_ac - 1.1120294319098811) < 1e-10, (v2_ac, wr_ac)
    assert abs(v2_ca - 1.1120294319098811) < 1e-10, (v2_ca, wr_ca)
    assert abs(v2_aa - 1.1120294319098811) < 1e-10, (v2_aa, wr_aa)
    print(f"V2(AC)={v2_ac} worst_r={wr_ac}")
    print(f"V2(CA)={v2_ca} worst_r={wr_ca}")
    print(f"V2(AA)={v2_aa} worst_r={wr_aa}")
    ok("A constants/channel")

    # [B] r=16 structure and exact formulas
    checked = 0
    # small/medium w: direct V_Q and direct joint checks (O(h*m))
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        m = const["m"]
        t = w - 16
        if t < 1 or h <= m:
            continue
        s = clumped_r16(w)
        assert len(s) == h
        cnt = pair_counts_word(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == 16
        assert cnt["CA"] == 16
        assert cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"] == h

        ac_pos, ca_pos = ac_ca_positions(s)
        assert len(ac_pos) == 16
        assert len(ca_pos) == 16
        # positions
        a0 = w - 16
        P = [2 * w - 30 + 2 * j for j in range(15)]
        Q = [2 * w - 31 + 2 * j for j in range(16)]
        assert ac_pos == sorted([a0] + P)
        assert ca_pos == sorted(Q)

        # distance multiset checks (explicit)
        ac_block_d = multiset_distances(h, P)
        ca_d = multiset_distances(h, Q)
        cross_block = multiset_cross(h, P, Q)
        cross_a0_ca = multiset_cross(h, [a0], Q)
        cross_a0_acblock = multiset_cross(h, [a0], P)

        # expected AC block distances: 2*k with multiplicity 15-k, k=1..14
        exp_ac_block = {}
        for k in range(1, 15):
            d = min(2 * k, h - 2 * k)
            exp_ac_block[d] = exp_ac_block.get(d, 0) + (15 - k)
        assert ac_block_d == exp_ac_block, (w, ac_block_d, exp_ac_block)

        # expected CA distances: 2*k with multiplicity 16-k, k=1..15
        exp_ca = {}
        for k in range(1, 16):
            d = min(2 * k, h - 2 * k)
            exp_ca[d] = exp_ca.get(d, 0) + (16 - k)
        assert ca_d == exp_ca, (w, ca_d, exp_ca)

        # expected a0-to-AC-block
        exp_a0_ac = {}
        for val in [w - 14, w - 12, w - 10, w - 8, w - 6, w - 4, w - 2]:
            d = min(val, h - val)
            exp_a0_ac[d] = exp_a0_ac.get(d, 0) + 2
        d_w = min(w, h - w)
        exp_a0_ac[d_w] = exp_a0_ac.get(d_w, 0) + 1
        assert cross_a0_acblock == exp_a0_ac, (w, cross_a0_acblock, exp_a0_ac)

        # expected a0-to-CA
        exp_a0_ca = {}
        for val in [w - 15, w - 13, w - 11, w - 9, w - 7, w - 5, w - 3, w - 1]:
            d = min(val, h - val)
            exp_a0_ca[d] = exp_a0_ca.get(d, 0) + 2
        assert cross_a0_ca == exp_a0_ca, (w, cross_a0_ca, exp_a0_ca)

        # expected cross block: 1*30,3*28,...,29*2
        exp_cross_block = {}
        for k in range(1, 16):  # k=1..15 gives odd 2k-1
            odd = 2 * k - 1
            mult = 2 * (16 - k)
            d = min(odd, h - odd)
            exp_cross_block[d] = exp_cross_block.get(d, 0) + mult
        assert cross_block == exp_cross_block, (w, cross_block, exp_cross_block)

        # exact formula components
        comp = exact_r16_components(h, m)
        # direct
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

        # decomposition identity: V_AC = V_{AA+CC}/4 - E[D*d]/(2m) + E[d^2]/(4m^2)
        decomp = V_aacc / 4 - dj["edd"] / (2 * m) + dj["ed2"] / (4 * m * m)
        assert abs(decomp - V_ac) < tol, (w, decomp, V_ac)

        # CS bound should hold (telescoping |d|<=1)
        B_cs = (math.sqrt(max(V_aacc, 0.0)) / 2 + 1 / (2 * m)) ** 2
        assert V_ac <= B_cs + 1e-12
        assert V_ca <= B_cs + 1e-12
        checked += 1

    # large w: formula-only checks (no O(h*m) direct pass)
    for w in [2000, 5000, 1066548]:
        h = 2 * w
        m = const["m"]
        comp = exact_r16_components(h, m)
        # internal consistency
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12
        assert abs(comp["v_aacc_decomp"] - comp["v_aacc"]) < 1e-9
        # decomposition identity
        decomp = comp["v_aacc"] / 4 - comp["edd"] / (2 * m) + comp["ed2"] / (4 * m * m)
        assert abs(decomp - comp["v_ac"]) < 1e-12
        # CS bound holds (using exact V_aacc)
        B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
        assert comp["v_ac"] <= B_cs + 1e-12
        assert comp["v_ca"] <= B_cs + 1e-12
        # non-negative
        assert comp["v_ac"] >= -1e-12
        assert comp["v_ca"] >= -1e-12
        assert comp["v_aacc"] >= -1e-12
        assert comp["ed2"] >= -1e-12
        checked += 1
    assert checked >= 8
    ok(f"B r=16 structure+exact formulas+decomposition+CS validity ({checked} instances)")

    # [C] comparison / certificate boundary
    L = const["L"]
    m = const["m"]
    p = const["p"]
    c_B = const["c_B"]
    ln8192 = const["ln8192"]
    rho = const["rho"]
    R = const["R"]

    # boundary31 class-level singleton-AC route-D Bernstein bound (explicit V_AC control)
    # D_D = c_B*h^4/(L*ln8192) - 9*h^3/(2*m)
    # A_AC = 27*rho^2*h^4/(2*m) + 9*h^4/(8*m^2)
    # B_AC = (R^2+1)*h^2 + 9*h^4/(2*m*sqrt(h*m))
    # certified iff D_D*t^2 - B_AC*t - A_AC >= 0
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
        a = A_AC(h)
        b = B_AC(h)
        root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
        return math.ceil(root)

    def ac_class_certified(h: int, t: int) -> bool:
        d = D_D(h)
        if d <= 0:
            return False
        return d * t * t - B_AC(h) * t - A_AC(h) >= 0

    def exact_certified(h: int, pair: str) -> bool:
        w = h // 2
        t = w - 16
        comp = exact_r16_components(h, m)
        V = comp["v_ac"] if pair == "AC" else comp["v_ca"]
        eps = 2 * t / (3 * h * h)
        return n_needed(const, h, V, eps) <= budget(const, h)

    # comparison point analogous to boundary31/52/53: h=2,133,096 (just above H_D), L=1000,m=998
    h_cmp = 2_133_096
    w_cmp = h_cmp // 2
    t_cmp = w_cmp - 16
    assert t_cmp == 1_066_532
    t_star = t_star_ac_class(h_cmp)
    print(f"t_star_AC_CS (class-level boundary31, h={h_cmp}) = {t_star}")
    assert t_star > t_cmp, (t_star, t_cmp)
    assert t_star > w_cmp - 1  # empty on the whole BAL-AC range at this h
    assert not ac_class_certified(h_cmp, t_cmp)
    assert ac_class_certified(h_cmp, t_star)
    assert not ac_class_certified(h_cmp, t_star - 1)

    comp_cmp = exact_r16_components(h_cmp, m)
    eps_cmp = 2 * t_cmp / (3 * h_cmp * h_cmp)
    N_ac = n_needed(const, h_cmp, comp_cmp["v_ac"], eps_cmp)
    N_ca = n_needed(const, h_cmp, comp_cmp["v_ca"], eps_cmp)
    B = budget(const, h_cmp)
    ratio_ac = N_ac / B
    ratio_ca = N_ca / B
    print(f"comparison h={h_cmp} t={t_cmp} (r=16)")
    print(f"  V_AC={comp_cmp['v_ac']:.16e} V_CA={comp_cmp['v_ca']:.16e} V_AACC={comp_cmp['v_aacc']:.16e}")
    B_cs_actual = (math.sqrt(max(comp_cmp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
    print(f"  B_CS_ac={B_cs_actual:.16e}")
    print(f"  ratio_ac={ratio_ac:.16e} ratio_ca={ratio_ca:.16e}")
    assert ratio_ac < 1.0e-4, ratio_ac
    assert ratio_ca < 1.0e-4, ratio_ca

    # CS slack ratios
    slack_ac = B_cs_actual / comp_cmp["v_ac"]
    slack_ca = B_cs_actual / comp_cmp["v_ca"]
    print(f"  CS slack AC={slack_ac:.12f} CA={slack_ca:.12f}")
    assert slack_ac > 5.0
    assert slack_ca > 5.0

    # small-h boundary for L=1000, m=998, h>m
    def scan_boundary(pair: str):
        first_pass = None
        last_fail = None
        for h in range(m + 2, 20000, 2):
            t = h // 2 - 16
            if t < 1:
                continue
            okp = exact_certified(h, pair)
            if not okp:
                last_fail = h
            elif first_pass is None:
                first_pass = h
                break
        return last_fail, first_pass

    ac_fail, ac_pass = scan_boundary("AC")
    ca_fail, ca_pass = scan_boundary("CA")
    print(f"small-h AC: fail={ac_fail} pass={ac_pass}")
    print(f"small-h CA: fail={ca_fail} pass={ca_pass}")
    assert ac_pass is not None and ac_fail is not None
    assert ca_pass is not None and ca_fail is not None
    assert ac_fail + 2 == ac_pass
    assert ca_fail + 2 == ca_pass
    # verify explicitly
    assert not exact_certified(ac_fail, "AC")
    assert exact_certified(ac_pass, "AC")
    assert not exact_certified(ca_fail, "CA")
    assert exact_certified(ca_pass, "CA")

    # sampled larger h
    for h in [ac_pass, ac_pass + 2, ac_pass + 100, 6000, 10000, 50000, 100000, 1_000_000, 10_000_000]:
        if h <= m or h // 2 - 16 < 1:
            continue
        assert exact_certified(h, "AC")
    for h in [ca_pass, ca_pass + 2, ca_pass + 100, 6000, 10000, 50000, 100000, 1_000_000, 10_000_000]:
        if h <= m or h // 2 - 16 < 1:
            continue
        assert exact_certified(h, "CA")
    ok("C comparison/certificate/boundary")

    # [D] exact AC decomposition identity on sampled A/C-only words
    import random
    rng = random.Random(50654)
    for h in [40, 100, 200, 500]:
        for _ in range(5):
            # random A/C word
            s = "".join(rng.choice("AC") for _ in range(h))
            # ensure both AC and CA exist sometimes; not required
            dj = direct_joint_components(s, m if m < h else h - 2)
            mm = m if m < h else h - 2
            V_ac = V_Q(s, mm, {"AC"})
            V_ca = V_Q(s, mm, {"CA"})
            V_aacc = V_Q(s, mm, {"AA", "CC"})
            decomp = V_aacc / 4 - dj["edd"] / (2 * mm) + dj["ed2"] / (4 * mm * mm)
            assert abs(decomp - V_ac) < 1e-9, (h, decomp, V_ac)
            # also check CA decomposition with d_C = -d
            decomp_ca = V_aacc / 4 - (-dj["edd"]) / (2 * mm) + dj["ed2"] / (4 * mm * mm)
            assert abs(decomp_ca - V_ca) < 1e-9, (h, decomp_ca, V_ca)
    # also check r=16 formula agreement via direct on a few sizes
    for w in [30, 50, 100, 300]:
        h = 2 * w
        mm = 50
        s = clumped_r16(w)
        comp = exact_r16_components(h, mm)
        V_ac = V_Q(s, mm, {"AC"})
        V_ca = V_Q(s, mm, {"CA"})
        V_aacc = V_Q(s, mm, {"AA", "CC"})
        dj = direct_joint_components(s, mm)
        assert abs(comp["v_ac"] - V_ac) < 1e-9
        assert abs(comp["v_ca"] - V_ca) < 1e-9
        assert abs(comp["v_aacc"] - V_aacc) < 1e-9
        assert abs(comp["ed2"] - dj["ed2"]) < 1e-9
        assert abs(comp["edd"] - dj["edd"]) < 1e-9
    ok("D decomposition identity + formula agreement")

    # [L] local links
    base = os.path.dirname(__file__)
    for ref in [
        NOTE,
        "bal-pairmeter-boundary53-506.md",
        "bal-pairmeter-boundary52-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary53.py",
    ]:
        assert os.path.exists(os.path.join(base, ref)), ref
    # no closure claim marker is in note; we check when note exists
    note_path = os.path.join(base, NOTE)
    if os.path.exists(note_path):
        txt = open(note_path).read()
        for marker in [
            "No closure claim for milestone 2",
            "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
            "No bounded-r-family theorem",
            "No Lean proof",
        ]:
            assert marker in txt, marker
        ok("L local links + no-closure markers")
    else:
        ok("L local links (note not yet created)")

    if args.mutate:
        # break a key identity
        h = 2000
        mtest = 998
        comp = exact_r16_components(h, mtest)
        # mutate: wrong sign
        bad = comp["v_aacc"] / 4 + comp["edd"] / (2 * mtest) - comp["ed2"] / (4 * mtest * mtest)
        assert abs(bad - comp["v_ac"]) > 1e-6
        print("[mutate] forced failure would be detected")
        raise SystemExit(1)

    print("ALL OK")


if __name__ == "__main__":
    main()
