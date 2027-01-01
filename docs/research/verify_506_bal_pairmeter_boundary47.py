#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary47-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary47-506.md"


def ok(name: str) -> None:
    print(f"[ok] {name}")


def fail(name: str, msg: str) -> None:
    raise AssertionError(f"{name}: {msg}")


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


def clumped_r9(w: int) -> str:
    # r=f_AC=f_CA=9, t=w-9
    return clumped(w, w - 9)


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


def exact_r9_components(h: int, m: int) -> dict:
    w = h // 2
    assert h == 2 * w
    d8 = min(8, h - 8)
    d10 = min(10, h - 10)
    d12 = min(12, h - 12)
    d14 = min(14, h - 14)
    d16 = min(16, h - 16)
    d9 = min(9, h - 9)
    d11 = min(11, h - 11)
    d13 = min(13, h - 13)
    d15 = min(15, h - 15)
    # AC distances {2*7,4*6,6*5,d8*4,d10*3,d12*2,d14*1,w-7*2,w-5*2,w-3*2,w-1*2}
    v_ac = (
        9 / (h * m)
        + 2
        * (
            7 * f_overlap(h, m, 2)
            + 6 * f_overlap(h, m, 4)
            + 5 * f_overlap(h, m, 6)
            + 4 * f_overlap(h, m, d8)
            + 3 * f_overlap(h, m, d10)
            + 2 * f_overlap(h, m, d12)
            + 1 * f_overlap(h, m, d14)
            + 2 * f_overlap(h, m, w - 7)
            + 2 * f_overlap(h, m, w - 5)
            + 2 * f_overlap(h, m, w - 3)
            + 2 * f_overlap(h, m, w - 1)
        )
        / (h * m * m)
        - 81 / (h * h)
    )
    # CA distances {2*8,4*7,6*6,d8*5,d10*4,d12*3,d14*2,d16*1}
    v_ca = (
        9 / (h * m)
        + 2
        * (
            8 * f_overlap(h, m, 2)
            + 7 * f_overlap(h, m, 4)
            + 6 * f_overlap(h, m, 6)
            + 5 * f_overlap(h, m, d8)
            + 4 * f_overlap(h, m, d10)
            + 3 * f_overlap(h, m, d12)
            + 2 * f_overlap(h, m, d14)
            + 1 * f_overlap(h, m, d16)
        )
        / (h * m * m)
        - 81 / (h * h)
    )
    E_ac2 = 9 * m / h + 2 * (
        7 * f_overlap(h, m, 2)
        + 6 * f_overlap(h, m, 4)
        + 5 * f_overlap(h, m, 6)
        + 4 * f_overlap(h, m, d8)
        + 3 * f_overlap(h, m, d10)
        + 2 * f_overlap(h, m, d12)
        + 1 * f_overlap(h, m, d14)
        + 2 * f_overlap(h, m, w - 7)
        + 2 * f_overlap(h, m, w - 5)
        + 2 * f_overlap(h, m, w - 3)
        + 2 * f_overlap(h, m, w - 1)
    ) / h
    E_ca2 = 9 * m / h + 2 * (
        8 * f_overlap(h, m, 2)
        + 7 * f_overlap(h, m, 4)
        + 6 * f_overlap(h, m, 6)
        + 5 * f_overlap(h, m, d8)
        + 4 * f_overlap(h, m, d10)
        + 3 * f_overlap(h, m, d12)
        + 2 * f_overlap(h, m, d14)
        + 1 * f_overlap(h, m, d16)
    ) / h
    # cross distances {1*16,3*14,5*12,7*10,d9*8,d11*6,d13*4,d15*2,w-8*2,w-6*2,w-4*2,w-2*2,w*1}
    E_cross = (
        16 * f_overlap(h, m, 1)
        + 14 * f_overlap(h, m, 3)
        + 12 * f_overlap(h, m, 5)
        + 10 * f_overlap(h, m, 7)
        + 8 * f_overlap(h, m, d9)
        + 6 * f_overlap(h, m, d11)
        + 4 * f_overlap(h, m, d13)
        + 2 * f_overlap(h, m, d15)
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
        + f_overlap(h, m, d8)
        + f_overlap(h, m, d10)
        + f_overlap(h, m, d12)
        + f_overlap(h, m, d14)
        + f_overlap(h, m, d16)
        - 2 * f_overlap(h, m, w - 7)
        - 2 * f_overlap(h, m, w - 5)
        - 2 * f_overlap(h, m, w - 3)
        - 2 * f_overlap(h, m, w - 1)
    ) / (h * m)
    # V_{AA+CC} from AC decomposition identity
    v_aacc = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    # also direct: Var((I_ac+I_ca)/m)
    v_aacc_direct = v_ac + v_ca + 2 * (E_cross / (m * m) - 81 / (h * h))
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
        "d8": d8,
        "d10": d10,
        "d12": d12,
        "d14": d14,
        "d16": d16,
        "d9": d9,
        "d11": d11,
        "d13": d13,
        "d15": d15,
    }


def D_D(h: int, L: int, m: int, c_B: float, ln8192: float) -> float:
    return c_B * h**4 / (L * ln8192) - 9 * h**3 / (2 * m)


def t_star_cs_ac(h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float):
    # Class-level boundary31/32 CS t_star (uses generic V_{AA+CC} <= t/(h*m)).
    D = D_D(h, L, m, c_B, ln8192)
    if D <= 0:
        return None, D
    A = 27 * rho * rho * h**4 / (2 * m) + 9 * h**4 / (8 * m * m)
    B = (R * R + 1) * h**2 + 9 * h**4 / (2 * m * math.sqrt(h * m))
    disc = B * B + 4 * A * D
    return math.ceil((B + math.sqrt(disc)) / (2 * D)), D


def exact_r9_certified(
    h: int, L: int, m: int, rho: float, R: float, c_B: float, ln8192: float, pair: str = "AC"
):
    w = h // 2
    if h != 2 * w or w < 10 or m >= h:
        return False, float("inf"), c_B * h**4 / L, w - 9
    t = w - 9
    eps = 2 * t / (3 * h * h)
    comp = exact_r9_components(h, m)
    v_pair = comp["v_ac"] if pair == "AC" else comp["v_ca"]
    var_exact = 3 * rho * rho / m + v_pair
    Bcoef = R * R + 1
    N_needed = ln8192 * (2 * var_exact / (eps * eps) + 2 * Bcoef / (3 * eps))
    budget = c_B * h**4 / L
    return N_needed <= budget, N_needed, budget, t


def check_A(C: dict, mutate: bool) -> None:
    name = "A constants/V2"
    rho = C["rho"]
    R = C["R"]
    if abs(rho - 3307 / 3136) > 1e-15:
        fail(name, "rho")
    if abs(R - 59 / 56) > 1e-15:
        fail(name, "R")
    if abs(C["v2_ac"] - rho * rho) > 1e-12:
        fail(name, f"v2_ac={C['v2_ac']}")
    if abs(C["v2_ca"] - rho * rho) > 1e-12:
        fail(name, f"v2_ca={C['v2_ca']}")
    if C["wr_ac"] != ("A", "C"):
        fail(name, f"wr_ac={C['wr_ac']}")
    if C["wr_ca"] != ("C", "A"):
        fail(name, f"wr_ca={C['wr_ca']}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def positions(s: str, pair: str) -> list[int]:
    h = len(s)
    return [i for i in range(h) if s[i] + s[(i + 1) % h] == pair]


def dists(pos: list[int], h: int) -> list[int]:
    out = []
    for i in range(len(pos)):
        for j in range(i + 1, len(pos)):
            d = (pos[j] - pos[i]) % h
            out.append(min(d, h - d))
    return sorted(out)


def cross_dists(a: list[int], b: list[int], h: int) -> list[int]:
    out = []
    for i in a:
        for j in b:
            d = (j - i) % h
            out.append(min(d, h - d))
    return sorted(out)


def check_B(C: dict, mutate: bool) -> None:
    name = "B r9-clumped-exact-structure"
    # r=9 clumped subclass: S=A^{w-8} C^{w-8} (AC)^8, h=2w, t=w-9, f_AC=f_CA=9.
    for w in [10, 11, 12, 20, 50]:
        s = clumped_r9(w)
        h = 2 * w
        t = w - 9
        cnt = pair_counts_word(s)
        if cnt != {"AA": t, "CC": t, "AC": 9, "CA": 9}:
            fail(name, f"counts w={w}: {cnt}")
        ac_pos = positions(s, "AC")
        ca_pos = positions(s, "CA")
        expected_ac = [t, h - 16, h - 14, h - 12, h - 10, h - 8, h - 6, h - 4, h - 2]
        expected_ca = [h - 17, h - 15, h - 13, h - 11, h - 9, h - 7, h - 5, h - 3, h - 1]
        if ac_pos != expected_ac:
            fail(name, f"AC positions w={w}: {ac_pos} != {expected_ac}")
        if ca_pos != expected_ca:
            fail(name, f"CA positions w={w}: {ca_pos} != {expected_ca}")
        ac_d = dists(ac_pos, h)
        ca_d = dists(ca_pos, h)
        cr_d = cross_dists(ac_pos, ca_pos, h)
        expected_ac_d = sorted(
            [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6,
             min(8, h - 8), min(8, h - 8), min(8, h - 8), min(8, h - 8),
             min(10, h - 10), min(10, h - 10), min(10, h - 10),
             min(12, h - 12), min(12, h - 12),
             min(14, h - 14),
             w - 7, w - 7, w - 5, w - 5, w - 3, w - 3, w - 1, w - 1]
        )
        expected_ca_d = sorted(
            [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6,
             min(8, h - 8), min(8, h - 8), min(8, h - 8), min(8, h - 8), min(8, h - 8),
             min(10, h - 10), min(10, h - 10), min(10, h - 10), min(10, h - 10),
             min(12, h - 12), min(12, h - 12), min(12, h - 12),
             min(14, h - 14), min(14, h - 14),
             min(16, h - 16)]
        )
        expected_cr_d = sorted(
            [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
             3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
             5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
             7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
             min(9, h - 9), min(9, h - 9), min(9, h - 9), min(9, h - 9), min(9, h - 9), min(9, h - 9), min(9, h - 9), min(9, h - 9),
             min(11, h - 11), min(11, h - 11), min(11, h - 11), min(11, h - 11), min(11, h - 11), min(11, h - 11),
             min(13, h - 13), min(13, h - 13), min(13, h - 13), min(13, h - 13),
             min(15, h - 15), min(15, h - 15),
             w - 8, w - 8, w - 6, w - 6, w - 4, w - 4, w - 2, w - 2, w]
        )
        if ac_d != expected_ac_d:
            fail(name, f"AC dists w={w}: {ac_d} != {expected_ac_d}")
        if ca_d != expected_ca_d:
            fail(name, f"CA dists w={w}: {ca_d} != {expected_ca_d}")
        if cr_d != expected_cr_d:
            fail(name, f"cross dists w={w}: {cr_d} != {expected_cr_d}")

        # direct formula agreement for sampled m
        for m in [2, 3, 5, 7, 11, 50, 99, 100, 500, 997, h - 1]:
            if m <= 0 or m >= h:
                continue
            comp = exact_r9_components(h, m)
            # direct V
            v_ac_direct = V_Q(s, m, {"AC"})
            v_ca_direct = V_Q(s, m, {"CA"})
            v_aacc_direct = V_Q(s, m, {"AA", "CC"})
            if abs(comp["v_ac"] - v_ac_direct) > 1e-10:
                fail(name, f"v_ac mismatch w={w} m={m}: {comp['v_ac']} vs {v_ac_direct}")
            if abs(comp["v_ca"] - v_ca_direct) > 1e-10:
                fail(name, f"v_ca mismatch w={w} m={m}: {comp['v_ca']} vs {v_ca_direct}")
            if abs(comp["v_aacc_direct"] - v_aacc_direct) > 1e-10:
                fail(name, f"v_aacc_direct mismatch w={w} m={m}")
            if abs(comp["v_aacc"] - v_aacc_direct) > 1e-10:
                fail(name, f"v_aacc decomp mismatch w={w} m={m}: {comp['v_aacc']} vs {v_aacc_direct}")
            if abs(comp["edd"] - comp["edd_formula"]) > 1e-12:
                fail(name, f"edd formula mismatch w={w} m={m}")
            # CS bound holds (and is not used as the certificate)
            B_cs = (math.sqrt(v_aacc_direct) / 2 + 1 / (2 * m)) ** 2
            if v_ac_direct > B_cs + 1e-12:
                fail(name, f"CS bound violated w={w} m={m}")
            if v_ca_direct > B_cs + 1e-12:
                fail(name, f"CS bound violated (CA) w={w} m={m}")
            # E[d^2] non-negative
            if comp["ed2"] < -1e-12:
                fail(name, f"ed2 negative w={w} m={m}")

    if mutate:
        fail(name, "mutated")
    ok(name)


def check_C(C: dict, mutate: bool) -> None:
    name = "C class-level-CS-empty-vs-exact-certified-and-small-h"
    rho = C["rho"]
    R = C["R"]
    c_B = C["c_B"]
    ln8192 = C["ln8192"]
    L = C["L"]
    m = C["m"]

    # Concrete comparison point: just above H_D (same point as boundary31/39-46).
    h = 2_133_096
    w = h // 2
    t = w - 9
    t_star, D = t_star_cs_ac(h, L, m, rho, R, c_B, ln8192)
    if t_star != 64_492_651:
        fail(name, f"t_star_cs mismatch: {t_star}")
    if t_star <= t:
        fail(name, f"class-level CS unexpectedly non-empty: t_star={t_star} t={t}")
    if D <= 0:
        fail(name, "D_D not positive at comparison point")

    comp = exact_r9_components(h, m)
    v_aacc = comp["v_aacc"]
    B_cs = (math.sqrt(v_aacc) / 2 + 1 / (2 * m)) ** 2
    # slack ratios
    ratio_cs_ac = B_cs / comp["v_ac"]
    ratio_cs_ca = B_cs / comp["v_ca"]
    if not (15.45 < ratio_cs_ac < 15.46):
        fail(name, f"CS slack AC unexpected: {ratio_cs_ac}")
    if not (12.41 < ratio_cs_ca < 12.42):
        fail(name, f"CS slack CA unexpected: {ratio_cs_ca}")

    for pair, expected_ratio_lo, expected_ratio_hi in [("AC", 6.25622e-6, 6.25623e-6), ("CA", 6.25623e-6, 6.25624e-6)]:
        cert, N_needed, budget, t_out = exact_r9_certified(h, L, m, rho, R, c_B, ln8192, pair)
        if t_out != t:
            fail(name, f"t mismatch {pair}")
        if not cert:
            fail(name, f"exact r9 {pair} not certified at comparison point")
        ratio = N_needed / budget
        if not (expected_ratio_lo < ratio < expected_ratio_hi):
            fail(name, f"ratio out of expected range {pair}: {ratio}")

    # Small-h boundary (over even h > m so fixed-L window is meaningful).
    # AC: 5394 fail, 5396 pass. CA: 5396 fail, 5398 pass.
    ok5394_ac, _, _, _ = exact_r9_certified(5394, L, m, rho, R, c_B, ln8192, "AC")
    ok5396_ac, _, _, _ = exact_r9_certified(5396, L, m, rho, R, c_B, ln8192, "AC")
    ok5396_ca, _, _, _ = exact_r9_certified(5396, L, m, rho, R, c_B, ln8192, "CA")
    ok5398_ca, _, _, _ = exact_r9_certified(5398, L, m, rho, R, c_B, ln8192, "CA")
    if ok5394_ac:
        fail(name, "AC unexpectedly certified at h=5394")
    if not ok5396_ac:
        fail(name, "AC unexpectedly not certified at h=5396")
    if ok5396_ca:
        fail(name, "CA unexpectedly certified at h=5396")
    if not ok5398_ca:
        fail(name, "CA unexpectedly not certified at h=5398")

    # sampled larger h certified for both
    for pair in ["AC", "CA"]:
        for hh in [6000, 10000, 50000, 100000, 10**6, 10**7]:
            cert_h, _, _, _ = exact_r9_certified(hh, L, m, rho, R, c_B, ln8192, pair)
            if not cert_h:
                fail(name, f"{pair} unexpectedly not certified at h={hh}")

    # h=10^7 explicit ratios
    for pair, lo, hi in [("AC", 2.846512e-7, 2.846513e-7), ("CA", 2.846513e-7, 2.846514e-7)]:
        cert, N_needed, budget, _ = exact_r9_certified(10**7, L, m, rho, R, c_B, ln8192, pair)
        ratio = N_needed / budget
        if not cert or not (lo < ratio < hi):
            fail(name, f"h=10^7 {pair} ratio unexpected: cert={cert} ratio={ratio}")

    if mutate:
        fail(name, "mutated")
    ok(name)


def check_D(C: dict, mutate: bool) -> None:
    name = "D exact-AC-decomposition-sampled-and-r9-formula-agreement"
    # General exact decomposition identity on sampled BAL P=AC words (A/C-only,
    # f_AC=f_CA, h=2w). This is algebraic (telescoping d in {-1,0,1}).
    rng_states = [
        "A" * 5 + "C" * 5 + ("AC") * 2,  # r=2
        "A" * 4 + "C" * 4 + ("AC") * 3,  # r=3
        "A" * 3 + "C" * 3 + ("AC") * 4,  # r=4
        "A" * 2 + "C" * 2 + ("AC") * 5,  # r=5
        "A" * 1 + "C" * 1 + ("AC") * 6,  # r=6
        "A" * 1 + "C" * 1 + ("AC") * 7,  # r=7 (short)
        "A" * 1 + "C" * 1 + ("AC") * 8,  # r=8 (short)
        "A" * 1 + "C" * 1 + ("AC") * 9,  # r=9 (short)
        "A" * 6 + "C" * 2 + "A" * 2 + "C" * 6 + ("AC") * 2,  # different structure
        "A" * 3 + "C" * 5 + "A" * 3 + "C" * 5,  # r=2 balanced blocks
    ]
    for s in rng_states:
        h = len(s)
        cnt = pair_counts_word(s)
        if cnt["AC"] != cnt["CA"]:
            fail(name, f"not balanced AC/CA: {cnt}")
        if cnt["AA"] + cnt["CC"] + cnt["AC"] + cnt["CA"] != h:
            fail(name, "count sum")
        if any(ch not in "AC" for ch in s):
            fail(name, "non A/C word in test")
        f_ac = cnt["AC"]
        f_aacc = cnt["AA"] + cnt["CC"]
        if f_aacc != h - 2 * f_ac:
            fail(name, "A/C-only count identity")
        for m in range(1, h):
            v_ac = V_Q(s, m, {"AC"})
            v_aacc = V_Q(s, m, {"AA", "CC"})
            # direct d, D
            ss_d2 = 0.0
            ss_dd = 0.0
            for st in range(h):
                Iac = cnt_Q_window(s, m, st, {"AC"})
                Ica = cnt_Q_window(s, m, st, {"CA"})
                Iaacc = cnt_Q_window(s, m, st, {"AA", "CC"})
                d = Iac - Ica
                D = Iaacc / m - f_aacc / h
                ss_d2 += d * d
                ss_dd += D * d
            ed2 = ss_d2 / h
            edd = ss_dd / h
            rhs = v_aacc / 4 - edd / (2 * m) + ed2 / (4 * m * m)
            if abs(v_ac - rhs) > 1e-10:
                fail(name, f"decomposition mismatch h={h} m={m}: {v_ac} vs {rhs}")
            # also CA decomposition (symmetric)
            v_ca = V_Q(s, m, {"CA"})
            v_ca_decomp = v_aacc / 4 + edd / (2 * m) + ed2 / (4 * m * m)
            if abs(v_ca_decomp - v_ca) > 1e-9:
                fail(name, f"CA decomp identity fail h={h} m={m}")

    # r=9 formula agreement against direct window computation
    for w in [10, 11, 12, 20, 50]:
        s = clumped_r9(w)
        h = 2 * w
        for m in [2, 3, 5, 11, 99, 997, h - 1]:
            if m <= 0 or m >= h:
                continue
            comp = exact_r9_components(h, m)
            if abs(comp["v_ac"] - V_Q(s, m, {"AC"})) > 1e-10:
                fail(name, f"r9 v_ac formula mismatch w={w} m={m}")
            if abs(comp["v_ca"] - V_Q(s, m, {"CA"})) > 1e-10:
                fail(name, f"r9 v_ca formula mismatch w={w} m={m}")
            if abs(comp["v_aacc_direct"] - V_Q(s, m, {"AA", "CC"})) > 1e-10:
                fail(name, f"r9 v_aacc formula mismatch w={w} m={m}")
            if abs(comp["v_aacc"] - comp["v_aacc_direct"]) > 1e-10:
                fail(name, f"r9 v_aacc identity mismatch w={w} m={m}")
            if abs(comp["edd"] - comp["edd_formula"]) > 1e-12:
                fail(name, f"r9 edd formula mismatch w={w} m={m}")

    if mutate:
        fail(name, "mutated")
    ok(name)


def check_L(C: dict, mutate: bool) -> None:
    name = "L local-links-and-no-closure"
    import os

    base = os.path.dirname(__file__)
    for fn in [
        "bal-pairmeter-boundary46-506.md",
        "bal-pairmeter-boundary45-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        NOTE,
    ]:
        if not os.path.exists(os.path.join(base, fn)):
            fail(name, f"missing local link target: {fn}")
    # no-closure marker: note must contain the explicit no-closure sentence
    with open(os.path.join(base, NOTE), "r", encoding="utf-8") as f:
        text = f.read()
    for marker in [
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2.",
        "No whole-BAL-class replacement of the boundary31/32 CS bound",
        "No bounded-r-family theorem",
        "No Lean proof.",
    ]:
        if marker not in text:
            fail(name, f"missing no-closure marker: {marker}")
    if mutate:
        fail(name, "mutated")
    ok(name)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    C = constants()
    check_A(C, args.mutate)
    check_B(C, args.mutate)
    check_C(C, args.mutate)
    check_D(C, args.mutate)
    check_L(C, args.mutate)
    print("verify_506_bal_pairmeter_boundary47: PASS")


if __name__ == "__main__":
    main()
