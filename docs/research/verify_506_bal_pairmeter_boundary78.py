#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary78-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary78-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K_CH if out == x else Q0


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
    v2_comb, wr_comb = v2_for_set(["AC", "CA"])
    v2_aacc, wr_aacc = v2_for_set(["AA", "CC"])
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
        "v2_comb": v2_comb,
        "wr_comb": wr_comb,
        "v2_aacc": v2_aacc,
        "wr_aacc": wr_aacc,
    }


def f_overlap(h: int, m: int, d: int) -> int:
    d0 = min(d % h, (-d) % h)
    return max(0, m - d0) + max(0, m - (h - d0))


def S_max_sum(h: int, m: int, r: int) -> int:
    return sum((r - k) * f_overlap(h, m, 2 * k) for k in range(1, r))


def V_max(h: int, m: int, r: int) -> float:
    S = S_max_sum(h, m, r)
    return r / (h * m) + 2 * S / (h * m * m) - r * r / (h * h)


def S_union_sum(h: int, m: int, r: int) -> int:
    n = 2 * r
    return sum((n - k) * f_overlap(h, m, k) for k in range(1, n))


def V_union(h: int, m: int, r: int) -> float:
    n = 2 * r
    S = S_union_sum(h, m, r)
    return n / (h * m) + 2 * S / (h * m * m) - n * n / (h * h)


def T_word(w: int, r: int) -> str:
    assert 2 <= r <= w - 1
    t = w - r
    return "A" + "C" * (t + 1) + "A" * (t + 1) + "C" + ("AC") * (r - 2)


def S_word(w: int, r: int) -> str:
    assert 1 <= r <= w - 1
    t = w - r
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (r - 1)


def pair_counts_word(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def window_counts_for_word(s: str, m: int) -> tuple[list[int], list[int], list[int]]:
    h = len(s)
    ss = s + s
    pref_ac = [0] * (2 * h)
    pref_ca = [0] * (2 * h)
    pref_aacc = [0] * (2 * h)
    for i in range(2 * h - 1):
        q = ss[i] + ss[i + 1]
        pref_ac[i + 1] = pref_ac[i] + (1 if q == "AC" else 0)
        pref_ca[i + 1] = pref_ca[i] + (1 if q == "CA" else 0)
        pref_aacc[i + 1] = pref_aacc[i] + (1 if q in {"AA", "CC"} else 0)
    ac = [pref_ac[st + m] - pref_ac[st] for st in range(h)]
    ca = [pref_ca[st + m] - pref_ca[st] for st in range(h)]
    aacc = [pref_aacc[st + m] - pref_aacc[st] for st in range(h)]
    return ac, ca, aacc


def variance_from_counts(counts: list[int], m: int) -> float:
    h = len(counts)
    mean = sum(counts) / (h * m)
    return sum((c / m - mean) ** 2 for c in counts) / h


def positions_from_gaps(gaps: tuple[int, ...]) -> list[int]:
    pos = [0]
    s = 0
    for g in gaps[:-1]:
        s += g
        pos.append(s)
    return pos


def V_from_positions(h: int, m: int, positions: list[int]) -> float:
    r = len(positions)
    S = 0
    for i in range(r):
        for j in range(i + 1, r):
            d = min((positions[j] - positions[i]) % h, (positions[i] - positions[j]) % h)
            S += f_overlap(h, m, d)
    return r / (h * m) + 2 * S / (h * m * m) - r * r / (h * h)


def gap_vectors(h: int, r: int):
    if r == 1:
        if h >= 2:
            yield (h,)
        return
    max_first = h - 2 * (r - 1)
    for g in range(2, max_first + 1):
        for rest in gap_vectors(h - g, r - 1):
            yield (g,) + rest


def budget(h: int, L: int, c_B: float) -> float:
    return c_B * h**4 / L


def N_singleton(h: int, L: int, m: int, r: int, V: float, c: dict) -> float:
    t = h // 2 - r
    eps = 2 * t / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["rho"] ** 2 / m + V) / (eps * eps) + 2 * (c["R"] ** 2 + 1) / (3 * eps))


def N_comb(h: int, L: int, m: int, r: int, V: float, c: dict) -> float:
    t = h // 2 - r
    eps = 4 * t / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["v2_comb"] / m + V) / (eps * eps) + 2 * (2 * c["R"] ** 2 + 1) / (3 * eps))


def check_A(c: dict) -> None:
    rho = c["rho"]
    assert abs(c["v2_ac"] - rho * rho) < 1e-12
    assert abs(c["v2_ca"] - rho * rho) < 1e-12
    assert abs(c["v2_comb"] - c["v2_aacc"]) < 1e-12
    assert abs(c["v2_comb"] - 1.1130441254945858) < 1e-10
    assert c["L"] == 1000 and c["p"] == 2 and c["m"] == 998
    print("A OK")


def check_B(c: dict) -> None:
    # small exhaustive check: V_max is attained by clustered gap vector and is an upper bound
    for h in [20, 24, 28, 32]:
        w = h // 2
        for m in [6, 8, 10, h - 2]:
            if m <= 0 or m >= h:
                continue
            for r in range(1, min(w, 7) + 1):
                vmax = V_max(h, m, r)
                # enumerate all r-gap vectors summing to h with gaps>=2
                best = -1.0
                for gv in gap_vectors(h, r):
                    pos = positions_from_gaps(gv)
                    V = V_from_positions(h, m, pos)
                    if V > best:
                        best = V
                assert abs(best - vmax) < 1e-10, (h, m, r, best, vmax)
                # clustered witness
                gstar = (2,) * (r - 1) + (h - 2 * (r - 1),)
                Vstar = V_from_positions(h, m, positions_from_gaps(gstar))
                assert abs(Vstar - vmax) < 1e-10
                # word witnesses T/S when defined
                if 2 <= r <= w - 1:
                    sw = S_word(w, r)
                    tw = T_word(w, r)
                    ac_s, ca_s, aacc_s = window_counts_for_word(sw, m)
                    ac_t, ca_t, aacc_t = window_counts_for_word(tw, m)
                    assert abs(variance_from_counts(ca_s, m) - vmax) < 1e-10
                    assert abs(variance_from_counts(ac_t, m) - vmax) < 1e-10
                    # both <= vmax
                    assert variance_from_counts(ac_s, m) <= vmax + 1e-10
                    assert variance_from_counts(ca_t, m) <= vmax + 1e-10
    # V_union small check: unrestricted 2r-point transition sets and balanced words
    for h in [20, 24, 28]:
        w = h // 2
        for m in [6, 8, 10]:
            for r in range(1, min(w, 6) + 1):
                vu = V_union(h, m, r)
                # cluster of 2r consecutive positions
                n = 2 * r
                pos = list(range(n))
                Vcluster = V_from_positions(h, m, pos)
                assert abs(Vcluster - vu) < 1e-10
                # balanced word gives V_trans <= V_union
                if 2 <= r <= w - 1:
                    sw = S_word(w, r)
                    ac, ca, aacc = window_counts_for_word(sw, m)
                    # V_trans = V_{AA+CC}
                    Vtrans = variance_from_counts(aacc, m)
                    # also direct from transition positions
                    trans = []
                    for i in range(h):
                        q = sw[i] + sw[(i + 1) % h]
                        if q in ("AC", "CA"):
                            trans.append(i)
                    Vtrans2 = V_from_positions(h, m, trans)
                    assert abs(Vtrans - Vtrans2) < 1e-10
                    assert Vtrans <= vu + 1e-10
    print("B OK")


def check_C(c: dict) -> None:
    L = c["L"]
    m = c["m"]
    h = 2_133_096
    w = h // 2
    B = budget(h, L, c["c_B"])

    # O(1) per-r formulas using m=998 collapse
    m2 = (m - 1) // 2
    A = [0] * (m2 + 2)
    Bsum = [0] * (m2 + 2)
    for k in range(1, m2 + 1):
        ak = m - 2 * k
        A[k] = A[k - 1] + ak
        Bsum[k] = Bsum[k - 1] + k * ak

    def smax(r: int) -> int:
        K = r - 1 if r - 1 < m2 else m2
        if K <= 0:
            return 0
        return r * A[K] - Bsum[K]

    def vmax(r: int) -> float:
        S = smax(r)
        return r / (h * m) + 2 * S / (h * m * m) - r * r / (h * h)

    m1 = m - 1
    Au = [0] * (m1 + 2)
    Bu = [0] * (m1 + 2)
    for k in range(1, m1 + 1):
        ak = m - k
        Au[k] = Au[k - 1] + ak
        Bu[k] = Bu[k - 1] + k * ak

    def sunion(r: int) -> int:
        n = 2 * r
        K = n - 1 if n - 1 < m1 else m1
        if K <= 0:
            return 0
        return n * Au[K] - Bu[K]

    def vunion(r: int) -> float:
        n = 2 * r
        S = sunion(r)
        return n / (h * m) + 2 * S / (h * m * m) - n * n / (h * h)

    # cross-check formula against direct sums at sampled r
    for r in [1, 2, 3, 10, 33, 499, 500, 1000, 500000, 1063635, 1063636]:
        assert smax(r) == S_max_sum(h, m, r)
        assert abs(vmax(r) - V_max(h, m, r)) < 1e-15
        assert sunion(r) == S_union_sum(h, m, r)
        assert abs(vunion(r) - V_union(h, m, r)) < 1e-15

    # singleton full scan
    last_pass = None
    first_fail = None
    max_ratio_pass = -1.0
    max_ratio_pass_r = None
    for r in range(1, w):
        V = vmax(r)
        ratio = N_singleton(h, L, m, r, V, c) / B
        if ratio <= 1.0:
            last_pass = r
            if ratio > max_ratio_pass:
                max_ratio_pass = ratio
                max_ratio_pass_r = r
        else:
            if first_fail is None:
                first_fail = r
    assert last_pass == 1_063_635
    assert first_fail == 1_063_636
    assert max_ratio_pass_r == 1_063_635
    assert abs(max_ratio_pass - 0.9996746294715355) < 1e-12
    # explicit boundary numbers
    r = 1_063_635
    V = vmax(r)
    ratio = N_singleton(h, L, m, r, V, c) / B
    assert abs(V - 0.0006419568619075167) < 1e-15
    assert abs(ratio - 0.9996746294715355) < 1e-12
    r = 1_063_636
    V = vmax(r)
    ratio = N_singleton(h, L, m, r, V, c) / B
    assert abs(V - 0.0006417237410224763) < 1e-15
    assert abs(ratio - 1.0003028123700946) < 1e-12

    # combined V_union full scan
    last_pass_c = None
    first_fail_c = None
    max_ratio_pass_c = -1.0
    max_ratio_pass_c_r = None
    for r in range(1, w):
        V = vunion(r)
        ratio = N_comb(h, L, m, r, V, c) / B
        if ratio <= 1.0:
            last_pass_c = r
            if ratio > max_ratio_pass_c:
                max_ratio_pass_c = ratio
                max_ratio_pass_c_r = r
        else:
            if first_fail_c is None:
                first_fail_c = r
    assert last_pass_c == 1_064_972
    assert first_fail_c == 1_064_973
    assert max_ratio_pass_c_r == 1_064_972
    assert abs(max_ratio_pass_c - 0.9996604516087018) < 1e-12
    r = 1_064_972
    V = vunion(r)
    ratio = N_comb(h, L, m, r, V, c) / B
    assert abs(V - 0.0013195262047168699) < 1e-15
    assert abs(ratio - 0.9996604516087018) < 1e-12
    r = 1_064_973
    V = vunion(r)
    ratio = N_comb(h, L, m, r, V, c) / B
    assert abs(V - 0.0013185913704583108) < 1e-15
    assert abs(ratio - 1.0007297000901698) < 1e-12

    # context points (boundary73/74 r=33 comparison)
    r = 33
    V = vmax(r)
    ratio = N_singleton(h, L, m, r, V, c) / B
    assert abs(V - 5.00043039405456e-07) < 1e-18
    assert abs(ratio - 6.257385728712161e-06) < 1e-18
    Vc = vunion(r)
    ratio_c = N_comb(h, L, m, r, Vc, c) / B
    assert abs(Vc - 2.0001410925435916e-06) < 1e-18
    assert abs(ratio_c - 1.5665810057759453e-06) < 1e-18

    # boundary31/32 parametric t_star values (context only)
    # t_star_AC = 64,492,651 > w-1 ; t_star_combD = 1,574,312 > w-1
    # We just confirm the arithmetic context numbers used in the note.
    t_star_ac = 64_492_651
    t_star_comb = 1_574_312
    assert t_star_ac > w - 1
    assert t_star_comb > w - 1
    assert w - 1 == 1_066_547
    # singleton certified t range from scan
    assert w - last_pass == 2_913
    assert w - first_fail == 2_912
    # combined V_union certified t range from scan
    assert w - last_pass_c == 1_576
    assert w - first_fail_c == 1_575

    print("C OK")


def check_D(c: dict) -> None:
    # decomposition identity: for A/C-only word, cnt_AC-cnt_CA = 1_{s==A}-1_{s+m==A}
    # and V_trans = V_{AA+CC}
    # check on sampled explicit words
    L = c["L"]
    m = c["m"]
    for w, r in [(20, 3), (30, 5), (50, 7), (2779, 34)]:
        for word_fn in [S_word, T_word]:
            if r < 2 and word_fn is T_word:
                continue
            if r > w - 1:
                continue
            s = word_fn(w, r)
            h = len(s)
            ac, ca, aacc = window_counts_for_word(s, m if m < h else h - 2)
            mm = m if m < h else h - 2
            ss = s + s
            for st in range(0, h, max(1, h // 17)):
                d = ac[st] - ca[st]
                expected = (1 if ss[st] == "A" else 0) - (1 if ss[st + mm] == "A" else 0)
                assert d == expected
            # V_trans identity
            trans = [ac[i] + ca[i] for i in range(h)]
            vtrans = variance_from_counts(trans, mm)
            vaacc = variance_from_counts(aacc, mm)
            assert abs(vtrans - vaacc) < 1e-10
            # also = m - aacc in counts
            for i in range(h):
                assert trans[i] + aacc[i] == mm
    print("D OK")


def check_L() -> None:
    required = [
        "bal-pairmeter-boundary73-506.md",
        "bal-pairmeter-boundary74-506.md",
        "bal-pairmeter-boundary30-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary78.py",
    ]
    base = __file__.rsplit("/", 1)[0]
    for name in required:
        with open(base + "/" + name, "r", encoding="utf-8") as f:
            text = f.read()
        assert len(text) > 50, name
    note = open(base + "/" + NOTE, "r", encoding="utf-8").read()
    for marker in ["No closure claim", "fail-closed", "BOUNDARY-78"]:
        assert marker in note
    print("L OK")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    c = constants()
    if args.mutate:
        c["rho"] = 1.0
    check_A(c)
    check_B(c)
    check_C(c)
    check_D(c)
    check_L()
    print("BOUNDARY-78 verifier: all checks passed")


if __name__ == "__main__":
    main()
