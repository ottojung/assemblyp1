#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary77_506.md (stdlib only)."""

from __future__ import annotations

import argparse
import itertools
import math

NOTE = "bal-pairmeter-boundary77_506.md"
R33 = 33

# ---------------------------------------------------------------------------
# Channel V2 finite evaluation (unchanged constants from boundary69-72)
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


# ---------------------------------------------------------------------------
# Circular overlap, windows, and word families S_{w,r}, T_{w,r}
# ---------------------------------------------------------------------------

def f_overlap(h: int, m: int, d: int) -> int:
    d0 = min(d % h, (-d) % h)
    return max(0, m - d0) + max(0, m - (h - d0))


def T_word(w: int, r: int) -> str:
    assert 2 <= r <= w - 1, (w, r)
    t = w - r
    return "A" + "C" * (t + 1) + "A" * (t + 1) + "C" + ("AC") * (r - 2)


def clumped_general(w: int, r: int) -> str:
    assert 1 <= r <= w - 1, (w, r)
    t = w - r
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (r - 1)


def word_from_gaps(gaps: tuple[int, ...]) -> str:
    """A/C word whose AC transitions have the given cyclic gaps (each >=2)."""
    assert all(g >= 2 for g in gaps), gaps
    h = sum(gaps)
    s = ["A"] * h
    p = 0
    for g in gaps:
        s[p] = "A"
        s[(p + 1) % h] = "C"
        p += g
    assert p == h
    return "".join(s)


def pair_counts_word(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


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


def window_counts_for_word(s: str, m: int) -> tuple[list[int], list[int], list[int]]:
    h = len(s)
    assert 1 <= m < h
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


def variance_from_counts(counts: list[int], m: int, r: int | None = None) -> float:
    h = len(counts)
    mean = sum(counts) / (h * m)
    if r is not None:
        assert abs(mean - r / h) < 1e-12, (mean, r / h)
    return sum((c / m - mean) ** 2 for c in counts) / h


def direct_joint_from_counts(s: str, m: int, ac: list[int], ca: list[int]) -> dict:
    h = len(s)
    r = pair_counts_word(s)["AC"]
    n = float(h)
    ac2 = sum(x * x for x in ac) / n
    ca2 = sum(y * y for y in ca) / n
    cross = sum(x * y for x, y in zip(ac, ca)) / n
    d2 = sum((x - y) ** 2 for x, y in zip(ac, ca)) / n
    dd = sum((r / h - (x + y) / m) * (x - y) for x, y in zip(ac, ca)) / n
    return {"E_ac2": ac2, "E_ca2": ca2, "E_cross": cross, "ed2": d2, "edd": dd}


# ---------------------------------------------------------------------------
# Worst-case-over-placements formulas and boundary72 component formulas
# ---------------------------------------------------------------------------

def S_max_sum(h: int, m: int, r: int) -> int:
    return sum((r - k) * f_overlap(h, m, 2 * k) for k in range(1, r))


def V_max(h: int, m: int, r: int) -> float:
    assert h % 2 == 0
    w = h // 2
    assert 1 <= r <= w, (h, r)
    assert 1 <= m < h, (m, h)
    S = S_max_sum(h, m, r)
    return r / (h * m) + 2 * S / (h * m * m) - r * r / (h * h)


def S_from_gaps(gaps: tuple[int, ...], m: int) -> int:
    r = len(gaps)
    total = 0
    for k in range(1, r):
        for i in range(r):
            arc = sum(gaps[(i + t) % r] for t in range(k))
            if arc < m:
                total += m - arc
    return total


def gap_vectors(h: int, r: int):
    if r == 1:
        if h >= 2:
            yield (h,)
        return
    max_first = h - 2 * (r - 1)
    for g in range(2, max_first + 1):
        for rest in gap_vectors(h - g, r - 1):
            yield (g,) + rest


def exact_T_components(h: int, m: int, r: int) -> dict:
    assert h % 2 == 0
    w = h // 2
    assert 2 <= r <= w - 1, (h, r)
    assert 1 <= m < h, (m, h)

    def F(d: int) -> int:
        return f_overlap(h, m, d)

    S_ac = sum((r - k) * F(2 * k) for k in range(1, r))
    S_ca = sum((r - 1 - k) * F(2 * k) for k in range(1, r - 1)) + sum(
        F(w - r + 2 + 2 * j) for j in range(r - 1)
    )
    S_x = sum(2 * (r - k) * F(2 * k - 1) for k in range(1, r)) + sum(
        F(w - r + 1 + 2 * j) for j in range(r)
    )
    v_ac = r / (h * m) + 2 * S_ac / (h * m * m) - r * r / (h * h)
    v_ca = r / (h * m) + 2 * S_ca / (h * m * m) - r * r / (h * h)
    E_ac2 = r * m / h + 2 * S_ac / h
    E_ca2 = r * m / h + 2 * S_ca / h
    E_cross = S_x / h
    edd = -(E_ac2 - E_ca2) / m
    ed2 = E_ac2 - 2 * E_cross + E_ca2
    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - r * r / (h * h))
    v_aacc_decomp = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    return {
        "v_ac": v_ac,
        "v_ca": v_ca,
        "v_aacc": v_aacc,
        "v_aacc_decomp": v_aacc_decomp,
        "ed2": ed2,
        "edd": edd,
        "E_ac2": E_ac2,
        "E_ca2": E_ca2,
        "E_cross": E_cross,
    }


def exact_clumped_components(h: int, m: int, r: int) -> dict:
    assert h % 2 == 0
    w = h // 2
    assert 1 <= r <= w - 1, (h, r)
    assert 1 <= m < h, (m, h)

    def F(d: int) -> int:
        return f_overlap(h, m, d)

    ac_block = sum((r - 1 - k) * F(2 * k) for k in range(1, r - 1))
    a0_ac = sum(F(w - r + 2 + 2 * j) for j in range(r - 1))
    S_ac = ac_block + a0_ac
    S_ca = sum((r - k) * F(2 * k) for k in range(1, r))
    cross_block = sum(2 * (r - k) * F(2 * k - 1) for k in range(1, r))
    a0_ca = sum(F(w - r + 1 + 2 * j) for j in range(r))
    S_x = cross_block + a0_ca
    v_ac = r / (h * m) + 2 * S_ac / (h * m * m) - r * r / (h * h)
    v_ca = r / (h * m) + 2 * S_ca / (h * m * m) - r * r / (h * h)
    E_ac2 = r * m / h + 2 * S_ac / h
    E_ca2 = r * m / h + 2 * S_ca / h
    E_cross = S_x / h
    edd = -(E_ac2 - E_ca2) / m
    ed2 = E_ac2 - 2 * E_cross + E_ca2
    v_aacc = v_ac + v_ca + 2 * (E_cross / (m * m) - r * r / (h * h))
    v_aacc_decomp = 4 * (v_ac + edd / (2 * m) - ed2 / (4 * m * m))
    return {
        "v_ac": v_ac,
        "v_ca": v_ca,
        "v_aacc": v_aacc,
        "v_aacc_decomp": v_aacc_decomp,
        "ed2": ed2,
        "edd": edd,
        "E_ac2": E_ac2,
        "E_ca2": E_ca2,
        "E_cross": E_cross,
    }


def n_needed(const: dict, h: int, V_pair: float, eps: float) -> float:
    rho = const["rho"]
    Rconst = const["R"]
    m = const["m"]
    ln8192 = const["ln8192"]
    return ln8192 * (
        2 * (3 * rho * rho / m + V_pair) / (eps * eps)
        + 2 * (Rconst * Rconst + 1) / (3 * eps)
    )


def budget(const: dict, h: int) -> float:
    return const["c_B"] * (h**4) / const["L"]


def uniform_ratio(const: dict, h: int, r: int) -> float:
    w = h // 2
    t = w - r
    assert t >= 1, (h, r, t)
    eps = 2 * t / (3 * h * h)
    return n_needed(const, h, V_max(h, const["m"], r), eps) / budget(const, h)


def ok(name: str) -> None:
    print(f"[ok] {name}")


def rel_close(a: float, b: float, rel: float = 1e-12) -> bool:
    return abs(a - b) <= rel * max(1.0, abs(a), abs(b))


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
    m_fixed = const["m"]

    # [B1] Exhaustive cyclic gap vectors: S(g) <= S_max, equality at cluster.
    gap_checked = 0
    equality_checked = 0
    for h in range(4, 21, 2):
        for r in range(1, h // 2 + 1):
            ms = sorted({m for m in (1, 2, 3, h // 2, h - 1) if 1 <= m < h})
            gstar = (2,) * (r - 1) + (h - 2 * (r - 1),)
            assert all(g >= 2 for g in gstar) and sum(gstar) == h
            for m in ms:
                smax = S_max_sum(h, m, r)
                assert S_from_gaps(gstar, m) == smax, (h, r, m)
                equality_checked += 1
                for gaps in gap_vectors(h, r):
                    sg = S_from_gaps(gaps, m)
                    assert sg <= smax, (h, r, m, gaps, sg, smax)
                    gap_checked += 1
    print(
        f"  B1 exhaustive gap compression: {gap_checked} vectors, "
        f"{equality_checked} cluster equalities"
    )

    # [B2] Exhaustive small balanced A/C words: direct V_AC,V_CA <= V_max.
    word_checked = 0
    for h in range(4, 13, 2):
        w = h // 2
        for apos in itertools.combinations(range(h), w):
            s = ["C"] * h
            for i in apos:
                s[i] = "A"
            word = "".join(s)
            cnt = pair_counts_word(word)
            r = cnt["AC"]
            assert cnt["CA"] == r and cnt["AA"] == cnt["CC"]
            assert 1 <= r <= w
            for m in range(1, h):
                ac_counts, ca_counts, _ = window_counts_for_word(word, m)
                V_ac = variance_from_counts(ac_counts, m, r)
                V_ca = variance_from_counts(ca_counts, m, r)
                Vm = V_max(h, m, r)
                assert V_ac <= Vm + 1e-12, (h, word, m, V_ac, Vm)
                assert V_ca <= Vm + 1e-12, (h, word, m, V_ca, Vm)
                word_checked += 1
    print(f"  B2 exhaustive balanced small-word checks: {word_checked} (word,m) pairs")

    # [B3] Direct T/S checks, sharpness attaintment, and duality.
    ts_checked = 0
    for w in [3, 4, 5, 8, 12, 20, 40]:
        h = 2 * w
        ms = sorted({m for m in (2, w, h - 1) if 1 <= m < h})
        for r in range(1, w):
            S = clumped_general(w, r)
            for m in ms:
                ac_c, ca_c, aacc_c = window_counts_for_word(S, m)
                V_S_ac = variance_from_counts(ac_c, m, r)
                V_S_ca = variance_from_counts(ca_c, m, r)
                Vm = V_max(h, m, r)
                assert abs(V_S_ca - Vm) < 1e-12, (w, r, m, V_S_ca, Vm)
                assert V_S_ac <= Vm + 1e-12, (w, r, m, V_S_ac, Vm)
                if r >= 2:
                    T = T_word(w, r)
                    ac_t, ca_t, aacc_t = window_counts_for_word(T, m)
                    V_T_ac = variance_from_counts(ac_t, m, r)
                    V_T_ca = variance_from_counts(ca_t, m, r)
                    assert abs(V_T_ac - Vm) < 1e-12, (w, r, m, V_T_ac, Vm)
                    assert V_T_ca <= Vm + 1e-12, (w, r, m, V_T_ca, Vm)
                    assert abs(V_T_ac - V_S_ca) < 1e-12, (w, r, m)
                    assert abs(V_T_ca - V_S_ac) < 1e-12, (w, r, m)
                ts_checked += 1
    print(f"  B3 direct T/S sharpness and duality checks: {ts_checked} (w,r,m) triples")

    # [B4] Arbitrary gap words: direct variance agrees with S(g) and <= V_max.
    arbitrary_checked = 0
    test_gaps = [
        (2, 4, 2),
        (2, 2, 4, 2),
        (2, 3, 5, 4, 10),
        (3, 4, 5, 6, 2, 4, 12),
        (2, 2, 2, 2, 2, 2, 12),
    ]
    for gaps in test_gaps:
        h = sum(gaps)
        r = len(gaps)
        word = word_from_gaps(gaps)
        cnt = pair_counts_word(word)
        assert cnt["AC"] == r and cnt["CA"] == r
        ac_pos, _ = ac_ca_positions(word)
        assert len(ac_pos) == r
        for m in sorted({2, 3, max(2, h // 3), h - 1}):
            if not (1 <= m < h):
                continue
            ac_c, ca_c, _ = window_counts_for_word(word, m)
            V_ac = variance_from_counts(ac_c, m, r)
            V_ca = variance_from_counts(ca_c, m, r)
            arc_sum = S_from_gaps(gaps, m)
            arc_var = r / (h * m) + 2 * arc_sum / (h * m * m) - r * r / (h * h)
            assert abs(V_ac - arc_var) < 1e-12, (gaps, m, V_ac, arc_var)
            Vm = V_max(h, m, r)
            assert V_ac <= Vm + 1e-12 and V_ca <= Vm + 1e-12
            arbitrary_checked += 1
    print(f"  B4 arbitrary-gap arc/direct checks: {arbitrary_checked} (gaps,m) pairs")

    # [B5] Boundary72 formula continuity at L=1000,m=998 (h>m).
    for w in [600, 1000, 2000, 3000]:
        h = 2 * w
        assert m_fixed < h
        for r in sorted({min(33, w - 1), max(1, min(2, w - 1))}):
            if r < 1 or r > w - 1:
                continue
            compS = exact_clumped_components(h, m_fixed, r)
            Vm = V_max(h, m_fixed, r)
            assert abs(compS["v_ca"] - Vm) < 1e-12 * max(1.0, abs(Vm))
            if r >= 2:
                compT = exact_T_components(h, m_fixed, r)
                assert abs(compT["v_ac"] - Vm) < 1e-12 * max(1.0, abs(Vm))
                assert abs(compT["v_ac"] - compS["v_ca"]) < 1e-15
                assert abs(compT["v_ca"] - compS["v_ac"]) < 1e-15
    ok("B placement maximum / convex compression / sharpness witnesses")


def check_C(const: dict) -> None:
    m = const["m"]
    h = 5558
    w = h // 2
    assert w == 2779

    # r=33 instantiation (boundary73): exact values at h=5558.
    r33 = 33
    Vm33 = V_max(h, m, r33)
    assert abs(Vm33 - 0.00015675000784397367) < 1e-15, Vm33
    assert abs(uniform_ratio(const, h, r33) - 0.999748106690982) < 1e-12

    # Full fixed-(h,r) scan at h=5558: pass exactly r=1..33.
    pass_rs = []
    first_fail = None
    max_pass = -1.0
    max_pass_r = None
    for r in range(1, w):
        ratio = uniform_ratio(const, h, r)
        if ratio <= 1.0:
            assert r <= 33, (r, ratio)
            pass_rs.append(r)
            if ratio > max_pass:
                max_pass = ratio
                max_pass_r = r
        else:
            assert r >= 34, (r, ratio)
            if first_fail is None:
                first_fail = r
    assert pass_rs == list(range(1, 34)), pass_rs[:5]
    assert max_pass_r == 33 and abs(max_pass - 0.999748106690982) < 1e-12
    assert first_fail == 34
    assert abs(uniform_ratio(const, h, first_fail) - 1.0031576463100746) < 1e-12

    # r=34 first-fail constants.
    r34 = 34
    V34 = V_max(h, m, r34)
    assert abs(V34 - 0.00016625460834834523) < 1e-15, V34
    ratio34 = uniform_ratio(const, h, r34)
    assert abs(ratio34 - 1.0031576463100746) < 1e-12, ratio34
    assert ratio34 > 1.0

    # Explicit fail-closed witnesses T_{w,r34} (AC worst case) and S_{w,r34} (CA worst case).
    sT = T_word(w, r34)
    sS = clumped_general(w, r34)
    assert len(sT) == h and len(sS) == h
    acT, caT, _ = window_counts_for_word(sT, m)
    acS, caS, _ = window_counts_for_word(sS, m)
    VT_ac = variance_from_counts(acT, m, r34)
    VT_ca = variance_from_counts(caT, m, r34)
    VS_ac = variance_from_counts(acS, m, r34)
    VS_ca = variance_from_counts(caS, m, r34)
    assert abs(VT_ac - V34) < 1e-12, (VT_ac, V34)
    assert abs(VS_ca - V34) < 1e-12, (VS_ca, V34)
    assert VT_ac <= V34 + 1e-12 and VS_ca <= V34 + 1e-12
    cross = 0.00015476139828553685
    assert abs(VT_ca - cross) < 1e-12, (VT_ca, cross)
    assert abs(VS_ac - cross) < 1e-12, (VS_ac, cross)

    t34 = w - r34
    eps = 2 * t34 / (3 * h * h)
    B = budget(const, h)
    rT_ac = n_needed(const, h, VT_ac, eps) / B
    rT_ca = n_needed(const, h, VT_ca, eps) / B
    rS_ac = n_needed(const, h, VS_ac, eps) / B
    rS_ca = n_needed(const, h, VS_ca, eps) / B
    assert rT_ac > 1.0, rT_ac
    assert rS_ca > 1.0, rS_ca
    assert rT_ca <= 1.0, rT_ca
    assert rS_ac <= 1.0, rS_ac
    assert abs(rT_ac - ratio34) < 1e-9, (rT_ac, ratio34)
    assert abs(rS_ca - ratio34) < 1e-9, (rS_ca, ratio34)
    assert abs(rT_ca - 0.999910534244741) < 1e-9, rT_ca
    assert abs(rS_ac - 0.999910534244741) < 1e-9, rS_ac

    # r=33 witness cross values (boundary73).
    sT33 = T_word(w, r33)
    sS33 = clumped_general(w, r33)
    acT33, caT33, _ = window_counts_for_word(sT33, m)
    acS33, caS33, _ = window_counts_for_word(sS33, m)
    VT_ac33 = variance_from_counts(acT33, m, r33)
    VT_ca33 = variance_from_counts(caT33, m, r33)
    VS_ac33 = variance_from_counts(acS33, m, r33)
    VS_ca33 = variance_from_counts(caS33, m, r33)
    assert abs(VT_ac33 - Vm33) < 1e-12, (VT_ac33, Vm33)
    assert abs(VS_ca33 - Vm33) < 1e-12, (VS_ca33, Vm33)
    cross33 = 0.00014559351574227255
    assert abs(VT_ca33 - cross33) < 1e-12, (VT_ca33, cross33)
    assert abs(VS_ac33 - cross33) < 1e-12, (VS_ac33, cross33)
    print(
        f"  r=33: V_max={Vm33:.16e} uniform ratio={uniform_ratio(const, h, r33):.16f}"
    )
    print(
        f"  r=34: V_max={V34:.16e} uniform ratio={ratio34:.16f} (first fail)"
    )
    print(
        f"  T(r=34): V_AC=V_max ratio={rT_ac:.16f} > 1; V_CA ratio={rT_ca:.16f} <= 1"
    )
    print(
        f"  S(r=34): V_CA=V_max ratio={rS_ca:.16f} > 1; V_AC ratio={rS_ac:.16f} <= 1"
    )
    ok("C full fixed-(h,r) scan at h=5558: singleton subclass r<=33, first fail r=34, fail-closed T/S witnesses")

    m = const["m"]
    h = 5550
    w = h // 2
    r = R33
    t = w - r
    assert (w, t, h) == (2775, 2742, 5550)

    Vm = V_max(h, m, r)
    assert abs(Vm - 0.00015692506603844528) < 1e-15
    assert abs(uniform_ratio(const, h, r) - 1.0027334508238446) < 1e-12

    # Direct window counts on explicit witnesses T and S at h=5550.
    sT = T_word(w, r)
    sS = clumped_general(w, r)
    assert len(sT) == h == len(sS)
    ac_T, ca_T, aacc_T = window_counts_for_word(sT, m)
    ac_S, ca_S, aacc_S = window_counts_for_word(sS, m)
    V_T_ac = variance_from_counts(ac_T, m, r)
    V_T_ca = variance_from_counts(ca_T, m, r)
    V_S_ac = variance_from_counts(ac_S, m, r)
    V_S_ca = variance_from_counts(ca_S, m, r)
    assert abs(V_T_ac - Vm) < 1e-12
    assert abs(V_S_ca - Vm) < 1e-12
    assert abs(V_T_ca - 0.00014575249250668444) < 1e-12
    assert abs(V_S_ac - 0.00014575249250668444) < 1e-12

    eps = 2 * t / (3 * h * h)
    B = budget(const, h)
    r_T_ac = n_needed(const, h, V_T_ac, eps) / B
    r_T_ca = n_needed(const, h, V_T_ca, eps) / B
    r_S_ac = n_needed(const, h, V_S_ac, eps) / B
    r_S_ca = n_needed(const, h, V_S_ca, eps) / B
    assert abs(r_T_ac - 1.0027334508238446) < 1e-12
    assert abs(r_S_ca - 1.0027334508238446) < 1e-12
    assert abs(r_T_ca - 0.9995700155620392) < 1e-12
    assert abs(r_S_ac - 0.9995700155620392) < 1e-12
    assert r_T_ac > 1.0 and r_S_ca > 1.0
    assert r_T_ca <= 1.0 and r_S_ac <= 1.0
    print(
        f"uniform h={h} r={r} V_max={Vm:.16e} "
        f"ratio={uniform_ratio(const,h,r):.16e}"
    )
    print(
        f"  T(AC)={r_T_ac:.16e} S(CA)={r_S_ca:.16e} fail | "
        f"T(CA)={r_T_ca:.16e} S(AC)={r_S_ac:.16e} pass"
    )

    # Explicit r=33 uniform window h=5550..5558.
    expected = {
        5550: 1.0027334508238446,
        5552: 1.0019858672088724,
        5554: 1.0012391161356013,
        5556: 1.0004931963726691,
        5558: 0.999748106690982,
    }
    for hh, exp in expected.items():
        rr = uniform_ratio(const, hh, r)
        assert abs(rr - exp) < 1e-12, (hh, rr, exp)
        if hh <= 5556:
            assert rr > 1.0
        else:
            assert rr <= 1.0
    ok("C r=33 h=5550 uniform fail-closed witnesses and 5550..5558 window")

    # Even h scan 1000..9002 with h>m: uniform last fail 5556 / first pass 5558.
    scan_max = 9002
    max_fail = None
    first_pass_after_max_fail = None
    for hh in range(m + 2, scan_max + 1, 2):
        ww = hh // 2
        if ww - r < 1:
            continue
        rr = uniform_ratio(const, hh, r)
        if rr > 1.0:
            max_fail = hh
        elif max_fail is not None and first_pass_after_max_fail is None:
            first_pass_after_max_fail = hh
    assert max_fail == 5556, max_fail
    assert first_pass_after_max_fail == 5558, first_pass_after_max_fail
    for hh in range(m + 2, scan_max + 1, 2):
        ww = hh // 2
        if ww - r < 1:
            continue
        rr = uniform_ratio(const, hh, r)
        if hh <= 5556:
            assert rr > 1.0, (hh, rr)
        else:
            assert rr <= 1.0, (hh, rr)
    print(f"  uniform even scan 1000<=h<=9002: last fail={max_fail} first pass={5558}")
    ok("C small-h uniform scan last fail 5556 / first pass 5558 (both channels)")

    # Sampled larger h and comparison point through 10^7.
    for hh, exp in [
        (6000, None),
        (10000, None),
        (50000, None),
        (100000, None),
        (10**6, None),
        (2_133_096, 6.257385728712161e-06),
        (10**7, 2.8466249952360106e-07),
    ]:
        rr = uniform_ratio(const, hh, r)
        assert rr <= 1.0, (hh, rr)
        if exp is not None:
            assert rel_close(rr, exp, 1e-12), (hh, rr, exp)
        print(f"  h={hh} uniform ratio={rr:.12e}")
    ok("C sampled larger-h certification through 10^7")
def check_D(const: dict) -> None:
    m = const["m"]
    gaps_arbitrary = (3,) * 19 + (1200 - 3 * 19,)
    words = [
        T_word(600, R33),
        T_word(700, R33),
        T_word(500, 2),
        T_word(500, 100),
        clumped_general(600, R33),
        clumped_general(600, 2),
        word_from_gaps((2, 3, 5) + tuple([2] * 17) + (1200 - 10 - 34,)),
        word_from_gaps(gaps_arbitrary),
        "A" * 600 + "C" * 600,
        "AC" * 600,
        ("AAC" * 200) + "A" * 200 + "C" * 200,
    ]
    for s in words:
        h = len(s)
        if h <= m:
            continue
        ac_counts, ca_counts, aacc_counts = window_counts_for_word(s, m)
        V_ac = variance_from_counts(ac_counts, m)
        V_aacc = variance_from_counts(aacc_counts, m)
        dj = direct_joint_from_counts(s, m, ac_counts, ca_counts)
        decomp = V_aacc / 4 - dj["edd"] / (2 * m) + dj["ed2"] / (4 * m * m)
        assert abs(decomp - V_ac) < 1e-9, (len(s), decomp, V_ac)
    ok("D exact decomposition identity")


def check_L() -> None:
    required = [
        "bal-pairmeter-boundary76-506.md",
        "boundary73-506.md",
        "boundary72-506.md",
        "boundary71-506.md",
        "boundary31-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary77.py",
        "No closure claim for milestone 2.",
        "PLACEMENT-MAX",
        "UNIFORM-PLACEMENT-CERT",
        "0.999748106690982",
        "1.0031576463100746",
        "0.00016625460834834523",
        "0.00015675000784397367",
        "0.9992143681090208",
        "1.0101894212827789",
        "0.00015476139828553685",
        "0.9965984209303957",
        "0.999910534244741",
    ]
    text = open(
        __file__.replace("verify_506_bal_pairmeter_boundary77.py", NOTE),
        encoding="utf-8",
    ).read()
    for tok in required:
        assert tok in text, tok
    ok("L links / no-closure marker")
def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    const = constants()
    if args.mutate:
        # Deliberately wrong read length constant: must fail.
        const2 = dict(const)
        const2["m"] = const["m"] + 1
        check_C(const2)
        return
    check_A(const)
    check_B(const)
    check_C(const)
    check_D(const)
    check_L()
    print("PASS verify_506_bal_pairmeter_boundary77")


if __name__ == "__main__":
    main()
