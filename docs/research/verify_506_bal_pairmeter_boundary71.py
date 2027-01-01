#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary71-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary71-506.md"
R33 = 33

# ---------------------------------------------------------------------------
# Channel V2 finite evaluation (unchanged constants from boundary69/70)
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
# Circular overlap: f(h,m,delta) = max(0,m-delta0) + max(0,m-(h-delta0))
# where delta0 = min(delta mod h, (-delta) mod h)
# ---------------------------------------------------------------------------

def f_overlap(h: int, m: int, d: int) -> int:
    d0 = min(d % h, (-d) % h)
    return max(0, m - d0) + max(0, m - (h - d0))


# ---------------------------------------------------------------------------
# General clumped subclass: S_{w,r} = A^{t+1} C^{t+1} (AC)^{r-1},
# t = w-r, h = 2w, 1 <= r <= w-1.
# ---------------------------------------------------------------------------

def clumped_general(w: int, r: int) -> str:
    assert 1 <= r <= w - 1, (w, r)
    t = w - r
    return "A" * (t + 1) + "C" * (t + 1) + ("AC") * (r - 1)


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


def add_minwrap(out: dict[int, int], h: int, d: int, count: int) -> None:
    d0 = min(d % h, (-d) % h)
    out[d0] = out.get(d0, 0) + count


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


def direct_joint_from_counts(s: str, m: int, ac: list[int], ca: list[int]) -> dict:
    h = len(s)
    r = sum(1 for i in range(h) if s[i] + s[(i + 1) % h] in {"AC", "CA"})
    n = float(h)
    ac2 = sum(x * x for x in ac) / n
    ca2 = sum(x * x for x in ca) / n
    cross = sum(x * y for x, y in zip(ac, ca)) / n
    d2 = sum((x - y) ** 2 for x, y in zip(ac, ca)) / n
    dd = sum((r / h - (x + y) / m) * (x - y) for x, y in zip(ac, ca)) / n
    return {"E_ac2": ac2, "E_ca2": ca2, "E_cross": cross, "ed2": d2, "edd": dd}


def exact_clumped_components(h: int, m: int, r: int) -> dict:
    assert h % 2 == 0
    w = h // 2
    assert 1 <= r <= w - 1, (h, r)
    assert 1 <= m < h, (m, h)

    def F(d: int) -> int:
        return f_overlap(h, m, d)

    # AC positions: a0 plus r-1 periodic points.
    ac_block = sum((r - 1 - k) * F(2 * k) for k in range(1, r - 1))
    a0_ac = sum(F(w - r + 2 + 2 * j) for j in range(r - 1))
    S_ac = ac_block + a0_ac

    # CA positions: r periodic points.
    S_ca = sum((r - k) * F(2 * k) for k in range(1, r))

    # Cross AC x CA: periodic-periodic plus a0-to-CA.
    cross_block = sum(2 * (r - k) * F(2 * k - 1) for k in range(1, r))
    a0_ca = sum(F(w - r + 1 + 2 * j) for j in range(r))
    S_x = cross_block + a0_ca

    v_ac = r / (h * m) + 2 * S_ac / (h * m * m) - r * r / (h * h)
    v_ca = r / (h * m) + 2 * S_ca / (h * m * m) - r * r / (h * h)

    E_ac2 = r * m / h + 2 * S_ac / h
    E_ca2 = r * m / h + 2 * S_ca / h
    E_cross = S_x / h

    edd = -(E_ac2 - E_ca2) / m
    edd_formula = 2 * (
        sum(F(2 * k) for k in range(1, r)) - a0_ac
    ) / (h * m)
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
        "edd_formula": edd_formula,
        "E_ac2": E_ac2,
        "E_ca2": E_ca2,
        "E_cross": E_cross,
        "S_ac": S_ac,
        "S_ca": S_ca,
        "S_x": S_x,
        "a0_ac": a0_ac,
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


def expected_distance_multisets(h: int, w: int, r: int) -> dict[str, dict[int, int]]:
    """Exact distance multisets from Lemma R-CLUMPED-JOINT (1)."""
    pp: dict[int, int] = {}
    for k in range(1, r - 1):
        add_minwrap(pp, h, 2 * k, r - 1 - k)
    a0p: dict[int, int] = {}
    for j in range(r - 1):
        add_minwrap(a0p, h, w - r + 2 + 2 * j, 1)
    qq: dict[int, int] = {}
    for k in range(1, r):
        add_minwrap(qq, h, 2 * k, r - k)
    pq: dict[int, int] = {}
    for k in range(1, r):
        add_minwrap(pq, h, 2 * k - 1, 2 * (r - k))
    a0q: dict[int, int] = {}
    for j in range(r):
        add_minwrap(a0q, h, w - r + 1 + 2 * j, 1)
    return {"pp": pp, "a0p": a0p, "qq": qq, "pq": pq, "a0q": a0q}


def check_B(const: dict) -> None:
    # [B1] Exhaustive small-(w,r) positions, counts, and distance multisets.
    pos_checked = 0
    for w in range(2, 31):
        h = 2 * w
        for r in range(1, w):
            t = w - r
            s = clumped_general(w, r)
            assert len(s) == h
            cnt = pair_counts_word(s)
            assert cnt["AA"] == t and cnt["CC"] == t, (w, r, cnt)
            assert cnt["AC"] == r and cnt["CA"] == r, (w, r, cnt)
            assert sum(cnt.values()) == h

            ac_pos, ca_pos = ac_ca_positions(s)
            a0 = w - r
            P = [2 * w - 2 * r + 2 + 2 * j for j in range(r - 1)]
            Q = [2 * w - 2 * r + 1 + 2 * j for j in range(r)]
            assert len(ac_pos) == r and len(ca_pos) == r
            assert sorted(ac_pos) == sorted([a0] + P), (w, r, ac_pos)
            assert sorted(ca_pos) == sorted(Q), (w, r, ca_pos)

            exp = expected_distance_multisets(h, w, r)
            assert multiset_distances(h, P) == exp["pp"], (w, r, "pp")
            assert multiset_cross(h, [a0], P) == exp["a0p"], (w, r, "a0p")
            assert multiset_distances(h, Q) == exp["qq"], (w, r, "qq")
            assert multiset_cross(h, P, Q) == exp["pq"], (w, r, "pq")
            assert multiset_cross(h, [a0], Q) == exp["a0q"], (w, r, "a0q")
            pos_checked += 1
    print(f"  B1 exhaustive position/distance checks: {pos_checked} (w,r) pairs")

    # [B2] Direct-vs-closed-form checks on small words and varied m.
    small_checked = 0
    for w in range(2, 21):
        h = 2 * w
        ms = sorted({m for m in (2, 4, 10, h - 1) if 1 <= m < h})
        for r in range(1, w):
            s = clumped_general(w, r)
            for m in ms:
                ac_counts, ca_counts, aacc_counts = window_counts_for_word(s, m)
                V_ac = variance_from_counts(ac_counts, m)
                V_ca = variance_from_counts(ca_counts, m)
                V_aacc = variance_from_counts(aacc_counts, m)
                dj = direct_joint_from_counts(s, m, ac_counts, ca_counts)
                comp = exact_clumped_components(h, m, r)
                tol = 1e-9
                assert abs(comp["v_ac"] - V_ac) < tol, (w, r, m, comp["v_ac"], V_ac)
                assert abs(comp["v_ca"] - V_ca) < tol, (w, r, m, comp["v_ca"], V_ca)
                assert abs(comp["v_aacc"] - V_aacc) < tol, (w, r, m)
                assert abs(comp["v_aacc_decomp"] - V_aacc) < tol, (w, r, m)
                assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12, (w, r, m)
                assert abs(comp["ed2"] - dj["ed2"]) < tol, (w, r, m)
                assert abs(comp["edd"] - dj["edd"]) < tol, (w, r, m)
                assert abs(comp["E_ac2"] - dj["E_ac2"]) < tol, (w, r, m)
                assert abs(comp["E_ca2"] - dj["E_ca2"]) < tol, (w, r, m)
                assert abs(comp["E_cross"] - dj["E_cross"]) < tol, (w, r, m)
                decomp = (
                    V_aacc / 4
                    - dj["edd"] / (2 * m)
                    + dj["ed2"] / (4 * m * m)
                )
                assert abs(decomp - V_ac) < tol, (w, r, m)
                B_cs = (math.sqrt(max(V_aacc, 0.0)) / 2 + 1 / (2 * m)) ** 2
                assert V_ac <= B_cs + 1e-12, (w, r, m)
                assert V_ca <= B_cs + 1e-12, (w, r, m)
                small_checked += 1
    print(f"  B2 direct-vs-formula checks: {small_checked} (w,r,m) triples")

    # [B3] Fixed L=1000, m=998, r=33: direct moderate w + formula-only large w.
    m = const["m"]
    moderate = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        s = clumped_general(w, R33)
        assert pair_counts_word(s)["AC"] == R33
        assert pair_counts_word(s)["CA"] == R33
        ac_counts, ca_counts, aacc_counts = window_counts_for_word(s, m)
        V_ac = variance_from_counts(ac_counts, m)
        V_ca = variance_from_counts(ca_counts, m)
        V_aacc = variance_from_counts(aacc_counts, m)
        dj = direct_joint_from_counts(s, m, ac_counts, ca_counts)
        comp = exact_clumped_components(h, m, R33)
        assert abs(comp["v_ac"] - V_ac) < 1e-9, (w, comp["v_ac"], V_ac)
        assert abs(comp["v_ca"] - V_ca) < 1e-9, (w, comp["v_ca"], V_ca)
        assert abs(comp["v_aacc"] - V_aacc) < 1e-9, (w)
        assert abs(comp["v_aacc_decomp"] - V_aacc) < 1e-9, (w)
        assert abs(comp["edd"] - dj["edd"]) < 1e-9, (w)
        assert abs(comp["ed2"] - dj["ed2"]) < 1e-9, (w)
        B_cs = (math.sqrt(max(V_aacc, 0.0)) / 2 + 1 / (2 * m)) ** 2
        assert V_ac <= B_cs + 1e-12 and V_ca <= B_cs + 1e-12
        moderate += 1
    for w in [2000, 5000, 1066548]:
        h = 2 * w
        comp = exact_clumped_components(h, m, R33)
        assert comp["v_ac"] >= 0.0 and comp["v_ca"] >= 0.0
        assert comp["v_aacc"] >= 0.0
        assert abs(comp["v_aacc_decomp"] - comp["v_aacc"]) < 1e-12 * max(
            1.0, abs(comp["v_aacc"])
        )
        assert abs(comp["edd"] - comp["edd_formula"]) < 1e-12 * max(
            1.0, abs(comp["edd"])
        )
    print(f"  B3 fixed-m r=33 direct checks: {moderate} moderate + 3 formula-only")

    # [B4] Continuity with boundary69/70 on r=31/32 at the comparison point.
    h = 2_133_096
    c31 = exact_clumped_components(h, m, 31)
    c32 = exact_clumped_components(h, m, 32)
    assert abs(c31["v_ac"] - 4.1456313078052688e-07) < 1e-18
    assert abs(c31["v_ca"] - 4.418721586448578e-07) < 1e-18
    assert abs(c32["v_ac"] - 4.423280544284038e-07) < 1e-18
    assert abs(c32["v_ca"] - 4.7051820087532733e-07) < 1e-18
    ok("B general-r clumped structure / direct-vs-formula)")


def small_h_boundary(const: dict, r: int, key: str) -> tuple[int | None, int | None]:
    m = const["m"]
    fail = None
    pas = None
    for hh in range(m + 2, 9002, 2):
        ww = hh // 2
        tt = ww - r
        if tt < 1:
            continue
        e2 = 2 * tt / (3 * hh * hh)
        comp2 = exact_clumped_components(hh, m, r)
        N2 = n_needed(const, hh, comp2[key], e2)
        B2 = budget(const, hh)
        if N2 > B2:
            fail = hh
        elif fail is not None:
            pas = hh
            break
    return fail, pas


def check_C(const: dict) -> None:
    m = const["m"]
    h = 2_133_096
    w = h // 2
    r = R33
    t = w - r
    eps = 2 * t / (3 * h * h)
    comp = exact_clumped_components(h, m, r)
    B = budget(const, h)
    N_ac = n_needed(const, h, comp["v_ac"], eps)
    N_ca = n_needed(const, h, comp["v_ca"], eps)
    B_cs = (math.sqrt(max(comp["v_aacc"], 0.0)) / 2 + 1 / (2 * m)) ** 2
    N_cs = n_needed(const, h, B_cs, eps)
    t_star_ac_cs = 64_492_651  # class-level, unchanged (boundary31/32)
    assert t == 1_066_515
    assert t_star_ac_cs > t
    assert abs(comp["v_ac"] - 4.7097365710795373e-07) < 1e-18
    assert abs(comp["v_ca"] - 5.00043039405456e-07) < 1e-18
    assert abs(comp["v_aacc"] - 1.9410939097517898e-06) < 1e-18
    assert abs(B_cs - 1.434288240514524e-06) < 1e-18

    ratio_ac = N_ac / B
    ratio_ca = N_ca / B
    ratio_cs = N_cs / B
    print(f"comparison r={r} h={h} t={t} eps={eps:.12e} budget={B:.7e}")
    print(
        f"  V_AC={comp['v_ac']:.16e} V_CA={comp['v_ca']:.16e} "
        f"V_AACC={comp['v_aacc']:.16e}"
    )
    print(
        f"  B_CS={B_cs:.16e} B_CS/V_AC={B_cs / comp['v_ac']:.12f} "
        f"B_CS/V_CA={B_cs / comp['v_ca']:.12f}"
    )
    print(
        f"  ratio_ac={ratio_ac:.16e} ratio_ca={ratio_ca:.16e} "
        f"ratio_cs={ratio_cs:.16e}"
    )
    print(f"  t_star_ac_cs={t_star_ac_cs} > t={t}")
    assert abs(ratio_ac - 6.2573313232507315e-06) < 1e-18
    assert abs(ratio_ca - 6.257385728712161e-06) < 1e-18
    assert abs(ratio_cs - 6.259134236497272e-06) < 1e-18
    assert abs(B_cs / comp["v_ac"] - 3.0453682894323006) < 1e-12
    assert abs(B_cs / comp["v_ca"] - 2.868329578629616) < 1e-12
    assert N_ac <= B and N_ca <= B
    assert ratio_cs > ratio_ac and ratio_cs > ratio_ca

    # Explicit fail-closed / pass boundary points.
    for hh, pass_flag in [(5548, False), (5550, True)]:
        ww = hh // 2
        tt = ww - r
        e2 = 2 * tt / (3 * hh * hh)
        cc = exact_clumped_components(hh, m, r)
        ok_flag = n_needed(const, hh, cc["v_ac"], e2) <= budget(const, hh)
        assert ok_flag == pass_flag, (hh, "AC", ok_flag, pass_flag)
    for hh, pass_flag in [(5556, False), (5558, True)]:
        ww = hh // 2
        tt = ww - r
        e2 = 2 * tt / (3 * hh * hh)
        cc = exact_clumped_components(hh, m, r)
        ok_flag = n_needed(const, hh, cc["v_ca"], e2) <= budget(const, hh)
        assert ok_flag == pass_flag, (hh, "CA", ok_flag, pass_flag)

    h_fail_ac, h_pass_ac = small_h_boundary(const, r, "v_ac")
    assert h_fail_ac == 5548 and h_pass_ac == 5550, (h_fail_ac, h_pass_ac)
    print(f"small-h r=33 AC (h>m): last fail={h_fail_ac} first pass={h_pass_ac}")

    h_fail_ca, h_pass_ca = small_h_boundary(const, r, "v_ca")
    assert h_fail_ca == 5556 and h_pass_ca == 5558, (h_fail_ca, h_pass_ca)
    print(f"small-h r=33 CA (h>m): last fail={h_fail_ca} first pass={h_pass_ca}")

    for hh in [h_fail_ac, h_pass_ac, h_fail_ca, h_pass_ca, 6000, 10000,
               50000, 100000, 10**6, 10**7]:
        ww = hh // 2
        tt = ww - r
        if tt < 1 or hh <= m:
            continue
        e2 = 2 * tt / (3 * hh * hh)
        comp2 = exact_clumped_components(hh, m, r)
        N2ac = n_needed(const, hh, comp2["v_ac"], e2)
        N2ca = n_needed(const, hh, comp2["v_ca"], e2)
        B2 = budget(const, hh)
        print(f"  h={hh} ratio_ac={N2ac / B2:.6e} ratio_ca={N2ca / B2:.6e}")
        if hh >= 6000:
            assert N2ac <= B2
            assert N2ca <= B2
    ok("C r=33 exact-structure certificate / small-h boundary")


def check_D(const: dict) -> None:
    m = const["m"]
    words = [
        clumped_general(600, R33),
        clumped_general(700, R33),
        clumped_general(500, 1),
        clumped_general(500, 2),
        clumped_general(500, 100),
        "A" * 500 + "C" * 500,
        "AC" * 500,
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
        "boundary70-506.md",
        "boundary69-506.md",
        "boundary31-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary71.py",
        "No closure claim for milestone 2.",
    ]
    text = open(
        __file__.replace("verify_506_bal_pairmeter_boundary71.py", NOTE),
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
        const2 = dict(const)
        const2["c_B"] = const["c_B"] * 10
        h = 2_133_096
        w = h // 2
        t = w - R33
        eps = 2 * t / (3 * h * h)
        comp = exact_clumped_components(h, const2["m"], R33)
        B = budget(const2, h)
        N_ac = n_needed(const2, h, comp["v_ac"], eps)
        assert abs(N_ac / B - 6.2573313232507315e-06) < 1e-18
        return
    check_A(const)
    check_B(const)
    check_C(const)
    check_D(const)
    check_L()
    print("PASS verify_506_bal_pairmeter_boundary71")


if __name__ == "__main__":
    main()
