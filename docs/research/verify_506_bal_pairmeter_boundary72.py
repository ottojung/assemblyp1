#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary72-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary72-506.md"
R33 = 33

# ---------------------------------------------------------------------------
# Channel V2 finite evaluation (unchanged constants from boundary69/70/71)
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
# Circular overlap and the one-gap family T_{w,r}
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
        "S_ac": S_ac,
        "S_ca": S_ca,
        "S_x": S_x,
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
        "S_ac": S_ac,
        "S_ca": S_ca,
        "S_x": S_x,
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


def expected_T_multisets(h: int, w: int, r: int) -> dict[str, dict[int, int]]:
    acac: dict[int, int] = {}
    for k in range(1, r):
        add_minwrap(acac, h, 2 * k, r - k)
    caca: dict[int, int] = {}
    for k in range(1, r - 1):
        add_minwrap(caca, h, 2 * k, r - 1 - k)
    for j in range(r - 1):
        add_minwrap(caca, h, w - r + 2 + 2 * j, 1)
    cross: dict[int, int] = {}
    for k in range(1, r):
        add_minwrap(cross, h, 2 * k - 1, 2 * (r - k))
    for j in range(r):
        add_minwrap(cross, h, w - r + 1 + 2 * j, 1)
    return {"ac": acac, "ca": caca, "cross": cross}


def check_B(const: dict) -> None:
    # [B1] Exhaustive small-(w,r) positions, counts, distance multisets and duality.
    pos_checked = 0
    for w in range(3, 31):
        h = 2 * w
        for r in range(2, w):
            t = w - r
            s = T_word(w, r)
            assert len(s) == h
            cnt = pair_counts_word(s)
            assert cnt["AA"] == t and cnt["CC"] == t, (w, r, cnt)
            assert cnt["AC"] == r and cnt["CA"] == r, (w, r, cnt)
            assert sum(cnt.values()) == h

            ac_pos, ca_pos = ac_ca_positions(s)
            A_exp = sorted([(-2 * i) % h for i in range(r)])
            Q_exp = sorted([(w - r + 1) % h] + [(-1 - 2 * j) % h for j in range(r - 1)])
            assert sorted(ac_pos) == A_exp, (w, r, ac_pos, A_exp)
            assert sorted(ca_pos) == Q_exp, (w, r, ca_pos, Q_exp)

            exp = expected_T_multisets(h, w, r)
            assert multiset_distances(h, ac_pos) == exp["ac"], (w, r, "ac")
            assert multiset_distances(h, ca_pos) == exp["ca"], (w, r, "ca")
            assert multiset_cross(h, ac_pos, ca_pos) == exp["cross"], (w, r, "cross")
            pos_checked += 1
    print(f"  B1 exhaustive one-gap position/distance checks: {pos_checked} (w,r) pairs")

    # [B2] Direct-vs-closed-form and duality on small words and varied m.
    small_checked = 0
    for w in range(3, 21):
        h = 2 * w
        ms = sorted({m for m in (2, 4, 10, h - 1) if 1 <= m < h})
        for r in range(2, w):
            s = T_word(w, r)
            for m in ms:
                ac_counts, ca_counts, aacc_counts = window_counts_for_word(s, m)
                V_ac = variance_from_counts(ac_counts, m, r)
                V_ca = variance_from_counts(ca_counts, m, r)
                V_aacc = variance_from_counts(aacc_counts, m)
                dj = direct_joint_from_counts(s, m, ac_counts, ca_counts)
                comp = exact_T_components(h, m, r)
                cl = exact_clumped_components(h, m, r)
                tol = 1e-9
                assert abs(comp["v_ac"] - V_ac) < tol, (w, r, m, comp["v_ac"], V_ac)
                assert abs(comp["v_ca"] - V_ca) < tol, (w, r, m, comp["v_ca"], V_ca)
                assert abs(comp["v_aacc"] - V_aacc) < tol, (w, r, m)
                assert abs(comp["v_aacc_decomp"] - V_aacc) < tol, (w, r, m)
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
                assert V_ac <= B_cs + 1e-12 and V_ca <= B_cs + 1e-12
                # exact duality with the clumped family
                assert abs(comp["v_ac"] - cl["v_ca"]) < tol, (w, r, m)
                assert abs(comp["v_ca"] - cl["v_ac"]) < tol, (w, r, m)
                assert abs(comp["v_aacc"] - cl["v_aacc"]) < tol, (w, r, m)
                assert abs(comp["ed2"] - cl["ed2"]) < tol, (w, r, m)
                assert abs(comp["edd"] + cl["edd"]) < tol, (w, r, m)
                assert abs(comp["E_cross"] - cl["E_cross"]) < tol, (w, r, m)
                small_checked += 1
    print(f"  B2 direct-vs-formula/duality checks: {small_checked} (w,r,m) triples")

    # [B3] Fixed L=1000, m=998, r=33: direct moderate w and formula-only large w.
    m = const["m"]
    moderate = 0
    for w in [500, 600, 700, 800, 1000]:
        h = 2 * w
        s = T_word(w, R33)
        cnt = pair_counts_word(s)
        assert cnt["AC"] == R33 and cnt["CA"] == R33
        ac_counts, ca_counts, aacc_counts = window_counts_for_word(s, m)
        V_ac = variance_from_counts(ac_counts, m, R33)
        V_ca = variance_from_counts(ca_counts, m, R33)
        V_aacc = variance_from_counts(aacc_counts, m)
        dj = direct_joint_from_counts(s, m, ac_counts, ca_counts)
        comp = exact_T_components(h, m, R33)
        cl = exact_clumped_components(h, m, R33)
        assert abs(comp["v_ac"] - V_ac) < 1e-9, (w, comp["v_ac"], V_ac)
        assert abs(comp["v_ca"] - V_ca) < 1e-9, (w, comp["v_ca"], V_ca)
        assert abs(comp["v_aacc"] - V_aacc) < 1e-9, (w)
        assert abs(comp["v_aacc_decomp"] - V_aacc) < 1e-9, (w)
        assert abs(comp["edd"] - dj["edd"]) < 1e-9, (w)
        assert abs(comp["ed2"] - dj["ed2"]) < 1e-9, (w)
        assert abs(comp["v_ac"] - cl["v_ca"]) < 1e-12, (w)
        assert abs(comp["v_ca"] - cl["v_ac"]) < 1e-12, (w)
        assert abs(comp["v_aacc"] - cl["v_aacc"]) < 1e-12, (w)
        assert abs(comp["edd"] + cl["edd"]) < 1e-12, (w)
        moderate += 1
    for w in [2000, 5000, 1066548]:
        h = 2 * w
        comp = exact_T_components(h, m, R33)
        cl = exact_clumped_components(h, m, R33)
        assert comp["v_ac"] >= 0.0 and comp["v_ca"] >= 0.0
        assert comp["v_aacc"] >= 0.0
        assert abs(comp["v_aacc_decomp"] - comp["v_aacc"]) < 1e-12 * max(
            1.0, abs(comp["v_aacc"])
        )
        assert abs(comp["v_ac"] - cl["v_ca"]) < 1e-18, (w, h)
        assert abs(comp["v_ca"] - cl["v_ac"]) < 1e-18, (w, h)
        assert abs(comp["v_aacc"] - cl["v_aacc"]) < 1e-18, (w, h)
        assert abs(comp["edd"] + cl["edd"]) < 1e-18, (w, h)
    print(f"  B3 fixed-m r=33 direct checks: {moderate} moderate + 3 formula-only")

    # [B4] Continuity with boundary71 at h=2,133,096 (duality swaps AC/CA values).
    h = 2_133_096
    comp = exact_T_components(h, m, R33)
    assert abs(comp["v_ac"] - 5.00043039405456e-07) < 1e-18
    assert abs(comp["v_ca"] - 4.7097365710795373e-07) < 1e-18
    ok("B one-gap exact structure / direct-vs-formula / duality")


def check_C(const: dict) -> None:
    m = const["m"]
    h = 5550
    w = h // 2
    r = R33
    t = w - r
    assert (w, t, h) == (2775, 2742, 5550)

    sT = T_word(w, r)
    sS = clumped_general(w, r)
    assert len(sT) == h == len(sS)
    cntT = pair_counts_word(sT)
    assert cntT["AA"] == t and cntT["CC"] == t
    assert cntT["AC"] == r and cntT["CA"] == r

    # Direct window computation on the explicit witness.
    ac_counts, ca_counts, aacc_counts = window_counts_for_word(sT, m)
    V_ac_direct = variance_from_counts(ac_counts, m, r)
    V_ca_direct = variance_from_counts(ca_counts, m, r)
    V_aacc_direct = variance_from_counts(aacc_counts, m)
    dj = direct_joint_from_counts(sT, m, ac_counts, ca_counts)
    decomp = V_aacc_direct / 4 - dj["edd"] / (2 * m) + dj["ed2"] / (4 * m * m)
    assert abs(decomp - V_ac_direct) < 1e-9

    compT = exact_T_components(h, m, r)
    compS = exact_clumped_components(h, m, r)
    assert abs(compT["v_ac"] - V_ac_direct) < 1e-12
    assert abs(compT["v_ca"] - V_ca_direct) < 1e-12
    assert abs(compT["v_aacc"] - V_aacc_direct) < 1e-12
    assert abs(compT["edd"] - dj["edd"]) < 1e-9
    assert abs(compT["ed2"] - dj["ed2"]) < 1e-9

    assert abs(compT["v_ac"] - 0.00015692506603844528) < 1e-15
    assert abs(compT["v_ca"] - 0.00014575249250668444) < 1e-15
    assert abs(compT["v_aacc"] - 0.0006049940345648482) < 1e-15
    assert abs(compT["edd"] - (-0.011150228384697309)) < 1e-12
    assert abs(compS["v_ac"] - 0.00014575249250668444) < 1e-15
    assert abs(compS["v_ca"] - 0.00015692506603844528) < 1e-15
    assert abs(compT["v_ac"] - compS["v_ca"]) < 1e-18
    assert abs(compT["v_ca"] - compS["v_ac"]) < 1e-18
    assert abs(compT["v_aacc"] - compS["v_aacc"]) < 1e-18
    assert abs(compT["edd"] + compS["edd"]) < 1e-18
    assert abs(compT["ed2"] - compS["ed2"]) < 1e-18
    assert abs(compT["E_cross"] - compS["E_cross"]) < 1e-18

    eps = 2 * t / (3 * h * h)
    assert abs(eps - 5.9345832318805289e-05) < 1e-16
    B = budget(const, h)
    N_T_ac = n_needed(const, h, compT["v_ac"], eps)
    N_T_ca = n_needed(const, h, compT["v_ca"], eps)
    N_S_ac = n_needed(const, h, compS["v_ac"], eps)
    N_S_ca = n_needed(const, h, compS["v_ca"], eps)
    ratio_T_ac = N_T_ac / B
    ratio_T_ca = N_T_ca / B
    ratio_S_ac = N_S_ac / B
    ratio_S_ca = N_S_ca / B
    print(
        f"witness h={h} r={r} t={t} eps={eps:.16e} "
        f"budget={B:.12e} N_T_ac={N_T_ac:.12e}"
    )
    print(
        f"  T ratio_ac={ratio_T_ac:.16e} ratio_ca={ratio_T_ca:.16e} | "
        f"S ratio_ac={ratio_S_ac:.16e} ratio_ca={ratio_S_ca:.16e}"
    )
    assert abs(ratio_T_ac - 1.0027334508238446) < 1e-12
    assert abs(ratio_T_ca - 0.9995700155620392) < 1e-12
    assert abs(ratio_S_ac - 0.9995700155620392) < 1e-12
    assert abs(ratio_S_ca - 1.0027334508238446) < 1e-12
    assert ratio_T_ac > 1.0 and N_T_ac > B
    assert ratio_T_ca <= 1.0 and N_T_ca <= B
    assert ratio_S_ac <= 1.0 and N_S_ac <= B
    assert ratio_S_ca > 1.0 and N_S_ca > B

    # Explicit fail-closed window 5550..5556 and first pass 5558 for T AC.
    expected = {
        5550: 1.0027334508238446,
        5552: 1.0019858672088724,
        5554: 1.0012391161356013,
        5556: 1.0004931963726691,
        5558: 0.999748106690982,
    }
    for hh, expected_ratio in expected.items():
        ww = hh // 2
        tt = ww - r
        e2 = 2 * tt / (3 * hh * hh)
        cc = exact_T_components(hh, m, r)
        rr = n_needed(const, hh, cc["v_ac"], e2) / budget(const, hh)
        assert abs(rr - expected_ratio) < 1e-12, (hh, rr, expected_ratio)
        if hh <= 5556:
            assert rr > 1.0, (hh, rr)
        else:
            assert rr <= 1.0, (hh, rr)
    ok("C r=33 explicit h=5550 fail-closed witness and 5550..5558 window")

    # Small-h exact scan over even h with 1000 <= h <= 9002 (h > m).
    scan_max = 9002
    for key, want_fail, want_pass in [("v_ac", 5556, 5558), ("v_ca", 5548, 5550)]:
        max_fail = None
        for hh in range(m + 2, scan_max + 1, 2):
            ww = hh // 2
            tt = ww - r
            if tt < 1:
                continue
            e2 = 2 * tt / (3 * hh * hh)
            cc = exact_T_components(hh, m, r)
            rr = n_needed(const, hh, cc[key], e2) / budget(const, hh)
            if rr > 1.0:
                max_fail = hh
        assert max_fail == want_fail, (key, max_fail, want_fail)
        for hh in range(m + 2, scan_max + 1, 2):
            ww = hh // 2
            tt = ww - r
            if tt < 1:
                continue
            e2 = 2 * tt / (3 * hh * hh)
            cc = exact_T_components(hh, m, r)
            rr = n_needed(const, hh, cc[key], e2) / budget(const, hh)
            if hh <= want_fail:
                assert rr > 1.0, (key, hh, rr)
            else:
                assert rr <= 1.0, (key, hh, rr)
        print(f"  small-h scan T r=33 {key}: last fail={max_fail} first pass={want_pass}")
        # The exact duality implies the swapped clumped threshold.
        cl_key = "v_ca" if key == "v_ac" else "v_ac"
        hh = want_fail
        assert exact_T_components(hh, m, r)[key] == exact_clumped_components(hh, m, r)[cl_key]
    ok("C small-h scan and exact swap with boundary71 clumped thresholds")

    # Sampled larger h certification through 10^7.
    for hh in [6000, 10000, 50000, 100000, 10**6, 10**7]:
        ww = hh // 2
        tt = ww - r
        e2 = 2 * tt / (3 * hh * hh)
        cc = exact_T_components(hh, m, r)
        Nac = n_needed(const, hh, cc["v_ac"], e2)
        Nca = n_needed(const, hh, cc["v_ca"], e2)
        B2 = budget(const, hh)
        assert Nac <= B2 and Nca <= B2
        ra, rc = Nac / B2, Nca / B2
        print(f"  h={hh} T ratio_ac={ra:.12e} ratio_ca={rc:.12e}")
        if hh == 10**7:
            assert rel_close(ra, 2.8466249952360106e-07, 1e-12)
            assert rel_close(rc, 2.846619715009426e-07, 1e-12)
    ok("C sampled larger-h certification through 10^7")


def check_D(const: dict) -> None:
    m = const["m"]
    words = [
        T_word(600, R33),
        T_word(700, R33),
        T_word(500, 2),
        T_word(500, 100),
        clumped_general(600, R33),
        clumped_general(600, 2),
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
        "boundary71-506.md",
        "boundary70-506.md",
        "boundary31-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary72.py",
        "No closure claim for milestone 2.",
        "T-JOINT",
        "1.0027334508238446",
        "0.9995700155620392",
    ]
    text = open(
        __file__.replace("verify_506_bal_pairmeter_boundary72.py", NOTE),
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
        h = 5550
        r = R33
        w = h // 2
        t = w - r
        eps = 2 * t / (3 * h * h)
        comp = exact_T_components(h, const2["m"], r)
        B = budget(const2, h)
        N_ac = n_needed(const2, h, comp["v_ac"], eps)
        assert abs(N_ac / B - 1.0027334508238446) < 1e-12
        return
    check_A(const)
    check_B(const)
    check_C(const)
    check_D(const)
    check_L()
    print("PASS verify_506_bal_pairmeter_boundary72")


if __name__ == "__main__":
    main()
