#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary87-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary87-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K_CH if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> float:
    worst = -1.0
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
    return worst


def word_Swt(w: int, t: int) -> str:
    # S_{w,t} = A^{t+1} C^{t+1} (AC)^{w-t-1}
    return ("A" * (t + 1)) + ("C" * (t + 1)) + ("AC" * (w - t - 1))


def word_W(h: int, r: int) -> str:
    w = h // 2
    t = w - r
    T = t + 1
    gaps = [1] * (2 * r)
    gaps[0] = T
    gaps[1] = T
    s: list[str] = []
    for i, g in enumerate(gaps):
        if i % 2 == 0:
            s.append("A")
            s.extend(["C"] * (g - 1))
        else:
            s.append("C")
            s.extend(["A"] * (g - 1))
    out = "".join(s)
    assert len(out) == h
    return out


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def window_counts(s: str, m: int, Q: set[str]) -> list[int]:
    h = len(s)
    ss = s + s + s[:1]
    pref = [0] * (2 * h + 1)
    for i in range(2 * h):
        q = ss[i] + ss[i + 1]
        pref[i + 1] = pref[i] + (1 if q in Q else 0)
    return [pref[start + m] - pref[start] for start in range(h)]


def variance_from_counts(counts: list[int], m: int) -> float:
    mean = sum(counts) / len(counts)
    return sum((v - mean) ** 2 for v in counts) / len(counts) / (m * m)


Q_HAT_AA = {"AC", "CA", "CC"}  # complement of AA


def check_A() -> dict:
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    c = {
        "rho": 3307 / 3136,
        "R": 59 / 56,
        "c_B": 1 / 52500,
        "ln8192": math.log(8192),
        "L": L,
        "p": p,
        "m": m,
        "V2_Q": v2_for_set(["AC", "CA", "CC"]),
    }
    assert c["m"] == 998
    assert abs(c["V2_Q"] - 1.0938656134488238) < 1e-15
    # symmetry sanity: all 3-pair complements share V2
    assert abs(v2_for_set(["AA", "AC", "CA"]) - c["V2_Q"]) < 1e-15
    assert abs(v2_for_set(["AA", "CA", "CC"]) - c["V2_Q"]) < 1e-15
    assert abs(v2_for_set(["AA", "AC", "CC"]) - c["V2_Q"]) < 1e-15
    H = 18 * c["ln8192"] * L / (c["m"] * c["c_B"])
    c["H_floor"] = H
    assert abs(H - 8_532_377.868916761) < 1e-6
    print("A OK", "V2_Q_hatAA=", c["V2_Q"], "H_floor=", H)
    return c


def coeffs_t(h: int, c: dict) -> tuple[float, float, float]:
    # Quadratic in t (AA count): A2*t^2 + B2t*t + C2t >= 0
    A2 = c["c_B"] * h ** 4 / c["L"] - 18 * c["ln8192"] * h ** 3 / c["m"]
    B2t = 2 * (3 * c["R"] ** 2 + 1) * c["ln8192"] * h ** 2 - 2 * c["c_B"] * h ** 5 / c["L"]
    C2t = c["c_B"] * h ** 6 / c["L"] - c["ln8192"] * (54 * c["V2_Q"] * h ** 4 / c["m"] + 2 * (3 * c["R"] ** 2 + 1) * h ** 3)
    return A2, B2t, C2t


def holds_quad(h: int, t: int, c: dict) -> bool:
    A2, B2t, C2t = coeffs_t(h, c)
    return A2 * t * t + B2t * t + C2t >= 0


def N_routeA_hatAA_bound(h: int, t: int, c: dict) -> float:
    fQ = h - t
    epsA = fQ / (3 * h * h)
    VQ_bound = t * t / (h * c["m"])
    return c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + VQ_bound) / (epsA * epsA)
                          + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsA))


def N_routeA_actual(h: int, t: int, V_actual: float, c: dict) -> float:
    fQ = h - t
    epsA = fQ / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + V_actual) / (epsA * epsA)
                          + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsA))


def budget(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / c["L"]


def t_boundary(h: int, c: dict) -> tuple[str, object]:
    """Exact bound-form boundary for Q_hat_AA (lower-tail in t)."""
    A2, B2t, C2t = coeffs_t(h, c)
    disc = B2t * B2t - 4 * A2 * C2t
    if A2 > 0:
        # upward parabola: certified for t <= lo_root or t >= hi_root
        sq = math.sqrt(disc)
        r1 = (-B2t - sq) / (2 * A2)
        r2 = (-B2t + sq) / (2 * A2)
        lo, hi = min(r1, r2), max(r1, r2)
        t_max = math.floor(lo)
        return ("lower_tail", t_max)
    if A2 < 0:
        # downward parabola: certified between roots (if any)
        if disc < 0:
            return ("empty", None)
        sq = math.sqrt(disc)
        r1 = (-B2t - sq) / (2 * A2)
        r2 = (-B2t + sq) / (2 * A2)
        lo, hi = min(r1, r2), max(r1, r2)
        t_lo = math.ceil(lo)
        t_hi = math.floor(hi)
        return ("interval", (t_lo, t_hi))
    # A2 == 0 linear
    # B2t*t + C2t >= 0
    if B2t == 0:
        return ("all" if C2t >= 0 else "empty", None)
    root = -C2t / B2t
    if B2t > 0:
        return ("linear_lower_bounded", math.ceil(root))
    return ("linear_upper_bounded", math.floor(root))


def check_B(c: dict) -> None:
    # family + complement identities
    cases = [(5_000_000, 6967), (5_000_000, 2983), (1_066_548, 1575), (50, 7), (50, 1)]
    for w, t in cases:
        h = 2 * w
        r = w - t
        S = word_Swt(w, t)
        assert len(S) == h
        pc = pair_counts(S)
        assert pc["AA"] == t
        assert pc["CC"] == t
        assert pc["AC"] == r
        assert pc["CA"] == r
        fQ = sum(pc[q] for q in Q_HAT_AA)
        assert fQ == h - t
        assert fQ == w + r
        # pointwise window complement
        mm = min(98, h - 2)
        mm = 2 * (mm // 2)
        cntQ = window_counts(S, mm, Q_HAT_AA)
        cntAA = window_counts(S, mm, {"AA"})
        assert all(cntQ[i] + cntAA[i] == mm for i in range(h))
        VQ = variance_from_counts(cntQ, mm)
        VAA = variance_from_counts(cntAA, mm)
        assert abs(VQ - VAA) < 1e-18
        assert VAA <= t * t / (h * mm) + 1e-15

    # W witness
    h = 2_133_096
    r = 1_064_973
    t = h // 2 - r
    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc == {"AA": t, "CC": t, "AC": r, "CA": r}
    m = c["m"]
    cntQ = window_counts(W, m, Q_HAT_AA)
    cntAA = window_counts(W, m, {"AA"})
    assert all(cntQ[i] + cntAA[i] == m for i in range(h))
    VQ = variance_from_counts(cntQ, m)
    VAA = variance_from_counts(cntAA, m)
    assert abs(VQ - VAA) < 1e-18
    print("B OK")


def check_C(c: dict) -> None:
    H = c["H_floor"]
    assert abs(H - 8_532_377.868916761) < 1e-6

    # below-floor h=2,133,096: interval [1, 711028] (lower root is negative)
    h = 2_133_096
    w = h // 2
    A2, _, _ = coeffs_t(h, c)
    assert A2 < 0
    kind, val = t_boundary(h, c)
    assert kind == "interval"
    t_lo, t_hi = val
    assert t_lo <= 1
    assert t_hi == 711_028
    assert holds_quad(h, t_hi, c)
    assert not holds_quad(h, t_hi + 1, c)
    r_pass = N_routeA_hatAA_bound(h, t_hi, c) / budget(h, c)
    r_fail = N_routeA_hatAA_bound(h, t_hi + 1, c) / budget(h, c)
    assert abs(r_pass - 0.9999962510093213) < 1e-12
    assert abs(r_fail - 1.0000004701932292) < 1e-12
    # W point is inside the certified lower tail
    tW = 1_575
    assert holds_quad(h, tW, c)
    rW = N_routeA_hatAA_bound(h, tW, c) / budget(h, c)
    assert abs(rW - 8.347138367292103e-06) < 1e-15

    # just below floor h=8,532,376
    h = 8_532_376
    w = h // 2
    A2, _, _ = coeffs_t(h, c)
    assert A2 < 0
    kind, val = t_boundary(h, c)
    assert kind == "interval"
    t_lo, t_hi = val
    assert t_lo <= 1
    assert t_hi == 4_266_186
    assert t_hi == w - 2  # fails only at w-1
    assert holds_quad(h, t_hi, c)
    assert not holds_quad(h, t_hi + 1, c)
    assert abs(N_routeA_hatAA_bound(h, t_hi, c) / budget(h, c) - 0.9999998822624246) < 1e-12
    assert abs(N_routeA_hatAA_bound(h, t_hi + 1, c) / budget(h, c) - 1.00000081986722) < 1e-12

    # just above floor h=8,532,378
    h = 8_532_378
    w = h // 2
    A2, _, _ = coeffs_t(h, c)
    assert A2 > 0
    kind, t_max = t_boundary(h, c)
    assert kind == "lower_tail"
    assert t_max == 4_266_187
    assert t_max == w - 2  # fails only at w-1
    assert holds_quad(h, t_max, c)
    assert not holds_quad(h, t_max + 1, c)
    assert abs(N_routeA_hatAA_bound(h, t_max, c) / budget(h, c) - 0.9999996478612889) < 1e-12
    assert abs(N_routeA_hatAA_bound(h, t_max + 1, c) / budget(h, c) - 1.0000005854656453) < 1e-12

    # well above floor h=10^7: whole range certified (t_max >= w-1)
    h = 10_000_000
    w = h // 2
    kind, t_max = t_boundary(h, c)
    assert kind == "lower_tail"
    assert t_max >= w - 1
    assert holds_quad(h, 1, c)
    assert holds_quad(h, w - 1, c)
    assert abs(N_routeA_hatAA_bound(h, w - 1, c) / budget(h, c) - 0.8532382243024357) < 1e-12

    print("C OK")


def check_D(c: dict) -> None:
    # quadratic/original equivalence and regime consistency
    for h in [2_133_096, 8_532_376, 8_532_378, 10_000_000]:
        w = h // 2
        A2, B2t, C2t = coeffs_t(h, c)
        # sample t values
        ts = [1, 2, 10, 100, 1575, w // 3, w // 2, w - 1]
        ts = [t for t in ts if 1 <= t <= w - 1]
        for t in ts:
            q = A2 * t * t + B2t * t + C2t
            original = budget(h, c) - N_routeA_hatAA_bound(h, t, c)
            # same sign (allow tiny float slack at boundary)
            assert (q >= 0) == (original >= -1e-6)
            # equivalence via scaled form: q * ln8192 / (something)? easier compare ratio
            holds_q = q >= 0
            holds_orig = N_routeA_hatAA_bound(h, t, c) <= budget(h, c) + 1e-9
            assert holds_q == holds_orig

    # monotone in t (worse for larger t): if fails at t, fails at t+1 (above floor / lower tail)
    for h in [8_532_378, 10_000_000]:
        kind, t_max = t_boundary(h, c)
        assert kind == "lower_tail"
        w = h // 2
        for t in range(1, min(t_max + 3, w - 1)):
            if not holds_quad(h, t, c):
                assert not holds_quad(h, t + 1, c)

    # below-floor interval: inside interval holds, outside fails
    for h in [2_133_096, 8_532_376]:
        kind, val = t_boundary(h, c)
        assert kind == "interval"
        t_lo, t_hi = val
        w = h // 2
        for t in [max(1, t_lo), t_lo + 1, t_hi - 1, t_hi]:
            if 1 <= t <= w - 1:
                assert holds_quad(h, t, c)
        for t in [t_lo - 1, t_hi + 1]:
            if 1 <= t <= w - 1:
                assert not holds_quad(h, t, c)
    print("D OK")


def check_L() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for token in [
        "Proposition B87 (exact route-A complement-reduced boundary for `Q_{hat AA}` on BAL-AC)",
        "Corollary B87-CERT",
        "No closure claim for milestone 2.",
        "verify_506_bal_pairmeter_boundary87.py",
        "bal-pairmeter-boundary84-506.md",
        "bal-pairmeter-boundary86-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        assert token in text, token
    assert "no closure" in text.lower()
    print("L OK")


def main() -> None:
    c = check_A()
    check_B(c)
    check_C(c)
    check_D(c)
    check_L()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
