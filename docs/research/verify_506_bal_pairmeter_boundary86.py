#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary86-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary86-506.md"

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
        "V2_Q": v2_for_set(["AA", "CA", "CC"]),
    }
    assert c["m"] == 998
    assert abs(c["V2_Q"] - 1.0938656134488238) < 1e-15
    H = 18 * c["ln8192"] * L / (c["m"] * c["c_B"])
    c["H_floor"] = H
    assert abs(H - 8_532_377.868916761) < 1e-6
    print("A OK", "V2_Q=", c["V2_Q"], "H_floor=", H)
    return c


def coeffs(h: int, c: dict) -> tuple[float, float, float]:
    # Quadratic in fQ = w+t: A2*fQ^2 + B2*fQ + C2 >= 0
    A2 = c["c_B"] * h ** 4 / c["L"] - 18 * c["ln8192"] * h ** 3 / c["m"]
    B2 = 36 * c["ln8192"] * h ** 4 / c["m"] - 2 * (3 * c["R"] ** 2 + 1) * c["ln8192"] * h ** 2
    C2 = -c["ln8192"] * (54 * c["V2_Q"] * h ** 4 / c["m"] + 18 * h ** 5 / c["m"])
    return A2, B2, C2


def holds_quad(h: int, t: int, c: dict) -> bool:
    w = h // 2
    fQ = w + t
    A2, B2, C2 = coeffs(h, c)
    return A2 * fQ * fQ + B2 * fQ + C2 >= 0


def N_routeA_hatAC_bound(h: int, t: int, c: dict) -> float:
    w = h // 2
    r = w - t
    fQ = w + t
    epsA = fQ / (3 * h * h)
    VQ_bound = r * r / (h * c["m"])
    return c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + VQ_bound) / (epsA * epsA)
                          + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsA))


def N_routeA_actual(h: int, t: int, V_actual: float, c: dict) -> float:
    w = h // 2
    fQ = w + t
    epsA = fQ / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + V_actual) / (epsA * epsA)
                          + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsA))


def budget(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / c["L"]


def t_boundary(h: int, c: dict) -> tuple[str, object]:
    """Return exact bound-form boundary description."""
    w = h // 2
    A2, B2, C2 = coeffs(h, c)
    disc = B2 * B2 - 4 * A2 * C2
    if A2 > 0:
        # upward parabola, one positive root
        sq = math.sqrt(disc)
        fQ_star = (-B2 + sq) / (2 * A2)
        t_star = math.ceil(fQ_star - w)
        return ("upper_tail", t_star)
    if A2 < 0:
        if disc < 0:
            return ("empty", None)
        sq = math.sqrt(disc)
        r1 = (-B2 - sq) / (2 * A2)
        r2 = (-B2 + sq) / (2 * A2)
        lo, hi = min(r1, r2), max(r1, r2)
        t_lo = math.ceil(lo - w)
        t_hi = math.floor(hi - w)
        return ("interval", (t_lo, t_hi))
    # A2 == 0: linear
    # B2*fQ + C2 >= 0
    fQ_star = -C2 / B2
    t_star = math.ceil(fQ_star - w)
    return ("linear_upper_tail", t_star)


Q = {"AA", "CA", "CC"}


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
        fQ = sum(pc[q] for q in Q)
        assert fQ == h - r
        assert fQ == w + t
        # pointwise window complement
        mm = min(98, h - 2)
        mm = 2 * (mm // 2)
        cntQ = window_counts(S, mm, Q)
        cntAC = window_counts(S, mm, {"AC"})
        assert all(cntQ[i] + cntAC[i] == mm for i in range(h))
        VQ = variance_from_counts(cntQ, mm)
        VAC = variance_from_counts(cntAC, mm)
        assert abs(VQ - VAC) < 1e-18
        assert VAC <= r * r / (h * mm) + 1e-15

    # W witness
    h = 2_133_096
    r = 1_064_973
    t = h // 2 - r
    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc == {"AA": t, "CC": t, "AC": r, "CA": r}
    m = c["m"]
    cntQ = window_counts(W, m, Q)
    cntAC = window_counts(W, m, {"AC"})
    assert all(cntQ[i] + cntAC[i] == m for i in range(h))
    VQ = variance_from_counts(cntQ, m)
    VAC = variance_from_counts(cntAC, m)
    assert abs(VQ - VAC) < 1e-18
    print("B OK")


def check_C(c: dict) -> None:
    H = c["H_floor"]
    assert abs(H - 8_532_377.868916761) < 1e-6
    # A2 sign matches floor
    h_below = 8_532_376
    h_above = 8_532_378
    A2_below, _, _ = coeffs(h_below, c)
    A2_above, _, _ = coeffs(h_above, c)
    assert A2_below < 0
    assert A2_above > 0
    # but h_below is not the "all-t obstruction" in the same way as AA:
    # below-floor can still be certified for large t (interval reaching w-1).
    kind, val = t_boundary(h_below, c)
    assert kind == "interval"
    t_lo, t_hi = val
    assert t_lo == 2
    w = h_below // 2
    assert t_hi >= w - 1
    assert not holds_quad(h_below, 1, c)
    assert holds_quad(h_below, 2, c)

    # h=2,133,096 (below floor): interval [355520, w-1]
    h = 2_133_096
    w = h // 2
    kind, val = t_boundary(h, c)
    assert kind == "interval"
    t_lo, t_hi = val
    assert t_lo == 355_520
    assert t_hi >= w - 1
    assert not holds_quad(h, t_lo - 1, c)
    assert holds_quad(h, t_lo, c)
    assert holds_quad(h, w - 1, c)
    r_fail = N_routeA_hatAC_bound(h, t_lo - 1, c) / budget(h, c)
    r_pass = N_routeA_hatAC_bound(h, t_lo, c) / budget(h, c)
    assert abs(r_fail - 1.0000004701932292) < 1e-12
    assert abs(r_pass - 0.9999962510093213) < 1e-12

    # h just above floor: upper tail, t_star=2
    h = 8_532_378
    w = h // 2
    kind, val = t_boundary(h, c)
    assert kind == "upper_tail"
    t_star = val
    assert t_star == 2
    assert not holds_quad(h, 1, c)
    assert holds_quad(h, 2, c)
    r_fail = N_routeA_hatAC_bound(h, 1, c) / budget(h, c)
    r_pass = N_routeA_hatAC_bound(h, 2, c) / budget(h, c)
    assert abs(r_fail - 1.0000005854656453) < 1e-12
    assert abs(r_pass - 0.9999996478612889) < 1e-12

    # h=10^7: whole range certified
    h = 10_000_000
    kind, val = t_boundary(h, c)
    assert kind == "upper_tail"
    assert val <= 1
    assert holds_quad(h, 1, c)
    r1 = N_routeA_hatAC_bound(h, 1, c) / budget(h, c)
    assert abs(r1 - 0.8532382243024357) < 1e-12

    # W point: bound-form fail-closed, actual-variance pass
    hW = 2_133_096
    tW = 1575
    assert not holds_quad(hW, tW, c)
    rW_bound = N_routeA_hatAC_bound(hW, tW, c) / budget(hW, c)
    assert abs(rW_bound - 3.97646368592352) < 1e-12
    W = word_W(hW, hW // 2 - tW)
    VAC_W = variance_from_counts(window_counts(W, c["m"], {"AC"}), c["m"])
    assert abs(VAC_W - 0.00032964796010074914) < 1e-15
    rW_actual = N_routeA_actual(hW, tW, VAC_W, c) / budget(hW, c)
    assert abs(rW_actual - 2.700341796578984e-05) < 1e-12
    # complement variance identity
    VQ_W = variance_from_counts(window_counts(W, c["m"], Q), c["m"])
    assert abs(VQ_W - VAC_W) < 1e-15

    print("C OK")


def check_D(c: dict) -> None:
    # quadratic/original equivalence
    for h in [2_133_096, 8_532_378, 10_000_000, 17_064_756]:
        w = h // 2
        A2, B2, C2 = coeffs(h, c)
        # sample t values
        for t in [1, 2, 10, 100, 1575, 355519, 355520, w // 2, w - 1]:
            if t < 1 or t >= w:
                continue
            fQ = w + t
            quad = A2 * fQ * fQ + B2 * fQ + C2 >= 0
            orig = N_routeA_hatAC_bound(h, t, c) <= budget(h, c)
            assert quad == orig
            assert quad == holds_quad(h, t, c)
        # monotonicity in the certified direction (for A2>0 upper tail, for A2<0 interval)
        kind, val = t_boundary(h, c)
        if kind == "upper_tail":
            t_star = val
            lo = max(1, t_star - 2)
            hi = min(w - 1, max(t_star + 30, 100))
            for t in range(lo, hi):
                if holds_quad(h, t, c):
                    assert holds_quad(h, t + 1, c)
        elif kind == "interval":
            t_lo, t_hi = val
            # inside interval holds
            for t in [t_lo, t_lo + 1, min(t_hi, w - 1)]:
                if 1 <= t < w:
                    assert holds_quad(h, t, c)
            # just outside lower end fails
            if t_lo > 1:
                assert not holds_quad(h, t_lo - 1, c)

    # algebraic identity: expanded quadratic matches original
    for h in [2_133_096, 10_000_000]:
        w = h // 2
        for t in [1, 1000, 50000, 355520, 1_579_689]:
            if t >= w:
                continue
            r = w - t
            fQ = w + t
            # original
            epsA = fQ / (3 * h * h)
            VQ_bound = r * r / (h * c["m"])
            original = c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + VQ_bound) / (epsA * epsA)
                                      + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsA))
            # expanded via quadratic (multiply inequality by fQ^2)
            A2, B2, C2 = coeffs(h, c)
            # original <= budget iff A2*fQ^2+B2*fQ+C2 >= 0
            # also check the numeric identity by reconstructing
            reconstructed = c["ln8192"] * (
                54 * c["V2_Q"] * h ** 4 / (c["m"] * fQ * fQ)
                + 18 * r * r * h ** 3 / (c["m"] * fQ * fQ)
                + 2 * (3 * c["R"] ** 2 + 1) * h ** 2 / fQ
            )
            assert abs(original - reconstructed) < 1e-3 * max(1.0, abs(original))
            # and quadratic equivalence
            lhs = A2 * fQ * fQ + B2 * fQ + C2
            rhs = (budget(h, c) - original) * c["L"] * fQ * fQ / h ** 4  # scaled
            # simpler: just use boolean equivalence already checked
            assert (original <= budget(h, c)) == (lhs >= -1e-6 * abs(lhs) - 1e-6)
    print("D OK")


def check_L() -> None:
    text = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for needle in [
        "No closure claim",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "bal-pairmeter-boundary85-506.md",
        "bal-pairmeter-boundary83-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "verify_506_bal_pairmeter_boundary86.py",
        "Q_{hat AC}",
    ]:
        assert needle in text, needle
    print("L OK")


def main() -> None:
    c = check_A()
    check_B(c)
    check_C(c)
    check_D(c)
    check_L()
    print("verify_506_bal_pairmeter_boundary86: OK")


if __name__ == "__main__":
    main()
