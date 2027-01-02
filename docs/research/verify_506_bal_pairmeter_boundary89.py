#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary89-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary89-506.md"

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
    arg = ("", "")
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
                arg = (r1, r2)
    return worst, arg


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
    v2_q, arg = v2_for_set(["AA", "AC", "CC"])
    v2_hatac, _ = v2_for_set(["AA", "CA", "CC"])
    c = {
        "rho": 3307 / 3136,
        "R": 59 / 56,
        "c_B": 1 / 52500,
        "ln8192": math.log(8192),
        "L": L,
        "p": p,
        "m": m,
        "V2_Q": v2_q,
    }
    assert c["m"] == 998
    assert abs(c["V2_Q"] - 1.0938656134488238) < 1e-15
    assert arg == ("A", "A")
    # symmetry sanity check (same value as Q_hat_AC)
    assert abs(v2_hatac - c["V2_Q"]) < 1e-15
    H = 18 * c["ln8192"] * L / (c["m"] * c["c_B"])
    c["H_floor"] = H
    assert abs(H - 8_532_377.868916761) < 1e-6
    print("A OK", "V2_Q=", c["V2_Q"], "argmax=", arg, "H_floor=", H)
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


def N_routeA_hatCA_bound(h: int, t: int, c: dict) -> float:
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
    fQ_star = -C2 / B2
    t_star = math.ceil(fQ_star - w)
    return ("linear_upper_tail", t_star)


Q = {"AA", "AC", "CC"}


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
        # pointwise window complement against CA
        mm = min(98, h - 2)
        mm = 2 * (mm // 2)
        cntQ = window_counts(S, mm, Q)
        cntCA = window_counts(S, mm, {"CA"})
        assert all(cntQ[i] + cntCA[i] == mm for i in range(h))
        VQ = variance_from_counts(cntQ, mm)
        VCA = variance_from_counts(cntCA, mm)
        assert abs(VQ - VCA) < 1e-18
        assert VCA <= r * r / (h * mm) + 1e-15

    # W witness
    h = 2_133_096
    r = 1_064_973
    t = h // 2 - r
    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc == {"AA": t, "CC": t, "AC": r, "CA": r}
    m = c["m"]
    cntQ = window_counts(W, m, Q)
    cntCA = window_counts(W, m, {"CA"})
    assert all(cntQ[i] + cntCA[i] == m for i in range(h))
    VQ = variance_from_counts(cntQ, m)
    VCA = variance_from_counts(cntCA, m)
    assert abs(VQ - VCA) < 1e-18
    # store for C
    c["V_CA_W"] = VCA
    print("B OK", "V_CA_W=", VCA)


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

    # below floor, just below: interval certified for t>=2 only
    kind, val = t_boundary(h_below, c)
    assert kind == "interval"
    t_lo, t_hi = val
    assert t_lo == 2
    w = h_below // 2
    assert t_hi >= w - 1
    assert not holds_quad(h_below, 1, c)
    assert holds_quad(h_below, 2, c)
    r1 = N_routeA_hatCA_bound(h_below, 1, c) / budget(h_below, c)
    r2 = N_routeA_hatCA_bound(h_below, 2, c) / budget(h_below, c)
    assert abs(r1 - 1.00000081986722) < 1e-12
    assert abs(r2 - 0.9999998822624246) < 1e-12

    # just above floor: upper tail t>=2
    kind2, t_star = t_boundary(h_above, c)
    assert kind2 == "upper_tail"
    assert t_star == 2
    assert not holds_quad(h_above, 1, c)
    assert holds_quad(h_above, 2, c)
    r1a = N_routeA_hatCA_bound(h_above, 1, c) / budget(h_above, c)
    r2a = N_routeA_hatCA_bound(h_above, 2, c) / budget(h_above, c)
    assert abs(r1a - 1.0000005854656453) < 1e-12
    assert abs(r2a - 0.9999996478612889) < 1e-12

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
    r_fail = N_routeA_hatCA_bound(h, t_lo - 1, c) / budget(h, c)
    r_pass = N_routeA_hatCA_bound(h, t_lo, c) / budget(h, c)
    assert abs(r_fail - 1.0000004701932292) < 1e-12
    assert abs(r_pass - 0.9999962510093213) < 1e-12

    # h=10^7 (well above floor): whole range certified
    h = 10_000_000
    w = h // 2
    kind, t_star = t_boundary(h, c)
    assert kind == "upper_tail"
    assert t_star <= 1
    assert holds_quad(h, 1, c)
    assert holds_quad(h, w - 1, c)
    r1 = N_routeA_hatCA_bound(h, 1, c) / budget(h, c)
    rw = N_routeA_hatCA_bound(h, w - 1, c) / budget(h, c)
    assert abs(r1 - 0.8532382243024357) < 1e-12
    assert rw < 1.0

    # W point
    hW = 2_133_096
    rW = 1_064_973
    tW = hW // 2 - rW
    assert tW == 1575
    bound_ratio = N_routeA_hatCA_bound(hW, tW, c) / budget(hW, c)
    assert abs(bound_ratio - 3.97646368592352) < 1e-12
    actual_ratio = N_routeA_actual(hW, tW, c["V_CA_W"], c) / budget(hW, c)
    assert abs(actual_ratio - 2.7001671956748576e-05) < 1e-12
    assert bound_ratio > 1.0
    assert actual_ratio < 1.0
    # actual-variance differs slightly from Q_hat_AC on W (checked directly)
    # Q_hat_AC had 2.700341796578984e-05; V_CA is slightly smaller here.
    assert abs(actual_ratio - 2.700341796578984e-05) > 1e-10
    print("C OK")


def check_D(c: dict) -> None:
    # Quadratic/original equivalence and regime-consistent checks.
    # Below-floor interval case.
    h = 2_133_096
    w = h // 2
    kind, val = t_boundary(h, c)
    assert kind == "interval"
    t_lo, t_hi = val
    for t in [1, 2, 100, t_lo - 1, t_lo, t_lo + 1, w // 2, t_hi, w - 1]:
        if t < 1 or t > w - 1:
            continue
        lhs = N_routeA_hatCA_bound(h, t, c)
        rhs = budget(h, c)
        q = holds_quad(h, t, c)
        assert q == (lhs <= rhs)
    # All sampled t in [t_lo, min(t_hi,w-1)] pass, others fail (interval regime).
    for t in range(1, w):
        if t % 50000 != 0 and t not in [1, 2, t_lo - 1, t_lo, t_hi, w - 1]:
            continue
        q = holds_quad(h, t, c)
        in_interval = (t_lo <= t <= min(t_hi, w - 1))
        assert q == in_interval

    # Above-floor case.
    h2 = 10_000_000
    w2 = h2 // 2
    kind2, t_star = t_boundary(h2, c)
    assert kind2 == "upper_tail"
    for t in [1, 2, 10, 1000, w2 // 2, w2 - 1]:
        lhs = N_routeA_hatCA_bound(h2, t, c)
        rhs = budget(h2, c)
        q = holds_quad(h2, t, c)
        assert q == (lhs <= rhs)
        assert q == (t >= t_star)
    print("D OK")


def check_E() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary86-506.md",
        "bal-pairmeter-boundary85-506.md",
        "bal-pairmeter-boundary83-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary89.py",
    ]:
        assert ref in text, ref
        assert (base / ref).exists(), ref
    assert "No closure claim" in text
    assert "fail-closed" in text
    print("E OK")


def main() -> None:
    c = check_A()
    check_B(c)
    check_C(c)
    check_D(c)
    check_E()
    print("verify_506_bal_pairmeter_boundary89: OK")


if __name__ == "__main__":
    main()
