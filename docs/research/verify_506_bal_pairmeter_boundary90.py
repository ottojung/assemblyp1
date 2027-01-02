#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary90-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary90-506.md"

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
    v2_hatac, arg_ac = v2_for_set(["AA", "CA", "CC"])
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
    H = 9 * c["ln8192"] * L / (2 * c["m"] * c["c_B"])
    c["H_floor_D3"] = H
    assert abs(H - 2_133_094.4672291903) < 1e-6
    print("A OK", "V2_Q=", c["V2_Q"], "argmax=", arg, "argmax_hatAC=", arg_ac, "H_floor_D3=", H)
    return c


def D_D3(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 9 * h ** 3 / (2 * c["m"])


def A_hatCA(h: int, c: dict) -> float:
    # 54*V2*h^4/(4*m) + 9*h^5/(8*m)
    return 54 * c["V2_Q"] * h ** 4 / (4 * c["m"]) + 9 * h ** 5 / (8 * c["m"])


def C_hatCA(h: int, c: dict) -> float:
    # (3*R^2+1)*h^2 - 9*h^4/(2*m)
    return (3 * c["R"] ** 2 + 1) * h ** 2 - 9 * h ** 4 / (2 * c["m"])


def t_star_hatCA(h: int, c: dict) -> int:
    d = D_D3(h, c)
    if d <= 0:
        raise ValueError("D<=0")
    a = A_hatCA(h, c)
    cc = C_hatCA(h, c)
    root = (cc + math.sqrt(cc * cc + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq(h: int, t: int, c: dict) -> bool:
    # original form: 9*r^2*h^3/(2*m*t^2) + 54*V2*h^4/(4*m*t^2) + (3*R^2+1)*h^2/t
    # <= c_B*h^4/(L*ln8192)
    d = D_D3(h, c)
    if d <= 0:
        return False
    r = h // 2 - t
    return (9 * r * r * h ** 3 / (2 * c["m"] * t * t)
            + 54 * c["V2_Q"] * h ** 4 / (4 * c["m"] * t * t)
            + (3 * c["R"] ** 2 + 1) * h ** 2 / t) <= c["c_B"] * h ** 4 / (c["L"] * c["ln8192"])


def holds_quad(h: int, t: int, c: dict) -> bool:
    d = D_D3(h, c)
    if d <= 0:
        return False
    return d * t * t - C_hatCA(h, c) * t - A_hatCA(h, c) >= 0


def N_D3_hatCA_bound(h: int, t: int, c: dict) -> float:
    # delta-precision complement-reduced bound-form count
    r = h // 2 - t
    return (54 * c["V2_Q"] * h ** 4 / (4 * c["m"] * t * t)
            + 9 * r * r * h ** 3 / (2 * c["m"] * t * t)
            + (3 * c["R"] ** 2 + 1) * h ** 2 / t) * c["ln8192"]


def N_D3_actual(h: int, t: int, V_actual: float, c: dict) -> float:
    epsD = 2 * t / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + V_actual) / (epsD * epsD)
                          + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsD))


def budget(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / c["L"]


Q = {"AA", "AC", "CC"}
QCOMP = {"CA"}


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
        assert pc["AA"] + pc["AC"] + pc["CA"] + pc["CC"] == h
        # complement identities
        fQ = sum(pc[q] for q in Q)
        assert fQ == h - r
        assert fQ == w + t
        deltaQ = c["p"] * fQ - 1 * h  # n_Q=1
        assert deltaQ == 2 * t
        # pointwise window complement against CA
        mm = min(98, h - 2)
        mm = 2 * (mm // 2)
        cntQ = window_counts(S, mm, Q)
        cntCA = window_counts(S, mm, {"CA"})
        assert all(cntQ[i] + cntCA[i] == mm for i in range(h))
        # variance identity
        VQ = variance_from_counts(cntQ, mm)
        VCA = variance_from_counts(cntCA, mm)
        assert abs(VQ - VCA) < 1e-18
        # spatial bound
        assert VCA <= r * r / (h * mm) + 1e-15

    # W witness (not S_{w,t} but BAL-AC)
    h = 2_133_096
    r = 1_064_973
    t = h // 2 - r
    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc == {"AA": t, "CC": t, "AC": r, "CA": r}
    fQ = sum(pc[q] for q in Q)
    assert fQ == h - r
    deltaQ = c["p"] * fQ - 1 * h
    assert deltaQ == 2 * t
    m = c["m"]
    cntQ = window_counts(W, m, Q)
    cntCA = window_counts(W, m, {"CA"})
    # full pointwise complement check
    assert all(cntQ[i] + cntCA[i] == m for i in range(h))
    VQ = variance_from_counts(cntQ, m)
    VCA = variance_from_counts(cntCA, m)
    assert abs(VQ - VCA) < 1e-18
    c["V_CA_W"] = VCA
    print("B OK", "V_CA_W=", VCA)


def check_C(c: dict) -> None:
    # floor
    H = c["H_floor_D3"]
    assert abs(H - 2_133_094.4672291903) < 1e-6
    h_floor_int = 2_133_094
    h_above = 2_133_095
    assert D_D3(h_floor_int, c) <= 0
    assert D_D3(h_above, c) > 0
    h_first_even = 2_133_096
    assert h_first_even % 2 == 0
    assert D_D3(h_first_even, c) > 0

    # just above floor: non-empty and tight
    w = h_first_even // 2
    ts = t_star_hatCA(h_first_even, c)
    assert ts == 533_278
    assert ts <= w - 1
    assert not holds_ineq(h_first_even, ts - 1, c)
    assert holds_ineq(h_first_even, ts, c)
    assert not holds_quad(h_first_even, ts - 1, c)
    assert holds_quad(h_first_even, ts, c)
    r_fail = N_D3_hatCA_bound(h_first_even, ts - 1, c) / budget(h_first_even, c)
    r_pass = N_D3_hatCA_bound(h_first_even, ts, c) / budget(h_first_even, c)
    assert abs(r_fail - 1.0000013944639476) < 1e-12
    assert abs(r_pass - 0.9999938937394705) < 1e-12
    assert r_fail > 1.0
    assert r_pass < 1.0

    # h=10^7 boundary-tight
    h = 10_000_000
    ts = t_star_hatCA(h, c)
    assert ts == 1_579_689
    assert not holds_ineq(h, 1_579_688, c)
    assert holds_ineq(h, 1_579_689, c)
    r_fail = N_D3_hatCA_bound(h, 1_579_688, c) / budget(h, c)
    r_pass = N_D3_hatCA_bound(h, 1_579_689, c) / budget(h, c)
    assert abs(r_fail - 1.0000002706896658) < 1e-12
    assert abs(r_pass - 0.9999984198780626) < 1e-12

    # W point (bound-form and actual-variance form)
    hW = 2_133_096
    tW = 1575
    assert not holds_ineq(hW, tW, c)
    rW_bound = N_D3_hatCA_bound(hW, tW, c) / budget(hW, c)
    assert abs(rW_bound - 457_212.87002722453) < 1e-6

    # actual variance on W (directly for CA / Q_hat_CA)
    assert abs(c["V_CA_W"] - 0.00032941402876527287) < 1e-15
    rW_actual = N_D3_actual(hW, tW, c["V_CA_W"], c) / budget(hW, c)
    assert abs(rW_actual - 3.1045493263096358) < 1e-12
    # differs slightly from Q_hat_AC actual-variance ratio (V_CA != V_AC on W)
    assert abs(rW_actual - 3.1047500820232727) > 1e-10

    print("C OK")


def check_D(c: dict) -> None:
    # quadratic/original equivalence and monotone tail
    for h in [2_133_096, 5_000_000, 10_000_000, 17_064_756]:
        d = D_D3(h, c)
        if d <= 0:
            continue
        ts = t_star_hatCA(h, c)
        w = h // 2
        for t in [max(1, ts - 3), ts - 1, ts, ts + 1, ts + 5, min(w - 1, max(ts, h // 4))]:
            if t < 1 or t >= w:
                continue
            assert holds_ineq(h, t, c) == holds_quad(h, t, c)
        # monotone tail: if holds at t, holds at t+1
        lo = max(1, ts - 2)
        hi = min(w - 1, ts + 30)
        for t in range(lo, hi):
            if holds_ineq(h, t, c):
                assert holds_ineq(h, t + 1, c)
    # algebraic identity: expanded form matches original
    for h in [2_133_096, 10_000_000]:
        for t in [1000, 50000, 533278, 1_579_689]:
            if t >= h // 2:
                continue
            r = h // 2 - t
            original = (9 * r * r * h ** 3 / (2 * c["m"] * t * t)
                        + 54 * c["V2_Q"] * h ** 4 / (4 * c["m"] * t * t)
                        + (3 * c["R"] ** 2 + 1) * h ** 2 / t)
            expanded = (A_hatCA(h, c) / (t * t) + C_hatCA(h, c) / t + 9 * h ** 3 / (2 * c["m"]))
            denom = max(abs(original), 1.0)
            assert abs(original - expanded) / denom < 1e-12
    print("D OK")


def check_E() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary85-506.md",
        "bal-pairmeter-boundary89-506.md",
        "bal-pairmeter-boundary83-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary90.py",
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
    print("verify_506_bal_pairmeter_boundary90: OK")


if __name__ == "__main__":
    main()
