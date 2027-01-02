#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary84-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary84-506.md"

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
        "V2_Q": v2_for_set(["AC", "CA", "CC"]),
    }
    assert c["m"] == 998
    assert abs(c["V2_Q"] - 1.0938656134488238) < 1e-15
    # floor
    H = 9 * c["ln8192"] * L / (2 * c["m"] * c["c_B"])
    c["H_floor_D3"] = H
    assert abs(H - 2_133_094.4672291903) < 1e-6
    print("A OK", "V2_Q=", c["V2_Q"], "H_floor_D3=", H)
    return c


def D_D3(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / (c["L"] * c["ln8192"]) - 9 * h ** 3 / (2 * c["m"])


def A_D3(h: int, c: dict) -> float:
    return 54 * c["V2_Q"] * h ** 4 / (4 * c["m"])


def B_D3(h: int, c: dict) -> float:
    return (3 * c["R"] ** 2 + 1) * h ** 2


def t_star_D3(h: int, c: dict) -> int:
    d = D_D3(h, c)
    if d <= 0:
        raise ValueError("D<=0")
    a = A_D3(h, c)
    b = B_D3(h, c)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)


def holds_ineq(h: int, t: int, c: dict) -> bool:
    d = D_D3(h, c)
    if d <= 0:
        return False
    return A_D3(h, c) / (t * t) + B_D3(h, c) / t <= d


def holds_quad(h: int, t: int, c: dict) -> bool:
    d = D_D3(h, c)
    if d <= 0:
        return False
    return d * t * t - B_D3(h, c) * t - A_D3(h, c) >= 0


def N_D3_bound(h: int, t: int, c: dict) -> float:
    # delta-precision complement-reduced bound-form count
    return (54 * c["V2_Q"] * h ** 4 / (4 * c["m"] * t * t)
            + 9 * h ** 3 / (2 * c["m"])
            + (3 * c["R"] ** 2 + 1) * h ** 2 / t) * c["ln8192"]


def N_D3_actual(h: int, t: int, V_actual: float, c: dict) -> float:
    epsD = 2 * t / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["V2_Q"] / c["m"] + V_actual) / (epsD * epsD)
                          + 2 * (3 * c["R"] ** 2 + 1) / (3 * epsD))


def budget(h: int, c: dict) -> float:
    return c["c_B"] * h ** 4 / c["L"]


Q = {"AC", "CA", "CC"}
QCOMP = {"AA"}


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
        assert fQ == h - t
        assert fQ == w + r
        deltaQ = c["p"] * fQ - 2 * h  # n_Q=2
        assert deltaQ == -2 * t
        # pointwise window complement
        m = min(98, h - 2)
        m = 2 * (m // 2)
        cntQ = window_counts(S, m, Q)
        cntAA = window_counts(S, m, {"AA"})
        assert all(cntQ[i] + cntAA[i] == m for i in range(h))
        # variance identity
        VQ = variance_from_counts(cntQ, m)
        VAA = variance_from_counts(cntAA, m)
        assert abs(VQ - VAA) < 1e-18
        # spatial bound
        assert VAA <= t * t / (h * m) + 1e-15

    # W witness (not S_{w,t} but BAL-AC)
    h = 2_133_096
    r = 1_064_973
    t = h // 2 - r
    W = word_W(h, r)
    pc = pair_counts(W)
    assert pc == {"AA": t, "CC": t, "AC": r, "CA": r}
    fQ = sum(pc[q] for q in Q)
    assert fQ == h - t
    deltaQ = c["p"] * fQ - 2 * h
    assert deltaQ == -2 * t
    m = c["m"]
    # pointwise complement on W (sampled starts check is enough but do all? h is 2M - cheap enough)
    cntQ = window_counts(W, m, Q)
    cntAA = window_counts(W, m, {"AA"})
    # check all (vectorized-ish in python loop is fine for 2M)
    for i in range(0, h, 97):  # sampled + endpoints
        assert cntQ[i] + cntAA[i] == m
    assert cntQ[0] + cntAA[0] == m
    assert cntQ[h - 1] + cntAA[h - 1] == m
    # full check
    assert all(cntQ[i] + cntAA[i] == m for i in range(h))
    VQ = variance_from_counts(cntQ, m)
    VAA = variance_from_counts(cntAA, m)
    assert abs(VQ - VAA) < 1e-18
    print("B OK")


def check_C(c: dict) -> None:
    # floor
    H = c["H_floor_D3"]
    assert abs(H - 2_133_094.4672291903) < 1e-6
    h_floor_int = 2_133_094
    h_above = 2_133_095
    assert D_D3(h_floor_int, c) <= 0
    assert D_D3(h_above, c) > 0
    # but BAL-AC family requires even h
    h_first_even = 2_133_096
    assert h_first_even % 2 == 0
    assert D_D3(h_first_even, c) > 0

    # just above floor: empty
    w = h_first_even // 2
    ts = t_star_D3(h_first_even, c)
    assert ts == 3_121_461
    assert ts > w - 1
    assert not holds_ineq(h_first_even, w - 1, c)
    assert not holds_quad(h_first_even, w - 1, c)

    # h=10^7 boundary-tight
    h = 10_000_000
    ts = t_star_D3(h, c)
    assert ts == 2983
    assert not holds_ineq(h, 2982, c)
    assert holds_ineq(h, 2983, c)
    assert not holds_quad(h, 2982, c)
    assert holds_quad(h, 2983, c)
    r_fail = N_D3_bound(h, 2982, c) / budget(h, c)
    r_pass = N_D3_bound(h, 2983, c) / budget(h, c)
    assert abs(r_fail - 1.0005003008690179) < 1e-12
    assert abs(r_pass - 0.9999726046541053) < 1e-12
    assert r_fail > 1.0
    assert r_pass < 1.0

    # W point (bound-form and actual-variance form)
    hW = 2_133_096
    tW = 1575
    assert not holds_ineq(hW, tW, c)
    rW_bound = N_D3_bound(hW, tW, c) / budget(hW, c)
    assert abs(rW_bound - 3.8218513440688984) < 1e-12

    # actual variance on W
    W = word_W(hW, hW // 2 - tW)
    VAA_W = variance_from_counts(window_counts(W, c["m"], {"AA"}), c["m"])
    # cross check with boundary83 reported value
    assert abs(VAA_W - 0.0005818635189864377) < 1e-12
    rW_actual = N_D3_actual(hW, tW, VAA_W, c) / budget(hW, c)
    assert abs(rW_actual - 3.3211969911618024) < 1e-9
    # also confirm complement variance
    VQ_W = variance_from_counts(window_counts(W, c["m"], Q), c["m"])
    assert abs(VQ_W - VAA_W) < 1e-15

    # reported boundary83 actual value (a bit looser string in boundary83)
    assert abs(rW_actual - 3.321196991141009) < 2e-10

    print("C OK")


def check_D(c: dict) -> None:
    # quadratic/original equivalence and monotone tail
    for h in [2_133_096, 5_000_000, 10_000_000, 17_064_756]:
        d = D_D3(h, c)
        if d <= 0:
            continue
        ts = t_star_D3(h, c)
        # equivalence around root
        for t in [max(1, ts - 3), ts - 1, ts, ts + 1, ts + 5, max(ts, h // 4)]:
            if t < 1 or t >= h // 2:
                continue
            assert holds_ineq(h, t, c) == holds_quad(h, t, c)
        # monotone tail: if holds at t, holds at t+1
        for t in range(max(1, ts - 1), min(ts + 20, h // 2 - 1)):
            if holds_ineq(h, t, c):
                assert holds_ineq(h, t + 1, c)
    print("D OK")


def check_L() -> None:
    text = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for needle in [
        "boundary83-506.md",
        "bal-pairmeter-combined-exact-boundary-506.md",
        "bal-pairmeter-aa-exact-boundary-506.md",
        "bal-combined-pair-budget-506.md",
        "joint-input-linear-goal-506.md",
        "No closure claim",
        "Q_{hat AA}",
        "t_star_D3",
    ]:
        assert needle in text, needle
    print("L OK")


def main() -> None:
    c = check_A()
    check_B(c)
    check_C(c)
    check_D(c)
    check_L()
    print("OK: bal-pairmeter-boundary84 verifier passed")


if __name__ == "__main__":
    main()
