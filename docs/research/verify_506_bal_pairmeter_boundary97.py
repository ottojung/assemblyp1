#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary97-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary97-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"
R_CONST = 59 / 56
C_B = 1 / 52500
LN8192 = math.log(8192)
L = 1000
P = 2
M_WIN = P * ((L - 1) // P)  # 998
Q_HAT_AA = ["AC", "CA", "CC"]
Q_HAT_CC = ["AA", "AC", "CA"]
Q_HAT_AC = ["AA", "CA", "CC"]
Q_HAT_CA = ["AA", "AC", "CC"]
H_FLOOR_D3 = 9 * LN8192 * L / (2 * M_WIN * C_B)


def Mval(out: str, x: str) -> float:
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
                        g += Mval(q[0], y1) * Mval(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
                arg = (r1, r2)
    return worst, arg


def word_Swt(w: int, t: int) -> str:
    return ("A" * (t + 1)) + ("C" * (t + 1)) + ("AC" * (w - t - 1))


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


V2_AA, ARG_AA = v2_for_set(Q_HAT_AA)
V2_CC, ARG_CC = v2_for_set(Q_HAT_CC)
V2_AC, ARG_AC = v2_for_set(Q_HAT_AC)
V2_CA, ARG_CA = v2_for_set(Q_HAT_CA)
V2 = V2_AA


def D_D3(h: int) -> float:
    return C_B * h ** 4 / (L * LN8192) - 9 * h ** 3 / (2 * M_WIN)


def RD_run(h: int, t: int) -> float:
    # run-singleton delta complement (Q_hat_AA/Q_hat_CC): eps_D=2t/(3*h^2), V_Q <= t^2/(h*m)
    N = LN8192 * (54 * V2 * h ** 4 / (4 * M_WIN * t * t)
                  + 9 * h ** 3 / (2 * M_WIN)
                  + (3 * R_CONST * R_CONST + 1) * h * h / t)
    B = C_B * h ** 4 / L
    return N / B


def RD_cross(h: int, t: int) -> float:
    # cross-pair delta complement (Q_hat_AC/Q_hat_CA): eps_D=2t/(3*h^2), V_Q <= r^2/(h*m)
    w = h // 2
    r = w - t
    N = LN8192 * (54 * V2 * h ** 4 / (4 * M_WIN * t * t)
                  + 9 * r * r * h ** 3 / (2 * M_WIN * t * t)
                  + (3 * R_CONST * R_CONST + 1) * h * h / t)
    B = C_B * h ** 4 / L
    return N / B


def tstar_run(h: int) -> int | None:
    D = D_D3(h)
    if D <= 0:
        return None
    A = 54 * V2 * h ** 4 / (4 * M_WIN)
    Bc = (3 * R_CONST * R_CONST + 1) * h * h
    root = (Bc + math.sqrt(Bc * Bc + 4 * A * D)) / (2 * D)
    c = math.ceil(root - 1e-15)
    while c > 1 and (D * c * c - Bc * c - A) < -1e-9:
        c += 1
    while c - 1 >= 1 and (D * (c - 1) * (c - 1) - Bc * (c - 1) - A) >= -1e-9:
        c -= 1
    return c


def tstar_cross(h: int) -> int | None:
    D = D_D3(h)
    if D <= 0:
        return None
    A = 54 * V2 * h ** 4 / (4 * M_WIN) + 9 * h ** 5 / (8 * M_WIN)
    Cc = (3 * R_CONST * R_CONST + 1) * h * h - 9 * h ** 4 / (2 * M_WIN)
    root = (Cc + math.sqrt(Cc * Cc + 4 * A * D)) / (2 * D)
    c = math.ceil(root - 1e-15)
    while c > 1 and (D * c * c - Cc * c - A) < -1e-9:
        c += 1
    while c - 1 >= 1 and (D * (c - 1) * (c - 1) - Cc * (c - 1) - A) >= -1e-9:
        c -= 1
    return c


def check_A() -> None:
    assert M_WIN == 998
    for name, val in [("AA", V2_AA), ("CC", V2_CC), ("AC", V2_AC), ("CA", V2_CA)]:
        assert abs(val - 1.0938656134488238) < 1e-15, (name, val)
    assert ARG_AA == ("A", "C")
    assert ARG_CC == ("A", "C")
    assert ARG_AC == ("A", "A")
    assert ARG_CA == ("A", "A")
    assert abs(H_FLOOR_D3 - 2133094.4672291903) < 1e-6, H_FLOOR_D3
    # floor integer boundary
    assert D_D3(2_133_094) <= 0
    assert D_D3(2_133_096) > 0
    print("A OK", "V2=", V2, "H_floor_D3=", H_FLOOR_D3)


def check_B() -> None:
    # family identities
    for w, t in [(5, 1), (5, 3), (20, 7), (1066548, 1575)]:
        s = word_Swt(w, t)
        h = 2 * w
        assert len(s) == h
        cnt = pair_counts(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == w - t
        assert cnt["CA"] == w - t
        r = w - t
        assert cnt["AA"] == h // 2 - r

    # non-mirror witnesses
    h = 10000
    w = h // 2
    t = 100
    rd_run = RD_run(h, t)
    rd_cross_mirror = RD_cross(h, w - t)
    assert abs(rd_run - 913.5098955027993) < 1e-9, rd_run
    assert abs(rd_cross_mirror - 0.3845657353610024) < 1e-12, rd_cross_mirror
    assert abs(rd_run - rd_cross_mirror) > 900

    h = 10_000_000
    w = h // 2
    t = 100
    rd_run = RD_run(h, t)
    rd_cross_mirror = RD_cross(h, w - t)
    assert abs(rd_run - 700.2089160335504) < 1e-9, rd_run
    assert abs(rd_cross_mirror - 2.800988669401422e-07) < 1e-18, rd_cross_mirror

    # structural sanity: run spatial term constant in t
    h = 10000
    w = h // 2
    # RD_run depends on t via 1/t^2 and 1/t only (plus constant)
    # RD_cross at mirror depends on (w-t)
    # just confirm not equal across several points
    for t in [1, 50, 100, 1000, 2500, 4999]:
        a = RD_run(h, t)
        b = RD_cross(h, w - t)
        if t != w - t:
            assert abs(a - b) > 1e-6, (t, a, b)
    print("B OK")


def check_C() -> None:
    # run floor obstruction; cross not floor-obstructed in the same way
    for h in [100, 1000, 2_133_094]:
        assert D_D3(h) <= 0
        assert tstar_run(h) is None

    # run is empty below/at floor (exhaustive for small h, endpoint+monotonicity logic for large)
    for h in [100, 1000]:
        w = h // 2
        for t in range(1, w):
            assert RD_run(h, t) > 1.0
    h = 2_133_094
    w = h // 2
    # run quadratic impossible when D_D3<=0 and A_D3,B_D3>0
    A = 54 * V2 * h ** 4 / (4 * M_WIN)
    Bc = (3 * R_CONST * R_CONST + 1) * h * h
    assert A > 0 and Bc > 0 and D_D3(h) <= 0
    # exhaustive impossible by quadratic sign (and check endpoint)
    assert RD_run(h, 1) > 1.0
    assert RD_run(h, w - 1) > 1.0
    assert abs(RD_run(h, w - 1) - 1.0000063731576907) < 1e-12

    # cross is NOT empty at h=2,133,094 despite D_D3<0 (downward-opening quadratic)
    assert RD_cross(h, 533_276) > 1.0
    assert RD_cross(h, 533_277) <= 1.0
    assert abs(RD_cross(h, 533_276) - 1.000006082462794) < 1e-12
    assert abs(RD_cross(h, 533_277) - 0.9999985816961207) < 1e-12
    # still an upper tail on this checked point
    assert RD_cross(h, w - 1) < 1.0
    print("C OK")


def check_D() -> None:
    # just-above-floor asymmetry
    h = 2_133_096
    w = h // 2
    assert w == 1_066_548
    ts_run = tstar_run(h)
    ts_cross = tstar_cross(h)
    assert ts_run == 3_121_461
    assert ts_cross == 533_278
    assert ts_run > w - 1
    assert ts_cross <= w - 1

    # run empty on family (endpoint check)
    assert RD_run(h, w - 1) > 1.0
    assert abs(RD_run(h, w - 1) - 1.0000054355416361) < 1e-12

    # cross boundary witnesses
    assert RD_cross(h, 533_277) > 1.0
    assert RD_cross(h, 533_278) <= 1.0
    assert abs(RD_cross(h, 533_277) - 1.0000013944639479) < 1e-12
    assert abs(RD_cross(h, 533_278) - 0.9999938937394705) < 1e-12

    # union is cross tail
    assert ts_cross == 533_278
    print("D OK")


def check_E() -> None:
    cases = [
        (3_000_000, 4922, 686_213),
        (5_000_000, 3495, 987_748),
        (8_532_376, 3056, 1_422_065),
        (10_000_000, 2983, 1_579_689),
    ]
    for h, erun, ecross in cases:
        ts_run = tstar_run(h)
        ts_cross = tstar_cross(h)
        assert ts_run == erun, (h, ts_run, erun)
        assert ts_cross == ecross, (h, ts_cross, ecross)
        assert ts_run < ts_cross
        # boundary witnesses
        assert RD_run(h, ts_run) <= 1.0
        assert RD_run(h, ts_run - 1) > 1.0
        assert RD_cross(h, ts_cross) <= 1.0
        assert RD_cross(h, ts_cross - 1) > 1.0

    # explicit witnesses from note
    h = 3_000_000
    assert abs(RD_run(h, 4921) - 1.0000919251635898) < 1e-12
    assert abs(RD_run(h, 4922) - 0.9999744806090013) < 1e-12
    assert abs(RD_cross(h, 4921) - 65631.49545033599) < 1e-6

    h = 10_000_000
    assert abs(RD_run(h, 2982) - 1.0005003008690179) < 1e-12
    assert abs(RD_run(h, 2983) - 0.9999726046541053) < 1e-12
    assert abs(RD_cross(h, 2982) - 598986.7415025068) < 0.1

    # monotonicity checks on checked h values (both ratios decreasing in t)
    for h in [2_133_096, 3_000_000, 10_000_000]:
        w = h // 2
        prev = float('inf')
        for t in range(1, w):
            v = RD_run(h, t)
            assert v <= prev + 1e-12, (h, t, prev, v)
            prev = v
        prev = float('inf')
        for t in range(1, w):
            v = RD_cross(h, t)
            assert v <= prev + 1e-12, (h, t, prev, v)
            prev = v
    print("E OK")


def check_L() -> None:
    text = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    norm = " ".join(text.split())
    for needle in [
        "No closure claim for milestone 2",
        "bal-pairmeter-boundary84-506.md",
        "bal-pairmeter-boundary85-506.md",
        "bal-pairmeter-boundary90-506.md",
        "bal-pairmeter-boundary91-506.md",
        "bal-pairmeter-boundary96-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary97.py",
        "No Lean proof.",
        "No global theorem",
    ]:
        assert needle in norm, needle
    print("L OK")


def main() -> None:
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_L()
    print("ALL OK")


if __name__ == "__main__":
    main()
