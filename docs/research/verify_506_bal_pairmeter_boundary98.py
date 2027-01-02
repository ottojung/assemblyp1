#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary98-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary98-506.md"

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


V2_AA, _ = v2_for_set(Q_HAT_AA)
V2_CC, _ = v2_for_set(Q_HAT_CC)
V2_AC, _ = v2_for_set(Q_HAT_AC)
V2_CA, _ = v2_for_set(Q_HAT_CA)
V2 = V2_AA


def D_D3(h: int) -> float:
    return C_B * h ** 4 / (L * LN8192) - 9 * h ** 3 / (2 * M_WIN)


def R_run_route(h: int, t: int) -> float:
    fQ = h - t
    eps = fQ / (3 * h * h)
    VQ = t * t / (h * M_WIN)
    N = (2 * (3 * V2 / M_WIN + VQ) / (eps * eps) + 2 * (3 * R_CONST * R_CONST + 1) / (3 * eps)) * LN8192
    B = C_B * h ** 4 / L
    return N / B


def R_cross_route(h: int, t: int) -> float:
    w = h // 2
    r = w - t
    fQ = w + t
    eps = fQ / (3 * h * h)
    VQ = r * r / (h * M_WIN)
    N = (2 * (3 * V2 / M_WIN + VQ) / (eps * eps) + 2 * (3 * R_CONST * R_CONST + 1) / (3 * eps)) * LN8192
    B = C_B * h ** 4 / L
    return N / B


def RD_run(h: int, t: int) -> float:
    N = LN8192 * (54 * V2 * h ** 4 / (4 * M_WIN * t * t)
                  + 9 * h ** 3 / (2 * M_WIN)
                  + (3 * R_CONST * R_CONST + 1) * h * h / t)
    B = C_B * h ** 4 / L
    return N / B


def RD_cross(h: int, t: int) -> float:
    w = h // 2
    r = w - t
    N = LN8192 * (54 * V2 * h ** 4 / (4 * M_WIN * t * t)
                  + 9 * r * r * h ** 3 / (2 * M_WIN * t * t)
                  + (3 * R_CONST * R_CONST + 1) * h * h / t)
    B = C_B * h ** 4 / L
    return N / B


def find_run_route_max(h: int) -> int:
    w = h // 2
    lo, hi = 1, w - 1
    if R_run_route(h, 1) > 1:
        return 0
    if R_run_route(h, hi) <= 1:
        return hi
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if R_run_route(h, mid) <= 1:
            lo = mid
        else:
            hi = mid - 1
    return lo


def find_cross_route_min(h: int) -> int:
    w = h // 2
    lo, hi = 1, w - 1
    if R_cross_route(h, hi) > 1:
        return w
    if R_cross_route(h, 1) <= 1:
        return 1
    while lo < hi:
        mid = (lo + hi) // 2
        if R_cross_route(h, mid) <= 1:
            hi = mid
        else:
            lo = mid + 1
    return lo


def find_run_delta_min(h: int) -> int | None:
    w = h // 2
    if RD_run(h, w - 1) > 1:
        return None
    lo, hi = 1, w - 1
    if RD_run(h, 1) <= 1:
        return 1
    while lo < hi:
        mid = (lo + hi) // 2
        if RD_run(h, mid) <= 1:
            hi = mid
        else:
            lo = mid + 1
    return lo


def find_cross_delta_min(h: int) -> int | None:
    w = h // 2
    if RD_cross(h, w - 1) > 1:
        return None
    lo, hi = 1, w - 1
    if RD_cross(h, 1) <= 1:
        return 1
    while lo < hi:
        mid = (lo + hi) // 2
        if RD_cross(h, mid) <= 1:
            hi = mid
        else:
            lo = mid + 1
    return lo


def check_A() -> None:
    assert M_WIN == 998
    for name, val in [("AA", V2_AA), ("CC", V2_CC), ("AC", V2_AC), ("CA", V2_CA)]:
        assert abs(val - 1.0938656134488238) < 1e-15, (name, val)
    assert abs(H_FLOOR_D3 - 2133094.4672291903) < 1e-6, H_FLOOR_D3
    assert D_D3(2_133_094) <= 0
    assert D_D3(2_133_096) > 0
    print("A OK", "V2=", V2, "H_floor_D3=", H_FLOOR_D3)


def check_B() -> None:
    # family identities
    for w, t in [(5, 1), (5, 3), (20, 7), (5000, 3000)]:
        s = word_Swt(w, t)
        h = 2 * w
        assert len(s) == h
        cnt = pair_counts(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == w - t
        assert cnt["CA"] == w - t
    # B96 mirror identity
    for h, t in [(10000, 100), (10000, 3000), (100000, 25000), (1000000, 123456)]:
        w = h // 2
        assert abs(R_run_route(h, t) - R_cross_route(h, w - t)) < 1e-10, (h, t)
    print("B OK")


def check_C() -> None:
    # all-four empty union at small h
    for h, tmid in [(100, 25), (1000, 250)]:
        w = h // 2
        vals = [R_run_route(h, tmid), R_cross_route(h, tmid), RD_run(h, tmid), RD_cross(h, tmid)]
        assert all(v > 1 for v in vals), (h, vals)
    assert abs(R_run_route(100, 25) - 19920.63033249463) < 1e-6
    assert abs(R_cross_route(100, 25) - 19920.63033249463) < 1e-6
    assert abs(RD_run(100, 25) - 40724.57029020984) < 1e-5
    assert abs(RD_cross(100, 25) - 40724.57029020984) < 1e-5
    assert abs(R_run_route(1000, 250) - 1003.2819147217854) < 1e-9
    assert abs(R_cross_route(1000, 250) - 1003.2819147217854) < 1e-9
    assert abs(RD_run(1000, 250) - 2253.287460166114) < 1e-8
    assert abs(RD_cross(1000, 250) - 2253.287460166114) < 1e-8

    # B96 thresholds (empty route-A union)
    assert find_run_route_max(100) == 0
    assert find_cross_route_min(100) == 50
    assert find_run_route_max(1000) == 0
    assert find_cross_route_min(1000) == 500
    # delta run empty by floor; delta cross also empty at these h
    assert D_D3(100) <= 0
    assert D_D3(1000) <= 0
    assert find_run_delta_min(100) is None
    assert find_run_delta_min(1000) is None
    assert find_cross_delta_min(100) is None
    assert find_cross_delta_min(1000) is None
    print("C OK")


def check_D() -> None:
    # h=10000
    h = 10000
    assert find_run_route_max(h) == 278
    assert find_cross_route_min(h) == 4722
    assert find_run_delta_min(h) is None  # D_D3 < 0 and endpoint fails
    assert D_D3(h) < 0
    assert find_cross_delta_min(h) == 4733
    # containment
    assert 4733 >= 4722
    # explicit all-four-fail gap witnesses
    cases = [
        (279, 1.0033558482537406, 683.4058019167161, 303.3092047774293, 61165.87278587264),
        (3000, 157.2944221558657, 53.76997999466589, 214.0940476988289, 95.5887995194294),
        (4721, 683.4058019167161, 1.0033558482537406, 213.6278563059678, 1.0633996716965497),
    ]
    for t, erun, ecross, edrun, edcross in cases:
        vals = [R_run_route(h, t), R_cross_route(h, t), RD_run(h, t), RD_cross(h, t)]
        exps = [erun, ecross, edrun, edcross]
        for v, e in zip(vals, exps):
            tol = 1e-6 if e > 1000 else 1e-9
            assert abs(v - e) < tol, (h, t, v, e)
        assert all(v > 1 for v in vals), (h, t, vals)
    # boundary witnesses
    assert R_run_route(h, 278) <= 1
    assert R_run_route(h, 279) > 1
    assert R_cross_route(h, 4722) <= 1
    assert R_cross_route(h, 4721) > 1
    assert RD_cross(h, 4733) <= 1
    assert RD_cross(h, 4732) > 1

    # h=100000
    h = 100000
    assert find_run_route_max(h) == 9753
    assert find_cross_route_min(h) == 40247
    assert find_run_delta_min(h) is None
    assert find_cross_delta_min(h) == 41117
    assert 41117 >= 40247
    t = 25000
    vals = [R_run_route(h, t), R_cross_route(h, t), RD_run(h, t), RD_cross(h, t)]
    exps = [9.485403063350171, 9.485403063350171, 21.34215279568993, 21.34215279568993]
    for v, e in zip(vals, exps):
        assert abs(v - e) < 1e-9, (h, t, v, e)
    assert all(v > 1 for v in vals)

    # h=500000
    h = 500000
    assert find_run_route_max(h) == 97441
    assert find_cross_route_min(h) == 152559
    assert find_run_delta_min(h) is None
    assert find_cross_delta_min(h) == 168454
    assert 168454 >= 152559
    t = 125000
    vals = [R_run_route(h, t), R_cross_route(h, t), RD_run(h, t), RD_cross(h, t)]
    exps = [1.896283124431474, 1.896283124431474, 4.2666369971960325, 4.2666369971960325]
    for v, e in zip(vals, exps):
        assert abs(v - e) < 1e-12, (h, t, v, e)
    assert all(v > 1 for v in vals)
    print("D OK")


def check_E() -> None:
    # checked containment U_RD subset U_RA, hence U_all = U_RA
    cases = [
        # (h, runA_max, crossA_min, runD_min_or_None, crossD_min_or_None)
        (100, 0, 50, None, None),
        (1000, 0, 500, None, None),
        (10000, 278, 4722, None, 4733),
        (100000, 9753, 40247, None, 41117),
        (500000, 97441, 152559, None, 168454),
        (1000000, 255030, 244970, None, 296796),
        (1500000, 443126, 306874, None, 407930),
        (2000000, 652423, 347577, None, 508057),
        (2133094, 711027, 355520, None, 533277),
        (2133096, 711028, 355520, None, 533278),
        (3000000, 1116711, 383289, 4922, 686213),
        (5000000, 2167952, 332048, 3495, 987748),
        (8532376, 4266186, 2, 3056, 1422065),
        (10000000, 4999999, 1, 2983, 1579689),
    ]
    for h, erunA, ecrossA, erunD, ecrossD in cases:
        runA = find_run_route_max(h)
        crossA = find_cross_route_min(h)
        runD = find_run_delta_min(h)
        crossD = find_cross_delta_min(h)
        assert runA == erunA, (h, runA, erunA)
        assert crossA == ecrossA, (h, crossA, ecrossA)
        assert runD == erunD, (h, runD, erunD)
        assert crossD == ecrossD, (h, crossD, ecrossD)

        # containment checks
        w = h // 2
        # route-A union coverage
        # delta cross subset of route-A cross (or both empty)
        if crossD is not None:
            assert crossD >= crossA, (h, crossD, crossA)
            # witness: crossD is in route-A cross
            assert R_cross_route(h, crossD) <= 1 + 1e-12
            # and crossD-? not needed; just containment
        # delta run subset of route-A union
        if runD is not None:
            # runD is certified by delta run; must be certified by route-A union
            in_runA = runD <= runA
            in_crossA = runD >= crossA
            assert in_runA or in_crossA, (h, runD, runA, crossA)
            # direct witness
            assert (R_run_route(h, runD) <= 1 + 1e-12) or (R_cross_route(h, runD) <= 1 + 1e-12)

        # For gap cases, verify the gap is exactly as stated
        if runA > 0 and crossA <= w - 1 and crossA > runA + 1:
            # there is a gap
            gap_lo = runA + 1
            gap_hi = crossA - 1
            # all four fail at gap endpoints
            for t in [gap_lo, gap_hi]:
                assert R_run_route(h, t) > 1
                assert R_cross_route(h, t) > 1
                assert (runD is None) or (RD_run(h, t) > 1)
                assert (crossD is None) or (RD_cross(h, t) > 1)

    # full-coverage cases
    for h in [1000000, 1500000, 2000000, 2133094, 2133096, 3000000, 5000000, 8532376, 10000000]:
        runA = find_run_route_max(h)
        crossA = find_cross_route_min(h)
        w = h // 2
        assert crossA <= runA + 1, (h, runA, crossA)  # overlap or meet => full cover
    print("E OK")


def check_F() -> None:
    # strict containment witnesses: route-A passes, all delta fail
    # h=10000,t=100
    h, t = 10000, 100
    assert R_run_route(h, t) < 1
    assert abs(R_run_route(h, t) - 0.3768777683096477) < 1e-12
    assert RD_run(h, t) > 1
    assert abs(RD_run(h, t) - 913.5098955027993) < 1e-9
    assert RD_cross(h, t) > 1
    assert abs(RD_cross(h, t) - 512856.1820305086) < 1e-3
    assert R_cross_route(h, t) > 1

    # h=2133094,t=533276
    h, t = 2133094, 533276
    assert R_run_route(h, t) < 1
    assert R_cross_route(h, t) < 1
    assert abs(R_run_route(h, t) - 0.4444610384837812) < 1e-12
    assert abs(R_cross_route(h, t) - 0.44444992605518463) < 1e-12
    assert RD_run(h, t) > 1
    assert RD_cross(h, t) > 1
    assert abs(RD_run(h, t) - 1.0000248343948337) < 1e-12
    assert abs(RD_cross(h, t) - 1.000006082462794) < 1e-12

    # at 533277 cross delta passes but route-A also passes
    t = 533277
    assert RD_cross(h, t) <= 1
    assert abs(RD_cross(h, t) - 0.9999985816961207) < 1e-12
    assert R_cross_route(h, t) < 1
    assert R_run_route(h, t) < 1
    print("F OK")


def check_L() -> None:
    text = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    norm = " ".join(text.split())
    for needle in [
        "No closure claim for milestone 2",
        "bal-pairmeter-boundary96-506.md",
        "bal-pairmeter-boundary97-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary98.py",
        "No Lean proof.",
        "No global theorem",
        "U_RD subset U_RA",
    ]:
        assert needle in norm, needle
    print("L OK")


def main() -> None:
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_L()
    print("ALL OK")


if __name__ == "__main__":
    main()
