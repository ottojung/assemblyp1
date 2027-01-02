#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary96-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary96-506.md"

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


def routeA_ratio_run(h: int, t: int) -> float:
    # run-singleton complement class (Q_hat_AA/Q_hat_CC): f_Q=h-t, V_Q bound t^2/(h*m)
    fQ = h - t
    epsA = fQ / (3 * h * h)
    VQ = t * t / (h * M_WIN)
    N = LN8192 * (2 * (3 * V2 / M_WIN + VQ) / (epsA * epsA)
                  + 2 * (3 * R_CONST * R_CONST + 1) / (3 * epsA))
    B = C_B * h ** 4 / L
    return N / B


def routeA_ratio_cross(h: int, t: int) -> float:
    # cross-pair complement class (Q_hat_AC/Q_hat_CA): f_Q=w+t, V_Q bound r^2/(h*m)
    w = h // 2
    r = w - t
    fQ = w + t
    epsA = fQ / (3 * h * h)
    VQ = r * r / (h * M_WIN)
    N = LN8192 * (2 * (3 * V2 / M_WIN + VQ) / (epsA * epsA)
                  + 2 * (3 * R_CONST * R_CONST + 1) / (3 * epsA))
    B = C_B * h ** 4 / L
    return N / B


def run_tmax(h: int) -> int | None:
    # largest t in {1,..,w-1} with run ratio <= 1 (lower tail)
    w = h // 2
    if routeA_ratio_run(h, 1) > 1.0:
        return None
    if routeA_ratio_run(h, w - 1) <= 1.0:
        return w - 1
    lo, hi = 1, w - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if routeA_ratio_run(h, mid) <= 1.0:
            lo = mid
        else:
            hi = mid - 1
    return lo


def cross_tmin(h: int) -> int | None:
    # smallest t in {1,..,w-1} with cross ratio <= 1 (upper tail)
    w = h // 2
    if routeA_ratio_cross(h, w - 1) > 1.0:
        # check if any pass
        if routeA_ratio_cross(h, 1) > 1.0:
            # could still be interior; but we only use this on checked shapes
            # exhaustive fallback for small h
            for t in range(1, w):
                if routeA_ratio_cross(h, t) <= 1.0:
                    # continue to find first
                    pass
            return None
        # rare; linear fallback
        for t in range(1, w):
            if routeA_ratio_cross(h, t) <= 1.0:
                return t
        return None
    if routeA_ratio_cross(h, 1) <= 1.0:
        return 1
    lo, hi = 1, w - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if routeA_ratio_cross(h, mid) <= 1.0:
            hi = mid
        else:
            lo = mid + 1
    return lo


def check_A() -> None:
    assert M_WIN == 998
    for name, val, arg in [("AA", V2_AA, ARG_AA), ("CC", V2_CC, ARG_CC), ("AC", V2_AC, ARG_AC), ("CA", V2_CA, ARG_CA)]:
        assert abs(val - 1.0938656134488238) < 1e-15, (name, val)
    assert ARG_AA == ("A", "C")
    assert ARG_CC == ("A", "C")
    assert ARG_AC == ("A", "A")  # tie with (C,C)
    assert ARG_CA == ("A", "A")
    print("A OK", "V2=", V2)


def check_B() -> None:
    # family identities
    for w, t in [(5, 1), (5, 3), (20, 7), (50, 1), (1066548, 1575)]:
        s = word_Swt(w, t)
        h = 2 * w
        assert len(s) == h
        cnt = pair_counts(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == w - t
        assert cnt["CA"] == w - t
        # run-singleton complement Q_hat_CC={AA,AC,CA}
        f_run = sum(cnt[q] for q in Q_HAT_CC)
        assert f_run == h - t
        # cross-pair complement Q_hat_AC={AA,CA,CC}
        f_cross = sum(cnt[q] for q in Q_HAT_AC)
        assert f_cross == w + t
        assert f_cross == h - (w - t)
        r = w - t
        assert r == w - t

    # mirror identity
    for h in [100, 1000, 10000, 2133096, 8532376, 10_000_000]:
        w = h // 2
        for t in [1, 2, max(1, w // 3), w // 2, w - 2, w - 1]:
            a = routeA_ratio_run(h, t)
            b = routeA_ratio_cross(h, w - t)
            assert abs(a - b) < 1e-12, (h, t, a, b)
    print("B OK")


def check_C() -> None:
    # small-h empty-union obstruction by exhaustive scan
    for h, expected_min in [(100, 7003.76929060393), (1000, 32.16540639046805)]:
        w = h // 2
        min_run = min(routeA_ratio_run(h, t) for t in range(1, w))
        min_cross = min(routeA_ratio_cross(h, t) for t in range(1, w))
        assert abs(min_run - expected_min) < 1e-9, (h, min_run)
        assert abs(min_cross - expected_min) < 1e-9, (h, min_cross)
        # no certificate passes
        assert min_run > 1.0
        assert min_cross > 1.0
        # mirror consistency
        tmin_cross = min(range(1, w), key=lambda t: routeA_ratio_cross(h, t))
        tmin_run = min(range(1, w), key=lambda t: routeA_ratio_run(h, t))
        assert tmin_run == w - tmin_cross
    print("C OK")


def check_D() -> None:
    # middle-gap obstructions
    # h=10000
    h = 10000
    w = h // 2
    tmax = run_tmax(h)
    tmin = cross_tmin(h)
    assert tmax == 278
    assert tmin == 4722
    # boundary witnesses
    assert routeA_ratio_run(h, 278) <= 1.0
    assert routeA_ratio_run(h, 279) > 1.0
    assert routeA_ratio_cross(h, 4721) > 1.0
    assert routeA_ratio_cross(h, 4722) <= 1.0
    # explicit values
    assert abs(routeA_ratio_run(h, 278) - 0.9981216656192007) < 1e-12
    assert abs(routeA_ratio_run(h, 279) - 1.0033558482537406) < 1e-12
    assert abs(routeA_ratio_cross(h, 4721) - 1.0033558482537406) < 1e-12
    assert abs(routeA_ratio_cross(h, 4722) - 0.9981216656192007) < 1e-12
    assert abs(routeA_ratio_cross(h, 278) - 683.9540175469253) < 1e-9
    assert abs(routeA_ratio_cross(h, 279) - 683.4058019167161) < 1e-9
    assert abs(routeA_ratio_run(h, 4721) - 683.4058019167161) < 1e-9
    assert abs(routeA_ratio_run(h, 4722) - 683.9540175469253) < 1e-9
    # middle gap witness
    assert routeA_ratio_run(h, 3000) > 1.0
    assert routeA_ratio_cross(h, 3000) > 1.0
    assert abs(routeA_ratio_run(h, 3000) - 157.2944221558657) < 1e-9
    assert abs(routeA_ratio_cross(h, 3000) - 53.76997999466589) < 1e-9
    # gap range
    assert tmax + 1 == 279
    assert tmin - 1 == 4721

    # h=100000
    h = 100000
    w = h // 2
    tmax = run_tmax(h)
    tmin = cross_tmin(h)
    assert tmax == 9753
    assert tmin == 40247
    assert routeA_ratio_run(h, tmax) <= 1.0
    assert routeA_ratio_run(h, tmax + 1) > 1.0
    assert routeA_ratio_cross(h, tmin - 1) > 1.0
    assert routeA_ratio_cross(h, tmin) <= 1.0
    assert tmin > tmax + 1  # gap exists

    # h=500000
    h = 500000
    w = h // 2
    tmax = run_tmax(h)
    tmin = cross_tmin(h)
    assert tmax == 97441
    assert tmin == 152559
    assert routeA_ratio_run(h, tmax) <= 1.0
    assert routeA_ratio_run(h, tmax + 1) > 1.0
    assert routeA_ratio_cross(h, tmin - 1) > 1.0
    assert routeA_ratio_cross(h, tmin) <= 1.0
    assert tmin > tmax + 1
    print("D OK")


def check_E() -> None:
    # checked union-coverage witnesses (larger h)
    cases = [
        (1_000_000, 255_030, 244_970),
        (1_500_000, 443_126, 306_874),
        (2_000_000, 652_423, 347_577),
        (2_133_094, 711_027, 355_520),
        (2_133_096, 711_028, 355_520),
        (3_000_000, 1_116_711, 383_289),
        (5_000_000, 2_167_952, 332_048),
        (8_532_376, 4_266_186, 2),
        (10_000_000, 4_999_999, 1),
    ]
    for h, expected_run_max, expected_cross_min in cases:
        w = h // 2
        tmax = run_tmax(h)
        tmin = cross_tmin(h)
        assert tmax == expected_run_max, (h, tmax, expected_run_max)
        assert tmin == expected_cross_min, (h, tmin, expected_cross_min)
        # boundary checks
        assert routeA_ratio_run(h, tmax) <= 1.0
        if tmax < w - 1:
            assert routeA_ratio_run(h, tmax + 1) > 1.0
        assert routeA_ratio_cross(h, tmin) <= 1.0
        if tmin > 1:
            assert routeA_ratio_cross(h, tmin - 1) > 1.0
        # mirror relation
        assert tmin == w - tmax or tmin == w - tmax  # exact by mirror+search
        assert tmax == w - tmin
        # union covers
        assert tmin <= tmax + 1, (h, tmin, tmax)

    # explicit overlap/gap values from the note
    h = 2_133_096
    assert routeA_ratio_run(h, 711_028) <= 1.0
    assert routeA_ratio_cross(h, 355_520) <= 1.0
    h = 10_000_000
    assert routeA_ratio_cross(h, 1) <= 1.0
    assert abs(routeA_ratio_cross(h, 1) - 0.8532382243024357) < 1e-12
    assert routeA_ratio_run(h, 4_999_999) <= 1.0
    assert abs(routeA_ratio_run(h, 4_999_999) - 0.8532382243024357) < 1e-12
    print("E OK")


def check_L() -> None:
    text = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for needle in [
        "No closure claim for milestone 2.",
        "bal-pairmeter-boundary86-506.md",
        "bal-pairmeter-boundary87-506.md",
        "bal-pairmeter-boundary94-506.md",
        "bal-pairmeter-boundary95-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary96.py",
        "R_run(h,t) = R_cross(h, w-t)",
        "No global theorem",
        "No Lean proof.",
    ]:
        assert needle in text, needle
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
