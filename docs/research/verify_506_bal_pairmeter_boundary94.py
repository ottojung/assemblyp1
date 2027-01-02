#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary94-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary94-506.md"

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
Q_HAT_CA = ["AA", "AC", "CC"]
Q_HAT_AC = ["AA", "CA", "CC"]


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


V2_Q, V2_ARG = v2_for_set(Q_HAT_CA)
V2_Q_AC, V2_ARG_AC = v2_for_set(Q_HAT_AC)


def routeA_ratio(h: int, t: int) -> float:
    w = h // 2
    r = w - t
    fQ = w + t
    epsA = fQ / (3 * h * h)
    VQ_bound = r * r / (h * M_WIN)
    N = LN8192 * (2 * (3 * V2_Q / M_WIN + VQ_bound) / (epsA * epsA)
                  + 2 * (3 * R_CONST * R_CONST + 1) / (3 * epsA))
    B = C_B * h ** 4 / L
    return N / B


def delta_ratio(h: int, t: int) -> float:
    r = h // 2 - t
    N = (54 * V2_Q * h ** 4 / (4 * M_WIN * t * t)
         + 9 * r * r * h ** 3 / (2 * M_WIN * t * t)
         + (3 * R_CONST * R_CONST + 1) * h ** 2 / t) * LN8192
    B = C_B * h ** 4 / L
    return N / B


def D_D3(h: int) -> float:
    return C_B * h ** 4 / (L * LN8192) - 9 * h ** 3 / (2 * M_WIN)


def A_hatCA(h: int) -> float:
    return 54 * V2_Q * h ** 4 / (4 * M_WIN) + 9 * h ** 5 / (8 * M_WIN)


def C_hatCA(h: int) -> float:
    return (3 * R_CONST * R_CONST + 1) * h ** 2 - 9 * h ** 4 / (2 * M_WIN)


def tstar_delta(h: int) -> int | None:
    w = h // 2
    if delta_ratio(h, w - 1) > 1.0:
        for t in range(1, w):
            if delta_ratio(h, t) <= 1.0:
                return t
        return None
    if delta_ratio(h, 1) <= 1.0:
        return 1
    lo, hi = 1, w - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if delta_ratio(h, mid) <= 1.0:
            hi = mid
        else:
            lo = mid + 1
    return lo


def routeA_tstar(h: int) -> int | None:
    w = h // 2
    if routeA_ratio(h, w - 1) > 1.0:
        for t in range(1, w):
            if routeA_ratio(h, t) <= 1.0:
                return t
        return None
    if routeA_ratio(h, 1) <= 1.0:
        return 1
    lo, hi = 1, w - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if routeA_ratio(h, mid) <= 1.0:
            hi = mid
        else:
            lo = mid + 1
    return lo


def check_A() -> None:
    assert M_WIN == 998
    assert abs(V2_Q - 1.0938656134488238) < 1e-15
    assert V2_ARG == ("A", "A")
    assert abs(V2_Q_AC - V2_Q) < 1e-15
    # argmax may differ by symmetry representation; value equality is the sanity check
    H_routeA = 18 * LN8192 * L / (M_WIN * C_B)
    H_d3 = 9 * LN8192 * L / (2 * M_WIN * C_B)
    assert abs(H_routeA - 8_532_377.868916761) < 1e-6
    assert abs(H_d3 - 2_133_094.4672291903) < 1e-6
    print("A OK", "V2_Q_hat_CA=", V2_Q, "argmax=", V2_ARG, "H_routeA=", H_routeA, "H_D3=", H_d3)


def check_B() -> None:
    # family/complement identities
    for w, t in [(5, 1), (5, 3), (20, 7), (50, 1), (1066548, 1575)]:
        s = word_Swt(w, t)
        h = 2 * w
        assert len(s) == h
        cnt = pair_counts(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == w - t
        assert cnt["CA"] == w - t
        fQ = sum(cnt[q] for q in Q_HAT_CA)
        assert fQ == w + t
        assert fQ == h - (w - t)
        deltaQ = P * fQ - 1 * h  # n_Q=1
        assert deltaQ == 2 * t
    print("B OK")


def check_C() -> None:
    # B89 route-A witnesses (imported boundary values)
    h = 2_133_096
    tsr = routeA_tstar(h)
    assert tsr == 355_520
    assert routeA_ratio(h, 355_519) > 1.0
    assert routeA_ratio(h, 355_520) <= 1.0
    assert abs(routeA_ratio(h, 355_519) - 1.0000004701932292) < 1e-12
    assert abs(routeA_ratio(h, 355_520) - 0.9999962510093213) < 1e-12

    h = 8_532_376
    assert routeA_tstar(h) == 2
    assert abs(routeA_ratio(h, 1) - 1.00000081986722) < 1e-12
    assert abs(routeA_ratio(h, 2) - 0.9999998822624246) < 1e-12

    h = 8_532_378
    assert routeA_tstar(h) == 2
    assert abs(routeA_ratio(h, 1) - 1.0000005854656453) < 1e-12
    assert abs(routeA_ratio(h, 2) - 0.9999996478612889) < 1e-12

    h = 10_000_000
    assert routeA_tstar(h) == 1
    assert abs(routeA_ratio(h, 1) - 0.8532382243024357) < 1e-12

    # B90 delta-precision witnesses (direct ratio formula)
    h = 2_133_096
    tsd = tstar_delta(h)
    assert tsd == 533_278
    assert delta_ratio(h, 533_277) > 1.0
    assert delta_ratio(h, 533_278) <= 1.0
    assert abs(delta_ratio(h, 533_277) - 1.0000013944639479) < 1e-12
    assert abs(delta_ratio(h, 533_278) - 0.9999938937394705) < 1e-12

    h = 10_000_000
    tsd = tstar_delta(h)
    assert tsd == 1_579_689
    assert delta_ratio(h, 1_579_688) > 1.0
    assert delta_ratio(h, 1_579_689) <= 1.0
    assert abs(delta_ratio(h, 1_579_688) - 1.0000002706896662) < 1e-12
    assert abs(delta_ratio(h, 1_579_689) - 0.9999984198780625) < 1e-12
    print("C OK")


def check_D() -> None:
    # Comparison on checked points: both upper-tail on BAL-AC range, route-A strictly easier.
    checked = [2_133_094, 2_133_096, 3_000_000, 5_000_000, 8_532_376, 8_532_378, 10_000_000]
    for h in checked:
        w = h // 2
        tsr = routeA_tstar(h)
        tsd = tstar_delta(h)
        assert tsr is not None
        assert tsd is not None
        # both are upper-tail on checked range: fail below, pass at/above threshold
        assert tsr == 1 or routeA_ratio(h, tsr - 1) > 1.0
        assert routeA_ratio(h, tsr) <= 1.0
        assert routeA_ratio(h, w - 1) <= 1.0
        assert delta_ratio(h, tsd - 1) > 1.0
        assert delta_ratio(h, tsd) <= 1.0
        assert delta_ratio(h, w - 1) <= 1.0
        # route-A strictly easier (smaller threshold) on this checked point
        assert tsr < tsd, (h, tsr, tsd)
        # explicit gap witness: route-A passes, delta fails at route-A threshold
        assert routeA_ratio(h, tsr) <= 1.0
        assert delta_ratio(h, tsr) > 1.0

    # explicit gap witnesses (route-A pass / delta fail)
    gap_witnesses = [
        (2_133_094, 355_520),
        (2_133_096, 355_520),
        (3_000_000, 383_289),
        (5_000_000, 332_048),
        (8_532_376, 2),
        (10_000_000, 1),
        (10_000_000, 1_579_688),
    ]
    for h, t in gap_witnesses:
        assert routeA_ratio(h, t) <= 1.0
        assert delta_ratio(h, t) > 1.0

    # D_D3<=0 case is NOT a delta all-t obstruction (direct formula check);
    # it is still an upper-tail feasible region on BAL-AC.
    h = 2_133_094
    assert D_D3(h) <= 0
    assert delta_ratio(h, 533_276) > 1.0
    assert delta_ratio(h, 533_277) <= 1.0
    # but passes at large t
    assert delta_ratio(h, h // 2 - 1) < 1.0

    # no delta-pass/routeA-fail found on checked grid
    for h in [2_133_096, 3_000_000, 5_000_000, 8_532_376, 10_000_000, 20_000_000]:
        w = h // 2
        for t in [1, 2, 10, 100, 1000, w // 4, w // 2, w - 1]:
            if t < 1 or t >= w:
                continue
            if delta_ratio(h, t) <= 1.0:
                assert routeA_ratio(h, t) <= 1.0
    print("D OK")


def check_E() -> None:
    # sanity: monotone upper-tail behavior on sampled points around thresholds
    for h in [2_133_096, 3_000_000, 10_000_000]:
        w = h // 2
        tsr = routeA_tstar(h)
        tsd = tstar_delta(h)
        for t in [max(1, tsr - 2), tsr - 1, tsr, tsr + 1, min(w - 1, tsr + 10)]:
            if t < 1 or t >= w:
                continue
            if t >= tsr:
                assert routeA_ratio(h, t) <= 1.0
            else:
                assert routeA_ratio(h, t) > 1.0
        for t in [max(1, tsd - 2), tsd - 1, tsd, tsd + 1, min(w - 1, tsd + 10)]:
            if t < 1 or t >= w:
                continue
            if t >= tsd:
                assert delta_ratio(h, t) <= 1.0
            else:
                assert delta_ratio(h, t) > 1.0
    print("E OK")


def check_L() -> None:
    base = Path(__file__).resolve().parents[2]
    text = (base / "docs" / "research" / NOTE).read_text(encoding="utf-8")
    for needle in [
        "B94-COMP",
        "No closure claim",
        "Q_{hat CA}",
        "route-A",
        "delta-precision",
        "fail-closed",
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
    print("verify_506_bal_pairmeter_boundary94: OK")


if __name__ == "__main__":
    main()
