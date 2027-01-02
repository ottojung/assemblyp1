#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary93-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary93-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"
RHO = 3307 / 3136
R_CONST = 59 / 56
C_B = 1 / 52500
LN8192 = math.log(8192)
L = 1000
P = 2
M_WIN = P * ((L - 1) // P)  # 998

Q_HAT_AA = ["AC", "CA", "CC"]
Q_HAT_CC = ["AA", "AC", "CA"]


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
    # S_{w,t} = A^{t+1} C^{t+1} (AC)^{w-t-1}
    return ("A" * (t + 1)) + ("C" * (t + 1)) + ("AC" * (w - t - 1))


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def window_counts(s: str, m: int, Q: set[str]) -> list[int]:
    h = len(s)
    ss = s + s[: m + 1]
    pref = [0] * (len(ss))
    for i in range(len(ss) - 1):
        q = ss[i] + ss[i + 1]
        pref[i + 1] = pref[i] + (1 if q in Q else 0)
    return [pref[start + m] - pref[start] for start in range(h)]


def variance_from_counts(counts: list[int], m: int) -> float:
    mean = sum(counts) / len(counts)
    return sum((v - mean) ** 2 for v in counts) / len(counts) / (m * m)


V2_Q = v2_for_set(Q_HAT_AA)[0]
V2_Q_CC = v2_for_set(Q_HAT_CC)[0]


def routeA_ratio(h: int, t: int) -> float:
    fQ = h - t
    N = (
        54 * V2_Q * h**4 / (M_WIN * fQ**2)
        + 18 * t * t * h**3 / (M_WIN * fQ**2)
        + 2 * (3 * R_CONST * R_CONST + 1) * h * h / fQ
    ) * LN8192
    B = C_B * h**4 / L
    return N / B


def delta_ratio(h: int, t: int) -> float:
    D_D3 = C_B * h**4 / (L * LN8192) - 9 * h**3 / (2 * M_WIN)
    A_D3 = 54 * V2_Q * h**4 / (4 * M_WIN)
    B_D3 = (3 * R_CONST * R_CONST + 1) * h * h
    return (A_D3 / (t * t) + B_D3 / t) / D_D3


def routeA_ratio_cc(h: int, t: int) -> float:
    fQ = h - t
    N = (
        54 * V2_Q_CC * h**4 / (M_WIN * fQ**2)
        + 18 * t * t * h**3 / (M_WIN * fQ**2)
        + 2 * (3 * R_CONST * R_CONST + 1) * h * h / fQ
    ) * LN8192
    B = C_B * h**4 / L
    return N / B


def delta_ratio_cc(h: int, t: int) -> float:
    D_D3 = C_B * h**4 / (L * LN8192) - 9 * h**3 / (2 * M_WIN)
    A_D3 = 54 * V2_Q_CC * h**4 / (4 * M_WIN)
    B_D3 = (3 * R_CONST * R_CONST + 1) * h * h
    return (A_D3 / (t * t) + B_D3 / t) / D_D3


def tstar_d(h: int) -> int | None:
    D_D3 = C_B * h**4 / (L * LN8192) - 9 * h**3 / (2 * M_WIN)
    if D_D3 <= 0:
        return None
    A_D3 = 54 * V2_Q * h**4 / (4 * M_WIN)
    B_D3 = (3 * R_CONST * R_CONST + 1) * h * h
    disc = B_D3 * B_D3 + 4 * A_D3 * D_D3
    return math.ceil((B_D3 + math.sqrt(disc)) / (2 * D_D3))


def routeA_max_t(h: int) -> int:
    w = h // 2
    lo, hi = 1, w - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if routeA_ratio(h, mid) <= 1.0:
            lo = mid
        else:
            hi = mid - 1
    return lo


def check_A() -> None:
    v2_q, arg = v2_for_set(Q_HAT_AA)
    v2_cc, arg_cc = v2_for_set(Q_HAT_CC)
    assert abs(v2_q - 1.0938656134488238) < 1e-15
    assert arg == ("A", "C")
    assert abs(v2_cc - 1.0938656134488238) < 1e-15
    assert arg_cc == ("A", "C")
    assert abs(v2_q - v2_cc) < 1e-15
    assert M_WIN == 998
    H_routeA = 18 * LN8192 * L / (M_WIN * C_B)
    H_d3 = 9 * LN8192 * L / (2 * M_WIN * C_B)
    assert abs(H_routeA - 8_532_377.868916761) < 1e-6
    assert abs(H_d3 - 2_133_094.4672291903) < 1e-6
    # checked coefficient identity on representative points
    for h, t in [(2_133_096, 1), (2_133_096, 711_028), (3_000_000, 1_116_712), (10_000_000, 2_983)]:
        assert abs(routeA_ratio(h, t) - routeA_ratio_cc(h, t)) < 1e-18
        assert abs(delta_ratio(h, t) - delta_ratio_cc(h, t)) < 1e-18
    print("A OK", "V2_Q_hat_AA=", v2_q, "argmax=", arg, "V2_Q_hat_CC=", v2_cc)


def check_B() -> None:
    # family/complement identities on representative BAL-AC words
    for w, t in [(5, 1), (5, 3), (20, 7), (50, 1)]:
        s = word_Swt(w, t)
        h = 2 * w
        assert len(s) == h
        cnt = pair_counts(s)
        assert cnt["AA"] == t
        assert cnt["CC"] == t
        assert cnt["AC"] == w - t
        assert cnt["CA"] == w - t
        Q = {"AC", "CA", "CC"}
        fQ = sum(cnt[q] for q in Q)
        assert fQ == h - t
        deltaQ = P * fQ - 2 * h  # n_Q=2
        assert deltaQ == -2 * t
        # pointwise complement: V_Q = V_AA
        m = M_WIN if h >= M_WIN else 4
        VQ = variance_from_counts(window_counts(s, m, Q), m)
        VAA = variance_from_counts(window_counts(s, m, {"AA"}), m)
        assert abs(VQ - VAA) < 1e-12
    # explicit boundary80/81-scale witness point identity
    w, t = 1_066_548, 1_575
    s = word_Swt(w, t)
    cnt = pair_counts(s)
    assert cnt["AA"] == t and cnt["CC"] == t
    assert cnt["AC"] == w - t
    print("B OK")


def check_C() -> None:
    # B87 route-A witnesses (imported boundary values), evaluated via Q_hat_AA formula
    h = 2_133_096
    rm = routeA_max_t(h)
    assert rm == 711_028
    assert routeA_ratio(h, 711_028) <= 1.0
    assert routeA_ratio(h, 711_029) > 1.0
    assert abs(routeA_ratio(h, 711_028) - 0.9999962510093213) < 1e-12
    assert abs(routeA_ratio(h, 711_029) - 1.0000004701932292) < 1e-12

    h = 8_532_376
    assert routeA_max_t(h) == 4_266_186
    assert abs(routeA_ratio(h, 4_266_186) - 0.9999998822624246) < 1e-12
    assert abs(routeA_ratio(h, 4_266_187) - 1.00000081986722) < 1e-12

    h = 8_532_378
    assert routeA_max_t(h) == 4_266_187
    assert abs(routeA_ratio(h, 4_266_187) - 0.9999996478612889) < 1e-12
    assert abs(routeA_ratio(h, 4_266_188) - 1.0000005854656453) < 1e-12

    h = 10_000_000
    assert routeA_max_t(h) == 4_999_999
    assert abs(routeA_ratio(h, 4_999_999) - 0.8532382243024357) < 1e-12
    assert abs(routeA_ratio(h, 1) - 2.800024039331982e-07) < 1e-15

    # B84 delta-precision witnesses
    h = 2_133_096
    ts = tstar_d(h)
    assert ts == 3_121_461
    assert ts > (h // 2 - 1)  # empty on BAL-AC family
    assert delta_ratio(h, 3_121_460) > 1.0
    assert delta_ratio(h, 3_121_461) <= 1.0

    h = 10_000_000
    ts = tstar_d(h)
    assert ts == 2_983
    assert delta_ratio(h, 2_982) > 1.0
    assert delta_ratio(h, 2_983) <= 1.0
    assert abs(delta_ratio(h, 2_982) - 1.0006359563700179) < 1e-10
    assert abs(delta_ratio(h, 2_983) - 0.9999651764645503) < 1e-10
    print("C OK")


def check_D() -> None:
    # explicit incomparability witnesses (both directions)
    # direction 1: routeA passes, delta fails (t=1)
    for h in [2_133_096, 3_000_000, 5_000_000, 8_532_376, 10_000_000]:
        assert routeA_ratio(h, 1) < 0.01
        assert delta_ratio(h, 1) > 1000

    # direction 2: delta passes, routeA fails
    witnesses = [
        (3_000_000, 1_116_712),
        (5_000_000, 2_167_953),
        (8_532_376, 4_266_187),
        (8_532_378, 4_266_188),
    ]
    for h, t in witnesses:
        d = delta_ratio(h, t)
        a = routeA_ratio(h, t)
        assert d < 1.0
        assert a > 1.0
    # explicit numeric witness values (checked)
    assert abs(delta_ratio(3_000_000, 1_116_712) - 1.9425767965071457e-05) < 1e-14
    assert abs(routeA_ratio(3_000_000, 1_116_712) - 1.0000026300100366) < 1e-12
    assert abs(delta_ratio(5_000_000, 2_167_953) - 2.5975459033153238e-06) < 1e-14
    assert abs(routeA_ratio(5_000_000, 2_167_953) - 1.0000009320038361) < 1e-9
    assert abs(delta_ratio(8_532_376, 4_266_187) - 5.1281622085918788e-07) < 1e-15
    assert abs(routeA_ratio(8_532_376, 4_266_187) - 1.00000081986722) < 1e-12
    assert abs(delta_ratio(8_532_378, 4_266_188) - 5.1281594037856133e-07) < 1e-15
    assert abs(routeA_ratio(8_532_378, 4_266_188) - 1.0000005854656453) < 1e-12

    # regime witnesses
    h = 2_133_096
    assert tstar_d(h) == 3_121_461
    assert tstar_d(h) > h // 2 - 1
    assert routeA_max_t(h) == 711_028

    h = 10_000_000
    assert routeA_max_t(h) == h // 2 - 1
    ts = tstar_d(h)
    assert ts == 2_983
    assert routeA_ratio(h, ts) < 1.0
    assert routeA_ratio(h, h // 2 - 1) < 1.0

    # boundary-tight witness values (explicit)
    assert abs(routeA_ratio(3_000_000, 1_116_711) - 0.9999997770756891) < 1e-12
    assert abs(routeA_ratio(3_000_000, 1_116_712) - 1.0000026300100366) < 1e-12
    assert abs(delta_ratio(3_000_000, 4_922) - 0.9999116879866357) < 1e-12
    assert abs(delta_ratio(3_000_000, 4_921) - 1.00031811481222) < 1e-12
    print("D OK")


def check_E() -> None:
    # delta upper-tail: if t passes then t+1 passes (on D_D3>0 points)
    for h in [3_000_000, 10_000_000]:
        ts = tstar_d(h)
        assert ts is not None
        for t in [ts, ts + 10, h // 4, h // 2 - 1]:
            if t > h // 2 - 1:
                continue
            assert delta_ratio(h, t) <= 1.0 + 1e-12
        for t in [1, 10, ts - 1]:
            if t < 1:
                continue
            assert delta_ratio(h, t) > 1.0

    # routeA lower-tail on checked grid: boundary is unique
    for h in [3_000_000, 5_000_000, 8_532_376]:
        rm = routeA_max_t(h)
        assert routeA_ratio(h, rm) <= 1.0
        assert routeA_ratio(h, rm + 1) > 1.0
        assert routeA_ratio(h, 1) < routeA_ratio(h, rm) < routeA_ratio(h, rm + 1)
    print("E OK")


def check_L() -> None:
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for needle in [
        "B84-CERT",
        "B87-CERT",
        "boundary84-506.md",
        "boundary87-506.md",
        "No closure claim",
        "incomparable",
        "Q_{hat AA}",
    ]:
        assert needle in note, needle
    print("L OK")


def main() -> None:
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_L()
    print("verify_506_bal_pairmeter_boundary93: OK")


if __name__ == "__main__":
    main()
