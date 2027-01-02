#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary108-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary109-506.md"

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
PAIRS = ["AA", "AC", "CA", "CC"]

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
    cnt = {q: 0 for q in PAIRS}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def delta_Q(cnt: dict[str, int], Qpairs: list[str]) -> int:
    h = cnt["AA"] + cnt["AC"] + cnt["CA"] + cnt["CC"]
    fQ = sum(cnt[q] for q in Qpairs)
    nQ = sum(1 for q in Qpairs if q in ("AC", "CA"))
    return P * fQ - nQ * h


def actual_VQ(s: str, Qpairs: list[str], mwin: int) -> float:
    h = len(s)
    b = [1 if (s[i] + s[(i + 1) % h]) in Qpairs else 0 for i in range(h)]
    total_len = h + mwin
    reps = (total_len + h - 1) // h
    bb = (b * reps)[:total_len]
    pref = [0]
    for x in bb:
        pref.append(pref[-1] + x)
    fQ = sum(b)
    mean = fQ / h
    total = 0.0
    for start in range(h):
        cntw = pref[start + mwin] - pref[start]
        d = cntw / mwin - mean
        total += d * d
    return total / h


def N_formula(V2Q: float, VQ: float, Qsize: int, eps: float) -> float:
    return (2 * (3 * V2Q / M_WIN + VQ) / (eps * eps)
            + 2 * (Qsize * R_CONST * R_CONST + 1) / (3 * eps)) * LN8192


def budget(h: int) -> float:
    return C_B * h ** 4 / L


def all_nonempty_proper_subsets() -> list[list[str]]:
    subs = []
    for mask in range(1, 15):
        subs.append([PAIRS[i] for i in range(4) if (mask >> i) & 1])
    return subs


def eval_point(w: int, t: int):
    s = word_Swt(w, t)
    h = 2 * w
    cnt = pair_counts(s)
    B = budget(h)
    rows = []
    for Qpairs in all_nonempty_proper_subsets():
        Qsize = len(Qpairs)
        fQ = sum(cnt[q] for q in Qpairs)
        dQ = delta_Q(cnt, Qpairs)
        V2Q, _arg = v2_for_set(Qpairs)
        VQ = actual_VQ(s, Qpairs, M_WIN)
        for margin in ("count", "delta"):
            if margin == "count":
                if fQ <= 0:
                    rows.append((tuple(Qpairs), Qsize, fQ, dQ, V2Q, VQ, margin, None, None, None))
                    continue
                eps = fQ / (3 * h * h)
            else:
                if dQ == 0:
                    rows.append((tuple(Qpairs), Qsize, fQ, dQ, V2Q, VQ, margin, None, None, None))
                    continue
                eps = abs(dQ) / (3 * h * h)
            N = N_formula(V2Q, VQ, Qsize, eps)
            rows.append((tuple(Qpairs), Qsize, fQ, dQ, V2Q, VQ, margin, eps, N, N / B))
    return h, cnt, B, rows


def bound_ratio_run_route(hh: int, tt: int) -> float:
    fQ = hh - tt
    eps = fQ / (3 * hh * hh)
    VQbound = tt * tt / (hh * M_WIN)
    V2Q = 1.0938656134488238
    N = (2 * (3 * V2Q / M_WIN + VQbound) / (eps * eps) + 2 * (3 * R_CONST * R_CONST + 1) / (3 * eps)) * LN8192
    return N / (C_B * hh ** 4 / L)


def bound_ratio_cross_route(hh: int, tt: int) -> float:
    w = hh // 2
    r = w - tt
    fQ = w + tt
    eps = fQ / (3 * hh * hh)
    VQbound = r * r / (hh * M_WIN)
    V2Q = 1.0938656134488238
    N = (2 * (3 * V2Q / M_WIN + VQbound) / (eps * eps) + 2 * (3 * R_CONST * R_CONST + 1) / (3 * eps)) * LN8192
    return N / (C_B * hh ** 4 / L)


def bound_ratio_run_delta(hh: int, tt: int) -> float:
    V2Q = 1.0938656134488238
    N = LN8192 * (54 * V2Q * hh ** 4 / (4 * M_WIN * tt * tt)
                  + 9 * hh ** 3 / (2 * M_WIN)
                  + (3 * R_CONST * R_CONST + 1) * hh * hh / tt)
    return N / (C_B * hh ** 4 / L)


def bound_ratio_cross_delta(hh: int, tt: int) -> float:
    w = hh // 2
    r = w - tt
    V2Q = 1.0938656134488238
    N = LN8192 * (54 * V2Q * hh ** 4 / (4 * M_WIN * tt * tt)
                  + 9 * r * r * hh ** 3 / (2 * M_WIN * tt * tt)
                  + (3 * R_CONST * R_CONST + 1) * hh * hh / tt)
    return N / (C_B * hh ** 4 / L)


def check_A() -> None:
    assert M_WIN == 998
    for qset in [Q_HAT_AA, Q_HAT_CC, Q_HAT_AC, Q_HAT_CA]:
        v2, _ = v2_for_set(qset)
        assert abs(v2 - 1.0938656134488238) < 1e-12
    v2aa, _ = v2_for_set(["AA"])
    v2cc, _ = v2_for_set(["CC"])
    assert abs(v2aa - v2cc) < 1e-12
    v2aacc, _ = v2_for_set(["AA", "CC"])
    assert abs(v2aacc - 1.1130441254945858) < 1e-10
    print("A OK")


def check_B() -> None:
    s = word_Swt(50, 25)
    cnt = pair_counts(s)
    assert cnt == {"AA": 25, "CC": 25, "AC": 25, "CA": 25}
    assert delta_Q(cnt, ["AA"]) == 50
    assert delta_Q(cnt, ["CC"]) == 50
    assert delta_Q(cnt, ["AC"]) == -50
    assert delta_Q(cnt, ["CA"]) == -50
    assert delta_Q(cnt, ["AA", "CC"]) == 100
    assert delta_Q(cnt, ["AC", "CA"]) == -100
    assert delta_Q(cnt, ["AA", "AC"]) == 0
    print("B OK")


def check_C() -> None:
    # main obstruction point h=100, t=25 (B98 all-four empty-union small-h point)
    h, cnt, B, rows = eval_point(50, 25)
    assert h == 100
    applicable = [r for r in rows if r[9] is not None]
    # B98 bound-based values (sanity cross-check)
    assert abs(bound_ratio_run_route(100, 25) - 19920.63033249463) < 1e-6
    assert abs(bound_ratio_cross_route(100, 25) - 19920.63033249463) < 1e-6
    assert abs(bound_ratio_run_delta(100, 25) - 40724.57029020984) < 1e-6
    assert abs(bound_ratio_cross_delta(100, 25) - 40724.57029020984) < 1e-6

    # all applicable fail even with actual V_Q(S) (stronger than bound-based)
    best = min(applicable, key=lambda r: r[9])  # closest to passing
    worst = max(applicable, key=lambda r: r[9])
    print("C point h=100 t=25 applicable=", len(applicable), "best_ratio(min)=", best[9])
    print("  best row:", best[0], "margin", best[6], "ratio", best[9], "fQ", best[2], "dQ", best[3])
    print("  worst row:", worst[0], "margin", worst[6], "ratio", worst[9])
    assert best[9] > 1.0, best

    # actual-VQ ratios <= corresponding bound-based ratios for the four B98 3-complements
    row = [r for r in rows if r[0] == tuple(Q_HAT_AA) and r[6] == "count"][0]
    assert 1.0 < row[9] <= bound_ratio_run_route(100, 25) + 1e-9
    row = [r for r in rows if r[0] == tuple(Q_HAT_AC) and r[6] == "count"][0]
    assert 1.0 < row[9] <= bound_ratio_cross_route(100, 25) + 1e-9
    row = [r for r in rows if r[0] == tuple(Q_HAT_AA) and r[6] == "delta"][0]
    assert 1.0 < row[9] <= bound_ratio_run_delta(100, 25) + 1e-9
    row = [r for r in rows if r[0] == tuple(Q_HAT_AC) and r[6] == "delta"][0]
    assert 1.0 < row[9] <= bound_ratio_cross_delta(100, 25) + 1e-9

    # inapplicable margins are exactly the zero-margin cases
    inapp = [r for r in rows if r[9] is None]
    for r in inapp:
        if r[6] == "count":
            assert r[2] == 0
        else:
            assert r[3] == 0

    for r in sorted(applicable, key=lambda x: x[9])[:12]:
        print("   ", r[0], "m="+r[6], "ratio=%.9f" % r[9], "fQ=", r[2], "dQ=", r[3], "V2=", "%.12f" % r[4], "VQ=", "%.12g" % r[5])
    print("C OK")

def check_D() -> None:
    # contrast point h=500000, t=125000 (B98 middle-gap point by bound-form):
    # bound-based CMB fails (B98), but actual-VQ certificate passes for some Q.
    # This shows the B98 gap is a bound-form gap at this point, not an actual-VQ obstruction.
    h, cnt, B, rows = eval_point(250000, 125000)
    assert h == 500000
    applicable = [r for r in rows if r[9] is not None]
    best = min(applicable, key=lambda r: r[9])
    print("D point h=500000 t=125000 applicable=", len(applicable), "best_ratio(min)=", best[9])
    print("  best row:", best[0], best[6], "ratio", best[9], "fQ", best[2], "dQ", best[3])
    # actual-VQ passes here (contrast)
    assert best[9] < 1.0

    # B98 bound-based cross-checks still hold (bound-form gap is real)
    assert abs(bound_ratio_run_route(500000, 125000) - 1.896283124431474) < 1e-9
    assert abs(bound_ratio_cross_route(500000, 125000) - 1.896283124431474) < 1e-9
    assert abs(bound_ratio_run_delta(500000, 125000) - 4.2666369971960325) < 1e-9
    assert abs(bound_ratio_cross_delta(500000, 125000) - 4.2666369971960325) < 1e-9
    # but actual-VQ is much smaller than bound
    row = [r for r in rows if r[0] == tuple(Q_HAT_AA) and r[6] == "count"][0]
    assert 0 < row[9] < bound_ratio_run_route(500000, 125000)
    row = [r for r in rows if r[0] == tuple(Q_HAT_AC) and r[6] == "count"][0]
    assert 0 < row[9] < bound_ratio_cross_route(500000, 125000)

    for r in sorted(applicable, key=lambda x: x[9])[:8]:
        print("   ", r[0], "m="+r[6], "ratio=%.12f" % r[9], "fQ=", r[2], "dQ=", r[3])
    print("D OK")


def check_E() -> None:
    # exact actual VQ matches naive window sum on h=100 (mwin=998 > h, wrap-around)
    s2 = word_Swt(50, 25)  # h=100
    for Qpairs in [["AA"], ["AC", "CA", "CC"], ["AA", "CC"], ["AC", "CA"], ["AC"]]:
        vq = actual_VQ(s2, Qpairs, M_WIN)
        assert vq >= 0
        h2 = len(s2)
        b = [1 if (s2[i] + s2[(i + 1) % h2]) in Qpairs else 0 for i in range(h2)]
        fQ = sum(b)
        mean = fQ / h2
        reps = (h2 + M_WIN - 1) // h2 + 1
        bb = (b * reps)[:h2 + M_WIN]
        total = 0.0
        for start in range(h2):
            cntw = sum(bb[start:start + M_WIN])
            d = cntw / M_WIN - mean
            total += d * d
        vq2 = total / h2
        assert abs(vq - vq2) < 1e-12, (Qpairs, vq, vq2)
    # complement identity: V_Q = V_{Q^c}
    s = word_Swt(5000, 3000)
    for Qpairs in [["AA"], ["AC"], ["AA", "CC"], ["AA", "AC"]]:
        comp = [q for q in PAIRS if q not in Qpairs]
        vq = actual_VQ(s, Qpairs, M_WIN)
        vqc = actual_VQ(s, comp, M_WIN)
        assert abs(vq - vqc) < 1e-12, (Qpairs, vq, vqc)
    print("E OK")

def check_L() -> None:
    text = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    norm = " ".join(text.split())
    for needle in [
        "No closure claim for milestone 2",
        "bal-pairmeter-boundary98-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-pairmeter-boundary108-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary109.py",
        "No Lean proof.",
        "fail-closed obstruction",
        "actual spatial variance",
        "V_Q(S)",
        "h=1,000,t=250",
        "h=500,000,t=125,000",
        "h=100,t=25",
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
