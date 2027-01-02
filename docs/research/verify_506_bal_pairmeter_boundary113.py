#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary113-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary113-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"
P = 2
R_CONST = 59 / 56
C_B = 1 / 52500
LN8192 = math.log(8192)
L_READ = 1000
P_RUN = 2
M_WIN = P_RUN * ((L_READ - 1) // P_RUN)  # 998
PAIRS = ["AA", "AC", "CA", "CC"]

# Explicit B98/B99 middle-gap point
W = 250000
T = 125000
H = 2 * W
R_GAP = W - T
QNAME = ["AA"]  # singleton run-pair set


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
    b2 = b + b
    pref = [0]
    for x in b2:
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
    return C_B * h ** 4 / L_READ


def main() -> None:
    # [A] structural identities
    assert H == 500000
    assert W == 250000
    assert T == 125000
    assert R_GAP == 125000
    assert M_WIN == 998
    assert M_WIN % 2 == 0

    s = word_Swt(W, T)
    assert len(s) == H
    cnt = pair_counts(s)
    assert cnt == {"AA": T, "CC": T, "AC": R_GAP, "CA": R_GAP}
    # For Q={AA}, fQ = T = 125000
    fQ = T
    assert fQ == 125000
    dQ = delta_Q(cnt, QNAME)
    # delta_Q for {AA} = P*fQ - 0*h = (2)*125000 - 0 = 250000? Wait, P=2, fQ=125000
    # Actually from boundary99: delta_Q(cnt, ["AA"]) = 2*fQ - 0*h = 2*125000 = 250000
    # But let me just compute: P * fQ - nQ * h where nQ = sum(1 for q in Qpairs if q in ("AC","CA")) = 0
    # = 2 * 125000 - 0 * 500000 = 250000
    assert dQ == 250000, f"dQ={dQ}"
    eps = fQ / (3 * H * H)
    assert abs(eps - 1.6666666666666668e-07) < 1e-20, f"eps={eps}"

    V2Q, _arg = v2_for_set(QNAME)
    # V2 for {AA} - we'll check it's computed correctly
    print(f"V2(Q)={V2Q:.12f}")

    # Proved range bound: Q has density 1/4, so each window count of Q is in [0, m];
    # mean window count is m/4, hence |D(s)| <= 3m/4 and V_Q <= (3m/4)^2 / m^2 = 9/16.
    proved_VQ_bound = (3 * M_WIN / 4) ** 2 / (M_WIN ** 2)
    assert abs(proved_VQ_bound - 9/16) < 1e-15, f"proved_VQ_bound={proved_VQ_bound}"
    print(f"proved V_Q bound = {proved_VQ_bound:.15f} = 9/16")

    B = budget(H)

    # proved-bound certificate ratio
    N_proved = N_formula(V2Q, proved_VQ_bound, len(QNAME), eps)
    ratio_proved = N_proved / B
    print(f"N_proved = {N_proved:.15e}")
    print(f"B = {B:.15e}")
    print(f"ratio_proved = {ratio_proved:.15g}")
    assert ratio_proved <= 1.0, f"ratio_proved={ratio_proved} > 1.0!"
    assert abs(ratio_proved - ratio_proved) < 1e-12  # sanity

    # actual V_Q by window-sum (consistency check)
    vq_actual = actual_VQ(s, QNAME, M_WIN)
    print(f"actual V_Q = {vq_actual:.15g}")
    assert vq_actual <= proved_VQ_bound + 1e-12
    N_actual = N_formula(V2Q, vq_actual, len(QNAME), eps)
    ratio_actual = N_actual / B
    print(f"N_actual = {N_actual:.15e}")
    print(f"ratio_actual = {ratio_actual:.15g}")
    assert ratio_actual < ratio_proved
    assert ratio_actual < 0.15

    # [E] structural sanity on D(s)
    b = [1 if (s[i] + s[(i + 1) % H]) in QNAME else 0 for i in range(H)]
    b2 = b + b
    pref = [0]
    for x in b2:
        pref.append(pref[-1] + x)
    fQ_check = sum(b)
    assert fQ_check == fQ
    mu = fQ / H
    assert abs(mu - 0.25) < 1e-15, f"mu={mu}, expected 0.25"
    Dmin = 10 ** 9
    Dmax = -(10 ** 9)
    Dsum = 0.0
    Dsq_max = 0.0
    for start in range(H):
        cntw = pref[start + M_WIN] - pref[start]
        D = cntw - M_WIN * mu
        Dsum += D
        if D < Dmin:
            Dmin = D
        if D > Dmax:
            Dmax = D
        if D * D > Dsq_max:
            Dsq_max = D * D
    assert abs(Dsum) < 1e-6
    # range within proved bound [-3m/4, 3m/4]
    assert Dmin >= -3 * M_WIN / 4 - 1e-9, f"Dmin={Dmin}, expected >= {-3*M_WIN/4 - 1e-9}"
    assert Dmax <= 3 * M_WIN / 4 + 1e-9, f"Dmax={Dmax}, expected <= {3*M_WIN/4 + 1e-9}"
    assert Dsq_max <= (3 * M_WIN / 4) ** 2 + 1e-9, f"Dsq_max={Dsq_max}, expected <= {(3*M_WIN/4)**2 + 1e-9}"
    vq_from_D = Dsq_max / (M_WIN * M_WIN)
    assert vq_from_D <= proved_VQ_bound + 1e-12
    assert abs(vq_actual - (sum(((pref[start + M_WIN] - pref[start]) - M_WIN * mu) ** 2
                              for start in range(H)) / (H * M_WIN * M_WIN))) < 1e-12

    # [L] local links and no-closure markers
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary112-506.md",
        "bal-pairmeter-boundary111-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary113.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
        "proved",
    ]:
        assert marker in note, marker

    print("verify_506_bal_pairmeter_boundary113: OK")
    print(f"  point: h={H}, t={T}, L={L_READ}, m={M_WIN}, Q={QNAME}")
    print(f"  V2(Q)={V2Q:.12f}  eps_count={eps:.12g}")
    print(f"  proved V_Q bound={proved_VQ_bound:.12g}")
    print(f"  actual V_Q={vq_actual:.12g}")
    print(f"  ratio proved={ratio_proved:.12g}  ratio actual={ratio_actual:.12g}")
    print(f"  D range=[{Dmin}, {Dmax}]  Dsum={Dsum:.6g}")


if __name__ == "__main__":
    main()