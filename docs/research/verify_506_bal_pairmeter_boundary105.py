#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary105-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary105-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"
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
QNAME = ["AA", "AC", "CA"]  # complement of CC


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


def b98_generic_vq_bound(t_gap: int, h: int, mwin: int) -> float:
    # B98 run-singleton generic spatial bound: V_Q <= t^2/(h*m)
    return (t_gap * t_gap) / (h * mwin)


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
    fQ = sum(cnt[q] for q in QNAME)
    assert fQ == H - cnt["CC"]
    assert fQ == H - T
    assert fQ == 375000
    eps = fQ / (3 * H * H)
    assert abs(eps - 1 / 2000000) < 1e-18

    V2Q, arg = v2_for_set(QNAME)
    assert abs(V2Q - 1.0938656134488238) < 1e-12

    # [B] proved range bound (structural, non-actual-V_Q)
    # bad set Q^c = {CC} is a contiguous block of T positions: indices
    # 125001..250000 (0-based inclusive). Verify contiguity structurally.
    cc_positions = [i for i in range(H) if s[i] == "C" and s[(i + 1) % H] == "C"]
    assert len(cc_positions) == T
    # contiguous cyclic block: gaps between consecutive positions are 1 except
    # one large gap wrapping around.
    gaps = [(cc_positions[(k + 1) % T] - cc_positions[k]) % H for k in range(T)]
    assert sorted(set(gaps)) == [1, H - T + 1] or sorted(set(gaps)) == [1, H - (cc_positions[-1] - cc_positions[0] + 1) + 1]
    assert min(gaps) == 1
    assert max(gaps) == H - T + 1
    assert T >= M_WIN
    assert H - T >= M_WIN
    mu_CC = M_WIN * T / H          # m*t/h = 249.5
    assert abs(mu_CC - 249.5) < 1e-12
    mu_Q = M_WIN * fQ / H          # m*f_Q/h = 748.5
    assert abs(mu_Q - 748.5) < 1e-12
    # D_Q(s) = cnt_Q - m*f_Q/h = (m - C(s)) - 748.5 = 249.5 - C(s)
    # C(s) in [0, m]  =>  D_Q in [249.5 - 998, 249.5] = [-748.5, 249.5]
    D_lo = 249.5 - M_WIN            # -748.5
    D_hi = 249.5 - 0                # 249.5
    assert abs(D_lo - (-748.5)) < 1e-12
    assert abs(D_hi - 249.5) < 1e-12
    Dsq_bound = max(D_lo * D_lo, D_hi * D_hi)
    assert abs(Dsq_bound - 748.5 * 748.5) < 1e-9
    proved_VQ_bound = Dsq_bound / (M_WIN * M_WIN)
    assert abs(proved_VQ_bound - (748.5 * 748.5) / (998 * 998)) < 1e-15
    assert abs(proved_VQ_bound - 0.5625) < 1e-12

    # B98 generic bound
    vq_b98 = b98_generic_vq_bound(T, H, M_WIN)
    assert abs(vq_b98 - (T * T) / (H * M_WIN)) < 1e-15
    assert abs(vq_b98 - 31.312625250501002) < 1e-9
    assert proved_VQ_bound < vq_b98 / 50  # much stronger than B98 generic bound

    # [C] proved-bound CMB certificate ratio <= 1
    B = budget(H)
    assert abs(B - C_B * H ** 4 / L_READ) < 1e-6
    N_proved = N_formula(V2Q, proved_VQ_bound, len(QNAME), eps)
    ratio_proved = N_proved / B
    assert abs(ratio_proved - 0.034260406013798136) < 1e-12
    assert ratio_proved < 0.035
    assert ratio_proved < 1.0
    assert proved_VQ_bound > 3 * V2Q / M_WIN

    # [D] B98 generic bound-form ratio reproduced as > 1 and actual-VQ consistency
    N_b98 = N_formula(V2Q, vq_b98, len(QNAME), eps)
    ratio_b98 = N_b98 / B
    assert abs(ratio_b98 - 1.896283124431474) < 1e-6
    assert ratio_b98 > 1.89

    vq_actual = actual_VQ(s, QNAME, M_WIN)
    assert vq_actual <= proved_VQ_bound + 1e-12
    N_actual = N_formula(V2Q, vq_actual, len(QNAME), eps)
    ratio_actual = N_actual / B
    assert abs(ratio_actual - 0.011512616265091985) < 5e-5
    assert ratio_actual < ratio_proved
    assert ratio_actual < 0.02

    # [E] structural sanity on C(s) / D_Q(s)
    bQ = [1 if (s[i] + s[(i + 1) % H]) in QNAME else 0 for i in range(H)]
    bCC = [1 if (s[i] + s[(i + 1) % H]) == "CC" else 0 for i in range(H)]
    assert all(bQ[i] + bCC[i] == 1 for i in range(H))
    b2 = bQ + bQ
    pref = [0]
    for x in b2:
        pref.append(pref[-1] + x)
    fQ_check = sum(bQ)
    assert fQ_check == fQ
    mu = fQ / H
    Cmin = 10 ** 9
    Cmax = -(10 ** 9)
    Dmin = 10 ** 9
    Dmax = -(10 ** 9)
    Dsum = 0.0
    Dsq_max = 0.0
    for start in range(H):
        cntw = pref[start + M_WIN] - pref[start]
        C = M_WIN - cntw          # # CC pairs in window
        D = cntw - M_WIN * mu     # centered count for Q
        Dsum += D
        if C < Cmin:
            Cmin = C
        if C > Cmax:
            Cmax = C
        if D < Dmin:
            Dmin = D
        if D > Dmax:
            Dmax = D
        if D * D > Dsq_max:
            Dsq_max = D * D
    assert abs(Dsum) < 1e-6
    # C(s) range within the proved [0, m]
    assert Cmin >= 0
    assert Cmax <= M_WIN
    # D_Q(s) range within the proved [-748.5, 249.5]
    assert Dmin >= -748.5 - 1e-9
    assert Dmax <= 249.5 + 1e-9
    assert Dsq_max <= 748.5 * 748.5 + 1e-9
    vq_from_D = Dsq_max / (M_WIN * M_WIN)
    assert vq_from_D <= proved_VQ_bound + 1e-12
    assert abs(vq_actual - (sum(((pref[start + M_WIN] - pref[start]) - M_WIN * mu) ** 2 for start in range(H)) / (H * M_WIN * M_WIN))) < 1e-12

    # [L] local links and no-closure markers
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary104-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-pairmeter-boundary98-506.md",
        "bal-pairmeter-boundary100-506.md",
        "bal-pairmeter-boundary101-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary105.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
    ]:
        assert marker in note, marker
    assert "proved" in note.lower()

    print("verify_506_bal_pairmeter_boundary105: OK")
    print(f"  point: h={H}, t={T}, L={L_READ}, m={M_WIN}, Q={QNAME}")
    print(f"  V2(Q)={V2Q:.12f}  eps_count={eps:.12g}")
    print(f"  proved V_Q bound={proved_VQ_bound:.12g}  (B98 bound={vq_b98:.12g})")
    print(f"  actual V_Q={vq_actual:.12g}")
    print(f"  ratio proved={ratio_proved:.12g}  ratio actual={ratio_actual:.12g}  ratio B98={ratio_b98:.12g}")
    print(f"  C range=[{Cmin}, {Cmax}]  D range=[{Dmin}, {Dmax}]  Dsum={Dsum:.6g}")


if __name__ == "__main__":
    main()
