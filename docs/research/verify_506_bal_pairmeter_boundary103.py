#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary103-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary103-506.md"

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
QNAME = ["AA", "AC", "CC"]  # complement of CA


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


def b98_generic_vq_bound(r_gap: int, h: int, mwin: int) -> float:
    # B98/B84 generic spatial bound used in the bound-form ratio: V_Q <= r^2/(h*m)
    return (r_gap * r_gap) / (h * mwin)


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
    assert fQ == H - cnt["CA"]
    assert fQ == W + T
    assert fQ == 375000

    # deltas (B99/B98): delta_AA=delta_CC=2t, delta_AC=delta_CA=-2t
    delta = {"AA": 2 * T, "CC": 2 * T, "AC": -2 * T, "CA": -2 * T}
    deltaQ = sum(delta[q] for q in QNAME)
    assert deltaQ == 2 * T
    assert deltaQ == 250000
    eps_delta = abs(deltaQ) / (3 * H * H)
    assert abs(eps_delta - 1 / 3000000) < 1e-18
    eps_count = fQ / (3 * H * H)
    assert abs(eps_count - 1 / 2000000) < 1e-18
    assert abs(eps_count / eps_delta - 1.5) < 1e-15

    V2Q, arg = v2_for_set(QNAME)
    assert abs(V2Q - 1.0938656134488238) < 1e-12

    # structural CA-position identity (B101): CA positions are exactly odd block {2t+1,2t+3,...,h-1}
    ca_pos = [i for i in range(H) if s[i] + s[(i + 1) % H] == "CA"]
    expected_ca = list(range(2 * T + 1, H, 2))
    assert ca_pos == expected_ca
    assert len(ca_pos) == R_GAP

    # [B] imported B101 proved odd-block range bound (structural, non-actual-V_Q)
    # For complement of CA: k(s)=|Aset_CA ∩ W(s)| = m/2 - e_bad(s), e_bad(s)=|W(s)∩{1,3,...,2t-1}|
    assert M_WIN // 2 == 499
    assert T == 125000
    # e_bad(s) is integer intersection count: 0 <= e_bad(s) <= min(m/2, t)
    assert min(M_WIN // 2, T) == 499
    mu_k = M_WIN * R_GAP / H
    assert abs(mu_k - 249.5) < 1e-12
    # D(s) = e_bad(s) - m*r/h
    D_lo = 0 - mu_k
    D_hi = (M_WIN // 2) - mu_k
    assert abs(D_lo - (-249.5)) < 1e-12
    assert abs(D_hi - 249.5) < 1e-12
    Dsq_bound = max(D_lo * D_lo, D_hi * D_hi)
    assert abs(Dsq_bound - 249.5 * 249.5) < 1e-9
    proved_VQ_bound = Dsq_bound / (M_WIN * M_WIN)
    assert abs(proved_VQ_bound - (249.5 * 249.5) / (998 * 998)) < 1e-15
    assert abs(proved_VQ_bound - 0.0625) < 1e-15

    # B98 generic bound
    vq_b98 = b98_generic_vq_bound(R_GAP, H, M_WIN)
    assert abs(vq_b98 - (R_GAP * R_GAP) / (H * M_WIN)) < 1e-15
    assert abs(vq_b98 - 31.312625250501002) < 1e-9
    assert proved_VQ_bound < vq_b98 / 400  # much stronger than B98 generic bound

    # [C] proved-bound CMB delta-precision certificate ratio <= 1
    B = budget(H)
    assert abs(B - C_B * H ** 4 / L_READ) < 1e-6
    N_proved = N_formula(V2Q, proved_VQ_bound, len(QNAME), eps_delta)
    ratio_proved = N_proved / B
    assert abs(N_proved - 10670685536703.24) < 1e-2
    assert abs(ratio_proved - 0.008963375850830721) < 1e-12
    assert ratio_proved < 0.01
    assert ratio_proved < 1.0
    # V_Q range bound dominates V2/m in this bound
    assert proved_VQ_bound > 3 * V2Q / M_WIN

    # [D] B98 generic bound-form delta ratio reproduced as > 1 and actual-VQ consistency
    N_b98 = N_formula(V2Q, vq_b98, len(QNAME), eps_delta)
    ratio_b98 = N_b98 / B
    assert abs(ratio_b98 - 4.2666369971960325) < 1e-6
    assert ratio_b98 > 4.26

    # actual V_Q by window-sum (consistency check, O(h))
    vq_actual = actual_VQ(s, QNAME, M_WIN)
    assert abs(vq_actual - 0.06233366733466961) < 1e-12
    assert vq_actual <= proved_VQ_bound + 1e-12
    N_actual = N_formula(V2Q, vq_actual, len(QNAME), eps_delta)
    ratio_actual = N_actual / B
    assert abs(ratio_actual - 0.008940713855210915) < 5e-5
    assert ratio_actual < ratio_proved  # actual is below proved range bound
    assert ratio_actual < 0.01

    # [E] structural sanity on D(s)
    b = [1 if (s[i] + s[(i + 1) % H]) in QNAME else 0 for i in range(H)]
    b2 = b + b
    pref = [0]
    for x in b2:
        pref.append(pref[-1] + x)
    fQ_check = sum(b)
    assert fQ_check == fQ
    mu = fQ / H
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
    # actual range is within the proved bound [-249.5, 249.5]
    assert Dmin >= -249.5 - 1e-9
    assert Dmax <= 249.5 + 1e-9
    assert Dsq_max <= 249.5 * 249.5 + 1e-9
    vq_from_D = Dsq_max / (M_WIN * M_WIN)
    assert vq_from_D <= proved_VQ_bound + 1e-12

    # [L] local links and no-closure markers
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary102-506.md",
        "bal-pairmeter-boundary101-506.md",
        "bal-pairmeter-boundary100-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-pairmeter-boundary98-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary103.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
    ]:
        assert marker in note, marker
    assert "proved" in note.lower()

    print("verify_506_bal_pairmeter_boundary103: OK")
    print(f"  point: h={H}, t={T}, L={L_READ}, m={M_WIN}, Q={QNAME}")
    print(f"  V2(Q)={V2Q:.12f}  eps_delta={eps_delta:.12g}  delta_Q={deltaQ}")
    print(f"  proved V_Q bound={proved_VQ_bound:.12g}  (B98 bound={vq_b98:.12g})")
    print(f"  actual V_Q={vq_actual:.12g}")
    print(f"  ratio proved={ratio_proved:.12g}  ratio actual={ratio_actual:.12g}  ratio B98={ratio_b98:.12g}")
    print(f"  D range=[{Dmin}, {Dmax}]  Dsum={Dsum:.6g}")


if __name__ == "__main__":
    main()
