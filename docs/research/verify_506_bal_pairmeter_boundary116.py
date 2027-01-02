#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary116-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary116-506.md"

# Exact channel and Bernoulli constants at epsilon = 1/20.
K_CH = Fraction(59, 56)
Q0 = Fraction(-1, 56)
PMATCH = Fraction(19, 20)
PERR = Fraction(1, 60)
ALPH = "ACGT"
P = 2
R_CONST = Fraction(59, 56)
C_B = Fraction(1, 52500)

# Explicit B98/B99 middle-gap point.
W = 250000
T = 125000
H = 2 * W
R_GAP = W - T
L_READ = 1000
M_WIN = P * ((L_READ - 1) // P)  # 998
PAIRS = ["AA", "AC", "CA", "CC"]
BUDGET = C_B * Fraction(H) ** 4 / L_READ

# Rigorous rational upper bound ln(8192) < 91/10.
# ln 2 = 2 * sum_{k>=0} (1/3)^(2k+1)/(2k+1).  Summing k=0,1,2 gives
# 842/1215; the k>=3 tail is at most (2/(3^7*7))*(1/(1-1/9)) = 1/6804.
LN2_PARTIAL = sum(
    2 * Fraction(1, 3 ** (2 * k + 1)) / (2 * k + 1) for k in range(3)
)
LN2_TAIL_BOUND = Fraction(1, 6804)
LN8192_UPPER = Fraction(91, 10)


def Mval(out: str, x: str) -> Fraction:
    return K_CH if out == x else Q0


def chan(y: str, x: str) -> Fraction:
    return PMATCH if y == x else PERR


def v2_for_set(Q: tuple[str, ...]) -> tuple[Fraction, tuple[str, str]]:
    """Exact V2(Q) = max_r E[G_Q(Y,c)^2 | pair r]."""
    worst = Fraction(-1)
    arg = ("", "")
    for r1 in ALPH:
        for r2 in ALPH:
            val = Fraction(0)
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = sum(Mval(q[0], y1) * Mval(q[1], y2) for q in Q)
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


def delta_q(Q: tuple[str, ...], t: int) -> int:
    return sum(2 * t if q in ("AA", "CC") else -2 * t for q in Q)


def actual_vq_exact(s: str, Q: tuple[str, ...], mwin: int) -> Fraction:
    """Exact V_Q(S) using integer window counts and one rational division."""
    h = len(s)
    b = [1 if (s[i] + s[(i + 1) % h]) in Q else 0 for i in range(h)]
    b2 = b + b
    pref = [0]
    for x in b2:
        pref.append(pref[-1] + x)
    fQ = sum(b)
    # D_s = cnt_Q(s,m)/m - fQ/h = (h*cnt - fQ*m)/(m*h).
    num = 0
    for start in range(h):
        c = pref[start + mwin] - pref[start]
        d = c * h - fQ * mwin
        num += d * d
    return Fraction(num, (mwin * mwin) * (h ** 3))


def N_upper(V2Q: Fraction, VQ_bound: Fraction, qsize: int, eps: Fraction) -> Fraction:
    """Exact rational upper bound on the direct Lemma-CMB Bernstein count."""
    return (
        2 * (3 * V2Q / M_WIN + VQ_bound) / (eps * eps)
        + 2 * (qsize * R_CONST * R_CONST + 1) / (3 * eps)
    ) * LN8192_UPPER


def main() -> None:
    # [0] Rigorous rational ln(8192) upper bound.
    assert LN2_PARTIAL == Fraction(842, 1215), LN2_PARTIAL
    assert LN2_PARTIAL + LN2_TAIL_BOUND == Fraction(23581, 34020)
    assert LN2_PARTIAL + LN2_TAIL_BOUND < Fraction(7, 10)
    assert 13 * Fraction(7, 10) == LN8192_UPPER
    assert LN8192_UPPER == Fraction(91, 10)

    # [A] Structural identities for S_{250000,125000}.
    assert H == 500000
    assert W == 250000
    assert T == 125000
    assert R_GAP == 125000
    assert M_WIN == 998
    assert M_WIN % 2 == 0
    assert BUDGET == Fraction(25000000000000000, 21)

    s = word_Swt(W, T)
    assert len(s) == H
    cnt = pair_counts(s)
    assert cnt == {"AA": T, "AC": R_GAP, "CA": R_GAP, "CC": T}

    # Applicable family: all non-empty proper Q, count margin always;
    # delta margin only when delta_Q != 0.
    all_instances: list[tuple[str, tuple[str, ...], int, int, Fraction]] = []
    for k in range(1, 4):
        for Q in itertools.combinations(PAIRS, k):
            fQ = sum(cnt[q] for q in Q)
            dQ = delta_q(Q, T)
            all_instances.append(("count", Q, fQ, dQ, Fraction(fQ, 3 * H * H)))
            if dQ != 0:
                all_instances.append(("delta", Q, fQ, dQ, Fraction(abs(dQ), 3 * H * H)))
    assert len(all_instances) == 24, len(all_instances)
    assert sum(1 for m, *_ in all_instances if m == "delta") == 10
    assert sum(1 for m, *_ in all_instances if m == "count") == 14

    # Existing coverage from boundaries 100-115 (distinct instances).
    prior: set[tuple[str, tuple[str, ...]]] = set()
    for Q in itertools.combinations(PAIRS, 3):
        prior.add(("count", Q))
        prior.add(("delta", Q))
    for Q in [("AA", "CC"), ("AC", "CA")]:
        prior.add(("count", Q))
        prior.add(("delta", Q))
    prior.add(("count", ("AA",)))
    prior.add(("count", ("CC",)))
    assert len(prior) == 14, len(prior)

    new_keys = {
        (m, Q) for m, Q, *_ in all_instances if (m, Q) not in prior
    }
    assert len(new_keys) == 10, len(new_keys)
    expected_new = {
        ("count", ("AA", "AC")),
        ("count", ("AA", "CA")),
        ("count", ("AC", "CC")),
        ("count", ("CA", "CC")),
        ("count", ("AC",)),
        ("count", ("CA",)),
        ("delta", ("AA",)),
        ("delta", ("CC",)),
        ("delta", ("AC",)),
        ("delta", ("CA",)),
    }
    assert new_keys == expected_new, sorted(new_keys)

    # [B] Proved 0/1 range bound V_Q <= max(rho, 1-rho)^2 and all 24 certificates.
    v2_cache: dict[tuple[str, ...], tuple[Fraction, tuple[str, str]]] = {}
    vq_cache: dict[tuple[str, ...], Fraction] = {}
    max_ratio = Fraction(-1)
    max_new_ratio = Fraction(-1)
    rows = []
    for margin, Q, fQ, dQ, eps in all_instances:
        if Q not in v2_cache:
            v2_cache[Q] = v2_for_set(Q)
            vq_cache[Q] = actual_vq_exact(s, Q, M_WIN)
        V2Q, _arg = v2_cache[Q]
        VQ_actual = vq_cache[Q]

        rho = Fraction(fQ, H)
        assert rho in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))
        proved_bound = max(rho, 1 - rho) ** 2
        expected_bound = Fraction(1, 4) if rho == Fraction(1, 2) else Fraction(9, 16)
        assert proved_bound == expected_bound, (rho, proved_bound)

        ratio_proved = N_upper(V2Q, proved_bound, len(Q), eps) / BUDGET
        ratio_actual = N_upper(V2Q, VQ_actual, len(Q), eps) / BUDGET

        assert VQ_actual <= proved_bound, (Q, VQ_actual, proved_bound)
        assert ratio_actual <= ratio_proved, (Q, margin)
        assert ratio_proved <= 1, (Q, margin, ratio_proved)
        assert ratio_proved < Fraction(312, 1000), (Q, margin, ratio_proved)
        assert ratio_actual < Fraction(105, 1000), (Q, margin, ratio_actual)

        if ratio_proved > max_ratio:
            max_ratio = ratio_proved
        if (margin, Q) in new_keys and ratio_proved > max_new_ratio:
            max_new_ratio = ratio_proved
        rows.append((margin, Q, fQ, dQ, eps, rho, proved_bound, V2Q, VQ_actual,
                     ratio_proved, ratio_actual))

    assert max_ratio == max_new_ratio
    assert Fraction(311, 1000) < max_ratio < Fraction(312, 1000)
    assert max_ratio == N_upper(
        v2_cache[("AC",)][0], Fraction(9, 16), 1, Fraction(1, 6000000)
    ) / BUDGET

    # Cross-check a few imported constants from boundaries 99/110-115.
    assert v2_cache[("AA",)][0] == v2_cache[("AC",)][0]
    assert v2_cache[("AC", "CA")][0] == v2_cache[("AA", "CC")][0]
    assert abs(float(v2_cache[("AA",)][0]) - 1.112029431909881) < 1e-12
    assert abs(float(v2_cache[("AC", "CA")][0]) - 1.113044125494586) < 1e-12
    assert abs(float(vq_cache[("AA",)]) - 0.186834667334669) < 1e-12
    assert abs(float(vq_cache[("AC",)]) - 0.062332669338677) < 1e-12
    assert abs(float(vq_cache[("AA", "CC")]) - 0.249332669338677) < 1e-12
    assert v2_cache[("AA",)][1] == ("A", "A")
    assert v2_cache[("AC",)][1] == ("A", "C")
    assert v2_cache[("CA",)][1] == ("C", "A")
    assert v2_cache[("CC",)][1] == ("C", "C")

    # [C] Print the 10 newly certified instances and the all-24 summary.
    print("newly certified instances (exact rational ratio with ln 8192 < 91/10):")
    for margin, Q, fQ, dQ, eps, rho, bound, V2Q, VQa, rp, ra in rows:
        if (margin, Q) in new_keys:
            print(
                f"  {margin:5s} Q={Q!s:16s} |Q|={len(Q)} fQ={fQ} dQ={dQ} "
                f"eps={float(eps):.12g} bound={bound} "
                f"V2={float(V2Q):.12f} VQact={float(VQa):.12f} "
                f"ratio_proved={float(rp):.15f} ratio_actual={float(ra):.15f}"
            )
    print("all 24 applicable instances: ratio_proved <= 1 (max = "
          f"{float(max_ratio):.15f})")
    print("14 prior instances from boundaries 100-115; 10 newly certified here")

    # [L] Local links and no-closure markers.
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary99-506.md",
        "bal-pairmeter-boundary100-506.md",
        "bal-pairmeter-boundary110-506.md",
        "bal-pairmeter-boundary111-506.md",
        "bal-pairmeter-boundary112-506.md",
        "bal-pairmeter-boundary113-506.md",
        "bal-pairmeter-boundary114-506.md",
        "bal-pairmeter-boundary115-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary116.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
        "proved",
    ]:
        assert marker in note, marker

    print("verify_506_bal_pairmeter_boundary116: OK")
    print("  point: h=500000, t=125000, L=1000, m=998")
    print("  24/24 applicable CMB count/delta instances certified")
    print(f"  max proved-bound ratio = {float(max_ratio):.15f}")


if __name__ == "__main__":
    main()
