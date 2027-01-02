#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary117-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary117-506.md"

# Exact channel and Bernoulli constants at epsilon = 1/20.
K_CH = Fraction(59, 56)
Q0 = Fraction(-1, 56)
PMATCH = Fraction(19, 20)
PERR = Fraction(1, 60)
ALPH = "ACGT"
R_CONST = Fraction(59, 56)
C_B = Fraction(1, 52500)
L_READ = 1000
P = 2
M_WIN = P * ((L_READ - 1) // P)  # 998
PAIRS = ["AA", "AC", "CA", "CC"]

# Rational ln bounds from ln 2 = 2 * sum_{k>=0} 3^{-(2k+1)}/(2k+1).
LN2_PARTIAL = sum(
    2 * Fraction(1, 3 ** (2 * k + 1)) / (2 * k + 1) for k in range(3)
)
LN2_TAIL_BOUND = Fraction(1, 6804)
LN8192_UPPER = Fraction(91, 10)       # ln 8192 < 91/10
LN8192_LOWER = Fraction(26, 3)        # ln 8192 > 13*(2/3) = 26/3


def Mval(out: str, x: str) -> Fraction:
    return K_CH if out == x else Q0


def chan(y: str, x: str) -> Fraction:
    return PMATCH if y == x else PERR


def v2_for_set(Q: tuple[str, ...]) -> Fraction:
    """Exact V2(Q) = max_r E[G_Q(Y,c)^2 | pair r]."""
    worst = Fraction(-1)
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
    return worst


def midpoint_word(t: int) -> str:
    """S_{2t,t} = A^{t+1} C^{t+1} (AC)^{t-1}, length 4t."""
    return ("A" * (t + 1)) + ("C" * (t + 1)) + ("AC" * (t - 1))


def pair_list(s: str) -> list[str]:
    h = len(s)
    return [s[i] + s[(i + 1) % h] for i in range(h)]


def pair_counts(pairs: list[str]) -> dict[str, int]:
    cnt = {q: 0 for q in PAIRS}
    for q in pairs:
        cnt[q] += 1
    return cnt


def delta_q(Q: tuple[str, ...], t: int) -> int:
    return sum(2 * t if q in ("AA", "CC") else -2 * t for q in Q)


def actual_vq_exact_from_pairs(pairs: list[str], Q: tuple[str, ...], mwin: int) -> Fraction:
    """Exact V_Q(S) using integer window counts and one rational division."""
    h = len(pairs)
    b = [1 if q in Q else 0 for q in pairs]
    b2 = b + b
    pref = [0]
    for x in b2:
        pref.append(pref[-1] + x)
    fQ = sum(b)
    num = 0
    for start in range(h):
        c = pref[start + mwin] - pref[start]
        d = c * h - fQ * mwin
        num += d * d
    return Fraction(num, (mwin * mwin) * (h ** 3))


def block_variance(h: int, t: int, mwin: int) -> Fraction:
    """Proposition B117-Block exact contiguous-block V_Q."""
    return (
        Fraction(t, h) * (1 - Fraction(t, h))
        - Fraction(mwin * mwin - 1, 3 * mwin * h)
    )


def even_block_bound(mwin: int) -> Fraction:
    """Proposition B117-Even bound (m/4 + 1)^2 / m^2."""
    return (Fraction(mwin, 4) + 1) ** 2 / Fraction(mwin * mwin)


def N_upper(V2Q: Fraction, VQ_bound: Fraction, qsize: int, eps: Fraction) -> Fraction:
    return (
        2 * (3 * V2Q / M_WIN + VQ_bound) / (eps * eps)
        + 2 * (qsize * R_CONST * R_CONST + 1) / (3 * eps)
    ) * LN8192_UPPER


def prefactor(V2Q: Fraction, VQ: Fraction, qsize: int, eps: Fraction) -> Fraction:
    """The rational prefactor multiplying ln 8192 in N(Q,eps;S)."""
    return (
        2 * (3 * V2Q / M_WIN + VQ) / (eps * eps)
        + 2 * (qsize * R_CONST * R_CONST + 1) / (3 * eps)
    )


def instances_for_midpoint(h: int, t: int):
    """All applicable (margin, Q, fQ, dQ, eps) for F_CMB^{count,delta}(S_{2t,t})."""
    f = {"AA": t, "AC": t, "CA": t, "CC": t}
    out = []
    for k in range(1, 4):
        for Q in itertools.combinations(PAIRS, k):
            fQ = sum(f[q] for q in Q)
            dQ = delta_q(Q, t)
            out.append(("count", Q, fQ, dQ, Fraction(fQ, 3 * h * h)))
            if dQ != 0:
                out.append(("delta", Q, fQ, dQ, Fraction(abs(dQ), 3 * h * h)))
    return out


def main() -> None:
    # [0] Rational ln(8192) upper and lower bounds.
    assert LN2_PARTIAL == Fraction(842, 1215), LN2_PARTIAL
    assert LN2_PARTIAL + LN2_TAIL_BOUND == Fraction(23581, 34020)
    assert LN2_PARTIAL + LN2_TAIL_BOUND < Fraction(7, 10)
    assert 13 * Fraction(7, 10) == LN8192_UPPER == Fraction(91, 10)
    assert Fraction(2, 3) < LN2_PARTIAL  # positive tail => ln 2 > 2/3
    assert 13 * Fraction(2, 3) == LN8192_LOWER == Fraction(26, 3)
    assert LN8192_LOWER < LN8192_UPPER

    # [A] Structural identities at the two midpoint points.
    T_CERT = 50000
    H_CERT = 4 * T_CERT          # 200000
    W_CERT = 2 * T_CERT          # 100000
    B_CERT = C_B * Fraction(H_CERT) ** 4 / L_READ

    T_OBS = 25000
    H_OBS = 4 * T_OBS            # 100000
    W_OBS = 2 * T_OBS            # 50000
    B_OBS = C_B * Fraction(H_OBS) ** 4 / L_READ

    assert (H_CERT, W_CERT) == (200000, 100000)
    assert (H_OBS, W_OBS) == (100000, 50000)
    assert B_CERT == Fraction(640000000000000, 21)
    assert B_OBS == Fraction(40000000000000, 21)

    pairs_cert = pair_list(midpoint_word(T_CERT))
    pairs_obs = pair_list(midpoint_word(T_OBS))
    assert len(pairs_cert) == H_CERT and len(pairs_obs) == H_OBS

    for t, h, pairs in [(T_CERT, H_CERT, pairs_cert), (T_OBS, H_OBS, pairs_obs)]:
        cnt = pair_counts(pairs)
        assert cnt == {"AA": t, "AC": t, "CA": t, "CC": t}, (t, cnt)
        # Exact pair-position decompositions for the midpoint word.
        assert [i for i, q in enumerate(pairs) if q == "AA"] == list(range(0, t))
        assert [i for i, q in enumerate(pairs) if q == "CC"] == list(range(t + 1, 2 * t + 1))
        assert [i for i, q in enumerate(pairs) if q == "AC"] == (
            [t] + [2 * t + 2 + 2 * j for j in range(t - 1)]
        )
        assert [i for i, q in enumerate(pairs) if q == "CA"] == list(
            range(2 * t + 1, 4 * t, 2)
        )

    # Exact V2(Q) for all 14 non-empty proper pair subsets.
    v2_cache: dict[tuple[str, ...], Fraction] = {}
    for k in range(1, 4):
        for Q in itertools.combinations(PAIRS, k):
            v2_cache[Q] = v2_for_set(Q)
    assert v2_cache[("AA",)] == v2_cache[("CC",)] == v2_cache[("AC",)] == v2_cache[("CA",)]
    assert v2_cache[("AA",)] == Fraction(10936249, 9834496)
    assert abs(float(v2_cache[("AA",)]) - 1.112029431909881) < 1e-12
    assert abs(float(v2_cache[("AA", "CC")]) - 1.113044125494586) < 1e-12
    assert abs(float(v2_cache[("AA", "AC")]) - 1.093534838999375) < 1e-12

    # [B] Proposition B117-Block and B117-Even; direct window sums as checks only.
    vb_cert = block_variance(H_CERT, T_CERT, M_WIN)
    vb_obs = block_variance(H_OBS, T_OBS, M_WIN)
    assert vb_cert == Fraction(37092999, 199600000)
    assert vb_obs == Fraction(18380499, 99800000)
    assert Fraction(3, 16) - Fraction(M_WIN * M_WIN - 1, 12 * M_WIN * T_CERT) == vb_cert
    assert Fraction(3, 16) - Fraction(M_WIN * M_WIN - 1, 12 * M_WIN * T_OBS) == vb_obs
    assert vb_cert < Fraction(1, 4) and vb_obs < Fraction(1, 4)

    even_cert = even_block_bound(M_WIN)
    assert even_cert == Fraction(251001, 3984016)
    assert even_cert < Fraction(63003, 1000000)

    # Direct window-sum consistency checks (not certificate inputs).
    for Q in [("AA",), ("CC",)]:
        assert actual_vq_exact_from_pairs(pairs_cert, Q, M_WIN) == vb_cert
        assert actual_vq_exact_from_pairs(pairs_obs, Q, M_WIN) == vb_obs
    for Q in [("AC",), ("CA",)]:
        assert actual_vq_exact_from_pairs(pairs_cert, Q, M_WIN) <= even_cert

    # [C] At h=200000, t=50000: 0/1-only failure set is exactly the four
    # singleton count instances; with sharper bounds all 24 pass.
    inst_cert = instances_for_midpoint(H_CERT, T_CERT)
    assert len(inst_cert) == 24
    assert sum(1 for m, *_ in inst_cert if m == "count") == 14
    assert sum(1 for m, *_ in inst_cert if m == "delta") == 10

    expected_fail_01 = {
        ("count", ("AA",)),
        ("count", ("CC",)),
        ("count", ("AC",)),
        ("count", ("CA",)),
    }
    fail_01 = set()
    max_ratio = Fraction(-1)
    max_key = None
    rows = []
    for margin, Q, fQ, dQ, eps in inst_cert:
        rho = Fraction(fQ, H_CERT)
        v01 = max(rho, 1 - rho) ** 2
        assert v01 in (Fraction(1, 4), Fraction(9, 16)), (Q, rho)
        assert rho in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))

        ratio_01 = N_upper(v2_cache[Q], v01, len(Q), eps) / B_CERT
        if ratio_01 > 1:
            fail_01.add((margin, Q))
            assert ratio_01 > Fraction(1946, 1000)

        if Q in [("AA",), ("CC",)]:
            vbound = vb_cert
            src = "block"
        elif Q in [("AC",), ("CA",)]:
            vbound = even_cert
            src = "even"
        else:
            vbound = v01
            src = "0/1"
        ratio = N_upper(v2_cache[Q], vbound, len(Q), eps) / B_CERT
        assert ratio <= 1, (margin, Q, ratio)
        rows.append((ratio, margin, Q, src, vbound))

        if ratio > max_ratio:
            max_ratio = ratio
            max_key = (margin, Q)

    assert fail_01 == expected_fail_01, sorted(fail_01)
    assert max_key in {("count", ("AA",)), ("count", ("CC",))}, max_key
    assert max_ratio == N_upper(v2_cache[("AA",)], vb_cert, 1, Fraction(1, 2400000)) / B_CERT
    assert Fraction(650, 1000) < max_ratio < Fraction(651, 1000)
    assert max_ratio == Fraction(814656246932307, 1251891200000000)

    # Spot-check selected sharpened ratios printed in the note.
    def ratio_for(Q, margin, vbound):
        eps = Fraction(T_CERT, 3 * H_CERT * H_CERT) if margin == "count" else Fraction(2 * T_CERT, 3 * H_CERT * H_CERT)
        return N_upper(v2_cache[Q], vbound, len(Q), eps) / B_CERT

    assert abs(float(ratio_for(("AA",), "count", vb_cert)) - 0.650740453269666) < 1e-12
    assert abs(float(ratio_for(("AA",), "delta", vb_cert)) - 0.162685365332065) < 1e-12
    assert abs(float(ratio_for(("AC",), "count", even_cert)) - 0.228213781819152) < 1e-12
    assert abs(float(ratio_for(("AC",), "delta", even_cert)) - 0.057053697469437) < 1e-12
    assert abs(float(N_upper(v2_cache[("AA", "AC", "CA")], Fraction(9, 16), 3,
                             Fraction(2 * T_CERT, 3 * H_CERT * H_CERT)) / B_CERT) - 0.486550573869810) < 1e-12

    # [D] At h=100000, t=25000: run-singleton count obstruction with exact V_Q.
    inst_obs = instances_for_midpoint(H_OBS, T_OBS)
    assert len(inst_obs) == 24
    eps_obs = Fraction(T_OBS, 3 * H_OBS * H_OBS)
    assert eps_obs == Fraction(1, 1200000)
    for Q in [("AA",), ("CC",)]:
        pref = prefactor(v2_cache[Q], vb_obs, 1, eps_obs)
        assert pref * LN8192_LOWER > B_OBS
        ratio_lower = pref * LN8192_LOWER / B_OBS
        ratio_upper_ln = pref * LN8192_UPPER / B_OBS
        assert ratio_lower > Fraction(245, 100)
        assert abs(float(ratio_lower) - 2.457218792658093) < 1e-12
        assert abs(float(ratio_upper_ln) - 2.580079732290998) < 1e-12

    # [L] Local links and no-closure markers.
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary116-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-pairmeter-boundary100-506.md",
        "bal-pairmeter-boundary104-506.md",
        "bal-pairmeter-boundary105-506.md",
        "bal-pairmeter-boundary106-506.md",
        "bal-pairmeter-boundary107-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary117.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
        "proved",
    ]:
        assert marker in note, marker

    print("verify_506_bal_pairmeter_boundary117: OK")
    print(f"  certified point: h={H_CERT}, t={T_CERT}, L={L_READ}, m={M_WIN}")
    print(f"  24/24 applicable CMB instances certified; max proved ratio = {float(max_ratio):.15f}")
    print(f"  block variance at certified point = {float(vb_cert):.15f}")
    print(f"  even-block bound = {float(even_cert):.15f}")
    print(f"  obstruction point: h={H_OBS}, t={T_OBS}")
    print(f"  block variance = {float(vb_obs):.15f}; lower-bound N/B = "
          f"{float(prefactor(v2_cache[('AA',)], vb_obs, 1, eps_obs) * LN8192_LOWER / B_OBS):.15f} > 1")
    print("  0/1-only failures at certified point:", sorted(fail_01))


if __name__ == "__main__":
    main()
