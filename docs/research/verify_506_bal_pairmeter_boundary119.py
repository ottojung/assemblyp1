#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary119-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary119-506.md"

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


def block_variance(t: int) -> Fraction:
    """Proposition B117-Block exact contiguous-block V_Q for AA/CC, h=4t."""
    h = 4 * t
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def even_block_bound() -> Fraction:
    """Proposition B117-Even bound (m/4 + 1)^2 / m^2 (uniform in t)."""
    return (Fraction(M_WIN, 4) + 1) ** 2 / Fraction(M_WIN * M_WIN)


def budget(t: int) -> Fraction:
    h = 4 * t
    return C_B * Fraction(h) ** 4 / L_READ


def eps_for(margin: str, Q: tuple[str, ...], t: int) -> Fraction:
    h = 4 * t
    f = {"AA": t, "AC": t, "CA": t, "CC": t}
    fQ = sum(f[q] for q in Q)
    if margin == "count":
        return Fraction(fQ, 3 * h * h)
    dQ = delta_q(Q, t)
    assert dQ != 0
    return Fraction(abs(dQ), 3 * h * h)


def vbound_for(Q: tuple[str, ...], t: int) -> Fraction:
    if Q in [("AA",), ("CC",)]:
        assert t >= M_WIN
        return block_variance(t)
    if Q in [("AC",), ("CA",)]:
        return even_block_bound()
    h = 4 * t
    f = {"AA": t, "AC": t, "CA": t, "CC": t}
    fQ = sum(f[q] for q in Q)
    rho = Fraction(fQ, h)
    return max(rho, 1 - rho) ** 2


def prefactor(V2Q: Fraction, VQ: Fraction, qsize: int, eps: Fraction) -> Fraction:
    return (
        2 * (3 * V2Q / M_WIN + VQ) / (eps * eps)
        + 2 * (qsize * R_CONST * R_CONST + 1) / (3 * eps)
    )


def N_value(V2Q: Fraction, VQ: Fraction, qsize: int, eps: Fraction, ln_bound: Fraction) -> Fraction:
    return prefactor(V2Q, VQ, qsize, eps) * ln_bound


def all_instances() -> list[tuple[str, tuple[str, ...]]]:
    out = []
    for k in range(1, 4):
        for Q in itertools.combinations(PAIRS, k):
            out.append(("count", Q))
            dQ = delta_q(Q, 1)  # sign pattern independent of t
            if dQ != 0:
                out.append(("delta", Q))
    return out


def ratio_upper(margin: str, Q: tuple[str, ...], t: int) -> Fraction:
    eps = eps_for(margin, Q, t)
    return N_value(v2_cache[Q], vbound_for(Q, t), len(Q), eps, LN8192_UPPER) / budget(t)


def ratio_lower(margin: str, Q: tuple[str, ...], t: int) -> Fraction:
    eps = eps_for(margin, Q, t)
    return N_value(v2_cache[Q], vbound_for(Q, t), len(Q), eps, LN8192_LOWER) / budget(t)


# Precompute V2 cache.
v2_cache: dict[tuple[str, ...], Fraction] = {}
for k in range(1, 4):
    for Q in itertools.combinations(PAIRS, k):
        v2_cache[Q] = v2_for_set(Q)


def main() -> None:
    # [0] Rational ln(8192) bounds.
    assert LN2_PARTIAL == Fraction(842, 1215)
    assert LN2_PARTIAL + LN2_TAIL_BOUND == Fraction(23581, 34020)
    assert LN2_PARTIAL + LN2_TAIL_BOUND < Fraction(7, 10)
    assert 13 * Fraction(7, 10) == LN8192_UPPER == Fraction(91, 10)
    assert Fraction(2, 3) < LN2_PARTIAL
    assert 13 * Fraction(2, 3) == LN8192_LOWER == Fraction(26, 3)

    # [A] Structural family identities.
    inst = all_instances()
    assert len(inst) == 24
    assert sum(1 for m, _ in inst if m == "count") == 14
    assert sum(1 for m, _ in inst if m == "delta") == 10
    for t in [998, 40291, 40292, 50000]:
        h = 4 * t
        pairs = pair_list(midpoint_word(t))
        assert len(pairs) == h
        cnt = {q: 0 for q in PAIRS}
        for q in pairs:
            cnt[q] += 1
        assert cnt == {"AA": t, "AC": t, "CA": t, "CC": t}
        # rho constant
        for k in range(1, 4):
            for Q in itertools.combinations(PAIRS, k):
                fQ = sum(t for _ in Q)
                assert Fraction(fQ, h) == Fraction(len(Q), 4)

    # V2 values (exact).
    assert v2_cache[("AA",)] == v2_cache[("CC",)] == v2_cache[("AC",)] == v2_cache[("CA",)]
    assert v2_cache[("AA",)] == Fraction(10936249, 9834496)

    # [B] Block/Even bounds are the B117 identities.
    assert block_variance(50000) == Fraction(37092999, 199600000)
    assert block_variance(25000) == Fraction(18380499, 99800000)
    eb = even_block_bound()
    assert eb == Fraction(251001, 3984016)
    # Block formula monotone in the good direction? V_Q decreases as t grows.
    # block_variance(t) = 3/16 - (m^2-1)/(12*m*t), so larger t => larger V_Q? No:
    # subtracting smaller (m^2-1)/(12*m*t) means larger value.
    assert block_variance(40292) > block_variance(25000)
    assert block_variance(50000) > block_variance(40292)
    # But still < 3/16.
    assert block_variance(10**9) < Fraction(3, 16)

    # Direct window-sum consistency checks at boundary points (not certificate inputs).
    for t in [40291, 40292]:
        pairs = pair_list(midpoint_word(t))
        for Q in [("AA",), ("CC",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) == block_variance(t)
        for Q in [("AC",), ("CA",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) <= eb

    # [C] Monotonicity of the upper-bound ratio for every instance when t >= m.
    # Common form: ratio(t) = LN_UP/B4 * g(t), B4=256/52500000.
    B4 = C_B * Fraction(4) ** 4 / L_READ
    assert B4 == Fraction(256, 52_500_000)
    C_RATIO = LN8192_UPPER / B4

    for margin, Q in inst:
        V2Q = v2_cache[Q]
        qsz = len(Q)
        f = {"AA": 1, "AC": 1, "CA": 1, "CC": 1}  # per-t counts
        fQ = sum(f[q] for q in Q)
        h_coeff = 4
        # eps = k_eps / t
        if margin == "count":
            # eps = fQ*t/(3*(4t)^2) = fQ/(48*t)
            k_eps = Fraction(fQ, 48)
        else:
            dQ = sum(2 if q in ("AA", "CC") else -2 for q in Q)  # delta_Q / t
            assert dQ != 0
            k_eps = Fraction(abs(dQ), 48)
        # N/ln = 2*(3*V2/m + VQ(t)) * t^2/k_eps^2 + 2*(qsz*R^2+1)/(3*k_eps) * t
        A_coef = 2 * Fraction(3 * V2Q, M_WIN) / (k_eps * k_eps)
        B_lin = 2 * (qsz * R_CONST * R_CONST + 1) / (3 * k_eps)
        if Q in [("AA",), ("CC",)]:
            # VQ(t) = 3/16 - (m^2-1)/(12*m*t)
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + Fraction(3, 16)) / (k_eps * k_eps)
            B_lin = -2 * Fraction(M_WIN * M_WIN - 1, 12 * M_WIN) / (k_eps * k_eps) + 2 * (
                qsz * R_CONST * R_CONST + 1
            ) / (3 * k_eps)
            # ratio = C_RATIO * (A_coef*t^2 + B_lin*t) / t^4 = C_RATIO*(A_coef/t^2 + B_lin/t^3)
            # decreasing when 2*A_coef*t + 3*B_lin > 0
            threshold_mono = -3 * B_lin / (2 * A_coef)
            assert threshold_mono < 700  # comfortably below M_WIN
            # verify at m and above
            for t in [M_WIN, 700, 40291, 40292, 10**6]:
                assert 2 * A_coef * t + 3 * B_lin > 0
            # algebraic monotonicity certificate: for t>=m, derivative numerator negative
            assert 2 * A_coef * M_WIN + 3 * B_lin > 0
        elif Q in [("AC",), ("CA",)]:
            VQ = eb
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ) / (k_eps * k_eps)
            # B_lin same positive linear term, VQ constant
            # ratio = C_RATIO*(A_coef/t^2 + B_lin/t^3), A_coef>0, B_lin>0 => decreasing for t>0
            assert A_coef > 0 and B_lin > 0
        else:
            fQn = sum(1 for _ in Q)
            rho = Fraction(fQn, 4)
            VQ = max(rho, 1 - rho) ** 2
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ) / (k_eps * k_eps)
            assert A_coef > 0 and B_lin > 0

        # Check the formula matches the direct ratio at two points.
        for t in [40291, 40292, 50000]:
            direct = ratio_upper(margin, Q, t)
            VQt = vbound_for(Q, t)
            formula = C_RATIO * (2 * (Fraction(3 * V2Q, M_WIN) + VQt) / (k_eps * k_eps) / (t * t) + 2 * (
                qsz * R_CONST * R_CONST + 1
            ) / (3 * k_eps) / (t ** 3))
            assert direct == formula, (margin, Q, t, direct, formula)

    # [D] Boundary threshold: t=40291 fails for AA/CC count; t=40292 passes all 24.
    t_fail = 40291
    t_pass = 40292

    r_fail_aa = ratio_upper("count", ("AA",), t_fail)
    r_fail_cc = ratio_upper("count", ("CC",), t_fail)
    assert r_fail_aa == r_fail_cc
    assert r_fail_aa > 1
    assert r_fail_aa == Fraction(409422301795728609375, 409412153226609438976)
    assert abs(float(r_fail_aa) - 1.000024788148176) < 1e-15

    # lower-bound is inconclusive at 40291 (so not a true-N obstruction there)
    assert ratio_lower("count", ("AA",), t_fail) < 1
    assert ratio_lower("count", ("AA",), t_fail) > Fraction(952, 1000)

    # but a genuine lower-bound obstruction holds at t=39000
    t_obs = 39000
    r_obs_lo = ratio_lower("count", ("AA",), t_obs)
    assert r_obs_lo > 1
    assert abs(float(r_obs_lo) - 1.0161343934349676) < 1e-12
    # and upper bound also fails there
    assert ratio_upper("count", ("AA",), t_obs) > 1

    # t=40292: all 24 pass
    worst = Fraction(-1)
    worst_key = None
    for margin, Q in inst:
        r = ratio_upper(margin, Q, t_pass)
        assert r <= 1, (margin, Q, float(r))
        if r > worst:
            worst = r
            worst_key = (margin, Q)
    assert worst_key in {("count", ("AA",)), ("count", ("CC",))}
    assert worst == ratio_upper("count", ("AA",), t_pass)
    assert worst < 1
    assert worst == Fraction(14622591947042015625, 14622951361521176576)
    assert abs(float(worst) - 0.9999754212080534) < 1e-15

    # [E] Infinite-tail certificate: by monotonicity, all 24 pass for every integer t>=40292.
    # We certify monotonicity algebraically above and check the boundary;
    # here we also sanity-check a spread of larger t values.
    for t in [40292, 40293, 40300, 41000, 45000, 50000, 100000, 10**6]:
        for margin, Q in inst:
            assert ratio_upper(margin, Q, t) <= 1, (t, margin, Q)
        # AA/CC count remains the bottleneck in this checked range
        w, k = max(((ratio_upper(margin, Q, t), (margin, Q)) for margin, Q in inst), key=lambda x: x[0])
        assert k[0] == "count" and k[1] in {("AA",), ("CC",)}

    # [F] Local links and no-closure markers.
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary117-506.md",
        "bal-pairmeter-boundary116-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-pairmeter-boundary100-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary119.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
        "proved",
        "fail-closed",
    ]:
        assert marker in note, marker

    print("verify_506_bal_pairmeter_boundary119: OK")
    print(f"  threshold t_pass={t_pass}, t_fail={t_fail}")
    print(f"  AA/CC count ratio at t=40291: {float(r_fail_aa):.15f} (upper bound > 1)")
    print(f"  AA/CC count ratio at t=40292: {float(worst):.15f} (upper bound <= 1)")
    print(f"  AA/CC count lower-bound ratio at t=39000: {float(r_obs_lo):.15f} (>1, genuine obstruction)")


if __name__ == "__main__":
    main()
