#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary120-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary120-506.md"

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

# ln2 = 2*sum_{j>=0} 1/((2j+1)*3^(2j+1)).  Use n=4 terms for the sharp bracket.
N_LN_TERMS = 4
LN2_PARTIAL_4 = sum(
    Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(N_LN_TERMS)
)
LN2_TAIL_4 = Fraction(9, 4 * (2 * N_LN_TERMS + 1) * 3 ** (2 * N_LN_TERMS + 1))
LN8192_LOWER = 13 * LN2_PARTIAL_4
LN8192_UPPER = 13 * (LN2_PARTIAL_4 + LN2_TAIL_4)

# B119 coarse bounds (kept as sanity anchors).
LN2_PARTIAL_3 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(3))
LN2_TAIL_3 = Fraction(1, 6804)
LN8192_COARSE_UPPER = Fraction(91, 10)
LN8192_COARSE_LOWER = Fraction(26, 3)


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
    """B117 exact contiguous-block V_Q for AA/CC, h=4t."""
    h = 4 * t
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def even_block_bound() -> Fraction:
    """B117 even-block bound (m/4 + 1)^2 / m^2 (uniform in t)."""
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


def ratio(margin: str, Q: tuple[str, ...], t: int, ln_bound: Fraction) -> Fraction:
    eps = eps_for(margin, Q, t)
    return N_value(v2_cache[Q], vbound_for(Q, t), len(Q), eps, ln_bound) / budget(t)


# Precompute V2 cache.
v2_cache: dict[tuple[str, ...], Fraction] = {}
for k in range(1, 4):
    for Q in itertools.combinations(PAIRS, k):
        v2_cache[Q] = v2_for_set(Q)


def main() -> None:
    inst = all_instances()
    assert len(inst) == 24
    assert sum(1 for m, _ in inst if m == "count") == 14
    assert sum(1 for m, _ in inst if m == "delta") == 10

    # [0] Rational ln(8192) bounds.
    # Coarse B119 bounds.
    assert LN2_PARTIAL_3 == Fraction(842, 1215)
    assert LN2_PARTIAL_3 + LN2_TAIL_3 == Fraction(23581, 34020)
    assert LN2_PARTIAL_3 + LN2_TAIL_3 < Fraction(7, 10)
    assert 13 * Fraction(7, 10) == LN8192_COARSE_UPPER == Fraction(91, 10)
    assert Fraction(2, 3) < LN2_PARTIAL_3
    assert 13 * Fraction(2, 3) == LN8192_COARSE_LOWER == Fraction(26, 3)

    # Sharp n=4 bounds: ln2 = 2*sum 1/((2j+1)*3^(2j+1)).
    # Partial sum is a lower bound (positive terms).
    # Tail bound: remainder < 2/((2n+1)*3^(2n+1)) * sum_{k>=0} 1/9^k = 9/(4*(2n+1)*3^(2n+1)).
    assert N_LN_TERMS == 4
    assert LN2_PARTIAL_4 == sum(
        Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(4)
    )
    # Explicit rational value (sanity): 2/3 + 2/81 + 2/1215 + 2/15309
    assert LN2_PARTIAL_4 == Fraction(2, 3) + Fraction(2, 81) + Fraction(2, 1215) + Fraction(2, 15309)
    assert LN2_TAIL_4 == Fraction(9, 4 * 9 * (3 ** 9))
    # Tail bound is valid because factor 1/(2j+1) <= 1/(2n+1) and geometric tail 9/8.
    # (Documentary algebraic identity; the inequality is the standard geometric bound.)
    assert LN2_TAIL_4 > 0
    assert LN8192_LOWER == 13 * LN2_PARTIAL_4
    assert LN8192_UPPER == 13 * (LN2_PARTIAL_4 + LN2_TAIL_4)
    assert LN8192_COARSE_LOWER < LN8192_LOWER < LN8192_UPPER < LN8192_COARSE_UPPER

    # [A] Structural family identities.
    for t in [998, 40092, 40093, 40292, 50000]:
        h = 4 * t
        pairs = pair_list(midpoint_word(t))
        assert len(pairs) == h
        cnt = {q: 0 for q in PAIRS}
        for q in pairs:
            cnt[q] += 1
        assert cnt == {"AA": t, "AC": t, "CA": t, "CC": t}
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
    assert block_variance(40093) > block_variance(40092)
    assert block_variance(10**9) < Fraction(3, 16)

    # Direct window-sum consistency checks at boundary points.
    for t in [40092, 40093]:
        pairs = pair_list(midpoint_word(t))
        for Q in [("AA",), ("CC",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) == block_variance(t)
        for Q in [("AC",), ("CA",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) <= eb

    # [C] Monotonicity of the ratio for every instance when t >= m.
    # ratio(t) = C * (A_Q / t^2 + B_Q / t^3), C = ln_bound/B4 > 0.
    # So sign of derivative is sign of -(2*A_Q*t + 3*B_Q).
    B4 = C_B * Fraction(4) ** 4 / L_READ
    assert B4 == Fraction(256, 52_500_000)

    for margin, Q in inst:
        V2Q = v2_cache[Q]
        qsz = len(Q)
        fQ = len(Q)
        if margin == "count":
            k_eps = Fraction(fQ, 48)
        else:
            dQ = sum(2 if q in ("AA", "CC") else -2 for q in Q)
            assert dQ != 0
            k_eps = Fraction(abs(dQ), 48)

        # A_coef, B_lin for ratio = C*(A_coef/t^2 + B_lin/t^3) (independent of ln).
        base_A = 2 * Fraction(3 * V2Q, M_WIN) / (k_eps * k_eps)
        B_lin = 2 * (qsz * R_CONST * R_CONST + 1) / (3 * k_eps)
        if Q in [("AA",), ("CC",)]:
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + Fraction(3, 16)) / (k_eps * k_eps)
            B_lin = -2 * Fraction(M_WIN * M_WIN - 1, 12 * M_WIN) / (k_eps * k_eps) + 2 * (
                qsz * R_CONST * R_CONST + 1
            ) / (3 * k_eps)
            # Monotone decreasing when 2*A_coef*t + 3*B_lin > 0.
            mono_threshold = -Fraction(3 * B_lin, 2 * A_coef)
            assert mono_threshold < 700 < M_WIN
            assert 2 * A_coef * M_WIN + 3 * B_lin > 0
        elif Q in [("AC",), ("CA",)]:
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + eb) / (k_eps * k_eps)
            assert A_coef > 0
            assert B_lin > 0
        else:
            # constant V_Q bound (0/1 range), B_lin > 0, A_coef > 0.
            h = 4  # dummy
            rho = Fraction(len(Q), 4)
            VQ_const = max(rho, 1 - rho) ** 2
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ_const) / (k_eps * k_eps)
            assert A_coef > 0
            assert B_lin > 0

        # The decreasing condition holds for all t >= M_WIN.
        if Q in [("AA",), ("CC",)]:
            assert 2 * A_coef * M_WIN + 3 * B_lin > 0
        else:
            # A_coef>0,B_lin>0 implies decreasing for all t>0.
            assert 2 * A_coef * 1 + 3 * B_lin > 0

        # Sanity: evaluate monotonicity numerically-adjacent integers.
        for t in [M_WIN, M_WIN + 1, 40092, 40093, 10**6]:
            # ratio decreases => ratio(t) >= ratio(t+1)
            r_t = ratio(margin, Q, t, LN8192_UPPER)
            r_t1 = ratio(margin, Q, t + 1, LN8192_UPPER)
            assert r_t > r_t1

    # [D] Exact threshold boundary for true N (tight ln bracket).
    t_fail = 40092
    t_pass = 40093

    # AA/CC count is the bottleneck at both points.
    worst_fail = max((ratio(m, Q, t_fail, LN8192_LOWER), m, Q) for m, Q in inst)
    worst_pass = max((ratio(m, Q, t_pass, LN8192_UPPER), m, Q) for m, Q in inst)
    assert worst_fail[1] == "count" and worst_fail[2] in [("AA",), ("CC",)]
    assert worst_pass[1] == "count" and worst_pass[2] in [("AA",), ("CC",)]

    # Genuine obstruction at t_fail: true N > B because N_lower > B.
    for Q in [("AA",), ("CC",)]:
        r_lo = ratio("count", Q, t_fail, LN8192_LOWER)
        r_hi = ratio("count", Q, t_fail, LN8192_UPPER)
        assert r_lo > 1  # genuine obstruction
        assert r_hi > 1  # also fails upper bound (consistent)
    # Sanity exact values (recomputed).
    r_fail_aa = ratio("count", ("AA",), t_fail, LN8192_LOWER)
    assert r_fail_aa > Fraction(1000017, 1000000)  # > 1.000017

    # Certification at t_pass: true N < B because N_upper < B.
    for margin, Q in inst:
        r_up = ratio(margin, Q, t_pass, LN8192_UPPER)
        assert r_up < 1, (margin, Q, float(r_up))
    r_pass_aa = ratio("count", ("AA",), t_pass, LN8192_UPPER)
    assert r_pass_aa < Fraction(999986, 1000000)  # < 0.999986
    assert r_pass_aa > Fraction(999985, 1000000)

    # Also record the ln-free rational threshold for AA/CC count.
    # N < B iff ln8192 < B(t)/prefactor(t).
    for t in [t_fail, t_pass]:
        eps = eps_for("count", ("AA",), t)
        pf = prefactor(v2_cache[("AA",)], vbound_for(("AA",), t), 1, eps)
        thresh = budget(t) / pf
        if t == t_fail:
            assert LN8192_LOWER > thresh  # obstruction (ln is above threshold)
            assert thresh < LN8192_UPPER
        else:
            assert LN8192_UPPER < thresh  # certified (ln is below threshold)
            assert thresh > LN8192_LOWER

    # B119 coarse-bound sanity: upper bound 91/10 still certifies at 40292 and fails at 40291.
    assert ratio("count", ("AA",), 40292, LN8192_COARSE_UPPER) < 1
    assert ratio("count", ("AA",), 40291, LN8192_COARSE_UPPER) > 1
    # Lower coarse bound gives obstruction at 39000 (B119).
    assert ratio("count", ("AA",), 39000, LN8192_COARSE_LOWER) > 1

    # [E] Infinite-tail sanity checks.
    for t in [t_pass, 50000, 10**5, 10**6]:
        for margin, Q in inst:
            assert ratio(margin, Q, t, LN8192_UPPER) < 1
    for t in [M_WIN, 10000, 30000, t_fail]:
        assert ratio("count", ("AA",), t, LN8192_LOWER) > 1

    # [L] Local links and no-closure markers.
    note_path = Path(__file__).resolve().parent / NOTE
    text = note_path.read_text(encoding="utf-8")
    for needle in [
        "B120-TrueThreshold",
        "ln8192",
        "LN8192_LOWER",
        "LN8192_UPPER",
        "N_lower",
        "N_upper",
        "No closure claim",
        "fail-closed",
    ]:
        assert needle in text, needle
    for ref in [
        "bal-pairmeter-boundary119-506.md",
        "bal-pairmeter-boundary117-506.md",
        "bal-pairmeter-boundary99-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary120.py",
    ]:
        assert ref in text, ref

    print("verify_506_bal_pairmeter_boundary120: ok")


if __name__ == "__main__":
    main()
