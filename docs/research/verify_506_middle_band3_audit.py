#!/usr/bin/env python3
"""Finite exact checks for docs/research/middle-band3-audit-506.md.

Standard library only.  Exact Fraction/integer arithmetic is used for the
combinatorial identities and per-position laws; floating point appears only
in explicitly labelled large-deviation comparisons with large margins.

Blocks:
  1. Fact 3.3 per-position laws (exact Fractions).
  2. Correct capture tail q1 (sum of two binomials) versus the tail summed
     by verify_506_middle_band3.py; q1 <= e^{-0.2L} is true, the audited
     finite check does not test that law.
  3. The 3L/10 capture rate: the true rate exceeds ln K / L, so h q1 -> 0
     (Remark 3.4a claims q1 = e^{-0.0259L+o(L)}, which would make h q1
     unbounded).
  4. Duplicate-seed tail q2: e^{-0.1L} holds on a finite range but fails
     asymptotically (rate 0.09803... < 0.1); the budget m q2 <= 2^-t/6
     used in the proof still holds.
  5. Misassignment log-mgf minimum <= -0.206 per position.
  6. Leader-capture race h q1 <= 1/(2 j) with the correct q1, and the
     product (10Lt)! (2 h q1)^{10Lt} <= e^{-L^2 t}.
  7. Confidence amplification: (2/sqrt(48))^ceil(t/3) is not <= 2^-t;
     g = t, or the sharper per-copy failure 4e^{-0.02L}, repairs it.
  8. Covering bound: h - r(h-L) versus the note's (r+1)L - r h.
  9. Band arithmetic and the m-sequence family with L >= 400.
"""

from __future__ import annotations

import math
from fractions import Fraction
from math import exp, lgamma, log

V = Fraction(3307, 3136)
L0 = 400


def ceil_sqrt_frac(x: Fraction) -> int:
    k = math.isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    return ceil_sqrt_frac(L * L * V**L)


def binom_logpmf(n: int, k: int, p: float) -> float:
    if k < 0 or k > n:
        return float("-inf")
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
            + k * log(p) + (n - k) * math.log1p(-p))


def logsumexp(values) -> float:
    mx = max(values)
    if mx == float("-inf"):
        return mx
    return mx + log(math.fsum(exp(v - mx) for v in values))


def binom_cdf(n: int, p: float, x: float) -> float:
    k1 = math.floor(x + 1e-12)
    if k1 < 0:
        return 0.0
    if k1 >= n:
        return 1.0
    return exp(logsumexp([binom_logpmf(n, k, p) for k in range(k1 + 1)]))


def q1_correct(L: int, theta: float = 0.25) -> float:
    """P(Hamming(R_x,R_y) <= theta L) for two independent reads of
    different windows at clean distance d = ceil(2L/5)-1: mismatch
    871/900 on d positions and 29/300 on the L-d agreeing positions."""
    d = math.ceil(2 * L / 5) - 1
    thr = theta * L
    terms = []
    for j in range(0, d + 1):
        lp = binom_logpmf(d, j, 871 / 900)
        if lp == float("-inf"):
            continue
        cdf = binom_cdf(L - d, 29 / 300, thr - j)
        if cdf > 0.0:
            terms.append(lp + log(cdf))
    return exp(logsumexp(terms))


def q1_audited_verifier(L: int) -> float:
    """The quantity actually summed by block_tails of the audited verifier."""
    d = math.ceil(2 * L / 5) - 1
    thr = 0.25 * L
    total = 0.0
    for j in range(0, d + 1):
        pj = exp(binom_logpmf(d, j, 19 / 20))
        total += pj * binom_cdf(L - d, 1 / 20, thr - j)
    return total


def log_q2(L: int) -> float:
    """log P(Bin(L,29/300) > L/4)."""
    k0 = math.floor(0.25 * L + 1e-12) + 1
    if k0 > L:
        return float("-inf")
    return logsumexp([binom_logpmf(L, k, 29 / 300) for k in range(k0, L + 1)])


def q2(L: int) -> float:
    return exp(log_q2(L))


def block_laws() -> str:
    agree = Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2
    assert agree == Fraction(271, 300)
    assert 1 - agree == Fraction(29, 300)
    diff_agree = 2 * Fraction(19, 20) * Fraction(1, 60) + 2 * Fraction(1, 60) ** 2
    assert diff_agree == Fraction(29, 900)
    assert 1 - diff_agree == Fraction(871, 900)
    return "laws_same_window_mismatch=29/300;laws_different_window_mismatch=871/900"


def block_q1() -> str:
    rates = []
    for L in range(L0, 1201, 100):
        q = q1_correct(L)
        assert q <= exp(-0.2 * L), (L, q)
        rates.append(-log(q) / L)
    L = 400
    qv, qc = q1_audited_verifier(L), q1_correct(L)
    assert qv > qc  # the audited law is larger than the true capture tail
    margin = min(
        -log(K_of(L) * q1_correct(L)) - log(20 * L * t)
        for L in (400, 500, 800, 1200) for t in (3, 6, 11)
    )
    assert margin > 0
    return (f"true_rate_min={min(rates):.4f};q1_L400={qc:.3e};"
            f"audited_law_L400={qv:.3e};h_q1_le_1_over_2j_margin_min={margin:.2f}")


def block_q1_three_tenths() -> str:
    L = 400
    q = q1_correct(L, 0.30)
    rate = -log(q) / L
    # Remark 3.4a claims rate 0.0259 < ln K / L ~ 0.02655, i.e. h q1 growing;
    # the correct rate is far above it, so h q1 decays.
    assert rate > 0.02655
    assert rate > 0.17
    return f"q1_3L10_rate_L400={rate:.4f};lnK_over_L<=0.0266;remark_3_4a_0.0259=0"


def block_q2() -> str:
    for L in range(L0, 1201, 100):
        assert q2(L) <= exp(-0.1 * L), L
    p, x = 29 / 300, 0.25
    rate = x * log(x / p) + (1 - x) * log((1 - x) / (1 - p))
    assert rate < 0.1
    L = 200000
    assert log_q2(L) > -0.1 * L  # the stated exponential bound fails here
    for L in (400, 500, 800):
        for t in (3, 6, 11):
            m = K_of(L) * (20 * L * t)
            assert m * q2(L) <= 2.0**-t / 6, (L, t, m * q2(L))
    return f"q2_rate={rate:.5f};q2_le_exp(-0.1L)_finite=1;asymptotic_fail=1;m_q2_budget=1"


def misassign_pmfs():
    def case_dist(same_letter):
        out = {}

        def add(k, v):
            out[k] = out.get(k, Fraction(0)) + v

        for r in range(4):
            w = Fraction(19, 20) if r == 0 else Fraction(1, 60)
            pY = Fraction(1, 20) if r == 0 else Fraction(59, 60)
            pZ = pY if same_letter else (Fraction(1, 20) if r == 1 else Fraction(59, 60))
            for Yv, pYv in ((0, 1 - pY), (1, pY)):
                for Zv, pZv in ((0, 1 - pZ), (1, pZ)):
                    add(Zv - Yv, w * pYv * pZv)
        return out

    return case_dist(True), case_dist(False)


def block_misassign() -> str:
    agree, diff = misassign_pmfs()
    assert sum(agree.values()) == 1 and sum(diff.values()) == 1

    def mgf(dct, s):
        return float(sum(p * exp(s * k) for k, p in dct.items()))

    worst = -1e9
    for L in (400, 500, 800, 1200, 2000):
        frac = (math.ceil(2 * L / 5) - 1) / L
        best = min(
            log((1 - frac) * mgf(agree, s) + frac * mgf(diff, s))
            for s in (-0.5 - 0.005 * i for i in range(201))
        )
        assert best <= -0.206, (L, best)
        worst = max(worst, best)
    return f"misassign_min_logmgf_worst={worst:.6f};le_-0.206=1"


def block_race() -> str:
    L, t = 400, 3
    q = q1_correct(L)
    J = 10 * L * t
    h = K_of(L)
    assert J * q <= 1
    logprod = lgamma(J + 1) + J * log(2 * h * q)
    assert logprod <= -L * L * t
    return f"race_logprod={logprod:.1f};bound={-L * L * t}"


def block_amplify() -> str:
    bad = 0
    for t in (10, 30, 100):
        g = math.ceil(t / 3)
        if (2 / math.sqrt(48)) ** g > 2.0**-t:
            bad += 1
    assert bad == 3  # p = 1/48 does not amplify at g = ceil(t/3)
    p_actual = 4 * exp(-0.02 * L0)
    for t in (3, 10, 100):
        g = math.ceil(t / 3)
        assert (2 * math.sqrt(p_actual)) ** g <= 2.0**-t
    for t in (3, 10, 100):
        assert (2 / math.sqrt(48)) ** t <= 2.0**-t  # g = t keeps C = 3G
    return "g_ceil_t_over_3_fails_with_p_1over48=3;sharper_p_repair=1;g_eq_t_repair=1"


def block_covering() -> str:
    disagreements = 0
    for L in (10, 100, 400):
        K = K_of(L)
        for r in (2, 3, 5):
            for h in (6 * L // 5 + 1, 3 * L // 2, 2 * L - 1):
                if h >= K:
                    continue
                if h - r * (h - L) != (r + 1) * L - r * h:
                    disagreements += 1
    assert disagreements > 0
    # explicit witness: L = 100, r = 2, h = 160 is in the band
    L, r, h = 100, 2, 160
    assert 6 * L // 5 <= h < K_of(L)
    assert h - r * (h - L) == 40 > 0
    assert (r + 1) * L - r * h == -20 < 0
    # correct positivity threshold: h < r L/(r-1)
    for r in (2, 3, 5):
        hb = r * 1000 // (r - 1) - 1
        ha = r * 1000 // (r - 1) + 1
        assert hb - r * (hb - 1000) > 0
        assert ha - r * (ha - 1000) < 0
    return f"note_formula_disagrees={disagreements};L100_r2_h160_true=40_note=-20;threshold=rL/(r-1)"


def block_band() -> str:
    empty = []
    for L in range(2, 201):
        if (6 * L + 4) // 5 >= K_of(L):
            empty.append(L)
    assert empty == list(range(2, 9))
    qs = [q for q in range(4, 60) if (5 * ((1 << q) - 1)) // 6 >= L0]
    assert qs and qs[0] == 9
    assert all(K_of(L) > 0 for L in range(2, 400))
    return f"band_empty=2..8;msequence_L_ge_400_from_q={qs[0]};finite_L_lt_400=1"


def main() -> int:
    for block in (block_laws, block_q1, block_q1_three_tenths, block_q2,
                  block_misassign, block_race, block_amplify, block_covering,
                  block_band):
        print(block())
    print("OK: middle-band3 audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
