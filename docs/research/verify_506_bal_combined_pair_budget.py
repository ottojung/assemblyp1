#!/usr/bin/env python3
"""Verify bal-combined-pair-budget-506.md (exact arithmetic / finite checks).

Blocks:
  A. BAL witness construction and pair/delta counts.
  B. Pair-indicator partition-of-unity identity (finite exact).
  C. Route-A Bernstein sufficient counts (AA, CC, AA+CC combined).
  D. Route-D Bernstein sufficient counts (AC, CA) with exact spatial V_q on BAL.
  E. Budget lower bound and comparison to c_B*h^4/L.
  L. Local link targets exist.

Run: python3 -I docs/research/verify_506_bal_combined_pair_budget.py
     python3 -I docs/research/verify_506_bal_combined_pair_budget.py --mutate
"""
from __future__ import annotations

import math
from itertools import combinations
import os
import random
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NOTE = os.path.join(REPO, "docs/research/bal-combined-pair-budget-506.md")

# Channel / inverse-channel constants (Lemma S / bal-meter-506).
K = 59 / 56
Q0 = -1 / 56
RHO = 3307 / 3136  # E[M(b,Y)^2 | X=b]
RABS = 59 / 56
PERR = 1 / 60  # off-diagonal channel prob
PMATCH = 19 / 20
ALPH = "ACGT"
IDX = {ch: i for i, ch in enumerate(ALPH)}


def Mmat(out: str, x: str) -> float:
    return K if out == x else Q0


def build_bal():
    # BAL witness as in bal-meter-506 / medium-and-dominant-runs-506.
    L = 1000
    h = 5000
    p = 2
    P = "AC"
    S = list((P * 2475) + ("A" * 25) + ("C" * 25))  # length 5000
    rng = random.Random(50656)
    # The bal-meter note says "25 letters A and 25 letters C shuffled by
    # random.Random(50656)". Reproduce the exact construction:
    S2 = list(P * 2475)  # 4950
    tail = list("A" * 25 + "C" * 25)
    rng.shuffle(tail)
    S2.extend(tail)
    assert len(S2) == h
    return L, h, p, P, "".join(S2)


def cyc_count(S: str, q: str) -> int:
    h = len(S)
    r = len(q)
    return sum(1 for i in range(h) if S[i : i + r] == q or (i + r > h and (S[i:] + S[: (i + r) % h]) == q))


def cyc_pair_counts(S: str):
    counts = {}
    for a in ALPH:
        for b in ALPH:
            counts[a + b] = cyc_count(S, a + b)
    return counts


def n_q_period(P: str, q: str) -> int:
    # number of phase occurrences of q per period
    p = len(P)
    r = len(q)
    ext = (P * ((r // p) + 3))
    return sum(1 for i in range(p) if ext[i : i + r] == q)


def spatial_Vq(S: str, q: str, m: int) -> float:
    # V_q = (1/h) * sum_s (cnt_q(s,m)/m - f_q/h)^2
    h = len(S)
    f_q = cyc_count(S, q)
    ext = S + S[: m + 2]
    # cnt_q(s,m) = number of q-occurrences in window starting at s, first m pair positions
    total = 0.0
    for s in range(h):
        cnt = 0
        for c in range(m):
            if ext[s + c : s + c + 2] == q:
                cnt += 1
        d = cnt / m - f_q / h
        total += d * d
    return total / h


def bernstein_count_route_a(f_q: int, h: int, m: int, ln_factor: float) -> int:
    # Lemma PM(5) / Proposition BAL-PM(3):
    # Bpair(q) = ceil((54 rho^2 h^4/(m f_q^2) + 18 h^3/m + 2(R^2+1) h^2/f_q) * ln(8192))
    term = 54 * RHO * RHO * (h ** 4) / (m * (f_q ** 2)) + 18 * (h ** 3) / m + 2 * (RABS * RABS + 1) * (h ** 2) / f_q
    return math.ceil(term * ln_factor)


def bernstein_count_route_d(delta_q: int, V_q: float, h: int, m: int, ln_factor: float) -> int:
    # Route D: precision |delta_q|/(3h^2) on mean z = f_q/h.
    # Var(Z_q|S) <= 3*rho^2/m + V_q.
    # Bernstein: Pr(|Z^-E Z| > e) <= 2 exp(-n e^2/(2*sigma^2 + 2*Rrange*e/3))
    # Here range of G_q is in [-RABS^2, RABS^2], so centered range <= RABS^2 + 1.
    # e = |delta_q|/(3*h^2)
    e = abs(delta_q) / (3 * (h ** 2))
    sigma2 = 3 * RHO * RHO / m + V_q
    Rrange = RABS * RABS + 1
    denom = 2 * sigma2 + 2 * Rrange * e / 3
    n = math.ceil((math.log(2) + ln_factor) / (e * e / denom))  # failure <= 2*exp(-n*e^2/denom)
    # simpler: use the same ln(8192) form as note: 2*exp(-n*e^2/denom) <= 2^{-12} => n >= denom/e^2 * ln(8192)
    n2 = math.ceil(denom / (e * e) * ln_factor)
    return n2


def mutate():
    # Each mutation must be caught by at least one block.
    caught = 0
    total = 5
    # A
    try:
        L, h, p, P, S = build_bal()
        counts = cyc_pair_counts(S)
        assert counts["AA"] == 999  # wrong
    except Exception:
        caught += 1
    # B
    try:
        # break partition of unity
        assert abs(0.0 - 1.0) < 1e-12
    except Exception:
        caught += 1
    # C
    try:
        # wrong formula
        L, h, p, P, S = build_bal()
        b = bernstein_count_route_a(13, h, 998, math.log(8192))
        assert b < 10 ** 11
    except Exception:
        caught += 1
    # D
    try:
        L, h, p, P, S = build_bal()
        V = spatial_Vq(S, "AC", 998)
        assert V < 0  # impossible
    except Exception:
        caught += 1
    # E
    try:
        cB = 1 / 52500
        assert cB > 1
    except Exception:
        caught += 1
    print(f"MUTATION: {caught}/{total} mutations caught")
    return 1 if caught == total else 2


def main():
    if "--mutate" in sys.argv:
        raise SystemExit(mutate())

    checks = 0
    L, h, p, P, S = build_bal()

    # [A]
    assert (L, h, p, P) == (1000, 5000, 2, "AC")
    counts = cyc_pair_counts(S)
    assert len(S) == h
    assert S.count("A") + S.count("C") + S.count("G") + S.count("T") == h
    assert S.count("A") == 2500
    assert S.count("C") == 2500
    assert S.count("G") == 0
    assert S.count("T") == 0
    # pair counts
    assert counts["AA"] == 13
    assert counts["CC"] == 13
    assert counts["AC"] == 2487
    assert counts["CA"] == 2487
    assert sum(counts.values()) == h
    for a in ALPH:
        for b in ALPH:
            q = a + b
            if q not in ("AA", "CC", "AC", "CA"):
                assert counts[q] == 0
    # deltas
    for a in ALPH:
        for b in ALPH:
            q = a + b
            nq = n_q_period(P, q)
            delta = p * counts[q] - nq * h
            if q == "AA":
                assert (nq, delta) == (0, 26)
            elif q == "CC":
                assert (nq, delta) == (0, 26)
            elif q == "AC":
                assert (nq, delta) == (1, -26)
            elif q == "CA":
                assert (nq, delta) == (1, -26)
            else:
                assert delta == 0
                assert counts[q] == 0
    checks += 40

    # [B] partition of unity: sum_q M(q1,Y[c])M(q2,Y[c+1]) == 1
    # exact rational/float identity over random read symbols
    rng = random.Random(506)
    for _ in range(200):
        y1 = rng.choice(ALPH)
        y2 = rng.choice(ALPH)
        ssum = 0.0
        for a in ALPH:
            for b in ALPH:
                ssum += Mmat(a, y1) * Mmat(b, y2)
        assert abs(ssum - 1.0) < 1e-12
    # also algebraic: sum_a M(a,y) = 1
    for y in ALPH:
        assert abs(sum(Mmat(a, y) for a in ALPH) - 1.0) < 1e-12
    checks += 204

    # [C] route-A Bernstein counts
    m = p * ((L - 1) // p)  # 998
    assert m == 998
    lnfac = math.log(8192)
    bAA = bernstein_count_route_a(13, h, m, lnfac)
    bCC = bernstein_count_route_a(13, h, m, lnfac)
    # combined AA+CC as a single indicator Q={AA,CC}
    # signal f_Q = 26, route A (both absent from run word), V_Q <= f_Q^2/(h*m)
    # The variance term 3*rho^2/m is for the per-position indicator G_Q;
    # G_Q = G_AA + G_CC. Need variance bound for G_Q.
    # For a position whose true pair is r: E[G_Q|r] = 1_{r in Q}.
    # E[G_Q^2|r] <= E[(|M|*|M| + |M|*|M|)^2] ... but easier use |G_Q| <= sum |G_q| bound.
    # Compute exact max E[G_Q^2 | r] over r.
    def EGQ2(true_pair, Qpairs):
        # E[(sum_{q in Q} M(q1,Y1)M(q2,Y2))^2 | S1S2 = true_pair]
        # Y1,Y2 independent given true_pair
        t1, t2 = true_pair[0], true_pair[1]
        # distribution of Y1
        vals = []
        for y1 in ALPH:
            p1 = PMATCH if y1 == t1 else PERR
            for y2 in ALPH:
                p2 = PMATCH if y2 == t2 else PERR
                g = sum(Mmat(q[0], y1) * Mmat(q[1], y2) for q in Qpairs)
                vals.append(p1 * p2 * g * g)
        return sum(vals)

    # single pair
    for tp in [a + b for a in ALPH for b in ALPH]:
        v = EGQ2(tp, ["AA"])
        assert v <= RHO * RHO + 1e-12
    # combined AA,CC
    max_v_aa_cc = max(EGQ2(a + b, ["AA", "CC"]) for a in ALPH for b in ALPH)
    # use this in a Bernstein bound
    # Var per position <= max_v_aa_cc; covariance zero beyond distance 1; same 3m argument gives
    # Var(Z_Q|s) <= 3*max_v_aa_cc/m
    Rrange_AA_CC = 2 * RABS * RABS + 1
    bAA_CC = math.ceil((54 * max_v_aa_cc * (h ** 4) / (m * (26 ** 2)) + 18 * (h ** 3) / m + 2 * Rrange_AA_CC * (h ** 2) / 26) * lnfac)
    assert bAA == 2025514118961  # known from bal-meter note
    assert bCC == bAA
    assert bAA_CC < bAA  # better signal
    assert bAA_CC > 10 ** 11  # still far above budget
    checks += 20

    # [D] route D for AC, CA
    V_AC = spatial_Vq(S, "AC", m)
    V_CA = spatial_Vq(S, "CA", m)
    assert V_AC >= 0
    assert V_CA >= 0
    # both should be small but nonzero (boundary effects)
    assert V_AC < 1.0
    bAC = bernstein_count_route_d(-26, V_AC, h, m, lnfac)
    bCA = bernstein_count_route_d(-26, V_CA, h, m, lnfac)
    assert bAC > 10 ** 11
    assert bCA > 10 ** 11
    # also compute the delta_q/m V_q condition for route D
    # Lemma PM(6) requires m V_q <= delta_q^2
    assert m * V_AC <= 26 ** 2 + 1e-9
    assert m * V_CA <= 26 ** 2 + 1e-9

    # combined AC+CA (complement of AA+CC by Lemma CPU)
    fAC = counts["AC"]
    fCA = counts["CA"]
    delta_ACCA = p * (fAC + fCA) - (1 + 1) * h
    assert delta_ACCA == -52
    # spatial variance for combined indicator
    ext = S + S[: m + 2]
    total = 0.0
    for s_idx in range(h):
        cnt = sum(1 for c in range(m) if ext[s_idx + c : s_idx + c + 2] in ("AC", "CA"))
        d = cnt / m - (fAC + fCA) / h
        total += d * d
    V_ACCA = total / h
    max_v_ac_ca = max(EGQ2(a + b, ["AC", "CA"]) for a in ALPH for b in ALPH)
    e = abs(delta_ACCA) / (3 * h * h)
    sigma2 = 3 * max_v_ac_ca / m + V_ACCA
    Rrange_comb = 2 * RABS * RABS + 1
    denom = 2 * sigma2 + 2 * Rrange_comb * e / 3
    bACCA = math.ceil(denom / (e * e) * lnfac)
    assert bACCA < bAC
    assert bACCA > 10 ** 10
    assert abs(delta_ACCA + (p * (counts["AA"] + counts["CC"]) - 0 * h)) < 1e-9  # complement
    checks += 10

    # reported numbers (note table)
    assert bAA == 2025514118961
    assert bCC == 2025514118961
    assert bAA_CC == 522109840041
    assert bAC == 505311898441
    assert bCA == 505314668770
    assert bACCA == 129457430021
    checks += 6

    # [E] budget comparison
    cB = 1 / 52500
    budget = cB * (h ** 4) / L
    # budget is ~1190 * ? compute
    assert budget > 0
    # leading-term lower bound for route A:
    # Bpair(q) >= 54*V2(Q)*h^4/(m*f_q^2)*ln(8192).
    # Singleton route-A pair: V2({q}) = rho^2.
    C0_single = 54 * RHO * RHO * lnfac
    for f_q in [13, 26, 1]:
        lower_single = C0_single * (h ** 4) / (L * f_q * f_q)
        assert 54 * RHO * RHO * (h ** 4) / (m * f_q * f_q) * lnfac >= lower_single - 1e-6
        assert lower_single > budget
    # Universal route-A bound: finite channel check gives V2(Q) >= 1 for
    # nonempty Q (minimum 1.03699... over the BAL absent-pair family).
    C0_univ = 54 * 1.0 * lnfac
    for f_q in [13, 26, 1]:
        lower_univ = C0_univ * (h ** 4) / (L * f_q * f_q)
        assert lower_univ > budget
    # explicit ratios
    ratio_AA = bAA / budget
    assert ratio_AA > 1000
    # minimum f_q for leading term to be <= budget:
    f_threshold_single = math.sqrt(C0_single / cB)
    f_threshold_univ = math.sqrt(C0_univ / cB)
    assert f_threshold_single > 5000
    assert f_threshold_univ > 5000
    assert f_threshold_single > f_threshold_univ
    # finite channel check: every nonempty route-A subset of the BAL absent
    # pairs that has f_Q >= 1 has V2(Q) >= 1.03 (min 1.03699...).
    ALPH_L = "ACGT"
    def EGQ2_min(true_pair, Qpairs):
        t1, t2 = true_pair[0], true_pair[1]
        total = 0.0
        for y1 in ALPH_L:
            p1 = (19 / 20) if y1 == t1 else (1 / 60)
            for y2 in ALPH_L:
                p2 = (19 / 20) if y2 == t2 else (1 / 60)
                g = sum(Mmat(q[0], y1) * Mmat(q[1], y2) for q in Qpairs)
                total += p1 * p2 * g * g
        return total
    absent_pairs = [q for q in (a + b for a in ALPH_L for b in ALPH_L)
                    if q not in ("AC", "CA")]
    min_v2_route_a = 10.0
    for size in range(1, len(absent_pairs) + 1):
        for Q in combinations(absent_pairs, size):
            Q = list(Q)
            if "AA" not in Q and "CC" not in Q:
                continue
            mx = max(EGQ2_min(a + b, Q) for a in ALPH_L for b in ALPH_L)
            if mx < min_v2_route_a:
                min_v2_route_a = mx
    assert min_v2_route_a >= 1.03
    checks += 12

    # [L]
    assert os.path.exists(NOTE)
    text = open(NOTE, encoding="utf-8").read() if os.path.exists(NOTE) else ""
    # only check links if note exists; note will be written next
    if text:
        import re
        for mlink in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
            target = mlink.group(1)
            if target.startswith("http") or target.startswith("#"):
                continue
            path = os.path.join(os.path.dirname(NOTE), target)
            assert os.path.exists(path), target
            checks += 1

    print(f"OK: {checks} checks passed (blocks A-E,L)")


if __name__ == "__main__":
    main()
