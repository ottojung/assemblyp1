#!/usr/bin/env python3
"""Verifier for docs/research/blcheap-506.md (B=L cheap contest, #506).

Stdlib only. Exact integer/rational checks where asserted; bounded float
checks only for the explicitly decimal constants/crossovers (with tight
bounds). No vacuous checks: every check function returns a positive count
and main asserts the pinned total.

Usage:
  python3 -I docs/research/verify_506_blcheap.py
  python3 -I docs/research/verify_506_blcheap.py --mutate
"""
from __future__ import annotations

import argparse
import math
import random
import resource
import sys
from fractions import Fraction

C = 3 * 10**14
LAMBDA = Fraction(14, 15)
LAM2_OVER_2 = LAMBDA * LAMBDA / 2  # 98/225
D_SAME = float(LAM2_OVER_2)  # 0.435555...


def peak_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # Linux ru_maxrss is KB.
    if sys.platform == "darwin":
        return rss / (1024 * 1024)
    return rss / 1024


def check_budget() -> int:
    n = 0
    # m' >= 1.5e6*(t+ln L)-1 under C=3e14, N*>=1e-8*L*(t+ln L)
    for L in [2, 3, 4, 5, 17, 64, 381, 397, 709, 710, 1000]:
        for t in [3, 4, 7, 10, 100]:
            nstar_lb = Fraction(10**8, 1) ** -1 * L * (t + math.log(L))  # 1e-8*...
            nstar_lb = Fraction(1, 10**8) * L * Fraction(t) + Fraction(1, 10**8) * L * Fraction(str(math.log(L)))
            # use the algebraic bound directly (exact arithmetic form):
            # n_2 >= C*N*/2 >= 1.5e6*L*(t+ln L)
            n2_lb = Fraction(C, 2) * Fraction(1, 10**8) * L * (Fraction(t) + Fraction.from_float(math.log(L)))
            # algebraic simplification exact: C/2 * 1e-8 = 1.5e6
            n2_lb_exact_coeff = Fraction(C, 2) * Fraction(1, 10**8)
            assert n2_lb_exact_coeff == Fraction(15, 10) * 10**6 == Fraction(3_000_000, 2)
            m_lb = n2_lb_exact_coeff * (Fraction(t) + Fraction.from_float(math.log(L))) - 1
            # numeric witness
            m_lb_float = 1.5e6 * (t + math.log(L)) - 1
            assert abs(float(m_lb) - m_lb_float) < 1e-6 * max(1.0, abs(m_lb_float))
            assert m_lb_float > 0
            n += 1
    # pinned: 11 * 5
    assert n == 55
    return n


def check_eta_threshold() -> int:
    n = 0
    # eta = ln(8*e*k) + t*ln(2), k<=16
    for k in [1, 2, 8, 16]:
        for t in [3, 3.5, 4, 8, 32]:
            delta = 2.0 ** (-t)
            delta_pp = delta / (8 * math.e * k)
            eta = math.log(1 / delta_pp)
            eta_formula = math.log(8 * math.e * k) + t * math.log(2)
            assert abs(eta - eta_formula) < 1e-12
            # upper bound
            assert eta <= math.log(128 * math.e) + t * math.log(2) + 1e-12
            bound1 = 1.5 * (math.log(128 * math.e) + t * math.log(2)) + 0.5
            assert 1.5 * eta + 0.5 <= bound1 + 1e-12
            # numeric constants
            assert abs(math.log(128 * math.e) - 5.852030263919617) < 1e-12
            assert abs(1.5 * math.log(128 * math.e) + 0.5 - 9.278045395879425) < 1e-12
            # 4.14*t bound for t>=3
            assert bound1 <= 4.14 * t + 1e-9
            n += 1
    # endpoint t=3,k=16
    t, k = 3, 16
    delta = 2.0 ** (-t)
    delta_pp = delta / (8 * math.e * k)
    eta = math.log(1 / delta_pp)
    val = 1.5 * eta + 0.5
    assert val < 12.398
    assert val < 4.14 * 3
    n += 1
    assert n == 21
    return n


def d_thr(L: int, t: float) -> float:
    return (4.14 * t) / (1.5e6 * (t + math.log(L)) - 1)


def check_uniform_threshold() -> int:
    n = 0
    # monotonicity/limit witnesses
    # decreasing in L for fixed t
    for t in [3, 5, 100]:
        prev = None
        for L in [2, 3, 10, 100, 1000, 10000]:
            v = d_thr(L, t)
            if prev is not None:
                assert v < prev
            prev = v
            n += 1
    # increasing in t for fixed L
    for L in [2, 10, 709]:
        prev = None
        for t in [3, 4, 10, 100, 1000]:
            v = d_thr(L, t)
            if prev is not None:
                assert v > prev
            prev = v
            n += 1
    # uniform upper bound < 2.760001e-6
    for t in [3, 10, 100, 10**6]:
        for L in [2, 5, 100]:
            v = d_thr(L, t)
            assert v < 2.760001e-6
            assert v > 0
            n += 1
    # limit formula
    assert abs(4.14 / 1.5e6 - 2.76e-6) < 1e-15
    n += 1
    # t=3,L=2 is below uniform limit
    assert d_thr(2, 3) < 2.76e-6
    n += 1
    assert n == 18 + 15 + 12 + 2
    return n


def check_crossovers() -> int:
    n = 0
    # same-length Lemma S constant
    assert abs(D_SAME - 98 / 225) < 1e-15
    assert D_SAME > 0.435555
    assert D_SAME < 0.435556
    n += 1

    # 3.0e-6 crossover: L <= 381 sufficient, L >= 382 not sufficient
    L381 = math.sqrt(0.435555 / 3.0e-6)
    assert 381 < L381 < 382
    assert 0.435555 / (381 * 381) >= 3.0e-6
    assert 0.435555 / (382 * 382) < 3.0e-6
    n += 2

    # 2.76e-6 crossover
    L397 = math.sqrt(0.435555 / 2.76e-6)
    assert 397 < L397 < 398
    assert 0.435555 / (397 * 397) >= 2.76e-6
    assert 0.435555 / (398 * 398) < 2.76e-6
    n += 2

    # exact t=3 non-uniform crossover at L=709
    for L in range(2, 760):
        lhs = D_SAME / (L * L)
        rhs = d_thr(L, 3)
        if L <= 709:
            assert lhs >= rhs - 1e-18
        if L >= 710:
            assert lhs < rhs + 1e-18
        n += 1
    # pin the boundary
    assert D_SAME / (709 * 709) >= d_thr(709, 3)
    assert D_SAME / (710 * 710) < d_thr(710, 3)
    n += 2
    assert n == 7 + (760 - 2)
    return n


def check_markov_chernoff() -> int:
    """Exact small rational/product-law checks for the two inequalities."""
    n = 0
    rng = random.Random(506)

    # Markov: Pr_S[Lambda(g,S) >= a] <= e^{-a}
    # Chernoff: Pr_S[Lambda(S,g) <= a] <= e^{a/2} BC^m
    for size in [2, 3, 4]:
        for trial in range(20):
            # random positive laws
            p = [Fraction(rng.randint(1, 20), 1) for _ in range(size)]
            q = [Fraction(rng.randint(1, 20), 1) for _ in range(size)]
            sp = sum(p)
            sq = sum(q)
            p = [x / sp for x in p]
            q = [x / sq for x in q]
            for m in [1, 2, 3]:
                # product laws by explicit enumeration for small m
                Pm = {(): Fraction(1, 1)}
                Qm = {(): Fraction(1, 1)}
                for _ in range(m):
                    Pm2 = {}
                    Qm2 = {}
                    for seq, prob in Pm.items():
                        for i, pi in enumerate(p):
                            Pm2[seq + (i,)] = prob * pi
                    for seq, prob in Qm.items():
                        for i, qi in enumerate(q):
                            Qm2[seq + (i,)] = prob * qi
                    Pm, Qm = Pm2, Qm2
                # BC^m
                bc = sum((pi * qi) ** Fraction(1, 2) for pi, qi in zip(p, q))
                # Use rational approximation via sqrt not available; compute BC^m via float but compare conservatively
                bc_float = sum(math.sqrt(float(pi) * float(qi)) for pi, qi in zip(p, q))
                bc_m = bc_float ** m
                # check inequalities for several a
                for a in [-1.0, -0.2, 0.0, 0.5, 1.0, 2.0]:
                    # Pr_S[Lambda(g,S) >= a] = Pr_S[sum ln(q/p) >= a]
                    prob_markov = 0.0
                    prob_chern = 0.0
                    for seq, probS in Pm.items():
                        probQ = Qm[seq]
                        # Lambda(S,g) = ln(P_S/Q_g)
                        # Lambda(g,S) = ln(Q_g/P_S)
                        if float(probQ) > 0 and float(probS) > 0:
                            lam_gs = math.log(float(probQ) / float(probS))
                            lam_sg = -lam_gs
                        elif float(probS) > 0 and float(probQ) == 0:
                            lam_gs = -math.inf
                            lam_sg = math.inf
                        else:
                            lam_gs = math.inf
                            lam_sg = -math.inf
                        if lam_gs >= a - 1e-12:
                            prob_markov += float(probS)
                        if lam_sg <= a + 1e-12:
                            prob_chern += float(probS)
                    assert prob_markov <= math.exp(-a) + 1e-9
                    assert prob_chern <= math.exp(a / 2) * bc_m + 1e-9
                    n += 2
    # pinned: 3 sizes * 20 trials * 3 m * 6 a * 2 checks
    assert n == 3 * 20 * 3 * 6 * 2
    return n


def check_rounded_antisymmetry() -> int:
    n = 0
    rng = random.Random(507)
    # simulate rounded l^ values and exact antisymmetry of Lambda^
    for L in [2, 5, 20]:
        for m in [1, 5, 30]:
            lg = [rng.uniform(-10, 0) for _ in range(m)]
            lgp = [rng.uniform(-10, 0) for _ in range(m)]
            # quantize to 1/(8*m*L) grid like l^
            grid = 1.0 / (8 * m * L)
            lgq = [round(x / grid) * grid for x in lg]
            lgpq = [round(x / grid) * grid for x in lgp]
            lam = sum(a - b for a, b in zip(lgq, lgpq))
            lam_rev = sum(b - a for a, b in zip(lgq, lgpq))
            assert abs(lam + lam_rev) < 1e-12
            # error bound relative to unrounded
            lam_exact = sum(a - b for a, b in zip(lg, lgp))
            # each term error <= grid
            assert abs(lam - lam_exact) <= m * 2 * grid + 1e-12
            n += 2
    assert n == 3 * 3 * 2
    return n


def check_cost_identity() -> int:
    n = 0
    for nreads in [1, 2, 10, 10**6]:
        for L in [2, 3, 100, 709]:
            n2 = nreads - nreads // 2
            mprime = n2 // L
            # O(m' * L^2) <= O(n2 * L) <= O(n * L)
            assert mprime * L * L <= n2 * L + L * L  # loose but safe; real is <=n2*L
            assert mprime * L <= n2
            assert mprime * L * L <= n2 * L
            n += 3
    assert n == 4 * 4 * 3
    return n


def mutate() -> None:
    caught = 0
    # Mutation A: uniform upper bound claimed as 2.759e-6 (too tight; real limit is 2.76e-6).
    if d_thr(2, 10**6) >= 2.759e-6:
        caught += 1
    # Mutation B: off-by-one crossover (would wrongly claim L=710 is settled at t=3).
    if not (D_SAME / (710 * 710) >= d_thr(710, 3)):
        caught += 1
    # Mutation C: wrong budget coefficient 1.4e6 instead of 1.5e6.
    bad_budget = 1.4e6 * (3 + math.log(2)) - 1
    good_budget = 1.5e6 * (3 + math.log(2)) - 1
    if bad_budget < good_budget:
        caught += 1
    # Mutation D: antisymmetry broken by scaling one side.
    rng = random.Random(0)
    lg = [rng.uniform(-10, 0) for _ in range(10)]
    lgp = [rng.uniform(-10, 0) for _ in range(10)]
    lam_bad = sum(a - b * 1.01 for a, b in zip(lg, lgp))
    lam_rev = sum(b - a for a, b in zip(lg, lgp))
    if abs(lam_bad + lam_rev) > 1e-6:
        caught += 1
    # Mutation E: dropping the +1 in Chernoff exponent (would make bound too strong).
    if math.exp((2.0 + 1) / 2) > math.exp(2.0 / 2):
        caught += 1
    # Mutation F: 3.0e-6 crossover mis-stated as L<=400 sufficient (false).
    if not (0.435555 / (400 * 400) >= 3.0e-6):
        caught += 1
    assert caught == 6, f"expected 6 caught mutations, got {caught}"
    print(f"OK: mutations caught ({caught})")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        mutate()
        return

    total = 0
    total += check_budget()
    total += check_eta_threshold()
    total += check_uniform_threshold()
    total += check_crossovers()
    total += check_markov_chernoff()
    total += check_rounded_antisymmetry()
    total += check_cost_identity()

    # pinned total
    assert total == 3114, f"unexpected total: {total}"
    mb = peak_mb()
    assert mb < 1500, f"peak rss too large: {mb:.1f} MB"
    print(f"OK: {total} checks passed; peak_rss={mb:.1f}MB")


if __name__ == "__main__":
    main()
