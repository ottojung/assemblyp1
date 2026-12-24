#!/usr/bin/env python3
"""Independent audit verifier for docs/research/blcheap-506.md.

Stdlib only. No code reuse from verify_506_blcheap.py.
Checks the B=L cheap-phase arithmetic/cost claims from scratch.
"""
from __future__ import annotations

import math
import random
import resource
import sys


def mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def check_budget():
    # X5(4): N*(L,L,delta) >= 1e-8 * L * (t + ln L), C=3e14
    # n2 >= n/2 >= C*N*/2 >= 1.5e6*L*(t+ln L)
    # m' = floor(n2/L) >= 1.5e6*(t+ln L) - 1
    C = 3 * 10**14
    coeff = C / 2 * 1e-8
    assert abs(coeff - 1.5e6) < 1e-6
    n = 0
    for L in [2, 3, 5, 17, 381, 397, 709, 710, 5000]:
        for t in [3, 4, 10, 100]:
            nstar_lb = 1e-8 * L * (t + math.log(L))
            n_min = C * nstar_lb
            n2_min = n_min / 2
            mprime_min = n2_min / L - 1  # floor bound
            formula = 1.5e6 * (t + math.log(L)) - 1
            assert abs(mprime_min - formula) < 1e-6
            # integer-floor version
            n2_int = math.ceil(n2_min)
            assert n2_int // L >= math.floor(formula) - 0  # conservative
            # actual floor bound
            assert n2_min / L - 1 <= n2_int // L
            assert math.floor(n2_min / L) >= math.floor(1.5e6 * (t + math.log(L)))
            n += 1
    return n


def check_eta():
    n = 0
    for k in [1, 2, 4, 8, 16]:
        for t in [3, 5, 20]:
            delta = 2.0 ** (-t)
            delta_pp = delta / (8 * math.e * k)
            eta = -math.log(delta_pp)
            # direct
            eta2 = t * math.log(2) + math.log(8 * math.e * k)
            assert abs(eta - eta2) < 1e-12
            # upper bound k<=16
            assert eta <= t * math.log(2) + math.log(128 * math.e) + 1e-12
            val = 1.5 * eta + 0.5
            bound = 1.5 * (math.log(128 * math.e) + t * math.log(2)) + 0.5
            assert val <= bound + 1e-12
            assert bound <= 4.14 * t + 1e-9  # since t>=3
            n += 1
    # critical endpoint
    t, k = 3, 16
    eta = t * math.log(2) + math.log(8 * math.e * k)
    assert 1.5 * eta + 0.5 < 4.14 * t
    n += 1
    return n


def d_thr(L, t):
    return (4.14 * t) / (1.5e6 * (t + math.log(L)) - 1)


def check_threshold():
    n = 0
    # The true claim: D_thr(L,t) < 2.76e-6 for all L>=2,t>=3.
    # Proof via cross-multiply: 4.14*t * 1.5e6 < 4.14*(1.5e6*(t+ln L)-1)
    # iff 0 < 4.14*(1.5e6*ln L - 1), which holds for L>=2.
    for L in [2, 3, 10, 381, 397, 709, 1000, 10**6]:
        for t in [3, 4, 10, 100, 10**5]:
            v = d_thr(L, t)
            assert v < 2.76e-6
            assert v > 0
            # cross-multiply identity
            lhs = 4.14 * t * 1.5e6
            rhs = 4.14 * (1.5e6 * (t + math.log(L)) - 1)
            assert rhs - lhs > 0
            n += 1
    # limit
    assert abs(4.14 / 1.5e6 - 2.76e-6) < 1e-18
    n += 1

    # The note's dropped-ln-L intermediate bound is weaker (can be > 2.76e-6):
    dropped = 4.14 * 3 / (1.5e6 * 3 - 1)
    assert dropped > 2.76e-6  # proof-text gap
    assert dropped < 2.761e-6
    # but actual D_thr(2,3) is well below
    assert d_thr(2, 3) < 2.242e-6
    n += 1

    # monotone in L (decreasing)
    for t in [3, 10]:
        prev = None
        for L in [2, 3, 10, 100, 1000]:
            v = d_thr(L, t)
            if prev is not None:
                assert v < prev
            prev = v
            n += 1
    return n


def check_crossovers():
    n = 0
    # Lemma S constant
    lam = 14 / 15
    d_same = lam * lam / 2
    assert abs(d_same - 98 / 225) < 1e-15
    assert 0.435555 < d_same < 0.435556
    n += 1

    # 3.0e-6
    assert 381 * 381 * 3.0e-6 <= 0.435555 < 382 * 382 * 3.0e-6
    n += 1
    # 2.76e-6
    assert 397 * 397 * 2.76e-6 <= 0.435555 < 398 * 398 * 2.76e-6
    n += 1

    # exact t=3 crossover
    for L in range(2, 800):
        left = d_same / (L * L)
        right = d_thr(L, 3)
        if L <= 709:
            assert left >= right - 1e-15
        if L >= 710:
            assert left < right + 1e-15
        n += 1
    # boundary
    assert d_same / (709 * 709) > d_thr(709, 3)
    assert d_same / (710 * 710) < d_thr(710, 3)
    n += 2
    return n


def check_two_sided_markov_chernoff():
    n = 0
    rng = random.Random(20261224)
    # Exact small-product check for:
    # Pr_S[Lambda(g,S) >= a] <= exp(-a)
    # Pr_S[Lambda(S,g) <= a] <= exp(a/2) * BC^m
    # and the two-sided rounded form Pr_S[Lambda^<=0]+Pr_g[Lambda^>0] <= 2e*sum min(P_S^m,P_g^m)
    for m in [1, 2, 3]:
        for size in [2, 3, 4]:
            for _ in range(15):
                rawp = [rng.randint(1, 9) for _ in range(size)]
                rawq = [rng.randint(1, 9) for _ in range(size)]
                sp, sq = sum(rawp), sum(rawq)
                p = [x / sp for x in rawp]
                q = [x / sq for x in rawq]
                # enumerate product distributions
                Ps = {(): 1.0}
                Qs = {(): 1.0}
                for _i in range(m):
                    Ps2 = {}
                    for seq, pr in Ps.items():
                        for j, pj in enumerate(p):
                            Ps2[seq + (j,)] = pr * pj
                    Qs2 = {}
                    for seq, pr in Qs.items():
                        for j, qj in enumerate(q):
                            Qs2[seq + (j,)] = pr * qj
                    Ps, Qs = Ps2, Qs2
                bc = sum(math.sqrt(pi * qi) for pi, qi in zip(p, q)) ** m
                # Markov/Chernoff
                for a in [-1.0, 0.0, 0.5, 1.0, 2.0]:
                    p_mark = 0.0
                    p_cher = 0.0
                    for seq, pS in Ps.items():
                        pQ = Qs[seq]
                        if pS > 0 and pQ > 0:
                            lam_sg = math.log(pS / pQ)
                            lam_gs = -lam_sg
                        elif pS > 0:
                            lam_sg = float('inf')
                            lam_gs = float('-inf')
                        else:
                            lam_sg = float('-inf')
                            lam_gs = float('inf')
                        if lam_gs >= a - 1e-12:
                            p_mark += pS
                        if lam_sg <= a + 1e-12:
                            p_cher += pS
                    assert p_mark <= math.exp(-a) + 1e-9
                    assert p_cher <= math.exp(a / 2) * bc + 1e-9
                    n += 2
                # two-sided rounded form with |Lambda^-Lambda|<=1
                # simulate a worst-case adverse rounding: Lambda^ = Lambda + 1 for S-side fail, Lambda-1 for g-side
                pS_fail = 0.0
                pG_fail = 0.0
                min_sum = 0.0
                for seq, pS in Ps.items():
                    pQ = Qs[seq]
                    min_sum += min(pS, pQ)
                    if pS > 0 and pQ > 0:
                        lam = math.log(pS / pQ)
                    elif pS > 0:
                        lam = float('inf')
                    else:
                        lam = float('-inf')
                    # adverse rounding
                    lam_hat = lam + 1.0  # worst for S deciding <=0? No, wait.
                # Direct check: Pr_S[Lambda <= 1] + Pr_g[Lambda(g,S) < 1] <= 2e*sum min
                pS_le1 = 0.0
                pG_lt1 = 0.0
                for seq, pS in Ps.items():
                    pQ = Qs[seq]
                    if pS > 0 and pQ > 0:
                        lam_sg = math.log(pS / pQ)
                        lam_gs = -lam_sg
                    elif pS > 0:
                        lam_sg = float('inf')
                        lam_gs = float('-inf')
                    elif pQ > 0:
                        lam_sg = float('-inf')
                        lam_gs = float('inf')
                    else:
                        lam_sg = 0.0
                        lam_gs = 0.0
                    if lam_sg <= 1 + 1e-12:
                        pS_le1 += pS
                    if lam_gs < 1 - 1e-12:  # Lambda(g,S) < 1
                        pG_lt1 += pQ
                    # also include equality case for <=1
                # recompute with <=1 on g side
                pG_le1 = 0.0
                for seq, pS in Ps.items():
                    pQ = Qs[seq]
                    if pS > 0 and pQ > 0:
                        lam_gs = math.log(pQ / pS)
                    elif pQ > 0:
                        lam_gs = float('inf')
                    else:
                        lam_gs = float('-inf')
                    if lam_gs <= 1 + 1e-12:
                        pG_le1 += pQ
                assert pS_le1 <= math.e * min_sum + 1e-9
                assert pG_le1 <= math.e * min_sum + 1e-9
                assert pS_le1 + pG_le1 <= 2 * math.e * min_sum + 1e-9
                n += 3
    return n


def check_antisymmetry_and_cost():
    n = 0
    rng = random.Random(99)
    for L in [2, 10, 100]:
        for m in [1, 7, 50]:
            a = [rng.uniform(-20, 0) for _ in range(m)]
            b = [rng.uniform(-20, 0) for _ in range(m)]
            grid = 1.0 / (8 * m * L)
            aq = [round(x / grid) * grid for x in a]
            bq = [round(x / grid) * grid for x in b]
            lam = sum(x - y for x, y in zip(aq, bq))
            lamr = sum(y - x for x, y in zip(aq, bq))
            assert abs(lam + lamr) < 1e-12
            n += 1
    # cost identity
    for nreads in [1, 2, 99, 10**6]:
        for L in [2, 5, 100, 709]:
            n2 = nreads - nreads // 2
            mprime = n2 // L
            assert mprime * L * L <= n2 * L
            assert n2 <= nreads
            n += 1
    return n


def main():
    random.seed(0)
    total = 0
    total += check_budget()
    total += check_eta()
    total += check_threshold()
    total += check_crossovers()
    total += check_two_sided_markov_chernoff()
    total += check_antisymmetry_and_cost()
    # pinned (budget=36, eta=16, threshold=52, crossovers=803, two_sided=1755, antisym+cost=25)
    expected = 36 + 16 + 52 + 803 + 1755 + 25
    assert total == expected, (total, expected)
    print(f"OK: {total} checks passed; peak_rss_mb={mb():.1f}")


if __name__ == '__main__':
    main()
