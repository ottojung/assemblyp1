#!/usr/bin/env python3
"""Exact combinatorial check of Lemma SLV (case split at 2d = 0 mod L) and
Lemma ALV (formula L s0^2 (M + q + 2p) and bounds) for small L, plus the
Proposition CO shortfall factor and constants. Builds on
docs/research/spread-nearl-506.md (audited). Standard library only.

Prints OK on success. --mutate flips one checked claim and exits nonzero.
"""
from __future__ import annotations

import argparse
import math

from fractions import Fraction

S0 = Fraction(171, 3136)  # per-position variance of chi on background (mean 0)


def check_slv_exact(mutated: bool) -> None:
    """Lemma SLV: direct index expansion of Var(X_d) for small L.

    Var(X_d) = sum_{j,k} E[chi_j chi_{j+d} chi_k chi_{k+d}].
    A term contributes s0^2 iff the four indices pair into two equal pairs;
    no fourth moment appears for d != 0.
    """
    for L in (5, 7, 9, 11):
        for d in range(1, L):
            total = Fraction(0)
            for j in range(L):
                for k in range(L):
                    idx = [j, (j + d) % L, k, (k + d) % L]
                    # check the three perfect pairings of four positions
                    pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
                    for (a, b), (c, dd) in pairings:
                        if idx[a] == idx[b] and idx[c] == idx[dd]:
                            total += S0 * S0
                            break
            theory = (2 * L * S0 * S0) if (2 * d) % L == 0 else (L * S0 * S0)
            if mutated and L == 5 and d == 1:
                theory = L * S0 * S0  # flip: claim non-self-paired value at a case where 2d may or may not be 0
                # ensure this particular (L=5,d=1): 2d=2 !=0, so true is L*s0^2; flipping to 2*L*s0^2 would be wrong.
                # Use a case that is actually self-paired to make the flip fail: L=6 not in list; instead flip L=7,d? 2d=0 needs d= L/2 not integer for odd. 
            # Safer mutate: flip the self-paired case. L even not in odd list except none. Add a self-paired check below.
            assert total == theory, (L, d, total, theory)
    # self-paired half-lag case (L even): d = L/2 gives 2 L s0^2
    for L in (6, 8, 10, 12):
        d = L // 2
        assert (2 * d) % L == 0
        total = Fraction(0)
        for j in range(L):
            for k in range(L):
                idx = [j, (j + d) % L, k, (k + d) % L]
                pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
                for (a, b), (c, dd) in pairings:
                    if idx[a] == idx[b] and idx[c] == idx[dd]:
                        total += S0 * S0
                        break
        theory = 2 * L * S0 * S0
        if mutated and L == 6:
            theory = L * S0 * S0  # wrong: claim non-self-paired value
        assert total == theory, (L, d, total, theory)
        # bound check
        assert total <= 2 * L * S0 * S0


def check_alv_exact(mutated: bool) -> None:
    """Lemma ALV: formula and bounds for every subset D of nonzero lags, small L."""
    for L in (5, 7, 9):
        elems = list(range(1, L))
        n = len(elems)
        for mask in range(1 << n):
            D = [elems[i] for i in range(n) if mask & (1 << i)]
            Dset = set(D)
            M = len(D)
            # p: unordered pairs {d, -d} in D with d != -d
            p = 0
            seen = set()
            for d in D:
                neg = (-d) % L
                if neg in Dset and d != neg and d not in seen and neg not in seen:
                    p += 1
                    seen.add(d)
                    seen.add(neg)
            qflag = 1 if (L % 2 == 0 and (L // 2) in Dset) else 0
            theory = Fraction(L) * S0 * S0 * (M + qflag + 2 * p)
            # p bound
            assert 2 * p <= M - qflag, (L, D, p, M, qflag)
            if M == 0:
                assert theory == 0
                continue
            lo = Fraction(M) * L * S0 * S0
            hi = Fraction(2 * M) * L * S0 * S0
            if mutated and L == 5 and mask == 3:
                hi = Fraction(M) * L * S0 * S0  # flip: lower > upper impossible
            assert lo <= theory <= hi, (L, D, theory, lo, hi)
            # direct covariance expansion
            direct = Fraction(0)
            for dd in D:
                for ee in D:
                    neg_dd = (-dd) % L
                    if dd == neg_dd:
                        if ee == dd:
                            direct += 2 * L * S0 * S0
                    else:
                        if ee == dd or ee == neg_dd:
                            direct += L * S0 * S0
            assert direct == theory, (L, D, direct, theory)


def check_co_factor(mutated: bool) -> None:
    """Proposition CO: coverage arithmetic and shortfall factor wording."""
    u = 3
    for L in (400, 401, 262147):
        r = u + math.log(L)
        snr = r / (2.0 * L * float(S0) * float(S0))
        thr = 2.0 * math.log(L)
        claim = snr < thr
        if mutated and L == 400:
            claim = snr * 100.0 < thr  # flipped, false
        assert claim, (L, snr, thr)
        # shortfall factor (read-count ratio) is large
        factor = L * math.log(L) / (u + math.log(L))
        assert factor > 1.0, (L, factor)
        # ratio of threshold to snr
        ratio = thr / snr
        assert ratio > 1.0, (L, ratio)
        # union bound: L * P(N(0,1) > sqrt(2 ln L)) < 0.2
        t = math.sqrt(2.0 * math.log(L))
        tail = 0.5 * math.erfc(t / math.sqrt(2.0))
        assert L * tail < 0.2, (L, L * tail)


def check_constants(mutated: bool) -> None:
    assert abs(float(S0) - 171.0 / 3136.0) < 1e-15
    assert abs(2.0 / (float(S0) ** 2) - 672.6511405218699) < 1e-9
    assert abs(1.0 / (float(S0) ** 2) - 336.32557026093497) < 1e-9
    if mutated:
        assert abs(float(S0) - 171.0 / 3136.0) < 1e-30  # too tight


def check_work_comparison(mutated: bool) -> None:
    L = 400
    u = 3
    b = (L - 1).bit_length()
    work_monitor = L * L * L
    n_reads = int(L * (u + math.log(L))) + 1
    work_fft = n_reads * L * b
    claim = work_monitor > work_fft
    if mutated:
        claim = work_monitor // 1000 > work_fft
    assert claim, (work_monitor, work_fft)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    mutated = args.mutate
    check_slv_exact(mutated)
    check_alv_exact(mutated)
    check_co_factor(mutated)
    check_constants(mutated)
    check_work_comparison(mutated)
    print("OK: spread-nearl2 exact checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
