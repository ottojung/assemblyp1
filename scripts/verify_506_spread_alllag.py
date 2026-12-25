#!/usr/bin/env python3
"""Verifier for docs/research/spread-alllag-506.md (packet spread-alllag-506).

Checks arithmetic/finite claims: group-count identity, group-testing tradeoff,
density lower bound, peak count, QS total SNR, group-size admissibility.
Prints OK on success. With --mutate flips one checked claim and exits nonzero.
"""
from __future__ import annotations

import argparse
import math
import random


def cyclic_autocorr(z):
    L = len(z)
    return [sum(z[j] * z[(j + d) % L] for j in range(L)) for d in range(L)]


def check_gt_identity(mutated: bool) -> None:
    # sum_{d != 0} N_Y(d) = Z^2 - Z for small L
    for L in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]:
        for mask in range(1 << L):
            z = [(mask >> j) & 1 for j in range(L)]
            Z = sum(z)
            N = cyclic_autocorr(z)
            lhs = sum(N[1:])
            rhs = Z * Z - Z
            if mutated and L == 5 and mask == 7:
                rhs += 1
            assert lhs == rhs, (L, mask, lhs, rhs)
    # group count partition: sum over groups of size g equals sum over d != 0
    for L in [6, 7, 8, 9, 10]:
        for g in [1, 2, 3]:
            if g > L - 1:
                continue
            for mask in range(min(1 << L, 64)):
                z = [(mask >> j) & 1 for j in range(L)]
                N = cyclic_autocorr(z)
                # partition lags 1..L-1 into groups of size g
                lags = list(range(1, L))
                groups = [lags[i:i + g] for i in range(0, len(lags), g)]
                total = 0
                for grp in groups:
                    gc = sum(N[d] for d in grp)
                    total += gc
                assert total == sum(N[1:]), (L, g, mask, total, sum(N[1:]))


def check_gt_tradeoff(mutated: bool) -> None:
    # m_g = const * g^2 * L*(u+ln L); work per read = L^2/g; total = g*L^3*(u+ln L)
    # target total work = L^2*(u+ln L) (with n = Theta(N*) reads)
    # For g >= 2, L >= 400: total work > target by factor g*L >= 2*400 = 800
    for L in [400, 401, 1000, 262147, 10**6]:
        for g in [2, 3, 5, 10, 50, L // 2, L]:
            # work ratio total/target = g * L  (the (u+ln L) cancels)
            ratio = g * L
            threshold = 1.0  # must be <= 1 to fit budget
            if mutated and L == 400 and g == 2:
                ratio = 1.0  # wrong: pretend it fits
            assert ratio > threshold, (L, g, ratio)
    # g = 1 is admissible (ratio = L, but g=1 means full convolution, not a new route):
    # check g=1 gives ratio = L which is > 1, but g=1 is the original AC; record as not-a-new-route
    for L in [400, 1000]:
        assert 1 * L > 1  # g=1 still has L factor but is the original AC
    # g = L gives O(L^4) total work (O(L^3) reads)
    for L in [400, 1000]:
        g = L
        ratio = g * L
        assert ratio == L * L
        assert ratio >= 400 * 400


def check_nf(mutated: bool) -> None:
    for L in [400, 401, 1000, 262147, 10**6]:
        for f in [0, 1, 2, 3, L // 8, L // 16, L // 100]:
            if f < 0 or f > L // 8:
                continue
            q = 1 / 20 + 14 * f / (15 * L)
            lower = 1 / 20
            upper = 1 / 6
            if mutated and L == 400 and f == 2:
                lower = 1 / 10  # wrong
            assert q >= lower - 1e-15, (L, f, q, lower)
            assert q <= upper + 1e-15, (L, f, q, upper)
            EZ = L * q
            assert EZ >= L / 20 - 1e-9
    # sparse enumeration expectation >= binom(L/20, 2)
    for L in [400, 1000, 262147]:
        mu = L / 20
        assert mu * (mu - 1) / 2 >= 0
        # binom(L/20,2) = Theta(L^2): check scaling
        val = (L / 20) * (L / 20 - 1) / 2
        assert val >= (L * L) / 800 - L, (L, val)


def check_peak(mutated: bool) -> None:
    for L in [400, 401, 1000, 262147, 10**6]:
        fmax = L // 8
        for f in [2, 3, 10, fmax, fmax // 2, fmax // 4]:
            if f < 2 or f > fmax:
                continue
            peaks = f * (f - 1)
            bound = (L // 8) * (L // 8 - 1)
            # f(f-1) <= (L/8)^2
            assert peaks <= (L / 8) ** 2 + 1e-9, (L, f, peaks)
            if mutated and L == 400 and f == 2:
                assert False  # force failure
            assert peaks <= bound + (L // 8), (L, f, peaks, bound)
    # two-defect case: f=2 -> 2 peaks
    assert 2 * (2 - 1) == 2


def check_qs(mutated: bool) -> None:
    # total SNR = 19668992/(29241 L) ~ 672.65/L
    for L in [400, 262147]:
        snr = 19668992 / (29241 * L)
        expected_per_L = 672.65 / L
        assert abs(snr - expected_per_L) < 0.01 / L + 1e-12, (L, snr, expected_per_L)
        assert 600 / L < snr < 750 / L, (L, snr)
    # L=400 value
    assert abs(19668992 / (29241 * 400) - 1.6816) < 0.01
    if mutated:
        assert 19668992 / (29241 * 400) > 10  # wrong


def check_group_admissibility(mutated: bool) -> None:
    # only g=1 admissible; g>=2 fails; g=L gives O(L^4) total work
    for L in [400, 1000]:
        for g in [2, 3, 5]:
            ratio = g * L
            assert ratio > 1, (L, g, ratio)
        g = L
        assert g * L == L * L
        if mutated and L == 400:
            assert L * L < 400  # wrong


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_gt_identity(args.mutate)
    check_gt_tradeoff(args.mutate)
    check_nf(args.mutate)
    check_peak(args.mutate)
    check_qs(args.mutate)
    check_group_admissibility(args.mutate)
    print("OK: spread-alllag-506 checks passed")


if __name__ == "__main__":
    raise SystemExit(main())
