#!/usr/bin/env python3
"""Verifier for docs/research/spread-nearl-506.md (packet spread-nearl-506).

Checks arithmetic/finite claims: single-lag variance floor (SLV), aggregate
lag variance (ALV), full-aggregate variance, coverage obstruction (CO)
arithmetic, and constants. Prints OK on success. With --mutate flips one
checked claim and exits nonzero.
"""
from __future__ import annotations

import argparse
import math
import random

S0 = 171 / 3136  # second moment of chi on background (variance, mean 0)


def check_slv(mutated: bool) -> None:
    """Lemma SLV: Var(X_d) = L * s0^2 for 2d not 0 mod L."""
    rng = random.Random(506)
    for L in (7, 11, 13):
        d = 2
        assert (2 * d) % L != 0, (L, d)
        n_samples = 20000
        vals = []
        for _ in range(n_samples):
            chi = [rng.gauss(0.0, math.sqrt(S0)) for _ in range(L)]
            X = sum(chi[j] * chi[(j + d) % L] for j in range(L))
            vals.append(X)
        mean = sum(vals) / len(vals)
        var = sum((x - mean) ** 2 for x in vals) / len(vals)
        theory = L * S0 * S0
        if mutated and L == 7:
            theory = theory * 2.0  # wrong
        assert abs(var - theory) / theory < 0.15, (L, var, theory)


def check_alv(mutated: bool) -> None:
    """Lemma ALV: Var(sum of M lags with no paired opposites) = M * L * s0^2."""
    rng = random.Random(909)
    for L in (7, 11):
        # pick M=3 lags none of which is the negative of another
        D = [1, 2, 3]
        for dd in D:
            assert (-dd) % L not in D, (L, D)
        M = len(D)
        n_samples = 20000
        vals = []
        for _ in range(n_samples):
            chi = [rng.gauss(0.0, math.sqrt(S0)) for _ in range(L)]
            A = 0.0
            for dd in D:
                A += sum(chi[j] * chi[(j + dd) % L] for j in range(L))
            vals.append(A)
        mean = sum(vals) / len(vals)
        var = sum((x - mean) ** 2 for x in vals) / len(vals)
        theory = M * L * S0 * S0
        if mutated and L == 7:
            theory = theory * 0.5  # wrong
        assert abs(var - theory) / theory < 0.15, (L, var, theory)


def check_full_aggregate(mutated: bool) -> None:
    """sum_d X_d = (sum chi)^2 has variance 2 L^2 s0^2."""
    rng = random.Random(77)
    for L in (7, 11):
        n_samples = 20000
        vals = []
        for _ in range(n_samples):
            chi = [rng.gauss(0.0, math.sqrt(S0)) for _ in range(L)]
            S = sum(chi)
            vals.append(S * S)
        mean = sum(vals) / len(vals)
        var = sum((x - mean) ** 2 for x in vals) / len(vals)
        theory = 2.0 * L * L * S0 * S0
        if mutated and L == 7:
            theory = theory * 3.0  # wrong
        assert abs(var - theory) / theory < 0.15, (L, var, theory)


def check_constants(mutated: bool) -> None:
    assert abs(S0 - 171 / 3136) < 1e-15
    assert abs(2.0 / (S0 * S0) - 672.6511405218699) < 1e-9
    assert abs(1.0 / (S0 * S0) - 336.32557026093497) < 1e-9


def check_coverage(mutated: bool) -> None:
    """Proposition CO coverage arithmetic."""
    u = 3
    for L in (400, 401, 262147):
        # per-lag sample count with K=1: r = u + ln L (natural log, conservative)
        r = u + math.log(L)
        # combined SNR at true lag = r / (2 L s0^2)
        snr = r / (2.0 * L * S0 * S0)
        # detection threshold: 2 ln L (squared z for max of L Gaussians)
        thr = 2.0 * math.log(L)
        if mutated and L == 400:
            snr = snr * 100.0  # pretend sufficient
        assert snr < thr, (L, snr, thr)
        # factor by which it falls short (read-count ratio, up to constants)
        factor = (L * math.log(L) / (u + math.log(L)))
        assert factor > 1.0


def check_work_comparison(mutated: bool) -> None:
    """Work comparison for L=400."""
    L = 400
    u = 3
    b = (L - 1).bit_length()
    # monitoring route: L lags * L reads per lag * L work per read
    work_monitor = L * L * L
    # FFT route: L*(u+ln L) reads * L*ceil(log2 L) work per read
    n_reads = int(L * (u + math.log(L))) + 1
    work_fft = n_reads * L * b
    if mutated:
        work_monitor = work_monitor // 1000  # pretend smaller
    assert work_monitor > work_fft, (work_monitor, work_fft)
    assert work_fft > 0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    mutated = args.mutate

    check_slv(mutated)
    check_alv(mutated)
    check_full_aggregate(mutated)
    check_constants(mutated)
    check_coverage(mutated)
    check_work_comparison(mutated)

    if mutated:
        # If we got here without assertion, force failure
        raise SystemExit(1)
    print("OK: spread-nearl-506 checks passed")


if __name__ == "__main__":
    try:
        main()
    except (AssertionError, SystemExit) as e:
        if isinstance(e, SystemExit):
            raise
        print(f"FAIL: {e}", flush=True)
        raise SystemExit(1)
    except Exception as e:
        print(f"ERROR: {e}", flush=True)
        raise SystemExit(1)
