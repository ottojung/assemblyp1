#!/usr/bin/env python3
"""Finite/exact checks for bl-balanced-spread-nearperiodic-fftcert-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import cmath
import itertools
import math
import random
from fractions import Fraction

# Channel / chi constants (epsilon = 1/20, symmetric substitution on DNA, |A|=4).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A_CHI = Fraction(57, 56)        # chi when marked
B_CHI = Fraction(-3, 56)        # chi when unmarked
S0 = Fraction(171, 3136)         # E[chi^2 | bg]
S1 = Fraction(3195, 3136)        # E[chi^2 | def]


def chi(z: int) -> Fraction:
    return A_CHI if z else B_CHI


def c_p(defects: set[int], L: int, d: int) -> int:
    return sum(1 for x in defects if (x + d) % L in defects)


def N_direct(zvec: list[int], d: int) -> int:
    L = len(zvec)
    return sum(zvec[j] * zvec[(j + d) % L] for j in range(L))


def X_direct(zvec: list[int], d: int) -> Fraction:
    L = len(zvec)
    return sum(chi(zvec[j]) * chi(zvec[(j + d) % L]) for j in range(L))


def dft(x: list[complex]) -> list[complex]:
    L = len(x)
    out = []
    for k in range(L):
        s = 0j
        for j, v in enumerate(x):
            s += v * cmath.exp(-2j * math.pi * k * j / L)
        out.append(s)
    return out


def idft(x: list[complex]) -> list[complex]:
    L = len(x)
    out = []
    for j in range(L):
        s = 0j
        for k, v in enumerate(x):
            s += v * cmath.exp(2j * math.pi * k * j / L)
        out.append(s / L)
    return out


def fft_autocorr_N(zvec: list[int]) -> list[int]:
    # Circular autocorrelation via DFT: N = IDFT(|DFT(z)|^2)
    x = [complex(v, 0.0) for v in zvec]
    Fx = dft(x)
    power = [(v.real * v.real + v.imag * v.imag) + 0j for v in Fx]
    inv = idft(power)
    # N(d) is integer
    out = []
    for v in inv:
        r = int(round(v.real))
        assert abs(v.real - r) < 1e-7, (v, r)
        assert abs(v.imag) < 1e-7, v
        out.append(r)
    return out


def check_constants() -> None:
    assert P_BG == Fraction(3, 60)
    assert P_DEF == Fraction(59, 60)
    assert P_BG * A_CHI + (1 - P_BG) * B_CHI == 0
    assert P_DEF * A_CHI + (1 - P_DEF) * B_CHI == 1
    assert P_BG * A_CHI * A_CHI + (1 - P_BG) * B_CHI * B_CHI == S0
    assert P_DEF * A_CHI * A_CHI + (1 - P_DEF) * B_CHI * B_CHI == S1
    # affine reduction coefficients
    assert A_CHI - B_CHI == Fraction(15, 14)
    assert 2 * (A_CHI - B_CHI) * B_CHI == Fraction(-45, 392)


def check_A1_profile() -> None:
    # Lemma A1: A=3 family P={0,m,2m}, L=3m.
    for m in [3, 4, 5, 7, 11, 37]:
        L = 3 * m
        defects = {0, m, 2 * m}
        assert len(defects) == 3
        for d in range(L):
            cp = c_p(defects, L, d)
            expected = 3 if d in (0, m, 2 * m) else 0
            assert cp == expected, (m, L, d, cp, expected)
        # spread/near-periodic sanity
        assert min(m, 2 * m, L - m, L - 2 * m) == m
        assert 3 <= L // 3  # defect fraction <= 1/3 (and small for larger L)


def check_B1_affine_reduction() -> None:
    # Lemma B1 exact for all binary vectors of small L and sampled larger L.
    def check_vec(zvec: list[int]) -> None:
        L = len(zvec)
        Z = sum(zvec)
        for d in range(L):
            lhs = X_direct(zvec, d)
            rhs = L * B_CHI * B_CHI + 2 * (A_CHI - B_CHI) * B_CHI * Z + (A_CHI - B_CHI) * (A_CHI - B_CHI) * N_direct(zvec, d)
            assert lhs == rhs, (L, d, zvec, lhs, rhs)

    for L in range(1, 9):
        for bits in itertools.product([0, 1], repeat=L):
            check_vec(list(bits))

    rng = random.Random(506)
    for L in [9, 12, 15, 21]:
        for _ in range(30):
            zvec = [1 if rng.random() < 0.2 else 0 for _ in range(L)]
            check_vec(zvec)
        # also include the A=3 family indicator vectors
        m = L // 3
        if 3 * m == L:
            zvec = [0] * L
            for x in [0, m, 2 * m]:
                zvec[x] = 1
            check_vec(zvec)


def check_B2_fft_matches_direct() -> None:
    # FFT autocorrelation matches direct N(d) for all lags.
    for m in [3, 4, 5, 7, 11, 37]:
        L = 3 * m
        # deterministic family-related vectors
        vectors = []
        base = [0] * L
        for x in [0, m, 2 * m]:
            base[x] = 1
        vectors.append(base[:])
        # noisy versions: flip a few positions deterministically
        noisy = base[:]
        for j in range(0, L, 5):
            noisy[j] = 1 - noisy[j]
        vectors.append(noisy)
        rng = random.Random(1000 + m)
        for _ in range(5):
            vectors.append([1 if rng.random() < 0.2 else 0 for _ in range(L)])

        for zvec in vectors:
            Nd_direct = [N_direct(zvec, d) for d in range(L)]
            Nd_fft = fft_autocorr_N(zvec)
            assert Nd_fft == Nd_direct, (L, Nd_direct[:5], Nd_fft[:5])

    # exhaustive small-L binary vectors
    for L in range(1, 9):
        for bits in itertools.product([0, 1], repeat=L):
            zvec = list(bits)
            assert fft_autocorr_N(zvec) == [N_direct(zvec, d) for d in range(L)]


def check_fft_profile_candidate() -> None:
    # Mean/profile-level certificate candidate: averaged FFT profile peaks at m,2m.
    # This is a finite deterministic sanity check, not a finite-sample proof.
    for m in [5, 7, 11]:
        L = 3 * m
        defects = {0, m, 2 * m}
        rng = random.Random(5060 + m)
        n_reads = 400
        avg = [0.0] * L
        for _ in range(n_reads):
            # sample one read: mark defects with p_def, background with p_bg
            zvec = []
            for j in range(L):
                p = float(P_DEF) if j in defects else float(P_BG)
                zvec.append(1 if rng.random() < p else 0)
            Nd = fft_autocorr_N(zvec)
            Z = sum(zvec)
            # convert to X_d via affine reduction
            for d in range(L):
                Xd = float(L * B_CHI * B_CHI + 2 * (A_CHI - B_CHI) * B_CHI * Z + (A_CHI - B_CHI) * (A_CHI - B_CHI) * Nd[d])
                avg[d] += Xd / n_reads
        # true lags should be the two largest nonzero-lag averages
        nonzero = [(d, avg[d]) for d in range(1, L)]
        nonzero.sort(key=lambda t: -t[1])
        top2 = {nonzero[0][0], nonzero[1][0]}
        assert top2 == {m, 2 * m}, (m, nonzero[:4])
        # means near 3 at true lags, near 0 elsewhere (loose deterministic check)
        assert avg[m] > 1.5
        assert avg[2 * m] > 1.5
        others = [abs(avg[d]) for d in range(1, L) if d not in (m, 2 * m)]
        assert max(others) < 1.0


def check_budget_gap() -> None:
    # Proposition C1: FFT is O(L log L) per read, budget is O(L).
    for L in [9, 33, 401, 262144]:
        log2L = math.log2(L)
        assert log2L > 1
        # direct all-lag is L*(L-1)/2 lag-evals in the symmetric view, or L^2 naive.
        direct = L * L
        fft_scale = L * max(1.0, log2L)
        assert fft_scale < direct  # FFT beats direct
        assert fft_scale > L       # but is over linear budget
    # explicit power-of-two scale
    L = 262144
    assert abs(math.log2(L) - 18.0) < 1e-9
    # total budget comparison
    n = 1000 * L  # representative n = Theta(L log L) scale factor omitted; ratio is per-read
    assert n * L * math.log2(L) > n * L


def run_all() -> None:
    check_constants()
    check_A1_profile()
    check_B1_affine_reduction()
    check_B2_fft_matches_direct()
    check_fft_profile_candidate()
    check_budget_gap()


def mutate() -> None:
    # Flip one assertion: wrong A1 profile value.
    L = 9
    defects = {0, 3, 6}
    assert c_p(defects, L, 3) == 0  # wrong on purpose


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION: unexpected pass")
        raise SystemExit(1)
    run_all()
    print("OK: bl-balanced spread near-periodic FFT-certificate checks passed")


if __name__ == "__main__":
    main()
