#!/usr/bin/env python3
"""Independent audit verifier for bl-balanced-spread-nearperiodic-fftcert-506.md.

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

P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A_CHI = Fraction(57, 56)
B_CHI = Fraction(-3, 56)
S0 = Fraction(171, 3136)
S1 = Fraction(3195, 3136)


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
    x = [complex(v, 0.0) for v in zvec]
    Fx = dft(x)
    power = [(v.real * v.real + v.imag * v.imag) + 0j for v in Fx]
    inv = idft(power)
    out = []
    for v in inv:
        r = int(round(v.real))
        assert abs(v.real - r) < 1e-7, (v, r)
        assert abs(v.imag) < 1e-7, v
        out.append(r)
    return out


def check_constants() -> None:
    assert P_BG == Fraction(3, 60) == Fraction(1, 20)
    assert P_DEF == Fraction(59, 60)
    assert P_BG * A_CHI + (1 - P_BG) * B_CHI == 0
    assert P_DEF * A_CHI + (1 - P_DEF) * B_CHI == 1
    assert P_BG * A_CHI * A_CHI + (1 - P_BG) * B_CHI * B_CHI == S0
    assert P_DEF * A_CHI * A_CHI + (1 - P_DEF) * B_CHI * B_CHI == S1
    assert A_CHI - B_CHI == Fraction(15, 14)
    assert 2 * (A_CHI - B_CHI) * B_CHI == Fraction(-45, 392)


def check_A1_profile_independent() -> None:
    # Independent difference-count check.
    for m in [3, 4, 5, 7, 11, 37, 101]:
        L = 3 * m
        P = [0, m, 2 * m]
        for d in range(L):
            # count pairs (x, x') with x'-x == d mod L
            hits = [(x, y) for x in P for y in P if (y - x) % L == d]
            cp = c_p(set(P), L, d)
            assert cp == len(hits)
            expected = 3 if d in (0, m, 2 * m) else 0
            assert cp == expected, (m, d, cp, hits)
        # periodicity of S
        for x in range(L):
            inP = x in set(P)
            assert ((x + m) % L in set(P)) == inP


def check_B1_affine_independent() -> None:
    # Algebraic identity by expansion on random/exhaustive vectors.
    rng = random.Random(5062026)
    for L in range(1, 9):
        for bits in itertools.product([0, 1], repeat=L):
            zvec = list(bits)
            Z = sum(zvec)
            for d in range(L):
                lhs = X_direct(zvec, d)
                rhs = L * B_CHI * B_CHI + 2 * (A_CHI - B_CHI) * B_CHI * Z + (A_CHI - B_CHI) * (A_CHI - B_CHI) * N_direct(zvec, d)
                assert lhs == rhs
    for L in [9, 12, 15, 21, 33]:
        for _ in range(20):
            zvec = [1 if rng.random() < 0.2 else 0 for _ in range(L)]
            Z = sum(zvec)
            for d in range(L):
                lhs = X_direct(zvec, d)
                rhs = L * B_CHI * B_CHI + 2 * (A_CHI - B_CHI) * B_CHI * Z + (A_CHI - B_CHI) * (A_CHI - B_CHI) * N_direct(zvec, d)
                assert lhs == rhs


def check_d0_mean_not_cp0() -> None:
    # Audit finding: for d!=0, E[X_d|R]=c_P(d); for d==0 mean is (L-A)*S0+A*S1.
    for m in [3, 4, 5, 11]:
        L = 3 * m
        defects = {0, m, 2 * m}
        # d==0 mean
        mean0 = (L - 3) * S0 + 3 * S1
        # c_P(0) is 3
        assert c_p(defects, L, 0) == 3
        assert mean0 != Fraction(3, 1)
        # exact formula
        assert mean0 == sum(S1 if j in defects else S0 for j in range(L))
        # d!=0 mean is c_P(d)
        for d in [1, m, 2 * m, m - 1]:
            Ed = sum(Fraction(1, 1) if (j in defects and (j + d) % L in defects) else Fraction(0, 1) for j in range(L))
            assert Ed == c_p(defects, L, d)


def check_fft_identity() -> None:
    rng = random.Random(991)
    for m in [3, 4, 5, 7, 11, 37]:
        L = 3 * m
        base = [0] * L
        for x in [0, m, 2 * m]:
            base[x] = 1
        vecs = [base[:]]
        noisy = base[:]
        for j in range(0, L, 5):
            noisy[j] = 1 - noisy[j]
        vecs.append(noisy)
        for _ in range(4):
            vecs.append([1 if rng.random() < 0.2 else 0 for _ in range(L)])
        for zvec in vecs:
            Nd_direct = [N_direct(zvec, d) for d in range(L)]
            Nd_fft = fft_autocorr_N(zvec)
            assert Nd_fft == Nd_direct
    for L in range(1, 9):
        for bits in itertools.product([0, 1], repeat=L):
            zvec = list(bits)
            assert fft_autocorr_N(zvec) == [N_direct(zvec, d) for d in range(L)]


def check_budget_gap() -> None:
    for L in [9, 33, 401, 262144]:
        log2L = math.log2(L)
        assert L * log2L < L * L
        assert L * log2L > L
    assert abs(math.log2(262144) - 18.0) < 1e-9


def check_note_repairs() -> None:
    path = 'docs/research/bl-balanced-spread-nearperiodic-fftcert-506.md'
    text = open(path).read()
    # must mention d!=0 qualification
    assert 'for `d != 0`' in text
    assert 'not `c_P(0)`' in text
    assert 'nonzero-lag defect profile' in text
    # must not contain the old wrong sentence
    assert 'Averaging over `n` reads gives an unbiased estimator of the same profile.' not in text
    # B2 proof should be explicit
    assert 'w(j)=z(-j)' in text
    assert 'DFT(N)(k)=DFT(w)(k)DFT(z)(k)=|DFT(z)(k)|^2' in text


def run_all() -> None:
    check_constants()
    check_A1_profile_independent()
    check_B1_affine_independent()
    check_d0_mean_not_cp0()
    check_fft_identity()
    check_budget_gap()
    check_note_repairs()


def mutate() -> None:
    # Flip A1: claim c_P(m)=0 (wrong).
    m = 5
    L = 3 * m
    defects = {0, m, 2 * m}
    assert c_p(defects, L, m) == 0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    if args.mutate:
        mutate()
        print('MUTATION: unexpected pass')
        raise SystemExit(1)
    run_all()
    print('OK: bl-balanced spread near-periodic FFT-certificate audit checks passed')


if __name__ == '__main__':
    main()
