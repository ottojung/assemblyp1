#!/usr/bin/env python3
"""Verify hL10 lag-1 cross-symbol bigram-matrix collision obstruction (#506 M2).

Stdlib only. Exact integer/Fraction comparisons. --mutate flips one assertion
and exits 1.

Claim (one concrete fail-closed obstruction; no closure claim): in the balanced
large-D h=L regime, the lag-1 cross-symbol pair-count matrix E[N_{x,y}^Y(1)|S]
can be identical for non-rotation primitive circular genomes. Explicit witness
family (L=8): S1=AACGCTGT, S2=AACGTGCT, S3=AACTGCGT. They share the same
lag-1 labeled bigram matrix m_{a,b}(1,S), hence identical lag-1 expected
observation matrices under epsilon=1/20 symmetric substitution, so the hL9
nearest-mean lag-1 rule cannot distinguish them. Lag 2 separates the family,
so the obstruction is lag-1-specific (not an all-constant-lag obstruction).
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction
from itertools import permutations

SIGMA = ("A", "C", "G", "T")
Q = 4
EPS = Fraction(1, 20)


def rot(s: tuple[str, ...], r: int) -> tuple[str, ...]:
    L = len(s)
    r %= L
    return s[r:] + s[:r]


def rotations(s: tuple[str, ...]) -> set[tuple[str, ...]]:
    return {rot(s, r) for r in range(len(s))}


def is_primitive(s: tuple[str, ...]) -> bool:
    L = len(s)
    for p in range(1, L):
        if L % p == 0 and all(s[i] == s[i % p] for i in range(L)):
            return False
    return True


def n_a(s: tuple[str, ...]) -> dict[str, int]:
    return {c: sum(1 for x in s if x == c) for c in SIGMA}


def D_eff(s: tuple[str, ...]) -> int:
    return len(s) - max(n_a(s).values())


def bigram_matrix(s: tuple[str, ...], d: int) -> dict[tuple[str, str], int]:
    L = len(s)
    m = {(a, b): 0 for a in SIGMA for b in SIGMA}
    for j in range(L):
        m[(s[j], s[(j + d) % L])] += 1
    return m


def matrix_equal(m1: dict, m2: dict) -> bool:
    return all(m1[k] == m2[k] for k in m1)


def max_abs_matrix_diff(m1: dict, m2: dict) -> Fraction:
    return max(abs(Fraction(m1[k]) - Fraction(m2[k])) for k in m1)


def f(x: str, a: str) -> Fraction:
    # symmetric substitution channel
    if x == a:
        return Fraction(1, 1) - EPS
    return EPS / Fraction(Q - 1, 1)


def expected_obs_matrix(s: tuple[str, ...], d: int) -> dict[tuple[str, str], Fraction]:
    # E[N_{x,y}^Y(d)|S] = sum_{a,b} m_{a,b}(d,S) * f_x(a) * f_y(b)
    m = bigram_matrix(s, d)
    out = {(x, y): Fraction(0, 1) for x in SIGMA for y in SIGMA}
    for a in SIGMA:
        for b in SIGMA:
            mab = m[(a, b)]
            if mab == 0:
                continue
            for x in SIGMA:
                fx = f(x, a)
                if fx == 0:
                    continue
                for y in SIGMA:
                    out[(x, y)] += Fraction(mab, 1) * fx * f(y, b)
    return out


def F_matrix() -> list[list[Fraction]]:
    # F[x,a] = f_x(a) in row=x,col=a order SIGMA
    return [[f(x, a) for a in SIGMA] for x in SIGMA]


def det4(M: list[list[Fraction]]) -> Fraction:
    # 4x4 determinant by Laplace
    det = Fraction(0, 1)
    for j in range(4):
        # minor for (0,j)
        rows = [r for r in range(4) if r != 0]
        cols = [c for c in range(4) if c != j]
        minor = det3([[M[r][c] for c in cols] for r in rows])
        sign = Fraction(1, 1) if j % 2 == 0 else Fraction(-1, 1)
        det += sign * M[0][j] * minor
    return det


def det3(M: list[list[Fraction]]) -> Fraction:
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def sample_read(s: tuple[str, ...], rng: random.Random) -> list[str]:
    L = len(s)
    r = rng.randrange(L)
    out = []
    for j in range(L):
        a = s[(r + j) % L]
        if rng.random() < float(EPS):
            # uniform among the other 3
            others = [c for c in SIGMA if c != a]
            out.append(others[rng.randrange(Q - 1)])
        else:
            out.append(a)
    return out


def obs_matrix_read(y: list[str], d: int) -> dict[tuple[str, str], int]:
    L = len(y)
    m = {(a, b): 0 for a in SIGMA for b in SIGMA}
    for j in range(L):
        m[(y[j], y[(j + d) % L])] += 1
    return m


def mean_obs(samples: list[dict[tuple[str, str], int]]) -> dict[tuple[str, str], Fraction]:
    n = len(samples)
    out = {(x, y): Fraction(0, 1) for x in SIGMA for y in SIGMA}
    for s in samples:
        for k in out:
            out[k] += Fraction(s[k], 1)
    for k in out:
        out[k] /= Fraction(n, 1)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    S1 = tuple("AACGCTGT")
    S2 = tuple("AACGTGCT")
    S3 = tuple("AACTGCGT")
    family = [S1, S2, S3]
    L = 8

    # Basic regime checks
    for S in family:
        assert len(S) == L
        counts = n_a(S)
        assert counts == {c: 2 for c in SIGMA}
        assert D_eff(S) == 6 == 3 * L // 4
        assert is_primitive(S)
    # non-rotation
    for i, S in enumerate(family):
        for j, T in enumerate(family):
            if i < j:
                assert tuple(T) not in rotations(S)

    # Explicit lag-1 bigram matrix is identical (the obstruction core).
    m1_1 = bigram_matrix(S1, 1)
    m2_1 = bigram_matrix(S2, 1)
    m3_1 = bigram_matrix(S3, 1)
    assert matrix_equal(m1_1, m2_1)
    assert matrix_equal(m1_1, m3_1)
    expected_m1 = {
        ("A", "A"): 1, ("A", "C"): 1, ("C", "G"): 1, ("C", "T"): 1,
        ("G", "C"): 1, ("G", "T"): 1, ("T", "A"): 1, ("T", "G"): 1,
    }
    for k in m1_1:
        assert m1_1[k] == expected_m1.get(k, 0)
    assert sum(m1_1.values()) == L
    # row/col sums = 2 (balanced)
    for a in SIGMA:
        assert sum(m1_1[(a, b)] for b in SIGMA) == 2
        assert sum(m1_1[(b, a)] for b in SIGMA) == 2

    # Channel matrix is invertible (mean identity <-> bigram identity).
    F = F_matrix()
    detF = det4(F)
    # explicit value: (1-e - e/3)^4? compute directly; just assert nonzero and record.
    assert detF != 0
    # also eigenstructure sanity: rows/cols sum to 1.
    for row in F:
        assert sum(row, Fraction(0, 1)) == 1
    assert F[0][0] == Fraction(19, 20)
    assert F[0][1] == Fraction(1, 60)

    # Expected lag-1 observation matrices are identical (obstruction).
    E1_1 = expected_obs_matrix(S1, 1)
    E2_1 = expected_obs_matrix(S2, 1)
    E3_1 = expected_obs_matrix(S3, 1)
    for k in E1_1:
        assert E1_1[k] == E2_1[k]
        assert E1_1[k] == E3_1[k]
    # explicit obstruction: hL9 nearest-mean separation is zero at lag 1
    sep12 = max_abs_matrix_diff(E1_1, E2_1)
    sep13 = max_abs_matrix_diff(E1_1, E3_1)
    sep23 = max_abs_matrix_diff(E2_1, E3_1)
    assert sep12 == 0
    assert sep13 == 0
    assert sep23 == 0

    # Lag-2 separates the family (lag-1-specific obstruction).
    m1_2 = bigram_matrix(S1, 2)
    m2_2 = bigram_matrix(S2, 2)
    m3_2 = bigram_matrix(S3, 2)
    assert not matrix_equal(m1_2, m2_2)
    assert not matrix_equal(m1_2, m3_2)
    assert not matrix_equal(m2_2, m3_2)
    E1_2 = expected_obs_matrix(S1, 2)
    E2_2 = expected_obs_matrix(S2, 2)
    E3_2 = expected_obs_matrix(S3, 2)
    sep12_2 = max_abs_matrix_diff(E1_2, E2_2)
    sep13_2 = max_abs_matrix_diff(E1_2, E3_2)
    sep23_2 = max_abs_matrix_diff(E2_2, E3_2)
    assert sep12_2 > 0
    assert sep13_2 > 0
    assert sep23_2 > 0
    # lag 7 (=-1) same as lag 1 collision, lag 3-6 differ
    for d in [3, 4, 5, 6]:
        assert not matrix_equal(bigram_matrix(S1, d), bigram_matrix(S2, d))
    assert matrix_equal(bigram_matrix(S1, 7), bigram_matrix(S2, 7))
    assert matrix_equal(bigram_matrix(S1, 7), bigram_matrix(S3, 7))

    # Monte Carlo sanity (not proof): lag-1 empirical means converge together;
    # lag-2 empirical means separate S1/S2.
    rng = random.Random(506010)
    n = 6000
    s1_l1 = [obs_matrix_read(sample_read(S1, rng), 1) for _ in range(n)]
    s2_l1 = [obs_matrix_read(sample_read(S2, rng), 1) for _ in range(n)]
    s1_l2 = [obs_matrix_read(sample_read(S1, rng), 2) for _ in range(n)]
    s2_l2 = [obs_matrix_read(sample_read(S2, rng), 2) for _ in range(n)]
    emp_s1_l1 = mean_obs(s1_l1)
    emp_s2_l1 = mean_obs(s2_l1)
    emp_s1_l2 = mean_obs(s1_l2)
    emp_s2_l2 = mean_obs(s2_l2)
    # lag 1 means should be close to each other and to the common expectation
    l1_emp_diff = max_abs_matrix_diff(emp_s1_l1, emp_s2_l1)
    l1_s1_exp_diff = max_abs_matrix_diff(emp_s1_l1, E1_1)
    # lag 2 should show visible separation (larger than lag-1 empirical noise)
    l2_emp_diff = max_abs_matrix_diff(emp_s1_l2, emp_s2_l2)
    assert l1_emp_diff < Fraction(15, 100)  # loose sanity bound
    assert l1_s1_exp_diff < Fraction(15, 100)
    assert l2_emp_diff > Fraction(10, 100)  # separated by a visible margin

    print("verify_506_spread_nearperiodic_hL10: OK")
    print(f"  family size={len(family)} L={L} D_eff={D_eff(S1)} primitive/balanced/non-rotation")
    print(f"  lag1 bigram matrices identical: {matrix_equal(m1_1, m2_1) and matrix_equal(m1_1, m3_1)}")
    print(f"  det(F)={detF} != 0 (invertible channel)")
    print(f"  lag1 E[N] separation S1/S2={sep12} S1/S3={sep13} S2/S3={sep23}")
    print(f"  lag2 E[N] separation S1/S2={sep12_2} S1/S3={sep13_2} S2/S3={sep23_2}")
    print(f"  MC n={n} lag1 empirical diff S1/S2={float(l1_emp_diff):.4f} lag2={float(l2_emp_diff):.4f}")

    if args.mutate:
        # Flip the core obstruction: claim lag-1 expected matrices separate.
        assert sep12 != 0, "mutated: lag-1 separation should be zero but was asserted nonzero"


if __name__ == "__main__":
    main()
