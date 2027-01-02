#!/usr/bin/env python3
"""Verify hL11 all-lag cross-symbol bigram-matrix collision obstruction (#506 M2).

Stdlib only. Exact integer/Fraction comparisons. --mutate flips one assertion
and exits 1.

Claim (one concrete fail-closed obstruction; no closure claim): in the balanced
large-D h=L regime, the cross-symbol pair-count matrices m(d,S) can be
identical for ALL lags d=1..L-1 for non-rotation primitive circular genomes.
Therefore the expected cross-symbol observation matrices E[N_{x,y}^Y(d)|S] are
identical for every lag d under epsilon=1/20 symmetric substitution, and no
estimator based on cross-symbol pair-count means (any constant/fixed lag set,
including {1,2} and including all lags) can distinguish these genomes by those
means. This strengthens hL10 (which gave a lag-1-only collision separated at
lag 2) and answers hL10 recommendation (ii).

Explicit witness pair (L=8, balanced D_eff=6):
  S1 = ACAGTCTG
  S2 = ACTGTCAG
Verified exhaustively over all balanced primitive length-8 circular
representatives: exactly 6 non-rotation all-lag collision pairs exist, and
every pair that collides at lags {1,2} also collides at all lags 1..7.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction

SIGMA = ("A", "C", "G", "T")
Q = 4
EPS = Fraction(1, 20)


def rot(s: tuple[str, ...], r: int) -> tuple[str, ...]:
    L = len(s)
    r %= L
    return s[r:] + s[:r]


def rotations(s: tuple[str, ...]) -> set[tuple[str, ...]]:
    return {rot(s, r) for r in range(len(s))}


def canon(s: tuple[str, ...]) -> tuple[str, ...]:
    return min(rot(s, r) for r in range(len(s)))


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


def balanced_primitive_reps(L: int) -> list[tuple[str, ...]]:
    # enumerate balanced genomes with counts L/4 each (requires 4|L)
    assert L % 4 == 0
    target = L // 4
    seen: set[tuple[str, ...]] = set()
    reps: list[tuple[str, ...]] = []

    def gen(pos: int, counts: list[int], cur: list[str]) -> None:
        if pos == L:
            s = tuple(cur)
            c = canon(s)
            if c not in seen:
                seen.add(c)
                reps.append(s)
            return
        for i, ch in enumerate(SIGMA):
            if counts[i] < target:
                counts[i] += 1
                cur.append(ch)
                gen(pos + 1, counts, cur)
                cur.pop()
                counts[i] -= 1

    gen(0, [0, 0, 0, 0], [])
    return [s for s in reps if is_primitive(s)]


def bigram_sig(s: tuple[str, ...], lags: tuple[int, ...]) -> tuple:
    sig = []
    for d in lags:
        m = bigram_matrix(s, d)
        sig.append(tuple(m[(a, b)] for a in SIGMA for b in SIGMA))
    return tuple(sig)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    # Explicit witness pair (the named obstruction).
    S1 = tuple("ACAGTCTG")
    S2 = tuple("ACTGTCAG")
    L = 8
    family = [S1, S2]

    # Basic regime checks.
    for S in family:
        assert len(S) == L
        counts = n_a(S)
        assert counts == {c: 2 for c in SIGMA}
        assert D_eff(S) == 6 == 3 * L // 4
        assert is_primitive(S)
    # non-rotation
    assert tuple(S2) not in rotations(S1)
    assert canon(S1) != canon(S2)

    # Channel matrix is invertible (mean identity <-> bigram identity).
    F = F_matrix()
    detF = det4(F)
    assert detF == Fraction(2744, 3375)
    assert detF != 0
    for row in F:
        assert sum(row, Fraction(0, 1)) == 1
    assert F[0][0] == Fraction(19, 20)
    assert F[0][1] == Fraction(1, 60)

    # Core obstruction: ALL lags 1..L-1 collide.
    for d in range(1, L):
        m1 = bigram_matrix(S1, d)
        m2 = bigram_matrix(S2, d)
        assert matrix_equal(m1, m2), f"lag {d} should collide"
        # expected observation matrices identical for every lag
        E1 = expected_obs_matrix(S1, d)
        E2 = expected_obs_matrix(S2, d)
        for k in E1:
            assert E1[k] == E2[k], f"expected obs differs at lag {d}, coord {k}"
        assert max_abs_matrix_diff(E1, E2) == 0

    # Explicitly highlight lag 1 and lag 2 (hL10 recommendation (ii)).
    for d in (1, 2):
        assert matrix_equal(bigram_matrix(S1, d), bigram_matrix(S2, d))

    # A separating control: a different genome (hL10 S1) does NOT all-lag-collide
    # with this witness, showing this is not a trivial artifact.
    control = tuple("AACGCTGT")
    assert is_primitive(control)
    assert D_eff(control) == 6
    # control differs from S1 at lag 1 (and others)
    assert not matrix_equal(bigram_matrix(S1, 1), bigram_matrix(control, 1))

    # Exhaustive small-census check (L=8 balanced primitive representatives):
    # exactly 6 all-lag collision pairs; every {1,2}-collision is an all-lag collision.
    reps = balanced_primitive_reps(L)
    assert len(reps) == 312
    all_lags = tuple(range(1, L))
    by_all: dict[tuple, list[tuple[str, ...]]] = {}
    for s in reps:
        by_all.setdefault(bigram_sig(s, all_lags), []).append(s)
    all_collisions = [v for v in by_all.values() if len(v) > 1]
    assert len(all_collisions) == 6
    assert all(len(v) == 2 for v in all_collisions)

    by_12: dict[tuple, list[tuple[str, ...]]] = {}
    for s in reps:
        by_12.setdefault(bigram_sig(s, (1, 2)), []).append(s)
    collisions_12 = [v for v in by_12.values() if len(v) > 1]
    assert len(collisions_12) == 6
    # every lag-1,2 collision is an all-lag collision (same classes)
    sigs_all = {tuple(sorted(canon(x) for x in v)) for v in all_collisions}
    sigs_12 = {tuple(sorted(canon(x) for x in v)) for v in collisions_12}
    assert sigs_all == sigs_12

    # Witness is one of those classes.
    witness_key = tuple(sorted(canon(x) for x in family))
    assert witness_key in sigs_all

    # Monte Carlo sanity (not proof): lag-1 and lag-2 empirical means converge
    # together for the colliding pair; they are close to the common expectation.
    rng = random.Random(506011)
    n = 6000
    s1_l1 = [obs_matrix_read(sample_read(S1, rng), 1) for _ in range(n)]
    s2_l1 = [obs_matrix_read(sample_read(S2, rng), 1) for _ in range(n)]
    s1_l2 = [obs_matrix_read(sample_read(S1, rng), 2) for _ in range(n)]
    s2_l2 = [obs_matrix_read(sample_read(S2, rng), 2) for _ in range(n)]
    emp_s1_l1 = mean_obs(s1_l1)
    emp_s2_l1 = mean_obs(s2_l1)
    emp_s1_l2 = mean_obs(s1_l2)
    emp_s2_l2 = mean_obs(s2_l2)
    E1_1 = expected_obs_matrix(S1, 1)
    E1_2 = expected_obs_matrix(S1, 2)
    l1_emp_diff = max_abs_matrix_diff(emp_s1_l1, emp_s2_l1)
    l2_emp_diff = max_abs_matrix_diff(emp_s1_l2, emp_s2_l2)
    l1_s1_exp_diff = max_abs_matrix_diff(emp_s1_l1, E1_1)
    l2_s1_exp_diff = max_abs_matrix_diff(emp_s1_l2, E1_2)
    # loose sanity bounds (noise-level, not a certificate)
    assert l1_emp_diff < Fraction(15, 100)
    assert l2_emp_diff < Fraction(15, 100)
    assert l1_s1_exp_diff < Fraction(15, 100)
    assert l2_s1_exp_diff < Fraction(15, 100)

    if args.mutate:
        # Flip the core all-lag collision claim.
        assert not matrix_equal(bigram_matrix(S1, 1), bigram_matrix(S2, 1))

    # Compact report.
    print("verify_506_spread_nearperiodic_hL11: OK")
    print(f"  witness: {''.join(S1)} vs {''.join(S2)} (L={L}, D_eff=6, balanced)")
    print(f"  det(F)={detF}")
    print("  all lags 1..7: bigram matrices identical; E[N^Y(d)] identical")
    print(f"  L=8 exhaustive: {len(reps)} prim balanced reps; 6 all-lag collision pairs")
    print("  all {1,2}-collision pairs == all-lag collision pairs (same 6)")
    print(f"  MC n={n}: lag1 empirical diff={float(l1_emp_diff):.4f}, lag2={float(l2_emp_diff):.4f}")


if __name__ == "__main__":
    main()
