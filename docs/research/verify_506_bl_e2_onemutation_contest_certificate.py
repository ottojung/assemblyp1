#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Finite verifier for bl-e2-onemutation-contest-certificate-506.md.

Checks (B=L, epsilon=1/20, one-mutation E2 subclass):
  [A] constants f, ln(1/f), d_log, d2_log, tau_* formulas;
  [B] W1 is primitive/non-rotation, in E2^1(12), has the stated profile/beta,
      is SEP*-uncertified (beta>0.405) but beta < 1/2;
  [C] W2 is primitive/non-rotation, in E2^1(8), has stated profile/beta,
      beta > 1/2 (V2-beta certificate obstruction);
  [D] D1 S-side self-distance bound arithmetic for W1 and W2;
  [E] V2 beta-union empirical sanity on random one-mutation pairs:
      min-distance vote error <= beta + small Monte Carlo slack (sanity only);
  [F] D1 empirical sanity on W1/W2 (sanity only, not a proof).

Run: python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate.py
Mutation: python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate.py --mutate
"""
from __future__ import annotations

import math
import random
import sys

ALPH = "ACGT"
F = (math.sqrt(57.0) + 1.0) / 30.0
LN_INV_F = math.log(1.0 / F)


def d_log(L: int) -> float:
    return math.log(L / 0.40) / 1.255


def d2_log(L: int) -> float:
    return math.log((L - 1) / 0.115) / 1.255


def tau_star(L: int) -> int:
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def profile(g: str, s: str) -> list[int]:
    L = len(s)
    return sorted(ham(rot(g, r), s) for r in range(L))


def beta(g: str, s: str) -> float:
    return sum(F ** e for e in profile(g, s))


def is_primitive(s: str) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s == s[:d] * (L // d):
            return False
    return True


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and a in b + b


def self_distances(s: str) -> list[int]:
    L = len(s)
    return [ham(s, rot(s, r)) for r in range(1, L)]


def noisy_read(true_rot: str, rng: random.Random) -> str:
    out = []
    for c in true_rot:
        if rng.random() < 0.95:
            out.append(c)
        else:
            out.append(rng.choice([x for x in ALPH if x != c]))
    return "".join(out)


def min_dist_vote(y: str, s: str, g: str) -> str:
    L = len(s)
    ms = min(ham(y, rot(s, r)) for r in range(L))
    mg = min(ham(y, rot(g, r)) for r in range(L))
    if ms < mg:
        return "S"
    if mg < ms:
        return "g"
    return "tie"


def d1_vote(y: str, s: str, g: str, p: int) -> str:
    # D1: best-S alignment, then single-position vote at mutation p.
    L = len(s)
    scores = [(ham(y, rot(s, r)), r) for r in range(L)]
    ms = min(sc for sc, _ in scores)
    rho = min(r for sc, r in scores if sc == ms)
    q = (p - rho) % L
    yv = y[q]
    if yv == s[p]:
        return "S"
    if yv == g[p]:
        return "g"
    return "tie"


def check_a() -> None:
    assert abs(F - 0.28499448117569165) < 1e-12
    assert LN_INV_F >= 1.255
    for L in [2, 3, 5, 8, 12, 64, 1000, 10**6]:
        assert d_log(L) == math.log(L / 0.40) / 1.255
        assert d2_log(L) == math.log((L - 1) / 0.115) / 1.255
        ts = tau_star(L)
        assert ts >= (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255
        assert ts < (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255 + 1
    assert tau_star(64) == 10
    assert tau_star(10**6) == 25


def check_b() -> None:
    s = "GGATGCATGCAT"
    g = "GAATGCATGCAT"
    L = len(s)
    assert L == 12
    assert is_primitive(s)
    assert is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e[0] == 1
    assert e[1] == 2
    assert e == [1, 2, 2, 10, 10, 10, 12, 12, 12, 12, 12, 12]
    # E2^1 membership
    assert e[0] < d_log(L)
    assert e[1] < d2_log(L)
    b = beta(g, s)
    assert b > 0.405  # SEP* fails
    assert b < 0.5    # V2-beta certificate succeeds
    assert abs(b - 0.447449889) < 1e-6
    # margin
    gamma = 0.5 - b
    assert gamma > 0.052
    # uniqueness of best alignment and mutation position
    Lr = len(s)
    best = [(ham(rot(g, r), s), r) for r in range(Lr)]
    best.sort()
    assert best[0][0] == 1 and best[1][0] > 1
    r0 = best[0][1]
    diffs = [i for i in range(Lr) if s[i] != rot(g, r0)[i]]
    assert diffs == [1]


def check_c() -> None:
    s = "CCTCCCCC"
    g = "CCACCCCC"
    L = len(s)
    assert L == 8
    assert is_primitive(s)
    assert is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e == [1, 2, 2, 2, 2, 2, 2, 2]
    # E2^1 membership
    assert e[0] < d_log(L)
    assert e[1] < d2_log(L)
    b = beta(g, s)
    assert abs(b - (F + 7 * (F ** 2))) < 1e-12
    assert b > 0.5  # V2-beta certificate obstruction
    assert b > 0.853
    # unique best alignment / mutation position
    best = [(ham(rot(g, r), s), r) for r in range(L)]
    best.sort()
    assert best[0][0] == 1 and best[1][0] > 1
    diffs = [i for i in range(L) if s[i] != rot(g, best[0][1])[i]]
    assert diffs == [2]


def check_d() -> None:
    # W1: D1 S-side bound certified
    s = "GGATGCATGCAT"
    Ds = self_distances(s)
    assert sorted(Ds) == [2, 2, 11, 11, 11, 11, 11, 11, 12, 12, 12]
    d1_sum = sum(F ** d for d in Ds)
    assert abs(d1_sum - (2 * F**2 + 6 * F**11 + 3 * F**12)) < 1e-12
    assert d1_sum < 0.163
    err_bound = d1_sum + 1.0 / 30.0
    assert err_bound < 0.196
    assert err_bound < 0.5

    # W2: D1 S-side bound fails (obstruction)
    s2 = "CCTCCCCC"
    Ds2 = self_distances(s2)
    assert Ds2 == [2, 2, 2, 2, 2, 2, 2]
    d1_sum2 = sum(F ** d for d in Ds2)
    assert abs(d1_sum2 - 7 * F**2) < 1e-12
    assert d1_sum2 > 0.568
    err_bound2 = d1_sum2 + 1.0 / 30.0
    assert err_bound2 > 0.601
    assert err_bound2 > 0.5


def check_e() -> None:
    # Empirical sanity only: min-distance vote error should be well below beta
    # (V2 gives error <= beta; Monte Carlo checks a loose upper confidence margin).
    rng = random.Random(5064)
    cases = [
        ("GGATGCATGCAT", "GAATGCATGCAT"),
        ("CCTCCCCC", "CCACCCCC"),
    ]
    for s, g in cases:
        b = beta(g, s)
        L = len(s)
        wrong = tie = 0
        N = 4000
        for _ in range(N):
            phi = rng.randrange(L)
            y = noisy_read(rot(s, phi), rng)
            v = min_dist_vote(y, s, g)
            if v == "g":
                wrong += 1
            elif v == "tie":
                tie += 1
        err = (wrong + 0.5 * tie) / N
        # sanity: empirical error is below beta + 0.10 (very loose MC slack)
        assert err <= b + 0.10
        # and below 0.5 in these witnesses (actual contest works)
        assert err < 0.20


def check_f() -> None:
    # Empirical sanity only for D1 on W1/W2 (S-side).
    rng = random.Random(5065)
    # W1
    s = "GGATGCATGCAT"
    g = "GAATGCATGCAT"
    p = 1
    wrong = tie = 0
    N = 4000
    L = len(s)
    for _ in range(N):
        phi = rng.randrange(L)
        y = noisy_read(rot(s, phi), rng)
        v = d1_vote(y, s, g, p)
        if v == "g":
            wrong += 1
        elif v == "tie":
            tie += 1
    err = (wrong + 0.5 * tie) / N
    d1_sum = sum(F ** d for d in self_distances(s))
    # empirical should be below proved S-side bound + MC slack
    assert err <= d1_sum + 1.0 / 30.0 + 0.10
    assert err < 0.15

    # W2 obstruction: bound fails but actual is still good (sanity)
    s2 = "CCTCCCCC"
    g2 = "CCACCCCC"
    p2 = 2
    L2 = len(s2)
    wrong = tie = 0
    for _ in range(N):
        phi = rng.randrange(L2)
        y = noisy_read(rot(s2, phi), rng)
        v = d1_vote(y, s2, g2, p2)
        if v == "g":
            wrong += 1
        elif v == "tie":
            tie += 1
    err2 = (wrong + 0.5 * tie) / N
    d1_sum2 = sum(F ** d for d in self_distances(s2))
    assert d1_sum2 + 1.0 / 30.0 > 0.5  # bound fails (obstruction)
    # actual still small in this witness (sanity only)
    assert err2 < 0.20


def mutate() -> None:
    # break the W2 obstruction: wrongly claim V2-beta certifies W2
    s = "CCTCCCCC"
    g = "CCACCCCC"
    b = beta(g, s)
    assert b <= 0.5


def main() -> None:
    if "--mutate" in sys.argv:
        try:
            mutate()
        except AssertionError:
            print("MUTATION FAIL")
            sys.exit(1)
        print("MUTATION UNEXPECTEDLY PASSED")
        sys.exit(1)

    checks = [
        ("A", check_a),
        ("B", check_b),
        ("C", check_c),
        ("D", check_d),
        ("E", check_e),
        ("F", check_f),
    ]
    for name, fn in checks:
        fn()
        print(f"[{name}] OK")
    print("OK")


if __name__ == "__main__":
    main()
