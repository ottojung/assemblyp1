#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Finite verifier for bl-e2-twomutation-contest-certificate-506.md.

Checks (B=L, epsilon=1/20, two-mutation E2 subclass):
  [A] constants f, ln(1/f), d_log, d2_log, tau_* formulas;
  [B] W3 is primitive/non-rotation, in E2^2(10), has the stated profile/beta,
      is SEP*-uncertified (beta>0.405) but beta < 1/2;
  [C] W4 is primitive/non-rotation, in E2^2(18), has stated profile/beta,
      beta > 1/2 (V2-beta certificate obstruction);
  [D] V2 beta-union empirical sanity on random two-mutation pairs:
      min-distance vote error <= beta + small Monte Carlo slack (sanity only).

Run: python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate.py
Mutation: python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate.py --mutate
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


def check_a() -> None:
    assert abs(F - 0.28499448117569165) < 1e-12
    assert LN_INV_F >= 1.255
    for L in [2, 3, 5, 8, 10, 12, 18, 64, 1000, 10**6]:
        assert d_log(L) == math.log(L / 0.40) / 1.255
        assert d2_log(L) == math.log((L - 1) / 0.115) / 1.255
        ts = tau_star(L)
        assert ts >= (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255
        assert ts < (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255 + 1


def check_b() -> None:
    s = "TGTGTGTGCG"
    g = "TGTGTGTTTG"
    L = len(s)
    assert L == 10
    assert is_primitive(s)
    assert is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e[0] == 2
    assert e == [2, 2, 2, 2, 2, 9, 9, 9, 9, 10]
    # E2^2 membership
    assert e[0] < d_log(L)
    assert e[1] < d2_log(L)
    b = beta(g, s)
    # explicit algebraic beta: 5*f^2 + 4*f^9 + f^10
    assert abs(b - (5 * F**2 + 4 * F**9 + F**10)) < 1e-12
    assert b > 0.405  # SEP* fails
    assert b < 0.5    # V2-beta certificate succeeds
    assert abs(b - 0.40616241844954964) < 1e-9
    gamma = 0.5 - b
    assert gamma > 0.0938
    # two mutation positions at best alignment r=0
    best = [(ham(rot(g, r), s), r) for r in range(L)]
    best.sort()
    assert best[0][0] == 2
    r0 = 0
    diffs = [i for i in range(L) if s[i] != rot(g, r0)[i]]
    assert diffs == [7, 8]
    # best alignment need not be unique (ties exist); record the fact
    tied_best = [r for sc, r in best if sc == 2]
    assert r0 in tied_best
    assert len(tied_best) >= 2


def check_c() -> None:
    s = "CAAAAAAAAAAAAAAAAA"
    g = "GGAAAAAAAAAAAAAAAA"
    L = len(s)
    assert L == 18
    assert is_primitive(s)
    assert is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e == [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
    # E2^2 membership
    assert e[0] < d_log(L)
    assert e[1] < d2_log(L)
    b = beta(g, s)
    assert abs(b - (2 * F**2 + 16 * F**3)) < 1e-12
    assert b > 0.5  # V2-beta certificate obstruction
    assert abs(b - 0.5328081922256447) < 1e-9
    # two mutation positions at reference best alignment r=0
    best = [(ham(rot(g, r), s), r) for r in range(L)]
    best.sort()
    assert best[0][0] == 2
    diffs = [i for i in range(L) if s[i] != rot(g, 0)[i]]
    assert diffs == [0, 1]


def check_d() -> None:
    # Empirical sanity only: min-distance vote error should be well below beta.
    rng = random.Random(5066)
    cases = [
        ("TGTGTGTGCG", "TGTGTGTTTG"),
        ("CAAAAAAAAAAAAAAAAA", "GGAAAAAAAAAAAAAAAA"),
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
        # and actual contest is small in these witnesses
        assert err < 0.20


def mutate() -> None:
    # break the W4 obstruction: wrongly claim V2-beta certifies W4
    s = "CAAAAAAAAAAAAAAAAA"
    g = "GGAAAAAAAAAAAAAAAA"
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
    ]
    for name, fn in checks:
        fn()
        print(f"[{name}] OK")
    print("OK")


if __name__ == "__main__":
    main()
