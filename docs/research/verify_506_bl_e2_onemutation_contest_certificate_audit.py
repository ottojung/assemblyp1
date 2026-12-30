#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent audit verifier for bl-e2-onemutation-contest-certificate-506.md.

Audit target: commit e9a99a2278ae8006835d3b8dfc3f6d6465e77756.
This verifier independently rechecks the small exact certificate/obstruction
claims (B=L, epsilon=1/20, one-mutation E2 subclass).

Run:
  python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate_audit.py
Mutation:
  python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate_audit.py --mutate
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


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def profile(g: str, s: str) -> list[int]:
    L = len(s)
    return sorted(ham(rot(g, r), s) for r in range(L))


def beta_profile(g: str, s: str) -> float:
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


def min_dist_vote(y: str, s: str, g: str, tie: str = "S") -> str:
    L = len(s)
    ms = min(ham(y, rot(s, r)) for r in range(L))
    mg = min(ham(y, rot(g, r)) for r in range(L))
    if ms < mg:
        return "S"
    if mg < ms:
        return "g"
    return tie


def d1_vote(y: str, s: str, g: str, p: int) -> str:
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


W1S = "GGATGCATGCAT"
W1G = "GAATGCATGCAT"
W2S = "CCTCCCCC"
W2G = "CCACCCCC"


def check_constants() -> None:
    assert abs(F - 0.28499448117569165) < 1e-12
    assert LN_INV_F >= 1.255
    assert abs(LN_INV_F - 1.2552854631967958) < 1e-12
    # Chernoff parameter sanity: exp(-lambda)*((19/20) + (1/60)*exp(2lambda) + (1/30)*exp(lambda)) == f
    lam = 0.5 * math.log(57.0)
    val = math.exp(-lam) * (19 / 20 + (1 / 60) * math.exp(2 * lam) + (1 / 30) * math.exp(lam))
    assert abs(val - F) < 1e-12


def check_w1() -> None:
    s, g = W1S, W1G
    L = len(s)
    assert L == 12
    assert is_primitive(s) and is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e == [1, 2, 2, 10, 10, 10, 12, 12, 12, 12, 12, 12]
    assert e[0] == 1
    assert e[0] < d_log(L)
    assert e[1] < d2_log(L)
    b = beta_profile(g, s)
    assert abs(b - 0.4474505167851626) < 1e-9
    assert b > 0.405
    assert b < 0.5
    gamma = 0.5 - b
    assert gamma > 0.0525
    # uniqueness
    best = [(ham(rot(g, r), s), r) for r in range(L)]
    best.sort()
    assert best[0][0] == 1 and best[1][0] > 1
    r0 = best[0][1]
    diffs = [i for i in range(L) if s[i] != rot(g, r0)[i]]
    assert diffs == [1]


def check_w2() -> None:
    s, g = W2S, W2G
    L = len(s)
    assert L == 8
    assert is_primitive(s) and is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e == [1, 2, 2, 2, 2, 2, 2, 2]
    assert e[0] < d_log(L)
    assert e[1] < d2_log(L)
    b = beta_profile(g, s)
    assert abs(b - (F + 7 * F * F)) < 1e-12
    assert abs(b - 0.8535474612799034) < 1e-9
    assert b > 0.5
    best = [(ham(rot(g, r), s), r) for r in range(L)]
    best.sort()
    assert best[0][0] == 1 and best[1][0] > 1
    diffs = [i for i in range(L) if s[i] != rot(g, best[0][1])[i]]
    assert diffs == [2]


def check_d1_bounds() -> None:
    # W1
    Ds = self_distances(W1S)
    assert sorted(Ds) == [2, 2, 11, 11, 11, 11, 11, 11, 12, 12, 12]
    ssum = sum(F ** d for d in Ds)
    assert abs(ssum - (2 * F**2 + 6 * F**11 + 3 * F**12)) < 1e-12
    assert ssum < 0.163
    err = ssum + 1 / 30
    assert err < 0.196
    assert err < 0.5

    # W2 obstruction
    Ds2 = self_distances(W2S)
    assert Ds2 == [2, 2, 2, 2, 2, 2, 2]
    ssum2 = sum(F ** d for d in Ds2)
    assert abs(ssum2 - 7 * F * F) < 1e-12
    assert ssum2 > 0.568
    err2 = ssum2 + 1 / 30
    assert err2 > 0.601
    assert err2 > 0.5


def check_v2_both_sides_empirical() -> None:
    # Sanity only: under both truths, min-distance vote error (ties to S) is
    # below beta + MC slack. This exercises the "either truth" part of (a).
    rng = random.Random(506601)
    cases = [(W1S, W1G), (W2S, W2G)]
    for s, g in cases:
        b = beta_profile(g, s)
        L = len(s)
        for truth_name, truth_word, other in [("S", s, g), ("g", g, s)]:
            wrong = tiecount = 0
            N = 3000
            for _ in range(N):
                phi = rng.randrange(L)
                y = noisy_read(rot(truth_word, phi), rng)
                # vote between s and g (ties to S)
                ms = min(ham(y, rot(s, r)) for r in range(L))
                mg = min(ham(y, rot(g, r)) for r in range(L))
                if truth_name == "S":
                    # error if g wins or tie? tie goes to S, so only g-win is bad
                    if mg < ms:
                        wrong += 1
                    elif mg == ms:
                        tiecount += 1  # tie to S => correct for S
                        # not counted as wrong
                else:
                    # truth is g: tie goes to S => bad for g
                    if ms < mg:
                        wrong += 1
                    elif ms == mg:
                        wrong += 1  # tie to S is bad when truth is g
            err = wrong / N
            # V2 bound is <= beta; allow MC slack
            assert err <= b + 0.12
            # for these witnesses actual is small
            assert err < 0.25


def check_d1_empirical_sanity() -> None:
    rng = random.Random(506602)
    # W1
    wrong = tie = 0
    N = 3000
    L = len(W1S)
    for _ in range(N):
        phi = rng.randrange(L)
        y = noisy_read(rot(W1S, phi), rng)
        v = d1_vote(y, W1S, W1G, 1)
        if v == "g":
            wrong += 1
        elif v == "tie":
            tie += 1
    err = (wrong + 0.5 * tie) / N
    d1_sum = sum(F ** d for d in self_distances(W1S))
    assert err <= d1_sum + 1 / 30 + 0.10
    assert err < 0.15
    # W2
    wrong = tie = 0
    L2 = len(W2S)
    for _ in range(N):
        phi = rng.randrange(L2)
        y = noisy_read(rot(W2S, phi), rng)
        v = d1_vote(y, W2S, W2G, 2)
        if v == "g":
            wrong += 1
        elif v == "tie":
            tie += 1
    err2 = (wrong + 0.5 * tie) / N
    assert sum(F ** d for d in self_distances(W2S)) + 1 / 30 > 0.5
    assert err2 < 0.20


def mutate() -> None:
    # Mutate the core obstruction: falsely claim W2 is beta-certified.
    b = beta_profile(W2S, W2G)
    assert b <= 0.5, "mutated: W2 would be beta-certified"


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
        ("constants", check_constants),
        ("w1", check_w1),
        ("w2", check_w2),
        ("d1_bounds", check_d1_bounds),
        ("v2_both_sides_empirical", check_v2_both_sides_empirical),
        ("d1_empirical_sanity", check_d1_empirical_sanity),
    ]
    for name, fn in checks:
        fn()
        print(f"[{name}] OK")
    print("OK")


if __name__ == "__main__":
    main()
