#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent audit verifier for bl-e2-twomutation-contest-certificate-506.md (commit a4070cf5d).

Audit focus (#506 M2, epsilon=1/20, B=L):
  - recompute constants/formulas;
  - independently verify W3/W4 profiles, primitivity, non-rotation, E2^2 membership, beta;
  - verify V2-beta certificate/obstruction boundary and Hoeffding margin arithmetic;
  - confirm best-alignment mutation-position claims and non-uniqueness;
  - sanity-check empirical min-distance vote error <= beta + slack.

Run:
  python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate_audit.py
Mutation:
  python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate_audit.py --mutate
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


def best_alignments(g: str, s: str) -> list[int]:
    L = len(s)
    m = min(ham(rot(g, r), s) for r in range(L))
    return [r for r in range(L) if ham(rot(g, r), s) == m]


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


def check_a_constants() -> None:
    assert abs(F - 0.28499448117569165) < 1e-12
    assert LN_INV_F >= 1.255
    for L in [2, 5, 10, 18, 64, 1000]:
        assert math.isclose(d_log(L), math.log(L / 0.40) / 1.255, rel_tol=0, abs_tol=1e-12)
        assert math.isclose(d2_log(L), math.log((L - 1) / 0.115) / 1.255, rel_tol=0, abs_tol=1e-12)


def check_b_w3() -> None:
    s = "TGTGTGTGCG"
    g = "TGTGTGTTTG"
    L = 10
    assert len(s) == L and len(g) == L
    assert is_primitive(s) and is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e == [2, 2, 2, 2, 2, 9, 9, 9, 9, 10]
    assert e[0] == 2 < d_log(L)
    assert e[1] == 2 < d2_log(L)
    b = beta(g, s)
    assert abs(b - (5 * F**2 + 4 * F**9 + F**10)) < 1e-12
    assert 0.405 < b < 0.5
    assert abs(b - 0.40616241844954964) < 1e-9
    gamma = 0.5 - b
    assert abs(gamma - 0.09383758155045036) < 1e-12
    assert abs(2 * gamma * gamma - 0.017610983422474843) < 1e-12
    # best alignment positions / mutation coordinates at r=0
    best = best_alignments(g, s)
    assert 0 in best
    assert best == [0, 2, 4, 6, 8]  # non-unique, as note states
    diffs0 = [i for i in range(L) if s[i] != rot(g, 0)[i]]
    assert diffs0 == [7, 8]


def check_c_w4() -> None:
    s = "CAAAAAAAAAAAAAAAAA"
    g = "GGAAAAAAAAAAAAAAAA"
    L = 18
    assert len(s) == L and len(g) == L
    assert is_primitive(s) and is_primitive(g)
    assert not is_rotation(s, g)
    e = profile(g, s)
    assert e == [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
    assert e[0] == 2 < d_log(L)
    assert e[1] == 2 < d2_log(L)
    b = beta(g, s)
    assert abs(b - (2 * F**2 + 16 * F**3)) < 1e-12
    assert b > 0.5
    assert abs(b - 0.5328081922256447) < 1e-9
    best = best_alignments(g, s)
    assert best == [0, 1]
    diffs0 = [i for i in range(L) if s[i] != rot(g, 0)[i]]
    assert diffs0 == [0, 1]


def check_d_v2_union_sanity() -> None:
    # Sanity only: the imported V2 per-rotation bound implies vote error <= beta.
    # We empirically confirm the actual min-distance vote error is comfortably below
    # beta on the two witnesses (not a proof; note states this is sanity only).
    rng = random.Random(50620261231)
    for s, g, bound in [
        ("TGTGTGTGCG", "TGTGTGTTTG", 0.20),
        ("CAAAAAAAAAAAAAAAAA", "GGAAAAAAAAAAAAAAAA", 0.20),
    ]:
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
        assert err <= b + 0.10
        assert err < bound


def check_e_scope() -> None:
    # Scope guard: W4 is a certificate obstruction, not a proof that actual vote fails.
    # Actual empirical error on W4 is small (sanity), while V2-beta certificate fails.
    s = "CAAAAAAAAAAAAAAAAA"
    g = "GGAAAAAAAAAAAAAAAA"
    assert beta(g, s) > 0.5
    rng = random.Random(17)
    L = len(s)
    wrong = tie = 0
    N = 3000
    for _ in range(N):
        y = noisy_read(rot(s, rng.randrange(L)), rng)
        v = min_dist_vote(y, s, g)
        if v == "g":
            wrong += 1
        elif v == "tie":
            tie += 1
    err = (wrong + 0.5 * tie) / N
    # Actual vote is still decent here; only the V2 certificate is obstructed.
    assert err < 0.20


def mutate() -> None:
    # Mutation: falsely claim W4 is certified by the V2-beta bound.
    s = "CAAAAAAAAAAAAAAAAA"
    g = "GGAAAAAAAAAAAAAAAA"
    assert beta(g, s) < 0.5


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
        ("A", check_a_constants),
        ("B", check_b_w3),
        ("C", check_c_w4),
        ("D", check_d_v2_union_sanity),
        ("E", check_e_scope),
    ]
    for name, fn in checks:
        fn()
        print(f"[{name}] OK")
    print("OK")


if __name__ == "__main__":
    main()
