#!/usr/bin/env python3
"""Finite verifier for docs/research/two-multirun-highp3-506.md.

Checks a concrete J=3 TWO high-period/multi-run boundary case (M2, eps=1/20):
winding-invariant weight algebra, D_v != 0, lcm obstruction (no common multiple
L' <= L for all run periods), and nonzero phase fluctuation for the certified
weight at every admissible L' <= L.

Stdlib only.  Run with: python3 -I docs/research/verify_506_two_multirun_highp3.py
"""
from __future__ import annotations

import argparse
import math
import random
import sys
from collections import Counter
from typing import Dict, List, Tuple

ALPH = "ACGT"
Q0 = 1 / 60
K = 19 / 20
KQ = K - Q0  # 14/15

# Concrete boundary case.
L = 60
P1 = "AACAC"      # period 5, counts A:3,C:2
P2 = "AAGGAAG"    # period 7, counts A:4,G:3
P3 = "CCTTCCTTCCT"  # period 11, counts C:6,T:5
PERIODS = [len(P1), len(P2), len(P3)]
CLASSES = [P1, P2, P3]
K1, K2, K3 = 24, 17, 5
R1 = "TGTAGCACTCGAT"   # len 13, fixed
R2 = "GATCGTAGCTG"     # len 11, fixed
R3 = "TAGCTAGCTAGC"   # len 12, fixed
# Winding-invariant weight v=(v0,vA,vC,vG,vT) with A_{v,j}=0 for all j.
V0 = 0
V = {"A": 30, "C": -45, "G": -40, "T": 54}


def is_primitive(s: str) -> bool:
    return (s + s).find(s, 1) == len(s)


def lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def lcm_many(xs: List[int]) -> int:
    r = 1
    for x in xs:
        r = lcm(r, x)
    return r


def build_S() -> str:
    return P1 * K1 + R1 + P2 * K2 + R2 + P3 * K3 + R3


def counts(s: str) -> Dict[str, int]:
    c = Counter(s)
    return {b: c.get(b, 0) for b in ALPH}


def A_vj(v0: int, v: Dict[str, int], P: str) -> int:
    c = counts(P)
    return v0 * len(P) + sum(v[b] * c[b] for b in ALPH)


def D_v(v0: int, v: Dict[str, int], S: str) -> int:
    c = counts(S)
    return v0 * len(S) + sum(v[b] * c[b] for b in ALPH)


def phase_fluctuation(v: Dict[str, int], P: str, Lp: int) -> float:
    p = len(P)
    mean = sum(v[b] * P.count(b) for b in ALPH) / p
    worst = 0.0
    for r in range(p):
        s = sum(v[P[(r + i) % p]] for i in range(Lp)) / Lp
        worst = max(worst, abs(s - mean))
    return worst


def mean_identity(v0: int, v: Dict[str, int], S: str) -> float:
    # exact mean of Z_v over uniform start and exact 5% symmetric noise
    h = len(S)
    c = counts(S)
    return Q0 * sum(v[b] for b in ALPH) + KQ * sum(v[b] * c[b] for b in ALPH) / h


def mean_identity_rhs(v0: int, v: Dict[str, int], S: str, D: int) -> float:
    h = len(S)
    return Q0 * sum(v[b] for b in ALPH) + KQ * (D - v0 * h) / h


def check_A_structure(mutate: bool) -> None:
    S = build_S()
    h = len(S)
    assert h == 330
    assert L == 60
    assert h >= L >= 2
    assert is_primitive(S)
    assert is_primitive(P1) and is_primitive(P2) and is_primitive(P3)
    assert PERIODS == [5, 7, 11]
    assert lcm_many(PERIODS) == 385
    # multi-run J=3 and all alphabet letters used by some run word
    run_letters = set(P1) | set(P2) | set(P3)
    assert run_letters == set(ALPH)
    # no absent letter in S (all occur)
    s_counts = counts(S)
    assert all(s_counts[b] > 0 for b in ALPH)
    # high-period / no common multiple <= L
    assert 385 > L
    assert not any(all(Lp % p == 0 for p in PERIODS) for Lp in range(1, L + 1))
    # dominance proxy: residual small relative to run mass (R4 failure plausible)
    run_mass = len(P1) * K1 + len(P2) * K2 + len(P3) * K3
    residual = h - run_mass
    assert run_mass == 294 and residual == 36
    assert residual < h / 4
    if mutate:
        # pretend a common multiple exists
        assert any(all(35 % p == 0 for p in PERIODS) for p in [35])


def check_B_winding_invariant(mutate: bool) -> None:
    S = build_S()
    for P in CLASSES:
        assert A_vj(V0, V, P) == 0
    D = D_v(V0, V, S)
    assert D != 0
    # explicit D_v
    c = counts(S)
    expected = V0 * len(S) + sum(V[b] * c[b] for b in ALPH)
    assert D == expected
    # mean identity
    lhs = mean_identity(V0, V, S)
    rhs = mean_identity_rhs(V0, V, S, D)
    assert abs(lhs - rhs) < 1e-12
    # nontrivial on every class (not constant g)
    for P in CLASSES:
        vals = {V[P[i % len(P)]] for i in range(len(P))}
        assert len(vals) > 1
    if mutate:
        bad = dict(V)
        bad["A"] += 1
        assert A_vj(V0, bad, P1) == 0


def check_C_lcm_obstruction(mutate: bool) -> None:
    # For every admissible L' <= L, some period does not divide L'.
    for Lp in range(1, L + 1):
        bad = [p for p in PERIODS if Lp % p != 0]
        assert bad
        # and for this concrete winding-invariant weight, at least one
        # non-dividing class has nonzero phase fluctuation.
        flucs = [(p, phase_fluctuation(V, P, Lp)) for P, p in zip(CLASSES, PERIODS) if Lp % p != 0]
        assert flucs
        assert any(f > 1e-9 for _, f in flucs)
    # boundary witness: L'=55 divides 5 and 11 but not 7
    assert 55 % 5 == 0 and 55 % 11 == 0 and 55 % 7 != 0
    assert phase_fluctuation(V, P1, 55) == 0.0
    assert phase_fluctuation(V, P3, 55) == 0.0
    assert phase_fluctuation(V, P2, 55) > 0.7
    # L'=35 divides 5 and 7 but not 11
    assert 35 % 5 == 0 and 35 % 7 == 0 and 35 % 11 != 0
    assert phase_fluctuation(V, P3, 35) > 3.0
    if mutate:
        assert phase_fluctuation(V, P2, 55) == 0.0


def check_D_no_common_multiple(mutate: bool) -> None:
    Lcm = lcm_many(PERIODS)
    assert Lcm == 385
    # no L'<=L is common multiple
    admissible = [Lp for Lp in range(1, L + 1) if all(Lp % p == 0 for p in PERIODS)]
    assert admissible == []
    # but each period individually has multiples <=L
    for p in PERIODS:
        assert any(Lp % p == 0 for Lp in range(1, L + 1))
    if mutate:
        assert admissible == [35]


def check_L_links() -> None:
    import os
    root = os.path.join(os.path.dirname(__file__))
    for name in [
        "two-multirun-highp3-506.md",
        "two-meter-506.md",
        "two-multirun-meter-cert-506.md",
        "two-weighted-multirun-meter-candidate-506.md",
        "xreprm-remaining-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_two_multirun_highp3.py",
    ]:
        assert os.path.exists(os.path.join(root, name)), name


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    checks = [
        ("A_structure", check_A_structure),
        ("B_winding_invariant", check_B_winding_invariant),
        ("C_lcm_obstruction", check_C_lcm_obstruction),
        ("D_no_common_multiple", check_D_no_common_multiple),
    ]
    for name, fn in checks:
        fn(args.mutate)
        print(f"OK {name}")
    check_L_links()
    print("OK L_links")
    print("ALL OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
