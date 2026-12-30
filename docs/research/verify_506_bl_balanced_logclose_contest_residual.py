#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Finite verifier for bl-balanced-logclose-contest-residual-506.md.

Checks (B=L, epsilon=1/20, same-length rivals):
  [A] constants f, ln(1/f), d_log, d2_log, tau_* formulas;
  [B] profile-sum identity sum_rho e_rho = L^2 - sum_a n_a(S)n_a(g);
  [C] balanced-composition sum is 3L^2/4 when 4|L and same composition;
  [D] SEP* certificate on the explicit subclass e_(2) >= d2_log(L):
      beta <= f + (L-1)*f^{d2_log(L)} < 0.40;
  [E] explicit balanced log-close witness is primitive, non-rotation,
      log-close, non-SEP* (beta>0.405), and satisfies obstruction (i)-(iv);
  [F] exhaustive/sampled search: every non-SEP* log-close pair found has
      e_(1)<d_log, e_(2)<d2_log, e_(1)+e_(2)<tau_* (sanity, not proof).

Run: python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual.py
Mutation: python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual.py --mutate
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


def comp(s: str) -> dict[str, int]:
    return {c: s.count(c) for c in ALPH}


def balanced(s: str) -> bool:
    c = [s.count(a) for a in ALPH]
    return max(c) - min(c) <= 1


def sum_identity(g: str, s: str) -> int:
    L = len(s)
    return L * L - sum(comp(s)[a] * comp(g)[a] for a in ALPH)


def check_a() -> None:
    assert abs(F - 0.28499448117569165) < 1e-12
    assert LN_INV_F >= 1.255
    # d_log / d2_log / tau_star sanity
    for L in [2, 3, 5, 12, 64, 1000, 10**6]:
        assert d_log(L) == math.log(L / 0.40) / 1.255
        assert d2_log(L) == math.log((L - 1) / 0.115) / 1.255
        ts = tau_star(L)
        assert ts >= (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255
        assert ts < (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255 + 1
    # Lemma S algebraic chain used in (D)
    for L in range(2, 500):
        assert d_log(L) + d2_log(L) <= tau_star(L) + 0.05  # slack; exact in ints
    # sharp numeric points
    assert tau_star(64) == 10
    assert tau_star(10**6) == 25


def check_b() -> None:
    rng = random.Random(5061)
    for L in [5, 7, 8, 12, 16, 20]:
        for _ in range(200):
            s = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            e = profile(g, s)
            assert sum(e) == sum_identity(g, s)
    # exhaustive small
    for s in ["ACGT", "AACG", "AAACGT", "AAGCTT", "GGATGCATGCAT"]:
        for g in ["ACGT", "AACG", "AAACGT", "AAGCTT", "GAATGCATGCAT"]:
            if len(s) == len(g):
                assert sum(profile(g, s)) == sum_identity(g, s)


def check_c() -> None:
    rng = random.Random(5062)
    for L in [4, 8, 12, 16, 20, 40, 100]:
        base = []
        for a in ALPH:
            base.extend([a] * (L // 4))
        # pad if not divisible
        while len(base) < L:
            base.append(ALPH[len(base) % 4])
        rng.shuffle(base)
        s = "".join(base)
        rng.shuffle(base)
        g = "".join(base)
        if L % 4 == 0:
            assert balanced(s) and balanced(g)
            assert sum(comp(s)[a] * comp(g)[a] for a in ALPH) == 4 * (L // 4) * (L // 4)
            assert sum_identity(g, s) == 3 * L * L // 4
            assert sum(profile(g, s)) == 3 * L * L // 4
    # balanced same-composition but different arrangement
    s = "AACCGGTT"  # L=8 balanced
    g = "AAGGCCTT"  # same composition
    assert sum(profile(g, s)) == sum_identity(g, s) == 3 * 8 * 8 // 4


def check_d() -> None:
    # direct contrapositive / SEP* certificate:
    # if e_(2) >= d2_log(L) then beta <= f^{e_(1)} + (L-1)*f^{d2_log(L)} < f + 0.115 < 0.40
    # since ln(1/f) >= 1.255, (L-1)*f^{d2_log(L)} <= (L-1)*exp(-ln((L-1)/0.115)) = 0.115.
    for L in range(3, 5000):
        d2 = d2_log(L)
        term = (L - 1) * (F ** d2)
        # algebraic upper bound from ln(1/f) >= 1.255
        assert term <= 0.115 + 1e-12
        bound = F + term
        assert bound < F + 0.115 + 1e-12
        assert bound < 0.40
    # explicit: for non-rotation pair, e_(1)>=1
    assert F < 0.285


def check_e() -> None:
    # Explicit B=L log-close witness (near-balanced composition, spread 2).
    s = "GGATGCATGCAT"
    g = "GAATGCATGCAT"
    L = len(s)
    assert L == 12
    assert is_primitive(s)
    assert is_primitive(g)
    assert not is_rotation(s, g)
    # near-balanced composition (max-min count <= 2)
    cs, cg = [s.count(a) for a in ALPH], [g.count(a) for a in ALPH]
    assert max(cs) - min(cs) <= 2
    assert max(cg) - min(cg) <= 2
    assert ham(s, g) == 1
    e = profile(g, s)
    assert e[0] == 1
    assert e[1] == 2
    assert e == [1, 2, 2, 10, 10, 10, 12, 12, 12, 12, 12, 12]
    b = beta(g, s)
    assert b > 0.405
    assert b > 0.447
    assert b < 0.46
    # log-close
    assert e[0] < d_log(L)
    # obstruction conditions (Lemma S / profile note)
    assert e[1] < d2_log(L)
    assert e[0] + e[1] < tau_star(L)
    # profile sum / composition identity
    assert sum(e) == sum_identity(g, s)
    assert sum(e) == 107
    # for this near-balanced composition the mean of the remaining L-2 alignments is large
    rest = e[2:]
    mean_rest = sum(rest) / len(rest)
    assert mean_rest == sum(rest) / 10
    assert mean_rest > 10.0
    # count bounds (4)
    for D in range(0, 13):
        mD = sum(1 for x in e if x <= D)
        assert mD <= b / (F ** D) + 1e-9
        upper = mD + (L - mD) * (F ** (D + 1))
        assert b <= upper + 1e-9
    # cheap contest does not certify: SEP* would need beta^ <= 0.405
    # but actual beta is > 0.447
    assert b > 0.405


def check_f() -> None:
    rng = random.Random(5063)
    # exhaustive small L
    for L in [3, 4, 5, 6]:
        # enumerate all strings (small)
        all_s = ["".join(p) for p in __import__("itertools").product(ALPH, repeat=L)]
        # sample to keep fast
        sample = all_s if len(all_s) <= 4096 else rng.sample(all_s, 2000)
        for s in sample:
            if not is_primitive(s):
                continue
            for g in rng.sample(all_s, min(200, len(all_s))):
                if not is_primitive(g) or is_rotation(g, s):
                    continue
                e = profile(g, s)
                b = sum(F ** x for x in e)
                if b > 0.40:
                    assert e[0] < d_log(L)
                    assert e[1] < d2_log(L)
                    assert e[0] + e[1] < tau_star(L)
    # seeded larger L
    for L in [12, 16, 20, 24, 32]:
        for _ in range(3000):
            s = "".join(rng.choice(ALPH) for _ in range(L))
            if not is_primitive(s):
                continue
            # make a close mutant
            pos = rng.randrange(L)
            g = s[:pos] + rng.choice([c for c in ALPH if c != s[pos]]) + s[pos + 1:]
            if not is_primitive(g) or is_rotation(g, s):
                continue
            e = profile(g, s)
            b = sum(F ** x for x in e)
            if b > 0.40:
                assert e[0] < d_log(L)
                assert e[1] < d2_log(L)
                assert e[0] + e[1] < tau_star(L)


def mutate() -> None:
    # break the e_(2) certificate threshold
    s = "GGATGCATGCAT"
    g = "GAATGCATGCAT"
    b = beta(g, s)
    # wrong claim: SEP* certifies this pair
    assert b <= 0.405


def main() -> None:
    if "--mutate" in sys.argv:
        try:
            mutate()
        except AssertionError:
            print("MUTATION FAIL")
            sys.exit(1)
        print("MUTATION UNEXPECTEDLY PASSED")
        sys.exit(0)

    check_a()
    check_b()
    check_c()
    check_d()
    check_e()
    check_f()
    print("OK")


if __name__ == "__main__":
    main()
