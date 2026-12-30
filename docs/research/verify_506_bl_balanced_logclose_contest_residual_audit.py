#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent audit verifier for bl-balanced-logclose-contest-residual-506.md.

Target commit (not on current origin/optimal-noisy tip): 4701699fd
  docs/research/bl-balanced-logclose-contest-residual-506.md
  docs/research/verify_506_bl_balanced_logclose_contest_residual.py

Run:
  python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual_audit.py
Mutation:
  python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual_audit.py --mutate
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
    # Definition as in tournament-bl-logsep-506 / bl-logclose-profile-506.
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


def spread(s: str) -> int:
    c = [s.count(a) for a in ALPH]
    return max(c) - min(c)


def balanced(s: str) -> bool:
    # Note's definition: max_a n_a(w) - min_a n_a(w) <= 1.
    return spread(s) <= 1


def sum_identity(g: str, s: str) -> int:
    L = len(s)
    return L * L - sum(comp(s)[a] * comp(g)[a] for a in ALPH)


def check_constants() -> None:
    assert abs(F - 0.28499448117569165) < 1e-12
    assert LN_INV_F >= 1.255
    assert F < 0.285
    # Strict inequality underlying d_log+d2_log <= tau_star.
    for L in range(2, 5000):
        dl = d_log(L)
        d2 = d2_log(L)
        ts_real = (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255
        # (L-1)/0.115 = 8.69565...*(L-1) < 8.7*L, so d2_log < ln(8.7*L)/1.255.
        assert (L - 1) / 0.115 < 8.7 * L
        assert dl + d2 < ts_real + 1e-12
        assert dl + d2 <= tau_star(L) + 1e-12
        assert tau_star(L) >= ts_real - 1e-12
        assert tau_star(L) < ts_real + 1 + 1e-12
    assert tau_star(64) == 10
    assert tau_star(10 ** 6) == 25


def check_algebraic_certificate() -> None:
    # Proposition 2(a): for e_(2) >= d2_log(L), beta < f + 0.115 < 0.40.
    for L in range(3, 6000):
        d2 = d2_log(L)
        term = (L - 1) * (F ** d2)
        # exact algebraic bound
        assert term <= (L - 1) * math.exp(-math.log((L - 1) / 0.115)) + 1e-12
        assert abs((L - 1) * math.exp(-math.log((L - 1) / 0.115)) - 0.115) < 1e-12
        assert term <= 0.115 + 1e-12
        assert F + term < 0.40
    # SEP* implication: beta < 0.40 and |beta^-beta| <= 0.005 => beta^ < 0.405.
    beta_val = 0.399999
    beta_hat_max = beta_val + 0.005
    assert beta_hat_max < 0.405


def check_profile_sum() -> None:
    rng = random.Random(5061001)
    for L in [5, 7, 8, 12, 16, 20, 31]:
        for _ in range(120):
            s = "".join(rng.choice(ALPH) for _ in range(L))
            g = "".join(rng.choice(ALPH) for _ in range(L))
            e = profile(g, s)
            assert sum(e) == sum_identity(g, s)
    # Balanced same-composition, 4|L.
    rng = random.Random(5061002)
    for L in [4, 8, 12, 16, 20, 40, 100]:
        base = [a for a in ALPH for _ in range(L // 4)]
        s = base[:]
        g = base[:]
        rng.shuffle(s)
        rng.shuffle(g)
        s = "".join(s)
        g = "".join(g)
        assert balanced(s) and balanced(g)
        assert sum_identity(g, s) == 3 * L * L // 4
        assert sum(profile(g, s)) == 3 * L * L // 4


def check_witness_w1() -> None:
    s = "GGATGCATGCAT"
    g = "GAATGCATGCAT"
    L = len(s)
    assert L == 12
    assert is_primitive(s) and is_primitive(g)
    assert not is_rotation(s, g)
    assert ham(s, g) == 1
    e = profile(g, s)
    assert e == [1, 2, 2, 10, 10, 10, 12, 12, 12, 12, 12, 12]
    b = beta(g, s)
    assert 0.44745 < b < 0.44746
    assert b > 0.405  # non-SEP* in the note's residual boundary
    assert e[0] == 1 and e[0] < d_log(L)
    assert e[1] == 2 and e[1] < d2_log(L)
    assert e[0] + e[1] < tau_star(L)
    assert sum(e) == 107
    assert sum_identity(g, s) == 107
    # Count bounds.
    for D in range(0, 13):
        mD = sum(1 for x in e if x <= D)
        assert mD <= b / (F ** D) + 1e-9
        assert b <= mD + (L - mD) * (F ** (D + 1)) + 1e-9
    # R-2 audit fact: W1 is near-balanced (spread 2), not balanced by the note's definition.
    assert spread(s) == 2
    assert spread(g) == 2
    assert not balanced(s)
    assert not balanced(g)


def check_nonsep_sanity() -> None:
    # Sanity only: sampled non-SEP* log-close pairs lie in E_2(L).
    rng = random.Random(5061003)
    found = 0
    for L in [3, 4, 5, 6]:
        all_s = ["".join(p) for p in __import__("itertools").product(ALPH, repeat=L)]
        sample = all_s if len(all_s) <= 4096 else rng.sample(all_s, 2000)
        for s in sample:
            if not is_primitive(s):
                continue
            for g in rng.sample(all_s, min(150, len(all_s))):
                if not is_primitive(g) or is_rotation(g, s):
                    continue
                e = profile(g, s)
                b = sum(F ** x for x in e)
                if b > 0.40:
                    found += 1
                    assert e[0] < d_log(L)
                    assert e[1] < d2_log(L)
                    assert e[0] + e[1] < tau_star(L)
    for L in [12, 16, 20, 24, 32]:
        for _ in range(2000):
            s = "".join(rng.choice(ALPH) for _ in range(L))
            if not is_primitive(s):
                continue
            pos = rng.randrange(L)
            g = s[:pos] + rng.choice([c for c in ALPH if c != s[pos]]) + s[pos + 1:]
            if not is_primitive(g) or is_rotation(g, s):
                continue
            e = profile(g, s)
            b = sum(F ** x for x in e)
            if b > 0.40:
                found += 1
                assert e[0] < d_log(L)
                assert e[1] < d2_log(L)
                assert e[0] + e[1] < tau_star(L)
    assert found >= 1


MUTATIONS = (
    "certificate_direction",
    "profile_sum",
    "witness_beta",
    "witness_balance_claim",
    "tau_star_slack",
)


def mutate(which: str) -> None:
    if which == "certificate_direction":
        # Wrong: declare W1 SEP*-certified.
        assert beta("GAATGCATGCAT", "GGATGCATGCAT") <= 0.405
    elif which == "profile_sum":
        s = "GGATGCATGCAT"
        g = "GAATGCATGCAT"
        assert sum(profile(g, s)) == sum_identity(g, s) + 1
    elif which == "witness_beta":
        # Wrong: move threshold above actual beta.
        assert beta("GAATGCATGCAT", "GGATGCATGCAT") > 0.50
    elif which == "witness_balance_claim":
        # Wrong: W1 would be balanced-composition by the note's definition.
        assert balanced("GGATGCATGCAT") and balanced("GAATGCATGCAT")
    elif which == "tau_star_slack":
        # Wrong: pretend d_log+d2_log can exceed tau_star by 0.05.
        bad = False
        for L in range(2, 5000):
            if d_log(L) + d2_log(L) > tau_star(L) + 0.05:
                bad = True
                break
        assert bad
    else:
        raise AssertionError(f"unknown mutation {which}")


def main() -> None:
    if "--mutate" in sys.argv:
        which = sys.argv[sys.argv.index("--mutate") + 1] if sys.argv.index("--mutate") + 1 < len(sys.argv) else "certificate_direction"
        try:
            mutate(which)
        except AssertionError:
            print("MUTATION FAIL")
            sys.exit(1)
        print("MUTATION UNEXPECTEDLY PASSED")
        sys.exit(0)

    check_constants()
    check_algebraic_certificate()
    check_profile_sum()
    check_witness_w1()
    check_nonsep_sanity()
    print("OK")


if __name__ == "__main__":
    main()
