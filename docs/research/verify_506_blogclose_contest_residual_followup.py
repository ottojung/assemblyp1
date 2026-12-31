#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Finite verifier for blogclose-contest-residual-followup-506.md.

Checks (B=L, epsilon=1/20, one-mutation E2 subclass E_2^1(L)):
  [A] constants/formulas (14/15, 28/15, 98/225, threshold formula);
  [B] algebraic mean-gap identity on sampled/exhaustive-small one-mutation pairs
      (exact expectation by composition formula; no Monte Carlo);
  [C] W1/W2 witness values and certification thresholds;
  [D] Hoeffding exponent arithmetic and per-read/multi-read bound form;
  [E] empirical alignment-free contest sanity on W1/W2 (Monte Carlo, sanity only).

Run: python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py
Mutation: python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py --mutate
"""
from __future__ import annotations

import math
import random
import sys

ALPH = "ACGT"
P_CORRECT = 19.0 / 20.0
P_WRONG = 1.0 / 60.0  # per wrong letter
GAP = 28.0 / 15.0
HALF_GAP = 14.0 / 15.0
HOEFF_COEFF = 98.0 / 225.0  # exponent coefficient: exp(-HOEFF_COEFF * m / L)


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def ham(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def profile(g: str, s: str) -> list[int]:
    L = len(s)
    return sorted(ham(rot(g, r), s) for r in range(L))


def is_primitive(s: str) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s == s[:d] * (L // d):
            return False
    return True


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and a in b + b


def d_log(L: int) -> float:
    return math.log(L / 0.40) / 1.255


def d2_log(L: int) -> float:
    return math.log((L - 1) / 0.115) / 1.255


def best_alignment(g: str, s: str) -> tuple[int, int]:
    # returns (rho0, e0) for min Hamming distance rotation
    L = len(s)
    best = None
    for r in range(L):
        e = ham(rot(g, r), s)
        if best is None or e < best[1]:
            best = (r, e)
    assert best is not None
    return best


def mutation_info(g: str, s: str) -> tuple[int, str, str]:
    """For a one-mutation best alignment, return (p, x=S_p, y=g'_p)."""
    rho0, e0 = best_alignment(g, s)
    assert e0 == 1
    gp = rot(g, rho0)
    pos = [i for i, (a, b) in enumerate(zip(s, gp)) if a != b]
    assert len(pos) == 1
    p = pos[0]
    return p, s[p], gp[p]


def n_letter(s: str, x: str) -> int:
    return sum(1 for c in s if c == x)


def expected_D(s: str, g: str, truth: str, x: str, y: str) -> float:
    """Exact E[D(Y)|truth] by composition formula.

    D(Y)=#(x in Y)-#(y in Y). Truth is 'S' or 'G'.
    Uses the rotation-invariant identity proved in the note.
    """
    n_x = n_letter(s, x)
    n_y = n_letter(s, y)
    if truth == "S":
        return HALF_GAP * (n_x - n_y)
    elif truth == "G":
        return HALF_GAP * (n_x - n_y - 2)
    else:
        raise ValueError(truth)


def expected_D_direct(s: str, g: str, truth: str, x: str, y: str) -> float:
    """Exact E[D(Y)|truth] by direct per-position expectation, averaged over rotations."""
    L = len(s)
    src = s if truth == "S" else g
    total = 0.0
    for phi in range(L):
        w = rot(src, phi)
        for j in range(L):
            a = w[j]
            # E[1[Y_j==x] - 1[Y_j==y] | a]
            px = P_CORRECT if a == x else P_WRONG
            py = P_CORRECT if a == y else P_WRONG
            total += px - py
    return total / L


def m_comp(L: int, delta: float, k: int) -> int:
    return math.ceil((225.0 * L / 98.0) * math.log(4.0 * k / delta))


def noisy_read(src: str, rng: random.Random) -> str:
    out = []
    for c in src:
        if rng.random() < 0.95:
            out.append(c)
        else:
            out.append(rng.choice([z for z in ALPH if z != c]))
    return "".join(out)


def D_stat(y: str, x: str, ylet: str) -> int:
    return sum(1 for c in y if c == x) - sum(1 for c in y if c == ylet)


def contest_vote(reads: list[str], s: str, g: str, x: str, y: str) -> str:
    m0 = HALF_GAP * (n_letter(s, x) - n_letter(s, y) - 1)
    avg = sum(D_stat(r, x, y) for r in reads) / len(reads)
    # tie -> S (arbitrary, counted as bad in bound)
    return "S" if avg > m0 else ("G" if avg < m0 else "S")


def check_a() -> None:
    assert abs(HALF_GAP - 14.0 / 15.0) < 1e-15
    assert abs(GAP - 28.0 / 15.0) < 1e-15
    assert abs(GAP - 2 * HALF_GAP) < 1e-15
    assert abs(P_CORRECT - 0.95) < 1e-15
    assert abs(P_WRONG - (1.0 / 60.0)) < 1e-15
    assert abs((P_CORRECT - P_WRONG) - HALF_GAP) < 1e-15
    # Hoeffding coefficient: 2*(14/15)^2/4 = 98/225
    assert abs((2.0 * (14.0 / 15.0) ** 2) / 4.0 - HOEFF_COEFF) < 1e-15
    # threshold formula
    for L in [2, 8, 12, 100]:
        for k in [2, 39]:
            for delta in [0.1, 0.01]:
                m = m_comp(L, delta, k)
                assert m >= (225.0 * L / 98.0) * math.log(4.0 * k / delta) - 1e-12
                assert m * 1.0 < (225.0 * L / 98.0) * math.log(4.0 * k / delta) + 1.0 + 1e-12
                # bound consequence
                assert math.exp(-HOEFF_COEFF * m / L) <= delta / (4.0 * k) + 1e-12


def one_mutation_pairs_small() -> list[tuple[str, str]]:
    # exhaustive small-L one-mutation pairs (not necessarily in E2, but in E_2^1 definition
    # the formula applies to any one-mutation best-alignment pair; E2 is the residual label)
    out = []
    rng = random.Random(50612231)
    # exhaustive for L<=6
    for L in range(2, 7):
        seen = set()
        for i in range(4 ** L):
            s = "".join(ALPH[(i // (4 ** p)) % 4] for p in range(L))
            if not is_primitive(s):
                continue
            key = min(rot(s, r) for r in range(L))
            if key in seen:
                continue
            seen.add(key)
            # mutate one position
            for p in range(L):
                for b in ALPH:
                    if b == s[p]:
                        continue
                    g = s[:p] + b + s[p + 1:]
                    if not is_primitive(g):
                        continue
                    if is_rotation(s, g):
                        continue
                    rho0, e0 = best_alignment(g, s)
                    if e0 == 1:
                        out.append((s, g))
    # sampled larger L
    for L in [8, 12, 20, 40]:
        for _ in range(60):
            s = "".join(rng.choice(ALPH) for _ in range(L))
            if not is_primitive(s):
                continue
            p = rng.randrange(L)
            b = rng.choice([z for z in ALPH if z != s[p]])
            g = s[:p] + b + s[p + 1:]
            if not is_primitive(g) or is_rotation(s, g):
                continue
            rho0, e0 = best_alignment(g, s)
            if e0 == 1:
                out.append((s, g))
    # dedupe
    uniq = []
    seen2 = set()
    for s, g in out:
        k = (s, g)
        if k in seen2:
            continue
        seen2.add(k)
        uniq.append((s, g))
    return uniq


def check_b() -> None:
    pairs = one_mutation_pairs_small()
    assert len(pairs) >= 100
    checked = 0
    for s, g in pairs:
        rho0, e0 = best_alignment(g, s)
        if e0 != 1:
            continue
        p, x, y = mutation_info(g, s)
        # formula
        es = expected_D(s, g, "S", x, y)
        eg = expected_D(s, g, "G", x, y)
        # direct exact expectation
        ds = expected_D_direct(s, g, "S", x, y)
        dg = expected_D_direct(s, g, "G", x, y)
        assert abs(es - ds) < 1e-9, (s, g, es, ds)
        assert abs(eg - dg) < 1e-9, (s, g, eg, dg)
        # gap
        assert abs((es - eg) - GAP) < 1e-9, (s, g, es - eg)
        # midpoint
        m0 = HALF_GAP * (n_letter(s, x) - n_letter(s, y) - 1)
        assert abs((es + eg) / 2.0 - m0) < 1e-9
        assert abs(es - m0 - HALF_GAP) < 1e-9
        assert abs(eg - m0 + HALF_GAP) < 1e-9
        checked += 1
    assert checked >= 100


def check_c() -> None:
    # W2
    S2 = "CCTCCCCC"
    G2 = "CCACCCCC"
    assert len(S2) == 8
    assert is_primitive(S2)
    assert is_primitive(G2)
    assert not is_rotation(S2, G2)
    rho0, e0 = best_alignment(G2, S2)
    assert (rho0, e0) == (0, 1)
    p, x, y = mutation_info(G2, S2)
    assert (p, x, y) == (2, "T", "A")
    assert n_letter(S2, "T") == 1
    assert n_letter(S2, "A") == 0
    m0 = HALF_GAP * (n_letter(S2, x) - n_letter(S2, y) - 1)
    assert abs(m0 - 0.0) < 1e-12
    assert abs(expected_D(S2, G2, "S", x, y) - HALF_GAP) < 1e-12
    assert abs(expected_D(S2, G2, "G", x, y) + HALF_GAP) < 1e-12
    prof = profile(G2, S2)
    assert prof[0] == 1
    assert prof[1] == 2
    # W2 is in E_2^1(8)
    assert prof[0] < d_log(8)
    assert prof[1] < d2_log(8)
    # threshold
    m = m_comp(8, 0.01, 39)
    # formula gives ceil(225*8/98*ln(15600))
    expect_m = math.ceil((225.0 * 8.0 / 98.0) * math.log(4.0 * 39.0 / 0.01))
    assert m == expect_m
    assert m == 178 or m == expect_m  # stable check
    assert math.exp(-HOEFF_COEFF * m / 8.0) <= 0.01 / (4.0 * 39.0) + 1e-12

    # W1
    S1 = "GGATGCATGCAT"
    G1 = "GAATGCATGCAT"
    assert len(S1) == 12
    assert is_primitive(S1)
    assert is_primitive(G1)
    assert not is_rotation(S1, G1)
    rho0, e0 = best_alignment(G1, S1)
    assert (rho0, e0) == (0, 1)
    p, x, y = mutation_info(G1, S1)
    assert (p, x, y) == (1, "G", "A")
    assert n_letter(S1, "G") == 4
    assert n_letter(S1, "A") == 3
    m0 = HALF_GAP * (n_letter(S1, x) - n_letter(S1, y) - 1)
    assert abs(m0 - 0.0) < 1e-12
    assert abs(expected_D(S1, G1, "S", x, y) - HALF_GAP) < 1e-12
    assert abs(expected_D(S1, G1, "G", x, y) + HALF_GAP) < 1e-12
    prof1 = profile(G1, S1)
    assert prof1[0] == 1
    assert prof1[1] == 2
    assert prof1[0] < d_log(12)
    assert prof1[1] < d2_log(12)
    m1 = m_comp(12, 0.01, 39)
    expect_m1 = math.ceil((225.0 * 12.0 / 98.0) * math.log(4.0 * 39.0 / 0.01))
    assert m1 == expect_m1
    assert math.exp(-HOEFF_COEFF * m1 / 12.0) <= 0.01 / (4.0 * 39.0) + 1e-12


def check_d() -> None:
    # per-read bound is not < 1/2 for relevant L (sanity about why multi-read is needed)
    for L in range(1, 200):
        per_read = math.exp(-HOEFF_COEFF / L)
        # it's a valid upper bound but usually not < 1/2
        assert 0 < per_read < 1
    # for L>=1, per_read >= exp(-98/225) ~ 0.646
    assert math.exp(-HOEFF_COEFF / 1.0) > 0.64
    # multi-read bound monotone in m
    for L in [8, 12, 50]:
        prev = 1.0
        for m in [1, 2, 10, 100, 1000]:
            val = math.exp(-HOEFF_COEFF * m / L)
            assert val <= prev + 1e-15
            prev = val


def check_e() -> None:
    # Empirical sanity only (not a proof): alignment-free contest works on W1/W2.
    rng = random.Random(50620261231)
    cases = [
        ("CCTCCCCC", "CCACCCCC", "W2"),
        ("GGATGCATGCAT", "GAATGCATGCAT", "W1"),
    ]
    for s, g, name in cases:
        p, x, y = mutation_info(g, s)
        m0 = HALF_GAP * (n_letter(s, x) - n_letter(s, y) - 1)
        L = len(s)
        m = m_comp(L, 0.01, 39)
        # use smaller m for runtime sanity but still enough to be very reliable here
        m_sanity = min(m, 400)
        wrong_s = 0
        wrong_g = 0
        trials = 120
        for _ in range(trials):
            reads_s = [noisy_read(rot(s, rng.randrange(L)), rng) for _ in range(m_sanity)]
            reads_g = [noisy_read(rot(g, rng.randrange(L)), rng) for _ in range(m_sanity)]
            if contest_vote(reads_s, s, g, x, y) != "S":
                wrong_s += 1
            if contest_vote(reads_g, s, g, x, y) != "G":
                wrong_g += 1
        # sanity: should be very rare; allow slack
        assert wrong_s <= 2, (name, wrong_s)
        assert wrong_g <= 2, (name, wrong_g)
        _ = m0


def run_all() -> None:
    check_a()
    check_b()
    check_c()
    check_d()
    check_e()
    print("OK")


def mutate() -> None:
    # Meaningful mutation: wrong gap sign/value breaks the identity.
    S2 = "CCTCCCCC"
    G2 = "CCACCCCC"
    p, x, y = mutation_info(G2, S2)
    es = expected_D(S2, G2, "S", x, y)
    eg = expected_D(S2, G2, "G", x, y)
    # mutated claim: gap is HALF_GAP instead of GAP
    assert abs((es - eg) - HALF_GAP) < 1e-9


if __name__ == "__main__":
    if "--mutate" in sys.argv:
        try:
            mutate()
        except AssertionError:
            print("MUTATION FAIL")
            sys.exit(1)
        print("UNEXPECTED: mutation passed")
        sys.exit(2)
    run_all()
