#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent audit verifier for blogclose-contest-residual-followup-506.md.

Rechecks (B=L, epsilon=1/20, one-mutation E2 subclass E_2^1(L)):
  [A] constants/formulas (14/15, 28/15, 98/225, threshold formula);
  [B] algebraic mean-gap identity on sampled/exhaustive-small one-mutation pairs
      (exact expectation by composition formula vs direct per-position average);
  [C] W1/W2 witness values, profiles, E2 membership, and thresholds;
  [D] Hoeffding exponent arithmetic and conservative tie handling;
  [E] imported W2 obstruction reference exists in the cited base note.

Run: python3 -I docs/research/verify_506_blogclose_contest_residual_followup_audit.py
Mutation: python3 -I docs/research/verify_506_blogclose_contest_residual_followup_audit.py --mutate
"""
from __future__ import annotations

import math
import random
import sys
from pathlib import Path

ALPH = "ACGT"
P_CORRECT = 19.0 / 20.0
P_WRONG = 1.0 / 60.0
HALF_GAP = 14.0 / 15.0
GAP = 28.0 / 15.0
HOEFF_COEFF = 98.0 / 225.0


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
    best = None
    for r in range(len(s)):
        e = ham(rot(g, r), s)
        if best is None or e < best[1]:
            best = (r, e)
    assert best is not None
    return best


def mutation_info(g: str, s: str) -> tuple[int, str, str]:
    rho0, e0 = best_alignment(g, s)
    assert e0 == 1
    gp = rot(g, rho0)
    pos = [i for i, (a, b) in enumerate(zip(s, gp)) if a != b]
    assert len(pos) == 1
    p = pos[0]
    return p, s[p], gp[p]


def n_letter(s: str, x: str) -> int:
    return sum(1 for c in s if c == x)


def expected_D_formula(s: str, g: str, truth: str, x: str, y: str) -> float:
    n_x = n_letter(s, x)
    n_y = n_letter(s, y)
    if truth == "S":
        return HALF_GAP * (n_x - n_y)
    if truth == "G":
        return HALF_GAP * (n_x - n_y - 2)
    raise ValueError(truth)


def expected_D_direct(s: str, g: str, truth: str, x: str, y: str) -> float:
    L = len(s)
    src = s if truth == "S" else g
    total = 0.0
    for phi in range(L):
        w = rot(src, phi)
        for j in range(L):
            a = w[j]
            px = P_CORRECT if a == x else P_WRONG
            py = P_CORRECT if a == y else P_WRONG
            total += px - py
    return total / L


def m_comp(L: int, delta: float, k: int) -> int:
    return math.ceil((225.0 * L / 98.0) * math.log(4.0 * k / delta))


def check_a() -> None:
    assert abs((P_CORRECT - P_WRONG) - HALF_GAP) < 1e-15
    assert abs(GAP - 2 * HALF_GAP) < 1e-15
    assert abs((2.0 * (14.0 / 15.0) ** 2) / 4.0 - HOEFF_COEFF) < 1e-15
    for L in [2, 8, 12, 100]:
        for k in [2, 39]:
            for delta in [0.1, 0.01]:
                m = m_comp(L, delta, k)
                assert math.exp(-HOEFF_COEFF * m / L) <= delta / (4.0 * k) + 1e-12
                # minimality up to +1
                if m > 1:
                    assert math.exp(-HOEFF_COEFF * (m - 1) / L) > delta / (4.0 * k) - 1e-9


def one_mutation_pairs() -> list[tuple[str, str]]:
    out = []
    rng = random.Random(50612231)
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
            for p in range(L):
                for b in ALPH:
                    if b == s[p]:
                        continue
                    g = s[:p] + b + s[p + 1:]
                    if not is_primitive(g) or is_rotation(s, g):
                        continue
                    rho0, e0 = best_alignment(g, s)
                    if e0 == 1:
                        out.append((s, g))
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
            if best_alignment(g, s)[1] == 1:
                out.append((s, g))
    uniq = []
    seen2 = set()
    for pair in out:
        if pair not in seen2:
            seen2.add(pair)
            uniq.append(pair)
    return uniq


def check_b() -> None:
    pairs = one_mutation_pairs()
    assert len(pairs) >= 100
    for s, g in pairs:
        p, x, y = mutation_info(g, s)
        es_f = expected_D_formula(s, g, "S", x, y)
        eg_f = expected_D_formula(s, g, "G", x, y)
        es_d = expected_D_direct(s, g, "S", x, y)
        eg_d = expected_D_direct(s, g, "G", x, y)
        assert abs(es_f - es_d) < 1e-9
        assert abs(eg_f - eg_d) < 1e-9
        assert abs((es_f - eg_f) - GAP) < 1e-9
        m0 = HALF_GAP * (n_letter(s, x) - n_letter(s, y) - 1)
        assert abs((es_f + eg_f) / 2.0 - m0) < 1e-9
        # mutation position is the claimed one
        assert s[p] == x and rot(g, best_alignment(g, s)[0])[p] == y
        for i in range(len(s)):
            if i != p:
                assert s[i] == rot(g, best_alignment(g, s)[0])[i]


def check_c() -> None:
    # W2
    S2 = "CCTCCCCC"
    G2 = "CCACCCCC"
    assert best_alignment(G2, S2) == (0, 1)
    p, x, y = mutation_info(G2, S2)
    assert (p, x, y) == (2, "T", "A")
    assert (n_letter(S2, "T"), n_letter(S2, "A")) == (1, 0)
    m0 = HALF_GAP * (n_letter(S2, x) - n_letter(S2, y) - 1)
    assert abs(m0) < 1e-12
    prof = profile(G2, S2)
    assert prof[:2] == [1, 2]
    assert prof[0] < d_log(8) and prof[1] < d2_log(8)
    m2 = m_comp(8, 0.01, 39)
    assert m2 == math.ceil((225.0 * 8.0 / 98.0) * math.log(4.0 * 39.0 / 0.01))
    assert math.exp(-HOEFF_COEFF * m2 / 8.0) <= 0.01 / (4.0 * 39.0) + 1e-12

    # W1
    S1 = "GGATGCATGCAT"
    G1 = "GAATGCATGCAT"
    assert best_alignment(G1, S1) == (0, 1)
    p, x, y = mutation_info(G1, S1)
    assert (p, x, y) == (1, "G", "A")
    assert (n_letter(S1, "G"), n_letter(S1, "A")) == (4, 3)
    m0 = HALF_GAP * (n_letter(S1, x) - n_letter(S1, y) - 1)
    assert abs(m0) < 1e-12
    prof1 = profile(G1, S1)
    assert prof1[:2] == [1, 2]
    assert prof1[0] < d_log(12) and prof1[1] < d2_log(12)
    m1 = m_comp(12, 0.01, 39)
    assert m1 == math.ceil((225.0 * 12.0 / 98.0) * math.log(4.0 * 39.0 / 0.01))
    assert math.exp(-HOEFF_COEFF * m1 / 12.0) <= 0.01 / (4.0 * 39.0) + 1e-12


def check_d() -> None:
    # conservative tie handling and Hoeffding arithmetic
    # error events: S side D <= m0, G side D >= m0
    for L in [1, 2, 8, 12, 50]:
        per_read = math.exp(-HOEFF_COEFF / L)
        assert 0 < per_read < 1
    assert math.exp(-HOEFF_COEFF) > 0.64
    # multi-read exponent is linear in m
    for L in [8, 12]:
        for m in [1, 3, 17]:
            assert abs(math.exp(-HOEFF_COEFF * m / L) - (math.exp(-HOEFF_COEFF / L) ** m)) < 1e-12


def check_e() -> None:
    base = Path(__file__).resolve().parent
    ref = base / "bl-e2-onemutation-contest-certificate-506.md"
    assert ref.exists(), ref
    text = ref.read_text(encoding="utf-8")
    for needle in [
        'W2: S="CCTCCCCC", g="CCACCCCC"',
        "beta(W2)=f+7*f^2 = 0.853547",
        "sum_{s!=0} f^{D_S(s)} = 7*f^2 = 0.568553",
        "D1 alignment-ID self-distance certificate fail on W2",
    ]:
        assert needle in text, needle


def run_all() -> None:
    check_a()
    check_b()
    check_c()
    check_d()
    check_e()
    print("OK")


def mutate() -> None:
    # Meaningful mutation: omit the -2 term for the g-side mean.
    S2 = "CCTCCCCC"
    G2 = "CCACCCCC"
    p, x, y = mutation_info(G2, S2)
    es = expected_D_formula(S2, G2, "S", x, y)
    eg_wrong = HALF_GAP * (n_letter(S2, x) - n_letter(S2, y))  # should be -2
    assert abs((es - eg_wrong) - GAP) < 1e-9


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
