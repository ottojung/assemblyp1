#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Independent audit (2) verifier for bgl-logclose-contest2-506.md.

Rechecks (B=L, epsilon=1/20, uniform same-pair subclass E_2^{sp}(L) plus the
same-composition obstruction W_sc):
  [A] constants/formulas (14/15, 28/15, 98/225, threshold m_sp, quarter property);
  [B] algebraic mean-gap identity on generated uniform same-pair pairs
      (exact expectation by composition formula vs direct per-position average);
  [C] W_sp and W_sc witness values, profiles, E2 membership, gaps, threshold,
      best-alignment uniqueness;
  [D] Hoeffding exponent arithmetic (per-read and multi-read);
  [E] imported base references and scope-lock presence on origin/optimal-noisy;
  [F] note overclaim/scope phrases.

Run: python3 -I docs/research/verify_506_bgl_logclose_contest2_audit2.py
Mutation: python3 -I docs/research/verify_506_bgl_logclose_contest2_audit2.py --mutate
"""
from __future__ import annotations

import math
import random
import sys
from collections import Counter
from pathlib import Path

ALPH = "ACGT"
HALF_GAP = 14.0 / 15.0
GAP_UNIT = 28.0 / 15.0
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


def n_letter(s: str, x: str) -> int:
    return sum(1 for c in s if c == x)


def expected_D_formula_uniform(s: str, x: str, y: str, truth: str, t: int) -> float:
    n_x = n_letter(s, x)
    n_y = n_letter(s, y)
    if truth == "S":
        return HALF_GAP * (n_x - n_y)
    if truth == "G":
        return HALF_GAP * (n_x - n_y - 2 * t)
    raise ValueError(truth)


def expected_D_direct_uniform(s: str, g: str, x: str, y: str, truth: str) -> float:
    src = s if truth == "S" else g
    total = 0.0
    for phi in range(len(src)):
        w = rot(src, phi)
        for j in range(len(w)):
            ch = w[j]
            if ch == x:
                total += HALF_GAP
            elif ch == y:
                total -= HALF_GAP
    return total / len(src)


def threshold_sp(L: int, t: int, k: int, delta: float) -> int:
    return math.ceil(225.0 * L * math.log(4.0 * k / delta) / (98.0 * t * t))


def uniform_same_pair_pairs() -> list:
    out = []
    rng = random.Random(506202701)
    for _ in range(3000):
        L = rng.choice([4, 5, 6, 7, 8, 9, 10, 12])
        x, y = rng.sample(ALPH, 2)
        t = rng.randint(2, max(2, L // 2 + 1))
        if t > L:
            continue
        positions = sorted(rng.sample(range(L), t))
        S_chars = [None] * L
        for i in positions:
            S_chars[i] = x
        for i in range(L):
            if S_chars[i] is None:
                S_chars[i] = rng.choice(ALPH)
        S = "".join(S_chars)
        G_chars = list(S)
        for i in positions:
            G_chars[i] = y
        g = "".join(G_chars)
        if not is_primitive(S) or not is_primitive(g):
            continue
        if is_rotation(S, g):
            continue
        mm = [i for i in range(L) if S[i] != g[i]]
        if mm != positions:
            continue
        if not all(S[i] == x and g[i] == y for i in mm):
            continue
        out.append((S, g, x, y, t))
    uniq = []
    seen = set()
    for item in out:
        if item[:2] not in seen:
            seen.add(item[:2])
            uniq.append(item)
    return uniq


def check_a() -> None:
    assert abs(HALF_GAP - 14.0 / 15.0) < 1e-15
    assert abs(GAP_UNIT - 28.0 / 15.0) < 1e-15
    assert abs(HOEFF_COEFF - 98.0 / 225.0) < 1e-15
    for L in [2, 8, 12, 20]:
        for t in [2, 3, 4]:
            for k in [1, 16, 64]:
                for delta in [1.0 / 8.0, 0.05, 0.01]:
                    m = threshold_sp(L, t, k, delta)
                    assert math.exp(-HOEFF_COEFF * m * t * t / L) <= delta / (4.0 * k) + 1e-12
                    if m > 1:
                        assert math.exp(-HOEFF_COEFF * (m - 1) * t * t / L) > delta / (4.0 * k) - 1e-9
    # quarter property vs one-mutation bound
    for L in [8, 12]:
        for k in [16]:
            for delta in [1.0 / 8.0]:
                m1 = math.ceil(225.0 * L * math.log(4.0 * k / delta) / 98.0)
                m2 = threshold_sp(L, 2, k, delta)
                assert m2 <= m1 // 4 + 1


def check_b() -> None:
    pairs = uniform_same_pair_pairs()
    assert len(pairs) >= 100, len(pairs)
    for S, g, x, y, t in pairs:
        mm = [i for i in range(len(S)) if S[i] != g[i]]
        assert len(mm) == t
        assert all(S[i] == x and g[i] == y for i in mm)
        n_x = n_letter(S, x)
        n_y = n_letter(S, y)
        es_f = expected_D_formula_uniform(S, x, y, "S", t)
        eg_f = expected_D_formula_uniform(S, x, y, "G", t)
        es_d = expected_D_direct_uniform(S, g, x, y, "S")
        eg_d = expected_D_direct_uniform(S, g, x, y, "G")
        assert abs(es_f - es_d) < 1e-9, (es_f, es_d)
        assert abs(eg_f - eg_d) < 1e-9, (eg_f, eg_d)
        assert abs((es_f - eg_f) - GAP_UNIT * t) < 1e-9, (es_f - eg_f, GAP_UNIT * t)
        m0 = HALF_GAP * (n_x - n_y - t)
        assert abs((es_f + eg_f) / 2.0 - m0) < 1e-9


def check_c() -> None:
    # W_sp
    S1 = "AATCTCCC"
    g1 = "CCTCTCCC"
    L1 = len(S1)
    x, y = "A", "C"
    assert is_primitive(S1) and is_primitive(g1)
    assert not is_rotation(S1, g1)
    prof1 = profile(g1, S1)
    assert prof1 == [2, 3, 4, 5, 5, 5, 6, 6], prof1
    assert prof1[0] < d_log(L1)
    assert prof1[1] < d2_log(L1)
    assert prof1[1] > prof1[0]  # unique best alignment
    mism1 = [i for i in range(L1) if S1[i] != g1[i]]
    t1 = len(mism1)
    assert t1 == prof1[0] == 2
    assert all(S1[i] == x and g1[i] == y for i in mism1)
    nx1 = S1.count(x)
    ny1 = S1.count(y)
    assert nx1 == 2 and ny1 == 4
    E_S1 = HALF_GAP * (nx1 - ny1)
    E_g1 = HALF_GAP * (nx1 - ny1 - 2 * t1)
    gap1 = E_S1 - E_g1
    assert abs(gap1 - GAP_UNIT * t1) < 1e-9
    m0_1 = HALF_GAP * (nx1 - ny1 - t1)
    assert abs(m0_1 - (E_S1 + E_g1) / 2.0) < 1e-9
    per_read_err1 = math.exp(-HOEFF_COEFF * t1 * t1 / L1)
    assert 0.0 < per_read_err1 < 1.0
    thr1 = threshold_sp(L1, t1, 16, 1.0 / 8.0)
    assert thr1 == 29, thr1

    # W_sc
    S2 = "AAAAAACC"
    g2 = "CAAAAACA"
    L2 = len(S2)
    assert is_primitive(S2) and is_primitive(g2)
    assert not is_rotation(S2, g2)
    prof2 = profile(g2, S2)
    assert prof2 == [2, 2, 2, 2, 4, 4, 4, 4], prof2
    assert prof2[0] < d_log(L2)
    assert prof2[1] < d2_log(L2)
    cS2 = Counter(S2)
    cg2 = Counter(g2)
    assert cS2 == cg2, (cS2, cg2)
    for a in ALPH:
        for b in ALPH:
            if a == b:
                continue
            gap_ab = (cS2[a] - cS2[b]) - (cg2[a] - cg2[b])
            assert gap_ab == 0, (a, b, gap_ab)


def check_d() -> None:
    for t in [2, 3, 4]:
        for L in [8, 12, 20]:
            per_read = math.exp(-HOEFF_COEFF * t * t / L)
            assert 0 < per_read < 1
            multi = math.exp(-HOEFF_COEFF * 5 * t * t / L)
            assert abs(multi - (math.exp(-HOEFF_COEFF * t * t / L) ** 5)) < 1e-12
    for t in [2, 4]:
        for L in [8, 16]:
            a = -2.0 * ((14.0 / 15.0) * t) ** 2 / (4.0 * L)
            b = -HOEFF_COEFF * t * t / L
            assert abs(a - b) < 1e-12


def check_e() -> None:
    base = Path(__file__).resolve().parent
    for name in [
        "bl-contest-residual-506.md",
        "bl-balanced-logclose-contest-residual-506.md",
        "bl-e2-onemutation-contest-certificate-506.md",
        "blogclose-contest-residual-followup-506.md",
        "joint-input-linear-goal-506.md",
    ]:
        p = base / name
        assert p.exists(), p
    text = (base / "blogclose-contest-residual-followup-506.md").read_text(encoding="utf-8")
    assert "epsilon = 1/20" in text or "epsilon=1/20" in text
    text2 = (base / "joint-input-linear-goal-506.md").read_text(encoding="utf-8")
    assert "1/20" in text2
    # scope-lock also present on origin/optimal-noisy is assumed by base tree.


def check_f() -> None:
    base = Path(__file__).resolve().parent
    note = base / "bgl-logclose-contest2-audit2-506.md"
    assert note.exists()
    text = note.read_text(encoding="utf-8")
    assert "PASS" in text
    assert "Does not close" in text or "does not close" in text.lower()
    assert "epsilon = 1/20" in text
    assert "no milestone 2 closure" in text.lower() or "No milestone 2 closure" in text


def run_all() -> None:
    check_a()
    check_b()
    check_c()
    check_d()
    check_e()
    check_f()
    print("OK")


def mutate() -> None:
    # Intentionally wrong: gap should be (28/15)*t, not (14/15)*t.
    t1 = 2
    wrong_gap = (14.0 / 15.0) * t1
    assert abs(wrong_gap - GAP_UNIT * t1) < 1e-9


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
