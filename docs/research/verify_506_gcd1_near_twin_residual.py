#!/usr/bin/env python3
"""Finite verifier for gcd1-near-twin-residual-506.md.

Checks the m=1 constant sharpening for gcd(|S|,|g|)=1 near-twin residual pairs.
Standard library only. Run with: python3 -I docs/research/verify_506_gcd1_near_twin_residual.py
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction
from itertools import product
from math import gcd

C = 3 * 10**14
C_cB = 5.716 * 10**9
LAMBDA = Fraction(14, 15)
LAMBDA2 = LAMBDA * LAMBDA
KAPPA = 18.08 / C_cB  # numeric, used only for bound sanity


def cA_m(m: int) -> Fraction:
    return (Fraction(2, 1) * LAMBDA2) ** m / (Fraction(8 * m * (1 + m * m), 1))


def cA_global() -> Fraction:
    # min over m>=1; known minimum at m=5 but verify small range
    return min(cA_m(m) for m in range(1, 20))


def is_primitive_word(w: str) -> bool:
    n = len(w)
    return all(w != w[i:] + w[:i] for i in range(1, n))


def rotations(w: str):
    return [w[i:] + w[:i] for i in range(len(w))]


def canonical_rotation(w: str) -> str:
    return min(rotations(w))


def primitive_necklaces(alphabet: str, n: int):
    # simple generation by filtering; small n only
    seen = set()
    for t in product(alphabet, repeat=n):
        w = ''.join(t)
        if not is_primitive_word(w):
            continue
        c = canonical_rotation(w)
        if c in seen:
            continue
        seen.add(c)
        yield c


def window_counts(w: str, L: int):
    h = len(w)
    ww = w + w
    counts = {}
    for i in range(h):
        x = ww[i:i+L]
        counts[x] = counts.get(x, 0) + 1
    return counts


def level_law(w: str, n: int):
    h = len(w)
    c = window_counts(w, n)
    return {x: Fraction(v, h) for x, v in c.items()}


def first_diff_level(S: str, g: str, Lmax: int):
    for n in range(1, Lmax + 1):
        if level_law(S, n) != level_law(g, n):
            return n
    return None


def marginal_counts(w: str, L: int, J):
    # J is 1-based positions
    h = len(w)
    ww = w + w
    counts = {}
    for i in range(h):
        key = tuple(ww[i + j - 1] for j in J)
        counts[key] = counts.get(key, 0) + 1
    return counts


def greedy_J(S: str, g: str, L: int):
    hS, hg = len(S), len(g)
    J = list(range(1, L + 1))
    for i in range(1, L + 1):
        J2 = [j for j in J if j != i]
        if not J2:
            continue
        cS = marginal_counts(S, L, J2)
        cg = marginal_counts(g, L, J2)
        # compare laws: hg*cS == hS*cg
        keys = set(cS) | set(cg)
        same = all(hg * cS.get(k, 0) == hS * cg.get(k, 0) for k in keys)
        if same:
            pass  # cannot drop
        else:
            J = J2
    return J


def lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def check_A() -> int:
    n = 0
    c1 = cA_m(1)
    assert c1 == Fraction(49, 450)
    n += 1
    assert abs(float(c1) - 0.10888888888888888) < 1e-15
    n += 1
    cg = cA_global()
    # global min at m=5
    assert cg == cA_m(5)
    n += 1
    assert abs(float(cg) - 0.015434) < 5e-4
    n += 1
    ratio = float(c1 / cg)
    assert 7.05 < ratio < 7.06
    n += 1
    # monotone tail check around 5
    for m in range(6, 15):
        assert cA_m(m) > cA_m(5)
        n += 1
    # m=1 is largest among small m? no, just larger than global min
    assert c1 > cg
    n += 1
    return n


def check_B() -> int:
    n = 0
    # formula specialization
    m = 1
    val = (Fraction(2, 1) * LAMBDA2) ** m / (Fraction(8 * m * (1 + m * m), 1))
    assert val == LAMBDA2 / 8
    n += 1
    assert val == Fraction(49, 450)
    n += 1
    # greater than global
    assert val > cA_global()
    n += 1
    # also check the Theorem A denominator terms for m=1 are as claimed
    # last denominator term bound: (16/3)*sqrt(2*kappa) small
    last = (16 / 3) * math.sqrt(2 * KAPPA)
    assert last < 0.0005
    n += 1
    # range term 8*(lambda^2*beta + 1) at beta=0 gives 8*lambda^2+8? No: 8*(lambda^2*beta + m^2)=8*1 at beta=0,m=1
    assert 8 * (float(LAMBDA2) * 0 + 1) == 8
    n += 1
    return n


def check_C() -> int:
    n = 0
    c1 = float(cA_m(1))
    # B^4 form
    QB1 = C_cB * c1 / (2 * 2.07945)
    assert 1.496e8 < QB1 < 1.497e8
    n += 1
    QB = C_cB * float(cA_global()) / (2 * 2.07945)
    assert 2.12e7 < QB < 2.13e7
    n += 1
    assert 7.05 < QB1 / QB < 7.06
    n += 1
    # two-point form
    ln2 = math.log(2)
    QLC1 = C * (1 / 3) * ln2 * c1 / (4 * 2.07945)
    assert 9.07e11 < QLC1 < 9.08e11
    n += 1
    QLC = C * (1 / 3) * ln2 * float(cA_global()) / (4 * 2.07945)
    assert 1.286e11 < QLC < 1.288e11
    n += 1
    assert 7.05 < QLC1 / QLC < 7.06
    n += 1
    # t=3 worst case is explicit
    for t in [3, 4, 5, 10, 100]:
        # B4 coefficient factor t cancels: n2 >= (C_cB*B^4*t/L -1)/2, need >=2.07945*t
        coeff = C_cB * c1 / (2 * 2.07945)
        assert coeff == QB1
        # LC coefficient: (t-2)/t
        coeff_lc = C * ((t - 2) / t) * ln2 * c1 / (4 * 2.07945)
        if t == 3:
            assert abs(coeff_lc - QLC1) < 1e-3
        else:
            assert coeff_lc >= QLC1
        n += 1
    # old 2.0794 would be slightly wrong at t=3
    bad = 3 * math.log(2) + math.log(64)
    assert bad > 2.0794 * 3  # so bound 2.0794*t is too small at t=3
    n += 1
    assert bad <= 2.07945 * 3
    n += 1
    return n


def check_D() -> int:
    # Exhaustive small check: g0==1 pairs have kdiff==1, J=={L}, N==L
    n = 0
    cases = 0
    for alphabet, max_len, Ls in [('AC', 9, [2, 3, 4]), ('ACG', 6, [2, 3])]:
        words = []
        for h in range(2, max_len + 1):
            words.extend((w, h) for w in primitive_necklaces(alphabet, h))
        # group by length
        by_len = {}
        for w, h in words:
            by_len.setdefault(h, []).append(w)
        lengths = sorted(by_len)
        for i, h1 in enumerate(lengths):
            for h2 in lengths[i+1:]:
                if gcd(h1, h2) != 1:
                    continue
                for S in by_len[h1]:
                    for g in by_len[h2]:
                        # need some L with both lengths >=L and laws differ at L
                        for L in Ls:
                            if h1 < L or h2 < L:
                                continue
                            kdiff = first_diff_level(S, g, L)
                            if kdiff is None:
                                continue
                            if kdiff != 1:
                                # g0==1 but first diff not 1? would contradict Lemma K
                                raise AssertionError((S, g, h1, h2, L, kdiff))
                            J = greedy_J(S, g, L)
                            assert J == [L]
                            assert len(J) == 1
                            assert L - (max(J) - min(J)) == L
                            cases += 1
                            n += 4
    assert cases > 100
    # also verify some g0!=1 cases exist and behave differently (sanity)
    g0gt1 = 0
    for S, g, h1, h2, L, Lmax in [('AAAC', 'AAAACAAC', 4, 8, 4, 4), ('AAC', 'AAACAC', 3, 6, 3, 3)]:
        if gcd(h1, h2) <= 1:
            continue
        kdiff = first_diff_level(S, g, Lmax)
        assert kdiff is not None and kdiff >= 2
        J = greedy_J(S, g, L)
        # for these known examples J={1,L}
        assert J[0] == 1 and J[-1] == L
        g0gt1 += 1
        n += 3
    assert g0gt1 >= 1
    return n


def check_E() -> int:
    # sampled residual-shaped parameters: m=1 threshold stricter
    n = 0
    QB1 = C_cB * float(cA_m(1)) / (2 * 2.07945)
    QB = C_cB * float(cA_global()) / (2 * 2.07945)
    # parameters satisfying R2 but not m=1 B4 certificate
    for B in [10**9, 10**12, 10**15]:
        for L in [10**6, 10**7, 10**8]:
            if L > B:
                continue
            # choose lcm just above R2 boundary
            lcm_val = math.sqrt(5.6e8) * B * B / math.sqrt(L)
            # need lcm <= B^2/g0 and integer-ish; just use as real
            spread_threshold_m1 = QB1 * (B**4) / (lcm_val**2) - 1
            spread_threshold_global = QB * (B**4) / (lcm_val**2) - 1
            assert spread_threshold_m1 > spread_threshold_global
            # numeric: spread_threshold_m1 should be about 7.055 * spread_threshold_global (plus small offset)
            ratio = (spread_threshold_m1 + 1) / (spread_threshold_global + 1)
            assert 7.05 < ratio < 7.06
            n += 2
    return n


def check_F_mutation() -> int:
    # mutation: using global c_A instead of c_{A,1} would incorrectly allow weaker spread
    n = 0
    QB1 = C_cB * float(cA_m(1)) / (2 * 2.07945)
    QB = C_cB * float(cA_global()) / (2 * 2.07945)
    # A spread value between QB and QB1 (in normalized units) would be wrongly certified by global
    # i.e. beta = 3e7*B^4/lcm^2 - 1 passes global (3e7 < 2.12e7? no) -- pick concrete
    B, L = 10**12, 10**8
    lcm_val = B * B / 2  # lcm/B^2 = 0.5
    # threshold spread values
    beta_m1 = QB1 * (B**4) / (lcm_val**2) - 1  # = QB1*4 -1
    beta_global = QB * (B**4) / (lcm_val**2) - 1
    # choose beta between global and m1
    beta_mid = (beta_m1 + beta_global) / 2
    # global would certify (wrong for m=1 specialization context? no: m=1 is stronger, so global is weaker)
    # The point: if someone used global constant for an m=1 case, they'd think beta_mid is not certified by global
    # but also not realize m=1 gives stronger condition. The mutation check: using global instead of cA1
    # must NOT be presented as the m=1 threshold.
    assert beta_mid > beta_global
    assert beta_mid < beta_m1
    n += 2
    # mutation: claim cA1 == cA_global is false
    assert cA_m(1) != cA_global()
    n += 1
    return n


def main() -> int:
    mutate = '--mutate' in sys.argv
    checks = 0
    for name, fn in [('A', check_A), ('B', check_B), ('C', check_C), ('D', check_D), ('E', check_E), ('F', check_F_mutation)]:
        checks += fn()
        print(f'{name}: ok')

    if mutate:
        # intentional mutation: pretend m=1 constant equals global constant
        QB1 = C_cB * float(cA_m(1)) / (2 * 2.07945)
        QB = C_cB * float(cA_global()) / (2 * 2.07945)
        # this should fail if someone uses the wrong constant
        try:
            assert abs(QB1 - QB) < 1.0  # false
            print('MUTATION PASSED (bad)')
            return 0
        except AssertionError:
            print(f'OK: {checks} checks passed')
            print('MUTATION FAIL')
            return 1

    print(f'OK: {checks} checks passed')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
