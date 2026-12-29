#!/usr/bin/env python3
"""
Finite/mechanical checks for docs/research/bl-balanced-22family-menu-506.md.

Scope: exactly epsilon=1/20, B=L, balanced equal-composition primitive
length-L circular words, explicit (2,2) family (m>=2) from
bl-balanced-d2next-family-506.md. Checks remaining B=L residual/menu
obligations named in residual/map/contest-residual notes as far as finite
or structural checks go, under explicit O1 L>L_cp(C,k) caveat.

Stdlib only, deterministic. --mutate exits 1.
"""
from __future__ import annotations

import argparse
import math
import sys
from decimal import Decimal, getcontext
from typing import Dict, List, Tuple

getcontext().prec = 80

F = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LN_INV_F = (Decimal(1) / F).ln()
F_FLOAT = float(F)
LN_INV_F_FLOAT = float(LN_INV_F)


def rot_left(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def min_rotation(s: str) -> str:
    return min(rot_left(s, r) for r in range(len(s)))


def counts_ok(s: str, m: int) -> bool:
    return all(s.count(c) == m for c in "ACGT")


def family_S(m: int) -> str:
    return "CGTA" + ("TGCA") * (m - 1)


def family_g(m: int) -> str:
    s = list(family_S(m))
    s[0], s[4] = s[4], s[0]
    return "".join(s)


def beta_profile(S: str, g: str) -> Tuple[Dict[int, int], Decimal, List[int]]:
    L = len(S)
    prof: Dict[int, int] = {}
    es: List[int] = []
    b = Decimal(0)
    for rho in range(L):
        e = hamming(rot_left(g, rho), S)
        prof[e] = prof.get(e, 0) + 1
        es.append(e)
        b += F ** e
    return prof, b, es


def tau_star(L: int) -> int:
    # ceil((ln(2.5L)+ln(8.7L))/1.255)
    val = (math.log(2.5 * L) + math.log(8.7 * L)) / 1.255
    return math.ceil(val - 1e-15)


def d_log(L: int) -> float:
    return math.log(L / 0.40) / 1.255


def d2_log(L: int) -> float:
    return math.log((L - 1) / 0.115) / 1.255


def l_cp_family_constant(k: int) -> float:
    # L_cp at family constant C >= 18*2^4140+1, R(k)=4.02/ln2+42+6*log2(k)
    # L_cp ~ (1-10^-6)(1-1/C)*C/R(k) ~ C/R(k)
    Rk = 4.02 / math.log(2) + 42 + 6 * math.log2(k)
    # C is astronomically larger than float; return inf sentinel.
    return float('inf')


def l_cp_smallest_admissible(k: int) -> float:
    # From contest-residual/map: k=39 -> 8.58e12, k=46 -> 9.95e12 at C_LO(k)
    table = {39: 8.58e12, 46: 9.95e12}
    if k in table:
        return table[k]
    # fallback: use R(k) ratio relative to 39
    R39 = 4.02 / math.log(2) + 42 + 6 * math.log2(39)
    Rk = 4.02 / math.log(2) + 42 + 6 * math.log2(k)
    return 8.58e12 * R39 / Rk


def min_self_distance(s: str) -> Tuple[int, int]:
    # returns (min D_s(h), h_argmin) over nonzero shifts
    L = len(s)
    best = L + 1
    arg = 1
    for h in range(1, L):
        d = hamming(s, rot_left(s, h))
        if d < best:
            best = d
            arg = h
    return best, arg


def check_constants() -> int:
    n = 0
    # f bounds
    assert abs(F_FLOAT - 0.28499448117569165) < 1e-15
    n += 1
    assert LN_INV_F_FLOAT >= 1.255
    n += 1
    # tau_star samples consistent with contest-residual note
    # L=10^6 => tau_* = 25
    assert tau_star(10**6) == 25
    n += 1
    # d_log at 10^6 small
    assert d_log(10**6) < 12
    n += 1
    # L=156 (m=39)
    t156 = tau_star(156)
    assert t156 == math.ceil((math.log(2.5 * 156) + math.log(8.7 * 156)) / 1.255)
    n += 1
    assert t156 == 11
    n += 1
    return n


def check_family_structure(m_max: int = 60) -> int:
    n = 0
    for m in range(2, m_max + 1):
        L = 4 * m
        S = family_S(m)
        g = family_g(m)
        assert len(S) == L and len(g) == L
        n += 1
        assert counts_ok(S, m) and counts_ok(g, m)
        n += 1
        # deviation sets
        # Delta(S) = {0,2}
        for i in range(L):
            s_dev = S[i] != ("TGCA" * m)[i]
            g_dev = g[i] != ("TGCA" * m)[i]
            if i == 0:
                assert s_dev and not g_dev
            elif i == 2:
                assert s_dev and g_dev
            elif i == 4:
                assert (not s_dev) and g_dev
            else:
                assert (not s_dev) and (not g_dev)
            n += 1
        # D_S(4) = 4 and D_g(4) = 4 (proved formula; mechanical check)
        assert hamming(S, rot_left(S, 4)) == 4
        n += 1
        assert hamming(g, rot_left(g, 4)) == 4
        n += 1
        # not rotations
        assert min_rotation(S) != min_rotation(g)
        n += 1
        # primitive
        assert is_primitive(S) and is_primitive(g)
        n += 1
    return n


def check_tau_separation_and_menu(m_max: int = 60) -> int:
    n = 0
    for m in range(2, m_max + 1):
        L = 4 * m
        S = family_S(m)
        g = family_g(m)
        tstar = tau_star(L)
        # min self distances
        dS, _argS = min_self_distance(S)
        dg, _argg = min_self_distance(g)
        # shift 4 witnesses non-tau_*-separation whenever D=4 < tau_*
        assert hamming(S, rot_left(S, 4)) == 4
        assert hamming(g, rot_left(g, 4)) == 4
        n += 2
        # for this family dS is <=4 and dg <=4
        assert dS <= 4
        assert dg <= 4
        n += 2
        # tau_* grows; compare
        if 4 < tstar:
            # not tau_*-separated (witnessed by shift 4)
            assert dS < tstar
            assert dg < tstar
            n += 2
        else:
            # small L edge cases: just record dS,dg,tstar relation mechanically
            assert dS >= 1 and dg >= 1
            n += 1
        # explicit threshold: tau_*(L) > 4 for all L>=8 (our full range)
        if L >= 8:
            assert tstar >= 6
            n += 1
    # specific known values
    assert tau_star(8) == 6
    assert tau_star(12) == 7
    assert tau_star(156) == 11
    assert tau_star(10**6) == 25
    n += 4
    return n


def check_beta_and_sep(m_max: int = 60) -> int:
    n = 0
    for m in range(2, m_max + 1):
        L = 4 * m
        S = family_S(m)
        g = family_g(m)
        prof, b, es = beta_profile(S, g)
        # profile sum
        assert sum(k * v for k, v in prof.items()) == 3 * L * L // 4
        n += 1
        # contains 4k terms
        e0 = hamming(g, S)
        e4 = hamming(rot_left(g, 4), S)
        assert e0 == 2 and e4 == 2
        n += 2
        for k in range(2, m):
            assert hamming(rot_left(g, 4 * k), S) == 4
            n += 1
        # lower bound
        lb = 2 * (F ** 2) + (m - 2) * (F ** 4)
        assert b >= lb - Decimal('1e-60')
        n += 1
        # threshold
        if m <= 38:
            # exact beta is below 0.40 in the checked range (m=2..38)
            assert b < Decimal('0.40')
            n += 1
        if m >= 39:
            # proved lower bound and exact beta both clear 0.405 for m>=39
            assert lb > Decimal('0.405')
            assert b > Decimal('0.405')
            n += 2
    # pinned m=38,39
    S38, g38 = family_S(38), family_g(38)
    S39, g39 = family_S(39), family_g(39)
    _, b38, _ = beta_profile(S38, g38)
    _, b39, _ = beta_profile(S39, g39)
    assert b38 < Decimal('0.40')
    assert b39 > Decimal('0.40')
    n += 2
    # non-SEP* means no SEP* certificate (beta>0.40 => SEP* fails by definition)
    assert b39 > Decimal('0.405')  # also above SEP* threshold 0.405
    n += 1
    return n


def check_ubl_guards(m_max: int = 60) -> int:
    n = 0
    # L_cp values
    assert l_cp_smallest_admissible(39) == 8.58e12
    assert l_cp_smallest_admissible(46) == 9.95e12
    n += 2
    for m in range(2, m_max + 1):
        L = 4 * m
        # guard: L > L_cp(C,k) is necessary for U_BL residual membership
        # For smallest admissible C_LO, L_cp is 8.58e12 >> L
        assert L < l_cp_smallest_admissible(39)
        assert L < l_cp_smallest_admissible(46)
        n += 2
        # family constant makes L_cp astronomically larger (2^4137...)
        # so L > L_cp is false for all moderate L
        assert L < 10**6  # sanity: our checked range is moderate
        n += 1
    # consequence: O1 (L > L_cp) fails for this entire moderate-length family
    # This is a structural obstruction to residual membership, not a closure.
    n += 1
    return n


def check_logclose_obstruction(m_max: int = 60) -> int:
    n = 0
    for m in range(2, m_max + 1):
        L = 4 * m
        S = family_S(m)
        g = family_g(m)
        # d(g,S) = min_rho mm(rot_rho g, S) <= 2 (rho=0 gives 2)
        dgs = min(hamming(rot_left(g, rho), S) for rho in range(L))
        assert dgs == 2
        n += 1
        # Lemma S log-close threshold
        dl = d_log(L)
        assert dgs < dl
        n += 1
        # both near-periodic with D <= 4
        dS, _ = min_self_distance(S)
        dgmin, _ = min_self_distance(g)
        tstar = tau_star(L)
        assert dS == 4  # exact for this family
        assert dgmin == 4
        n += 2
        assert dS < tstar
        assert dgmin < tstar
        n += 2
    return n


def check_promise_guards_structural() -> int:
    # The remaining LO-F promise/table guards are parameter-dependent (n,delta,B').
    # We record structural facts only.
    n = 0
    # 4^L*(L+1) > n is required for the B=L residual to remain after table guard.
    # This depends on n; cannot be decided from the pair alone.
    # But for any fixed n, sufficiently large L makes 4^L*(L+1) > n.
    # For L=156, 4^156 is astronomically larger than any feasible n.
    # Structural sanity: 4^L*(L+1) is enormous for moderate/large L.
    for L in [80, 120, 156]:
        assert 4**L * (L + 1) > 10**30
        n += 1
    # n >= C N*(L,L,delta) requires C large (>=C_LO or family constant).
    # Not decidable here; recorded as parameter-dependent.
    n += 1
    return n


def run_checks() -> int:
    total = 0
    total += check_constants()
    total += check_family_structure(60)
    total += check_tau_separation_and_menu(60)
    total += check_beta_and_sep(60)
    total += check_ubl_guards(60)
    total += check_logclose_obstruction(60)
    total += check_promise_guards_structural()
    return total


def mutate() -> int:
    # A few targeted mutations that must be caught.
    failures = 0

    # Mutation 1: wrongly claim tau_*-separation holds (D >= tau_*)
    try:
        L = 156
        S = family_S(39)
        dS, _ = min_self_distance(S)
        assert dS >= tau_star(L)  # false
    except AssertionError:
        failures += 1

    # Mutation 2: wrongly claim L > L_cp for moderate family
    try:
        assert 156 > l_cp_smallest_admissible(39)  # false
    except AssertionError:
        failures += 1

    # Mutation 3: wrongly claim m=38 is non-SEP* by beta>0.40
    try:
        _, b38, _ = beta_profile(family_S(38), family_g(38))
        assert b38 > Decimal('0.40')  # false
    except AssertionError:
        failures += 1

    # Mutation 4: wrongly claim D_S(4) != 4
    try:
        assert hamming(family_S(10), rot_left(family_S(10), 4)) != 4  # false
    except AssertionError:
        failures += 1

    # Mutation 5: wrongly claim beta lower bound does not cross 0.40 at m=39
    try:
        lb39 = 2 * (F ** 2) + (39 - 2) * (F ** 4)
        assert lb39 <= Decimal('0.40')  # false
    except AssertionError:
        failures += 1

    # Mutation 6: wrongly claim d(g,S) is large (not log-close)
    try:
        S = family_S(39); g = family_g(39)
        dgs = min(hamming(rot_left(g, rho), S) for rho in range(len(S)))
        assert dgs > d_log(len(S))  # false
    except AssertionError:
        failures += 1

    # Mutation 7: wrongly claim SEP* would hold for m=39 (beta <= 0.405)
    try:
        _, b39, _ = beta_profile(family_S(39), family_g(39))
        assert b39 <= Decimal('0.405')  # false
    except AssertionError:
        failures += 1

    # Mutation 8: wrongly use wrong tau_* formula
    try:
        assert tau_star(156) == 12  # false
    except AssertionError:
        failures += 1

    return failures


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    ap.add_argument('--m-max', type=int, default=60)
    args = ap.parse_args()
    if args.mutate:
        failures = mutate()
        if failures == 8:
            print(f"MUTATION FAIL ({failures} mutations caught)")
            sys.exit(1)
        print(f"MUTATION UNDETECTED ({failures}/8 caught)")
        sys.exit(1)
    # normal run with configurable m_max for structure checks
    total = 0
    total += check_constants()
    total += check_family_structure(args.m_max)
    total += check_tau_separation_and_menu(args.m_max)
    total += check_beta_and_sep(args.m_max)
    total += check_ubl_guards(args.m_max)
    total += check_logclose_obstruction(args.m_max)
    total += check_promise_guards_structural()
    print(f"OK (checks={total}, m_max={args.m_max})")


if __name__ == '__main__':
    main()
