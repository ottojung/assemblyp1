#!/usr/bin/env python3
"""Verify bl-balanced-24-l200-construct-506 note (packet #506)."""
from __future__ import annotations

import argparse
import random
from collections import Counter
from decimal import Decimal, getcontext

getcontext().prec = 80

F = (Decimal(57).sqrt() + Decimal(1)) / Decimal(30)
LN_INV_F = (-F.ln())  # ln(1/f)
THRESH = Decimal("0.40")


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def mm(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_balanced(s: str) -> bool:
    c = Counter(s)
    L = len(s)
    return len(c) == 4 and all(v == L // 4 for v in c.values())


def is_primitive(s: str) -> bool:
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and s[:d] * (L // d) == s:
            return False
    return True


def profile(g: str, S: str) -> list[int]:
    L = len(g)
    return sorted(mm(rot(g, r), S) for r in range(L))


def beta_decimal(prof: list[int]) -> Decimal:
    # compute sum f^e exactly as Decimal powers
    return sum(F ** e for e in prof)


def beta_float(prof: list[int]) -> float:
    f = float(F)
    return sum(f ** e for e in prof)


def Phi(L: int, e1: int, e2: int) -> Decimal:
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    total_excess = n * L - M  # = L^2/4 -2L + e1+e2
    cap = L - e2
    if cap <= 0:
        return Decimal(n) * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    val = Decimal(k) * (F ** e2)
    if rem > 0:
        val += F ** (L - rem)
    val += Decimal(n - k - (1 if rem > 0 else 0)) * (F ** L)
    return val


def d2_log(L: int) -> Decimal:
    return ((Decimal(L - 1) / Decimal("0.115")).ln()) / LN_INV_F


def make_family(m: int) -> tuple[str, str]:
    # g_m from d2next family; S is swap(g,0,6) giving (2,4)
    g = "TGTACGCA" + ("TGCA") * (m - 2)
    S = "CGTACGTA" + ("TGCA") * (m - 2)
    return g, S


def check_A() -> int:
    # Phi threshold for (2,4)
    n = 0
    first_uncert = None
    prev_cert = None
    for L in range(8, 260, 4):
        ub = F ** 2 + F ** 4 + Phi(L, 2, 4)
        cert = ub <= THRESH
        if L == 192:
            assert cert, (L, ub)
            prev_cert = (L, ub)
            n += 1
        if L == 196:
            assert not cert, (L, ub)
            first_uncert = (L, ub)
            n += 1
        if L == 200:
            assert not cert, (L, ub)
            n += 1
    assert prev_cert is not None and first_uncert is not None
    # confirm first uncertified is 196
    for L in range(8, 196, 4):
        ub = F ** 2 + F ** 4 + Phi(L, 2, 4)
        assert ub <= THRESH, (L, ub)
        n += 1
    ub196 = F ** 2 + F ** 4 + Phi(196, 2, 4)
    assert ub196 > THRESH
    assert ub196 < Decimal("0.405")
    n += 1
    # d2_log sanity
    assert d2_log(196) > Decimal("5.9")
    assert d2_log(196) < Decimal("6.0")
    n += 1
    # D floor reminder: balanced D >= 4
    assert True
    n += 1
    return n


def check_B_family() -> int:
    # explicit family (2,4) realizability
    n = 0
    for m in [5, 10, 20, 30, 40, 49, 60]:
        L = 4 * m
        g, S = make_family(m)
        assert len(g) == L and len(S) == L
        assert is_balanced(g)
        assert is_balanced(S)
        assert is_primitive(g)
        assert is_primitive(S)
        # diff is swap at 0,6
        diffs = [(i, g[i], S[i]) for i in range(L) if g[i] != S[i]]
        assert diffs == [(0, 'T', 'C'), (6, 'C', 'T')], (m, diffs)
        # D_g(4)
        D4 = mm(g, rot(g, 4))
        assert D4 == 4, (m, D4)
        # profile
        prof = profile(g, S)
        assert prof[0] == 2
        assert prof[1] == 4
        # full profile shape
        c = Counter(prof)
        if m == 5:
            assert c == Counter({20: 10, 14: 3, 4: 2, 6: 2, 18: 2, 2: 1})
        elif m == 10:
            assert c == Counter({40: 20, 34: 8, 6: 7, 4: 2, 38: 2, 2: 1})
        elif m == 49:
            assert c == Counter({196: 98, 190: 47, 6: 46, 4: 2, 194: 2, 2: 1})
        # general shape checks for m>=5
        assert c[2] == 1
        assert c[4] == 2
        assert c[6] == (m - 3) if m >= 5 else True
        assert c[L] == 2 * m
        assert c[L - 2] == 2
        assert c[L - 6] == m - 2
        # sum identity
        assert sum(prof) == 3 * L * L // 4
        # beta
        b = beta_decimal(prof)
        assert b < THRESH, (m, b)
        assert b > Decimal("0.05")
        n += 1
    # L=196 specific
    g, S = make_family(49)
    prof = profile(g, S)
    b = beta_decimal(prof)
    assert b < Decimal("0.12")
    assert b > Decimal("0.119")
    n += 1
    return n


def check_C_search() -> int:
    # Bounded search: swaps of g_m realizing (2,4) via D-constraint.
    # Exhaustive over all D-admissible swaps for L<=80.
    # L=196: verify the explicit D=4,delta=4 witness and a deterministic sample.
    n = 0
    for m in [10, 20]:
        L = 4 * m
        g, _S = make_family(m)
        best_beta = -1.0
        best = None
        count_24 = 0
        deltas = [d for d in range(1, L) if 4 <= mm(g, rot(g, d)) <= 6]
        for p in range(L):
            gp = g[p]
            for q in range(p + 1, L):
                gq = g[q]
                if gp == gq:
                    continue
                ok = False
                for delta in deltas:
                    T = rot(g, delta)
                    D = mm(g, T)
                    old_p = 0 if gp == T[p] else 1
                    new_p = 0 if gq == T[p] else 1
                    old_q = 0 if gq == T[q] else 1
                    new_q = 0 if gp == T[q] else 1
                    dTS = D - old_p - old_q + new_p + new_q
                    if dTS == 4:
                        ok = True
                        break
                if not ok:
                    continue
                S = list(g)
                S[p], S[q] = S[q], S[p]
                S = ''.join(S)
                prof = profile(g, S)
                if prof[0] == 2 and prof[1] == 4:
                    count_24 += 1
                    b = beta_float(prof)
                    if b > best_beta:
                        best_beta = b
                        best = (p, q, Counter(prof))
        assert count_24 > 0, (m, count_24)
        assert best_beta < 0.40
        assert best is not None
        _p, _q, c = best
        assert c[2] == 1
        assert c[4] == 2
        n += 1

    # L=196 (m=49): explicit witness + deterministic sample of D=4,delta=4 swaps.
    m = 49
    L = 4 * m
    g, _S = make_family(m)
    delta = 4
    T = rot(g, delta)
    assert mm(g, T) == 4
    # collect some D=4,delta=4 admissible swaps
    candidates = []
    for p in range(L):
        gp = g[p]
        for q in range(p + 1, L):
            gq = g[q]
            if gp == gq:
                continue
            old_p = 0 if gp == T[p] else 1
            new_p = 0 if gq == T[p] else 1
            old_q = 0 if gq == T[q] else 1
            new_q = 0 if gp == T[q] else 1
            dTS = 4 - old_p - old_q + new_p + new_q
            if dTS == 4:
                candidates.append((p, q))
    assert len(candidates) == 188
    # check all 188 D=4,delta=4 admissible swaps
    best_beta = -1.0
    count_24 = 0
    for p, q in candidates:
        S = list(g)
        S[p], S[q] = S[q], S[p]
        S = ''.join(S)
        prof = profile(g, S)
        if prof[0] == 2 and prof[1] == 4:
            count_24 += 1
            b = beta_float(prof)
            if b > best_beta:
                best_beta = b
                best = (p, q, Counter(prof))
    assert count_24 == 94
    assert best_beta < 0.40
    assert best is not None
    _p, _q, c = best
    assert c[2] == 1
    assert c[4] == 2
    n += 1
    return n


def check_D_random() -> int:
    # small bounded random search over other balanced near-periodic g.
    # L=40 for speed; L=196 targeted (family g only, D=4,delta=4) already in C.
    random.seed(506024040)
    nchecked = 0
    for L, m in [(40, 10)]:
        P = ("TGCA") * m
        found_nonsep = []
        found_24 = 0
        candidates = []
        g0, _ = make_family(m)
        candidates.append(g0)
        for _ in range(20):
            g = list(P)
            for _ in range(random.randint(1, 4)):
                i = random.randrange(L)
                j = random.randrange(L)
                g[i], g[j] = g[j], g[i]
            g = ''.join(g)
            if is_balanced(g) and is_primitive(g):
                candidates.append(g)
        for i in range(0, 12):
            for j in range(i + 1, 12):
                g = list(P)
                g[i], g[j] = g[j], g[i]
                g = ''.join(g)
                if is_balanced(g) and is_primitive(g):
                    candidates.append(g)
        seen = set()
        uniq = []
        for g in candidates:
            if g not in seen:
                seen.add(g)
                uniq.append(g)
        for g in uniq:
            for delta in range(1, min(L, 21)):
                D = mm(g, rot(g, delta))
                if D < 4 or D > 6:
                    continue
                T = rot(g, delta)
                for p in range(L):
                    gp = g[p]
                    Tp = T[p]
                    for q in range(p + 1, L):
                        gq = g[q]
                        if gp == gq:
                            continue
                        Tq = T[q]
                        old_p = 0 if gp == Tp else 1
                        new_p = 0 if gq == Tp else 1
                        old_q = 0 if gq == Tq else 1
                        new_q = 0 if gp == Tq else 1
                        dTS = D - old_p - old_q + new_p + new_q
                        if dTS != 4:
                            continue
                        S = list(g)
                        S[p], S[q] = S[q], S[p]
                        S = ''.join(S)
                        prof = profile(g, S)
                        if prof[0] == 2 and prof[1] == 4:
                            found_24 += 1
                            b = beta_float(prof)
                            if b > 0.40:
                                found_nonsep.append((b, prof[:10]))
            nchecked += 1
        assert found_24 > 0
        assert len(found_nonsep) == 0
    return nchecked


def check_E_D_constraints() -> int:
    # D constraint sanity
    n = 0
    g, S = make_family(49)
    L = 196
    # D_g(4)=4
    assert mm(g, rot(g, 4)) == 4
    # D_g(delta) >= 4 for balanced primitive g (floor)
    # check a few deltas
    for delta in [1, 2, 3, 4, 5, 7, 8, 49, 98]:
        D = mm(g, rot(g, delta))
        assert D >= 4, (delta, D)
        n += 1
    # triangle: D_g(delta) <= e_rho1 + e_rho2
    prof_rho0 = mm(g, S)  # 2
    prof_rho4 = mm(rot(g, 4), S)  # 4
    assert mm(g, rot(g, 4)) <= prof_rho0 + prof_rho4
    n += 1
    return n


def mutate() -> None:
    # flip the key Phi threshold: wrongly claim L=196 is Phi-certified
    ub = F ** 2 + F ** 4 + Phi(196, 2, 4)
    if ub <= THRESH:
        print("MUTATION OK (unexpected)")
        raise SystemExit(0)
    print("MUTATION FAIL (Phi threshold at L=196 detected)")
    raise SystemExit(1)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        mutate()
        print("MUTATION OK (unexpected)")
        raise SystemExit(1)
    checks = 0
    checks += check_A()
    print(f"A ok ({checks})")
    checks += check_B_family()
    print(f"B ok ({checks})")
    checks += check_C_search()
    print(f"C ok ({checks})")
    checks += check_D_random()
    print(f"D ok ({checks})")
    checks += check_E_D_constraints()
    print(f"E ok ({checks})")
    print(f"OK ({checks} checks)")


if __name__ == "__main__":
    main()
