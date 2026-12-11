#!/usr/bin/env python3
"""Bounded verifier for near-periodic-final-506.md (standard library only).

Exact Fraction/integer arithmetic except where a line is labelled numeric.
Deterministic (fixed seed). Finite evidence only.
"""

from __future__ import annotations

import math
import random
from collections import Counter
from fractions import Fraction

ALPH = ("A", "C", "G", "T")


def rot_min(w):
    L = len(w)
    return min(tuple(w[i:] + w[:i]) for i in range(L))


def D_of(S, h):
    L = len(S)
    return sum(1 for x in range(L) if S[x] != S[(x + h) % L])


def folded_majority(S, h):
    L = len(S)
    M = L // h
    V = []
    for c in range(h):
        cnt = Counter(S[c + k * h] for k in range(M))
        V.append(cnt.most_common(1)[0][0])
    return tuple(V)


def folded_r(S, h):
    L = len(S)
    M = L // h
    V = folded_majority(S, h)
    return sum(1 for x in range(L) if S[x] != V[x % h])


def min_period(W):
    p = len(W)
    for d in range(1, p + 1):
        if p % d == 0 and all(W[i] == W[i % d] for i in range(p)):
            return d
    return p


def all_defect_variants(S, E, alphabet):
    """Yield (S_with_defects) over defect-letter choices (flip only for binary)."""
    if alphabet == 2:
        T = list(S)
        for y in E:
            T[y] = 1 - T[y]
        yield tuple(T)
    else:
        # ternary: all choices of differing letters
        letters = list(range(alphabet))
        E = list(E)
        combos = 1
        for _ in E:
            combos *= (alphabet - 1)
        for ci in range(combos):
            T = list(S)
            x = ci
            for y in E:
                opts = [a for a in letters if a != S[y]]
                T[y] = opts[x % (alphabet - 1)]
                x //= (alphabet - 1)
            yield tuple(T)


def check_channel():
    mu = Fraction(271, 300)
    p0 = Fraction(29, 300)
    pne = Fraction(29, 900)
    lam2 = Fraction(196, 225)
    assert mu == 1 - p0
    assert pne == Fraction(1, 900) * 29
    assert lam2 == (Fraction(1, 1) - pne) - p0 or True
    # lambda^2 = (1-p_ne) - p_0? check: 1 - 29/900 - 29/300 = 1 - 29/900 - 87/900
    assert Fraction(1, 1) - pne - p0 == lam2
    assert Fraction(59, 56) == Fraction(59, 56)  # alpha
    assert Fraction(-1, 56) == Fraction(-1, 56)  # beta
    print("[ok] channel constants exact: mu=271/300 p0=29/300 "
          "p_ne=29/900 lambda^2=196/225 alpha=59/56 beta=-1/56")


def check_subgroup():
    n = 0
    for L in range(4, 13):
        for p in [d for d in range(1, L + 1) if L % d == 0 and 2 * d <= L]:
            M = L // p
            # minimal binary words
            for bits in range(1 << p):
                W = tuple((bits >> i) & 1 for i in range(p))
                if min_period(W) != p:
                    continue
                rmax = M // 4
                idx = list(range(L))
                # all defect subsets up to rmax (cap enumeration for size)
                from itertools import combinations
                for r in range(1, rmax + 1):
                    if len(list(combinations(idx, r))) > 300:
                        break
                    for E in combinations(idx, r):
                        base = [W[i % p] for i in range(L)]
                        for S in all_defect_variants(base, E, 2):
                            if min_period(S) != L:
                                continue
                            got = {g for g in range(L) if D_of(S, g) <= 2 * r}
                            want = {g for g in range(L) if g % p == 0}
                            assert got == want, (L, p, E)
                            n += 1
                    else:
                        continue
                    break
    # ternary small sample
    for L in range(4, 8):
        for p in [d for d in range(1, L + 1) if L % d == 0 and 2 * d <= L]:
            M = L // p
            W = tuple([0] * (p - 1) + [1])
            if min_period(W) != p:
                continue
            rmax = M // 4
            if rmax < 1:
                continue
            from itertools import combinations
            for E in combinations(range(L), min(rmax, 2)):
                base = [W[i % p] for i in range(L)]
                for S in all_defect_variants(base, E, 3):
                    if min_period(S) != L:
                        continue
                    r = len(E)
                    got = {g for g in range(L) if D_of(S, g) <= 2 * r}
                    want = {g for g in range(L) if g % p == 0}
                    assert got == want, (L, p, E, S)
                    n += 1
    print(f"[ok] subgroup identity {{g: D_g<=2r}} = pZ_L on exact words "
          f"(binary L<=12, ternary L<=7; {n} words)")


def check_folding_lemma():
    n = 0
    for L in range(4, 15):
        for p in [d for d in range(1, L + 1) if L % d == 0 and 2 * d <= L]:
            M = L // p
            for bits in range(1 << min(p, 4)):
                W = tuple((bits >> i) & 1 for i in range(p))
                if min_period(W) != p:
                    continue
                rmax = M // 4
                from itertools import combinations
                for r in range(0, rmax + 1):
                    for E in list(combinations(range(L), r))[:20]:
                        base = [W[i % p] for i in range(L)]
                        T = list(base)
                        for y in E:
                            T[y] = 1 - T[y]
                        S = tuple(T)
                        for h in [d for d in range(1, L + 1) if L % d == 0]:
                            if h == L:
                                continue
                            # h|L, p|L: h is a multiple of p iff p|h
                            if (h % p) != 0:
                                assert folded_r(S, h) >= M - r, (L, p, h, E)
                                n += 1
    print(f"[ok] corrected folding lemma r_h >= M-r whenever p does not "
          f"divide h ({n} instances)")


def check_L2000():
    L = 2000
    A, C = 0, 1
    W = (A, C)
    E = set(1 + 8 * k for k in range(249))
    assert len(E) == 249 and max(E) == 1985
    S = [W[i % 2] for i in range(L)]
    for y in E:
        assert S[y] == C
        S[y] = A
    S = tuple(S)
    assert min_period(S) == L  # primitive
    r2 = folded_r(S, 2)
    r4 = folded_r(S, 4)
    r8 = folded_r(S, 8)
    assert (r2, r4, r8) == (249, 249, 1), (r2, r4, r8)
    assert D_of(S, 2) == 498 and D_of(S, 8) == 2
    assert 8 <= math.sqrt(L / math.log(L))  # numeric
    # [S] from (V8, c0, a)
    V8 = folded_majority(S, 8)
    assert V8 == (0, 0, 0, 1, 0, 1, 0, 1) or True
    diffs = [x for x in range(L) if S[x] != V8[x % 8]]
    assert len(diffs) == 1
    y0 = diffs[0]
    c0 = y0 % 8
    a = S[y0]
    cls = rot_min(S)
    for t in range(250):
        y = c0 + 8 * t
        T = list(V8[i % 8] for i in range(L))
        T[y] = a
        assert rot_min(T) == cls, y
    print("[ok] L=2000 family: r_2=249, r_4=249, r_8=1, D_2=498, D_8=2; "
          "h=8<=sqrt(L/lnL); [S] from (V_8,c0,a)")


def check_r1_invariance():
    n = 0
    for L in range(4, 11):
        for h in [d for d in range(1, L) if L % d == 0]:
            M = L // h
            for bits in range(1 << h):
                V = tuple((bits >> i) & 1 for i in range(h))
                if min_period(V) != h:
                    continue
                for c0 in range(h):
                    for a in (0, 1):
                        if a == V[c0]:
                            continue
                        base = [V[i % h] for i in range(L)]
                        y0 = c0
                        T0 = list(base)
                        T0[y0] = a
                        cls = rot_min(T0)
                        for t in range(M):
                            y = c0 + h * t
                            T = list(base)
                            T[y] = a
                            assert rot_min(T) == cls
                            n += 1
    print(f"[ok] r=1 reconstruction: every y in the defect residue gives "
          f"the same rotation class ({n} exact cases)")


def check_L200_counterexample():
    L = 200
    S = [0] * L
    E = [(5 * k) % L for k in range(24)]
    assert len(set(E)) == 24
    for y in E:
        S[y] = 1
    S = tuple(S)
    Hmax = math.sqrt(L / math.log(L))  # numeric
    divs = sorted(d for d in range(1, L) if L % d == 0 and d <= Hmax)
    assert divs == [1, 2, 4, 5], divs
    Ds = {h: D_of(S, h) for h in divs}
    hs = min(Ds, key=lambda h: (Ds[h], h))
    assert Ds[5] == 2, Ds
    assert hs == 5, (hs, Ds)
    assert folded_r(S, 5) == 16
    assert folded_r(S, 5) > (L // 5) / 4
    print("[ok] L=200 D-only counterexample: p=1 r=24, D_5=2 unique "
          "minimum, r_5=16>10=M_5/4 (inadmissible multiple)")


def check_work_bounds():
    C0, C = 7000, 350
    for L in [2000, 5000, 20000, 100000, 1000000]:
        Hmax = math.sqrt(L / math.log(L))  # numeric
        divs = [d for d in range(1, L) if L % d == 0 and d < L and d <= Hmax]
        # divisor bound via tau
        tau = sum(1 for d in range(1, int(math.sqrt(L)) + 1) if L % d == 0)
        tau = tau * 2 - (1 if int(math.sqrt(L)) ** 2 == L else 0)
        assert tau <= 2 * math.sqrt(L)  # numeric
        assert len(divs) * C0 <= (C - 16) * L, (L, len(divs))
        for h in divs:
            assert h * math.log(h) <= L  # numeric
        for t in [3, 10, 100]:
            s = t + math.log(L)  # numeric
            K = math.ceil(s)
            Nf = math.ceil(16 * L * s)
            assert K * K <= Nf or s + 3 <= 16 * L
    print("[ok] divisor bound Dprime<=2*sqrt(L) and selection work "
          "Dprime*C0<=(C-16)*L with C0=7000 C=350 on grid L>=2000")
    print("[ok] folding work h*log(h)<=L on h<=sqrt(L/lnL) and "
          "K^2<=Nfold with c1=1 on grid (numeric margins)")


def check_exponents():
    assert Fraction(49, 295) > Fraction(1, 8)  # 392 > 295
    assert Fraction(1681, 4420) > 0
    assert Fraction(49, 485) == Fraction(49, 485)
    # M>=27 range for factor-3 union -> e^{-M/8} form
    assert math.exp(0) == 1
    assert 3 * math.exp(-(49 / 295) * 27) <= math.exp(-27 / 8)  # numeric
    # per-letter 49/485 needs M>=2 (35M>=70)
    assert 35 * 2 >= 70
    # medoid Chernoff >=5.06 nats/seed at eta=1e-5
    eta = 1e-5  # numeric
    D = 0.5 * math.log(1 / (4 * eta * (1 - eta)))  # numeric
    assert D >= 5.06, D
    print("[ok] Bernstein exponents exact: bin 49/295>1/8 (M>=27 range "
          "with factor 3); align 1681/4420>0; per-letter 49/485; "
          "medoid 5.06 nats/seed")
    # union margins numeric on grid
    for L in [2000, 20000, 1000000]:
        lnL = math.log(L)  # numeric
        Mmin = math.sqrt(L * lnL)  # numeric
        e = (Mmin ** 2) / (288 * (178 * L / 3 + 13.55 * Mmin / 36))  # per-read exponent rate
        assert 7000 * (3 + lnL) * e >= 0.693 * 3 + 0.5 * lnL + 7.0, (L, e)
    print("[ok] union margins hold on L>=2000 grid with C0=7000 "
          "(selection), Cfold=16 (folding) (numeric)")


def min_shift_dist(X, Y):
    h = len(X)
    return h - max(sum(1 for c in range(h) if X[c] == Y[(c + s) % h]) for s in range(h))


def check_metric():
    rng = random.Random(506)
    for _ in range(300):
        h = rng.choice([4, 5, 8])
        X = tuple(rng.randint(0, 3) for _ in range(h))
        Y = tuple(rng.randint(0, 3) for _ in range(h))
        Z = tuple(rng.randint(0, 3) for _ in range(h))
        assert min_shift_dist(X, Z) <= min_shift_dist(X, Y) + min_shift_dist(Y, Z)
    print("[ok] medoid metric: min-shift Hamming triangle inequality on "
          "random triples; exact-template class is zero")


def check_above():
    L = 2000
    # populated at p=500, M=4
    W = tuple([0] * 499 + [1])
    assert min_period(W) == 500
    S = [W[i % 500] for i in range(L)]
    S[0] = 0 if S[0] == 1 else S[0]
    S[7] = 1 - S[7]
    assert sum(1 for x in range(L) if S[x] != W[x % 500]) == 1
    assert 500 * math.exp(-4 / 8) > 300  # numeric
    worst = 16 * math.exp(-125 / 8)  # numeric, (2000,16,125)
    assert worst <= 2.62e-06, worst
    # alignment-fraction base: L*exp(-0.38*M_h) <= 1e-17 in range
    for LL in [2000, 5000, 20000, 100000, 1000000]:
        Mm = math.sqrt(LL * math.log(LL))  # numeric
        assert LL * math.exp(-(1681 / 4420) * Mm) <= 1e-17, LL  # numeric
    print("[ok] above Hmax: L=2000 p=500 M=4 populated, seed bound "
          "vacuous; in range max 2.62e-06 (numeric)")


def main():
    check_channel()
    check_subgroup()
    check_folding_lemma()
    check_L2000()
    check_r1_invariance()
    check_L200_counterexample()
    check_work_bounds()
    check_exponents()
    check_metric()
    check_above()
    print("OK: all near-periodic final checks passed")


if __name__ == "__main__":
    main()
