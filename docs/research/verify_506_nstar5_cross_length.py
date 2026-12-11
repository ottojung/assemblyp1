#!/usr/bin/env python3
"""Finite checks for nstar5-cross-length-separation-506.md.

Standard library only.  Exact rational arithmetic where the object is small,
floating-point logs for the divergence tables (labelled in the output).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, log
import sys

LAM = Fraction(14, 15)
CH = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


def rotations(w):
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(h)) for i in range(h)]


def primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) for p in range(1, h) if h % p == 0)


def necklaces(n, alpha=2):
    seen = set()
    out = []
    for w in product(range(alpha), repeat=n):
        if w in seen:
            continue
        for r in rotations(w):
            seen.add(r)
        out.append(w)
    return out


def spectrum(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return tuple(sorted(c.items()))


def window_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return c


def read_law(w, L):
    h = len(w)
    q = {}
    for y in product(range(4), repeat=L):
        p = Fraction(0)
        for x in range(h):
            pr = Fraction(1)
            for i in range(L):
                pr *= CH[w[(x + i) % h]][y[i]]
            p += pr
        q[y] = p / h
    return q


def kl_float(p, q):
    return sum(float(pv) * log(float(pv) / float(q[y])) for y, pv in p.items() if pv > 0)


def singleton_fibre_words(h, L):
    allw = necklaces(h)
    spec = defaultdict(list)
    for w in allw:
        spec[spectrum(w, L)].append(w)
    return [w for w in allw if primitive(w) and len(spec[spectrum(w, L)]) == 1]


def kstar_and_A(S, T, L):
    m = Fraction(len(T), len(S))
    for k in range(1, L + 1):
        if window_counts(S, k) == window_counts(T, k):
            continue
        # compare normalized laws at level k
        cS = window_counts(S, k)
        cT = window_counts(T, k)
        h, hp = len(S), len(T)
        if all(Fraction(cS.get(w, 0), h) == Fraction(cT.get(w, 0), hp) for w in set(cS) | set(cT)):
            continue
        # k* = k; A at level k-1
        if k == 1:
            return 1, None
        nS = window_counts(S, k - 1)
        nT = window_counts(T, k - 1)
        succS = defaultdict(Counter)
        succT = defaultdict(Counter)
        for w, cnt in window_counts(S, k).items():
            succS[w[:-1]][w[-1]] += cnt
        for w, cnt in window_counts(T, k).items():
            succT[w[:-1]][w[-1]] += cnt
        A = []
        for u in set(nS) | set(nT):
            lhs = Counter({c: Fraction(v) for c, v in succS[u].items()})
            rhs = Counter({c: Fraction(v) / m for c, v in succT[u].items()})
            if lhs != rhs:
                A.append(u)
        return k, A
    return None, None


def check_channel():
    ok = all(CH[a][b] == LAM * (1 if a == b else 0) + (1 - LAM) * Fraction(1, 4)
               for a in range(4) for b in range(4))
    check("K = lambda I + (1-lambda) 11^T/4 exactly", ok)
    check("1/56 = (1-lambda)/(4 lambda)", Fraction(1, 56) == (1 - LAM) / (4 * LAM))


def check_gcd_lemma():
    # arithmetic form: proportional compositions, non-point-mass => gcd >= 2
    ok = True
    for h in range(2, 31):
        for hp in range(h + 1, 31):
            for c0 in range(h + 1):
                c = (c0, h - c0)
                scaled = (Fraction(hp, h) * c[0], Fraction(hp, h) * c[1])
                if scaled[0].denominator != 1 or scaled[1].denominator != 1:
                    continue
                if gcd(h, hp) == 1:
                    # both must be point masses
                    if c != (h, 0) and c != (0, h):
                        ok = False
    check("Lemma 3.1 arithmetic, binary compositions h,h' <= 30", ok)
    ok = True
    for h in range(3, 13):
        for hp in range(h + 1, 13):
            comps = [(x, y, h - x - y) for x in range(h + 1) for y in range(h - x + 1)]
            for c in comps:
                scaled = [Fraction(hp, h) * x for x in c]
                if any(v.denominator != 1 for v in scaled):
                    continue
                if gcd(h, hp) == 1 and max(c) != h:
                    ok = False
    check("Lemma 3.1 arithmetic, ternary compositions h,h' <= 12", ok)


def check_lemma_A():
    pairs = [((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
             ((0, 0, 0, 0, 1, 1, 1, 1), (0, 0, 0, 0, 0, 1, 1, 1, 1, 1), 3),
             ((0, 0, 1, 2), (0, 0, 0, 1, 2, 0, 1, 2), 3),
             ((0, 0, 1, 2), (0, 0, 0, 1, 2, 0, 1, 2), 4)]
    for S, T, L in pairs:
        k, A = kstar_and_A(S, T, L)
        check(f"Lemma 3.2: pair {''.join(map(str,S))}/{''.join(map(str,T))} L={L} has k*={k} and |A|={len(A) if A else 0} >= 2",
              k is not None and A is not None and len(A) >= 2)


def check_nonprop():
    # one-C pair h, h+1, L=2, exact read laws
    S = (0,) * 4 + (1,)
    T = (0,) * 5 + (1,)
    L = 2
    qS, qT = read_law(S, L), read_law(T, L)
    kl = kl_float(qS, qT)
    bound = float(2 * LAM ** 2) / (len(S) ** 2 * len(T) ** 2)
    check(f"Proposition 4.1 one-C h=5,h'=6,L=2: KL={kl:.6g} >= {bound:.6g}", kl >= bound)
    # exact identity q_S = q_A (1 + S_L/h)
    from collections import defaultdict as dd
    vals = [(-Fraction(56, 57), Fraction(19, 20)), (Fraction(56), Fraction(1, 60)), (Fraction(0), Fraction(1, 30))]
    d = {Fraction(0): Fraction(1)}
    for _ in range(L):
        nd = dd(Fraction)
        for v, p in d.items():
            for dv, q in vals:
                nd[v + dv] += p * q
        d = nd
    Z = {0: Fraction(-56, 57), 1: Fraction(56), 2: Fraction(0), 3: Fraction(0)}
    qA = {y: CH[0][y[0]] * CH[0][y[1]] for y in product(range(4), repeat=L)}
    pred = {y: qA[y] * (1 + sum(Z[c] for c in y) / len(S)) for y in qA}
    check("one-C exact identity q_S = q_A(1+S_L/h) at L=2,h=5", pred == qS)


def check_prop():
    # Proposition 5.2: k* = 2 bound
    pairs2 = [((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
              ((0, 0, 0, 0, 1, 1, 1, 1), (0, 0, 0, 0, 0, 1, 1, 1, 1, 1), 3)]
    for S, T, L in pairs2:
        k, A = kstar_and_A(S, T, L)
        qS, qT = read_law(S, L), read_law(T, L)
        kl = kl_float(qS, qT)
        g = gcd(len(S), len(T))
        bound = float(8 * LAM ** 4 * g ** 2) / (len(S) ** 2 * len(T) ** 2)
        check(f"Proposition 5.2 {''.join(map(str,S))}/{''.join(map(str,T))} L={L}: k*={k}, KL={kl:.6g} >= {bound:.6g}",
              k == 2 and kl >= bound)
    # Proposition 5.3: general exponential bound
    pairs = [((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
             ((0, 0, 0, 0, 1, 1, 1, 1), (0, 0, 0, 0, 0, 1, 1, 1, 1, 1), 3),
             ((0, 0, 1, 2), (0, 0, 0, 1, 2, 0, 1, 2), 3)]
    for S, T, L in pairs:
        qS, qT = read_law(S, L), read_law(T, L)
        kl = kl_float(qS, qT)
        g = gcd(len(S), len(T))
        bound = float(8 * Fraction(28, 31) ** (2 * L) * g ** 2) / (len(S) ** 2 * len(T) ** 2)
        check(f"Proposition 5.3 {''.join(map(str,S))}/{''.join(map(str,T))} L={L}: KL={kl:.6g} >= {bound:.6g}",
              kl >= bound)
    # exact l1 inverse norm
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
    norm = max(sum(abs(M[i][j]) for i in range(4)) for j in range(4))
    check(f"||K^-1||_1->1 = {norm} = 31/28", norm == Fraction(31, 28))


def check_k2():
    S = (0, 0, 0, 1, 1, 1)
    T = (0, 0, 0, 0, 1, 1, 1, 1)
    L = 2
    h, hp = len(S), len(T)
    cS = window_counts(S, L)
    cT = window_counts(T, L)
    D = {w: Fraction(cT.get(w, 0), hp) - Fraction(cS.get(w, 0), h) for w in set(cS) | set(cT)}
    D = {w: v for w, v in D.items() if v}
    l1 = sum(abs(v) for v in D.values())
    check(f"Section 6: ||D_2||_1 = {l1} = 1/6", l1 == Fraction(1, 6))
    check(f"Section 6: 2/h' = {Fraction(2, hp)} > 1/6", Fraction(2, hp) > l1)
    check("Section 6: support of D_2 has 4 entries", len(D) == 4)
    g = gcd(h, hp)
    check(f"Section 6: ||D_2||_1 = 4g/(hh')", l1 == Fraction(4 * g, h * hp))
    qS, qT = read_law(S, L), read_law(T, L)
    kl = kl_float(qS, qT)
    claimed = float(2 * LAM ** 4) / hp ** 2
    correct = float(8 * LAM ** 4 * g ** 2) / (h ** 2 * hp ** 2)
    check(f"Section 6: exact KL={kl:.7g} < 2 lambda^4/h'^2={claimed:.7g}", kl < claimed)
    check(f"Section 6: exact KL={kl:.7g} >= 8 lambda^4 g^2/(h^2h'^2)={correct:.7g}", kl >= correct)
    # second pair attains the support bound
    S2, T2 = (0, 0, 1, 1), (0, 0, 0, 1, 1, 1)
    h2, hp2 = len(S2), len(T2)
    cS2, cT2 = window_counts(S2, L), window_counts(T2, L)
    D2 = {w: Fraction(cT2.get(w, 0), hp2) - Fraction(cS2.get(w, 0), h2) for w in set(cS2) | set(cT2)}
    D2 = {w: v for w, v in D2.items() if v}
    l12 = sum(abs(v) for v in D2.values())
    check(f"Section 6: 0011/000111 has ||D_2||_1 = 4g/(hh') = {Fraction(4*gcd(h2,hp2), h2*hp2)}",
          l12 == Fraction(4 * gcd(h2, hp2), h2 * hp2))


def census(L, Hmax):
    by = {}
    for h in range(L, Hmax + 1):
        ws = singleton_fibre_words(h, L)
        by[h] = [(w, read_law(w, L)) for w in ws]
    best_all = None
    best_prop = None
    for h in range(L, Hmax + 1):
        for hp in range(h + 1, Hmax + 1):
            for S, qS in by[h]:
                cS = Counter(S)
                for T, qT in by[hp]:
                    if spectrum(S, L) == spectrum(T, L):
                        continue
                    kl = kl_float(qS, qT)
                    if kl <= 0:
                        continue
                    ratio = kl / (L / hp ** 4)
                    prop = all(cS[a] * hp == Counter(T)[a] * h for a in range(4))
                    if best_all is None or ratio < best_all[0]:
                        best_all = (ratio, kl, h, hp, S, T)
                    if prop and (best_prop is None or ratio < best_prop[0]):
                        best_prop = (ratio, kl, h, hp, S, T)
    return best_all, best_prop


def check_census():
    for L, Hmax, want_all, want_prop in ((2, 8, 5.336, 27.966), (3, 8, 6.701, 65.206)):
        ba, bp = census(L, Hmax)
        check(f"census L={L}: all-min ratio {ba[0]:.3f} ~ {want_all}", abs(ba[0] - want_all) < 0.01)
        check(f"census L={L}: proportional-min ratio {bp[0]:.3f} ~ {want_prop}", abs(bp[0] - want_prop) < 0.01)


def oneC_ratio(L, h):
    vals = [(-Fraction(56, 57), Fraction(19, 20)), (Fraction(56), Fraction(1, 60)), (Fraction(0), Fraction(1, 30))]
    d = {Fraction(0): Fraction(1)}
    for _ in range(L):
        nd = defaultdict(Fraction)
        for v, p in d.items():
            for dv, q in vals:
                nd[v + dv] += p * q
        d = nd
    tot = 0.0
    for s, p in d.items():
        a = 1.0 + float(s) / h
        b = 1.0 + float(s) / (h + 1)
        tot += float(p) * a * log(a / b)
    return tot / (L / (h + 1) ** 4)


def check_oneC():
    mn = min(oneC_ratio(L, h) for L in (2, 3, 4, 5, 8, 16) for h in (L, 2*L, 4*L, 16*L, 64*L, 256*L, 1024*L))
    check(f"one-C ratio min over L<=16, h<=1024L is {mn:.3f} >= 5.4", mn >= 5.4)
    check(f"one-C ratio at L=2,h=2048 ~ v5/2 = {26.6}: {oneC_ratio(2, 2048):.3f}", abs(oneC_ratio(2, 2048) - 26.6) < 1.0)


def same_window_law(S, T, k):
    cS, cT = window_counts(S, k), window_counts(T, k)
    return all(Fraction(cS.get(w, 0), len(S)) == Fraction(cT.get(w, 0), len(T))
               for w in set(cS) | set(cT))


def check_run_argument():
    ok = True
    for h in range(2, 17):
        for hp in range(h + 1, 17):
            if gcd(h, hp) != 2:
                continue
            for S in necklaces(h):
                if not primitive(S):
                    continue
                cS = Counter(S)
                if len(cS) != 2 or cS[0] != cS[1]:
                    continue
                for T in necklaces(hp):
                    if not primitive(T):
                        continue
                    cT = Counter(T)
                    if not all(cS[a] * hp == cT[a] * h for a in range(2)):
                        continue
                    if same_window_law(S, T, 2):
                        ok = False
    check("Section 8.3: no primitive proportional g=2 pair has equal 2-window laws (h,h' <= 16)", ok)


def check_g3():
    S, T = (0, 0, 1), (0, 0, 0, 1, 0, 1)
    h, hp = len(S), len(T)
    cS, cT = Counter(S), Counter(T)
    prop = all(cS[a] * hp == cT[a] * h for a in range(4))
    allw = necklaces(hp)
    fibre = [u for u in allw if spectrum(u, 2) == spectrum(T, 2)]
    check("Section 8.5: g=3 example 001/000101 has proportional compositions",
          prop and gcd(h, hp) == 3)
    check("Section 8.5: 001/000101 are primitive with equal 2-window laws",
          primitive(S) and primitive(T) and same_window_law(S, T, 2))
    check(f"Section 8.5: 000101 has non-singleton 2-spectrum fibre (size {len(fibre)})",
          len(fibre) > 1)


def domain_wall(L):
    def window_law(w):
        d = {(): Fraction(1)}
        for a in w:
            nd = {}
            for y, p in d.items():
                for b in range(4):
                    nd[y + (b,)] = p * CH[a][b]
            d = nd
        return d
    qA = window_law([0] * L)
    qB = window_law([1] * L)
    cross = {y: Fraction(0) for y in product(range(4), repeat=L)}
    for j in range(1, L):
        for w in ([0] * (L - j) + [1] * j, [1] * (L - j) + [0] * j):
            for y, p in window_law(w).items():
                cross[y] += p
    m = {y: (qA[y] + qB[y]) / 2 for y in qA}
    C = {y: cross[y] - (L - 1) * (qA[y] + qB[y]) for y in qA}
    return 2 * sum(C[y] * C[y] / m[y] for y in C) / L


def check_domain_wall():
    vals = {L: domain_wall(L) for L in (2, 3, 4)}
    check(f"Section 8.4: domain-wall ratios L=2,3,4 = {float(vals[2]):.1f}, {float(vals[3]):.1f}, {float(vals[4]):.1f} ~ 99.2, 269, 3065",
          abs(vals[2] - 99.2) < 0.1 and abs(vals[3] - 269.1) < 0.1 and abs(vals[4] - 3064.7) < 0.2)


def main():
    check_channel()
    check_gcd_lemma()
    check_lemma_A()
    check_nonprop()
    check_prop()
    check_k2()
    check_census()
    check_oneC()
    check_run_argument()
    check_g3()
    check_domain_wall()
    print()
    if FAILS:
        print(f"{len(FAILS)} FAILED")
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
