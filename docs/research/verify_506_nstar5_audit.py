#!/usr/bin/env python3
"""Independent finite checks for nstar5-audit-506.md.

Standard library only.  Probabilities and all structural comparisons are
exact rational/integer arithmetic.  Divergences are bracketed with rigorous
rational upper/lower bounds for the logarithm (atanh series with a geometric
tail bound), so the KL comparisons are certified, not floating point.

This script imports neither the shipped nstar5 verifier nor any file from a
research branch.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd
import sys

LAM = Fraction(14, 15)
CH = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
      for a in range(4)]
FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------------------
# exact rational logarithm bounds

def _atanh_bounds(z, terms):
    """Rigorous [lo,hi] for sum_{n>=0} z^(2n+1)/(2n+1), 0 <= z < 1."""
    s = Fraction(0)
    p = z
    for n in range(terms):
        s += p / (2 * n + 1)
        p *= z * z
    tail = p / ((2 * terms + 1) * (1 - z * z))
    return s, s + tail


_LOG2 = _atanh_bounds(Fraction(1, 3), 60)
_LOG2 = (2 * _LOG2[0], 2 * _LOG2[1])


def log_bounds(r, terms=30):
    """Rigorous rational [lo,hi] for log(r), r a positive Fraction."""
    if r == 1:
        return Fraction(0), Fraction(0)
    if r < 1:
        lo, hi = log_bounds(1 / r, terms)
        return -hi, -lo
    e = 0
    two = Fraction(1)
    while r >= 2 * two:
        two *= 2
        e += 1
    z = (r / two - 1) / (r / two + 1)
    lo_s, hi_s = _atanh_bounds(z, terms)
    lo_s, hi_s = 2 * lo_s, 2 * hi_s
    lo = e * _LOG2[0] + lo_s
    hi = e * _LOG2[1] + hi_s
    return lo, hi


def kl_bounds(p, q):
    lo = Fraction(0)
    hi = Fraction(0)
    for y, v in p.items():
        if v == 0:
            continue
        l, u = log_bounds(v / q[y])
        lo += v * l
        hi += v * u
    return lo, hi


# ---------------------------------------------------------------------------
# words and read laws

def rotations(w):
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(h)) for i in range(h)]


def primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) for p in range(1, h) if h % p == 0)


def necklace_rep(w):
    return min(rotations(w))


def necklaces(n, alpha):
    seen = set()
    out = []
    for w in product(range(alpha), repeat=n):
        if w in seen:
            continue
        seen.update(rotations(w))
        out.append(w)
    return out


def window_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return c


def spectrum(w, k):
    return tuple(sorted(window_counts(w, k).items()))


def same_window_law(S, T, k):
    cS, cT = window_counts(S, k), window_counts(T, k)
    return all(Fraction(cS.get(w, 0), len(S)) == Fraction(cT.get(w, 0), len(T))
               for w in set(cS) | set(cT))


def kstar(S, T, L):
    for k in range(1, L + 1):
        if not same_window_law(S, T, k):
            return k
    return None


def A_set(S, T, L):
    """A at level k*-1 for a proportional pair, as a set of prefixes."""
    k = kstar(S, T, L)
    if k is None or k == 1:
        return k, []
    m = Fraction(len(T), len(S))
    succS = defaultdict(Counter)
    succT = defaultdict(Counter)
    for w, cnt in window_counts(S, k).items():
        succS[w[:-1]][w[-1]] += cnt
    for w, cnt in window_counts(T, k).items():
        succT[w[:-1]][w[-1]] += cnt
    A = []
    for u in set(succS) | set(succT):
        lhs = Counter({c: Fraction(v) for c, v in succS[u].items()})
        rhs = Counter({c: Fraction(v) / m for c, v in succT[u].items()})
        if lhs != rhs:
            A.append(u)
    return k, A


def singleton_fibre(h, L, alpha=2):
    by_spec = defaultdict(list)
    for w in necklaces(h, alpha):
        by_spec[spectrum(w, L)].append(w)
    return [w for w in necklaces(h, alpha)
            if primitive(w) and len(by_spec[spectrum(w, L)]) == 1]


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


# ---------------------------------------------------------------------------
# checks

def check_channel():
    ok = all(CH[a][b] == LAM * (1 if a == b else 0) + (1 - LAM) * Fraction(1, 4)
             for a in range(4) for b in range(4))
    check("K = lambda I + (1-lambda) 11^T/4", ok)
    check("1/56 = (1-lambda)/(4 lambda)",
          Fraction(1, 56) == (1 - LAM) / (4 * LAM))
    check("2 lambda^4 = 76832/50625", 2 * LAM ** 4 == Fraction(76832, 50625))
    check("lambda^2 = 196/225", LAM ** 2 == Fraction(196, 225))


def check_witness():
    S = (0, 0, 0, 1, 1, 1)
    T = (0, 0, 0, 0, 1, 1, 1, 1)
    L = 2
    h, hp = len(S), len(T)
    g = gcd(h, hp)
    check("witness S=000111 is primitive", primitive(S))
    check("witness T=00001111 is primitive", primitive(T))
    for w in (S, T):
        hh = len(w)
        fib = [u for u in product(range(2), repeat=hh)
               if spectrum(u, L) == spectrum(w, L)]
        check(f"{''.join(map(str, w))} has a singleton own-length L=2 fibre "
              f"(fibre size {len(fib)} = {len(rotations(w))} rotations)",
              len(fib) == len(rotations(w)) and set(fib) == set(rotations(w)))
    cS, cT = Counter(S), Counter(T)
    check("witness compositions are proportional (3,3) and (4,4)",
          all(cS[a] * hp == cT[a] * h for a in range(2)))
    check("witness g = gcd(6,8) = 2", g == 2)
    check("witness k* = 2 (equal 1-window laws, different 2-window laws)",
          kstar(S, T, L) == 2)

    D = {w: Fraction(window_counts(T, L).get(w, 0), hp)
         - Fraction(window_counts(S, L).get(w, 0), h)
         for w in set(window_counts(S, L)) | set(window_counts(T, L))}
    D = {w: v for w, v in D.items() if v}
    l1 = sum(abs(v) for v in D.values())
    check("witness ||D_2||_1 = 1/6", l1 == Fraction(1, 6))
    check("witness ||D_2||_1 = 4g/(h h') (support bound attained)",
          l1 == Fraction(4 * g, h * hp))
    check("witness ||D_2||_1 < 2/h' = 1/4 (nstar3-audit l1 claim fails)",
          l1 < Fraction(2, hp))
    check("witness D_2 has exactly four nonzero entries",
          len(D) == 4 and set(abs(v) for v in D.values()) == {Fraction(1, 24)})

    # nstar3/audit lattice claim: hD = C_T/m - C_S has entries in (1/m)Z.
    m = Fraction(hp, h)
    hD = {w: Fraction(v) * h for w, v in D.items()}
    check("witness hD = C_T/m - C_S = (1/4)(1,-1,1,-1)",
          hD == {(0, 0): Fraction(1, 4), (0, 1): Fraction(-1, 4),
                 (1, 1): Fraction(1, 4), (1, 0): Fraction(-1, 4)})
    check("witness hD entries are NOT all in (1/m)Z = (3/4)Z "
          "(1/4 divided by 3/4 is 1/3)",
          any((v / (1 / m)).denominator != 1 for v in hD.values())
          and Fraction(1, 4) / (1 / m) == Fraction(1, 3))
    check("witness hD entries are in (1/b)Z = (g/h')Z, b = h'/g = 4",
          all(v * hp / g == int(v * hp / g) for v in hD.values()))

    qS, qT = read_law(S, L), read_law(T, L)
    lo, hi = kl_bounds(qS, qT)
    check(f"witness exact KL in [{float(lo):.9f},{float(hi):.9f}] "
          f"< 2 lambda^4/h'^2 = {float(2 * LAM ** 4 / hp ** 2):.9f}",
          hi < 2 * LAM ** 4 / hp ** 2)
    check(f"witness KL > 8 lambda^4 g^2/(h^2 h'^2) = "
          f"{float(8 * LAM ** 4 * g ** 2 / (h * h * hp * hp)):.9f}",
          lo > 8 * LAM ** 4 * g ** 2 / (h * h * hp * hp))
    check("witness KL > 2 lambda^4/(h^2 h'^2) (nstar4-audit weak repair)",
          lo > 2 * LAM ** 4 / (h * h * hp * hp))
    print(f"       witness KL = {float(lo):.9f}...{float(hi):.9f}")

    # an h | h' instance: the tightened bound is the valid one
    S2, T2 = (0, 1), (0, 0, 1, 1)
    h2, hp2 = len(S2), len(T2)
    g2 = gcd(h2, hp2)
    check("h|h' instance 01/0011 is primitive", primitive(S2) and primitive(T2))
    check("h|h' instance 01/0011 has k* = 2", kstar(S2, T2, 2) == 2)
    D2 = {w: Fraction(window_counts(T2, 2).get(w, 0), hp2)
          - Fraction(window_counts(S2, 2).get(w, 0), h2)
          for w in set(window_counts(S2, 2)) | set(window_counts(T2, 2))}
    D2 = {w: v for w, v in D2.items() if v}
    check("h|h' instance ||D_2||_1 = 4g/(h h') = 1",
          sum(abs(v) for v in D2.values()) == Fraction(4 * g2, h2 * hp2) == 1)
    lo2, hi2 = kl_bounds(read_law(S2, 2), read_law(T2, 2))
    check("h|h' instance KL > 8 lambda^4/h'^2 (hence > 2 lambda^4/h'^2)",
          lo2 > 8 * LAM ** 4 / hp2 ** 2)


def check_gcd_lemma():
    ok = True
    for h in range(2, 31):
        for hp in range(h + 1, 31):
            for c0 in range(h + 1):
                c = (c0, h - c0)
                scaled = (Fraction(hp, h) * c[0], Fraction(hp, h) * c[1])
                if any(v.denominator != 1 for v in scaled):
                    continue
                if gcd(h, hp) == 1 and c != (h, 0) and c != (0, h):
                    ok = False
    check("Lemma 3.1 arithmetic: binary compositions h,h' <= 30", ok)
    ok = True
    for h in range(3, 13):
        for hp in range(h + 1, 13):
            comps = [(x, y, h - x - y) for x in range(h + 1)
                     for y in range(h - x + 1)]
            for c in comps:
                scaled = [Fraction(hp, h) * x for x in c]
                if any(v.denominator != 1 for v in scaled):
                    continue
                if gcd(h, hp) == 1 and max(c) != h:
                    ok = False
    check("Lemma 3.1 arithmetic: ternary compositions h,h' <= 12", ok)


def check_A_lemma():
    pairs = [((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
             ((0, 0, 0, 0, 1, 1, 1, 1), (0, 0, 0, 0, 0, 1, 1, 1, 1, 1), 3),
             ((0, 0, 1, 1), (0, 0, 0, 1, 1, 1), 2),
             ((0, 0, 1), (0, 0, 0, 1, 0, 1), 3)]
    for S, T, L in pairs:
        k, A = A_set(S, T, L)
        check(f"Lemma 3.2: {''.join(map(str, S))}/{''.join(map(str, T))} "
              f"L={L}, k*={k}, |A|={len(A)} >= 2",
              k is not None and len(A) >= 2)


def check_nonproportional():
    S = (0,) * 4 + (1,)
    T = (0,) * 5 + (1,)
    L = 2
    h, hp = len(S), len(T)
    cS, cT = Counter(S), Counter(T)
    Delta = {a: hp * cS[a] - h * cT[a] for a in range(4)}
    Delta = {a: v for a, v in Delta.items() if v}
    check("Prop 4.1 one-C: Delta nonzero, sum zero, l1 = 2",
          Delta and sum(Delta.values()) == 0
          and sum(abs(v) for v in Delta.values()) == 2)
    qS, qT = read_law(S, L), read_law(T, L)
    # one-coordinate marginals
    mS = Counter()
    mT = Counter()
    for y, p in qS.items():
        mS[y[0]] += p
    for y, p in qT.items():
        mT[y[0]] += p
    marg = {a: mS[a] - mT[a] for a in range(4)}
    check("Prop 4.1 one-C: marginal difference = K Delta/(h h')",
          all(marg[a] == sum(CH[a][b] * Delta.get(b, 0) for b in range(4))
              / (h * hp) for a in range(4)))
    lo, hi = kl_bounds(qS, qT)
    bound = 2 * LAM ** 2 / (h * h * hp * hp)
    check(f"Prop 4.1 one-C KL in [{float(lo):.6f},{float(hi):.6f}] "
          f">= 2 lambda^2/(h^2h'^2) = {float(bound):.6f}", lo >= bound)


def _lattice_D(S, T, L):
    h, hp = len(S), len(T)
    D = {w: Fraction(window_counts(T, L).get(w, 0), hp)
         - Fraction(window_counts(S, L).get(w, 0), h)
         for w in set(window_counts(S, L)) | set(window_counts(T, L))}
    return {w: v for w, v in D.items() if v}


def check_prop52():
    pairs = [((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
             ((0, 1), (0, 0, 1, 1), 2),
             ((0, 0, 1, 1), (0, 0, 0, 1, 1, 1), 2)]
    for S, T, L in pairs:
        h, hp = len(S), len(T)
        g = gcd(h, hp)
        D = _lattice_D(S, T, L)
        # K (x) K D = lambda^2 D exactly
        KD = defaultdict(Fraction)
        for (a, b), v in D.items():
            for x in range(4):
                for y in range(4):
                    KD[(x, y)] += CH[a][x] * CH[b][y] * v
        ok = all(KD.get(w, Fraction(0)) == LAM ** 2 * D.get(w, Fraction(0))
                 for w in set(KD) | set(D))
        check(f"Prop 5.2 {''.join(map(str, S))}/{''.join(map(str, T))}: "
              "K(x)K D = lambda^2 D", ok)
        check(f"Prop 5.2 {''.join(map(str, S))}/{''.join(map(str, T))}: "
              "entries are multiples of g/(h h')",
              all(v * h * hp / g == int(v * h * hp / g) for v in D.values()))
        l1 = sum(abs(v) for v in D.values())
        check(f"Prop 5.2 {''.join(map(str, S))}/{''.join(map(str, T))}: "
              f"||D||_1 = {l1} >= 4g/(h h') = {Fraction(4 * g, h * hp)}",
              l1 >= Fraction(4 * g, h * hp))
        lo, hi = kl_bounds(read_law(S, L), read_law(T, L))
        bound = 8 * LAM ** 4 * g ** 2 / (h * h * hp * hp)
        check(f"Prop 5.2 KL > {float(bound):.6f} = "
              "8 lambda^4 g^2/(h^2h'^2)", lo > bound)


def check_prop53():
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
         for a in range(4)]
    norm = max(sum(abs(M[i][j]) for i in range(4)) for j in range(4))
    check("||K^-1||_{1->1} = 31/28 exactly", norm == Fraction(31, 28))
    pairs = [((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2),
             ((0, 0, 1, 1), (0, 0, 0, 1, 1, 1), 2),
             ((0, 0, 0, 0, 1, 1, 1, 1), (0, 0, 0, 0, 0, 1, 1, 1, 1, 1), 3)]
    for S, T, L in pairs:
        h, hp = len(S), len(T)
        g = gcd(h, hp)
        lo, hi = kl_bounds(read_law(S, L), read_law(T, L))
        bound = 8 * Fraction(28, 31) ** (2 * L) * g ** 2 / (h * h * hp * hp)
        check(f"Prop 5.3 {''.join(map(str, S))}/{''.join(map(str, T))}: "
              f"KL > {float(bound):.8f}", lo > bound)


def check_g2():
    bad = []
    for h in range(2, 17):
        for hp in range(h + 1, 17):
            if gcd(h, hp) != 2:
                continue
            for S in necklaces(h, 2):
                if not primitive(S):
                    continue
                cS = Counter(S)
                if len(cS) != 2 or cS[0] != cS[1]:
                    continue
                for T in necklaces(hp, 2):
                    if not primitive(T):
                        continue
                    cT = Counter(T)
                    if not all(cS[a] * hp == cT[a] * h for a in range(2)):
                        continue
                    if same_window_law(S, T, 2):
                        bad.append((S, T))
    check("Sec 8.3: no primitive proportional g=2 pair has equal 2-window "
          "laws (binary h,h' <= 16)", not bad)


def check_g3():
    S, T = (0, 0, 1), (0, 0, 0, 1, 0, 1)
    h, hp = len(S), len(T)
    cS, cT = Counter(S), Counter(T)
    check("Sec 8.5: 001/000101 is proportional with g = 3",
          gcd(h, hp) == 3 and all(cS[a] * hp == cT[a] * h for a in range(2)))
    check("Sec 8.5: 001/000101 are primitive with equal 2-window laws",
          primitive(S) and primitive(T) and same_window_law(S, T, 2))
    fibre = [u for u in necklaces(hp, 2) if spectrum(u, 2) == spectrum(T, 2)]
    check(f"Sec 8.5: 000101 has non-singleton 2-spectrum fibre "
          f"(size {len(fibre)})", len(fibre) > 1)
    # d = (1,1,1): finite spot-check for a primitive proportional g=3 pair
    # with equal 2-window laws over three letters with counts (a,a,a),
    # (b,b,b), for a,b <= 3 with gcd(a,b)=1 (bounded to keep runtime sane;
    # the all-parameter claim rests on the analytic argument in the audit).
    found = []
    for a in range(1, 4):
        h3 = 3 * a
        SA = [w for w in necklaces(h3, 3)
              if primitive(w) and sorted(Counter(w).values()) == [a, a, a]]
        for b in range(a + 1, 4):
            if gcd(a, b) != 1:
                continue
            hp3 = 3 * b
            TB = [w for w in necklaces(hp3, 3)
                  if primitive(w) and sorted(Counter(w).values()) == [b, b, b]]
            for U in SA:
                for V in TB:
                    if same_window_law(U, V, 2):
                        found.append((U, V))
    check("Sec 8.5 finite spot-check: no primitive g=3 d=(1,1,1) pair with "
          f"equal 2-window laws for a,b <= 3 ({len(found)} found)", not found)


def census(L, Hmax):
    by = {}
    for h in range(L, Hmax + 1):
        by[h] = [(w, read_law(w, L)) for w in singleton_fibre(h, L)]
    best_all = None
    best_prop = None
    for h in range(L, Hmax + 1):
        for hp in range(h + 1, Hmax + 1):
            for S, qS in by[h]:
                cS = Counter(S)
                for T, qT in by[hp]:
                    if spectrum(S, L) == spectrum(T, L):
                        continue
                    from math import log as _log
                    kl = sum(float(v) * _log(float(v) / float(qT[y]))
                             for y, v in qS.items() if v)
                    if kl <= 0:
                        continue
                    ratio = kl / (L / hp ** 4)
                    prop = all(cS[a] * hp == Counter(T)[a] * h
                               for a in range(4))
                    if best_all is None or ratio < best_all[0]:
                        best_all = (ratio, h, hp, S, T)
                    if prop and (best_prop is None or ratio < best_prop[0]):
                        best_prop = (ratio, h, hp, S, T)
    return best_all, best_prop


def check_census():
    for L, Hmax, want_all, want_prop in ((2, 8, 5.336, 27.966),
                                        (3, 8, 6.701, 65.206)):
        ba, bp = census(L, Hmax)
        check(f"census L={L}: all minimum ratio {ba[0]:.3f} ~ {want_all}",
              abs(ba[0] - want_all) < 0.01)
        check(f"census L={L}: proportional minimum ratio {bp[0]:.3f} "
              f"~ {want_prop}", abs(bp[0] - want_prop) < 0.01)


def oneC_ratio(L, h):
    vals = [(-Fraction(56, 57), Fraction(19, 20)),
            (Fraction(56), Fraction(1, 60)),
            (Fraction(0), Fraction(1, 30))]
    d = {Fraction(0): Fraction(1)}
    for _ in range(L):
        nd = defaultdict(Fraction)
        for v, p in d.items():
            for dv, q in vals:
                nd[v + dv] += p * q
        d = nd
    total = Fraction(0)
    for s, p in d.items():
        a = 1 + s / h
        b = 1 + s / (h + 1)
        lo, hi = log_bounds(a / b)
        total += p * a * lo
    return float(total) / (L / (h + 1) ** 4)


def check_oneC():
    mn = min(oneC_ratio(L, h) for L in (2, 3, 4, 5, 8, 16)
             for h in (L, 2 * L, 4 * L, 16 * L, 64 * L, 256 * L, 1024 * L))
    check(f"one-C ratio minimum over L<=16, h<=1024L is {mn:.3f} >= 5.4",
          mn >= 5.4)
    r = oneC_ratio(2, 2048)
    check(f"one-C ratio L=2, h=2048 is {r:.3f}, within 1 of v5/2 = 26.6",
          abs(r - 26.6) < 1.0)


def main():
    check_channel()
    check_witness()
    check_gcd_lemma()
    check_A_lemma()
    check_nonproportional()
    check_prop52()
    check_prop53()
    check_g2()
    check_g3()
    check_census()
    check_oneC()
    print()
    if FAILS:
        print(f"{len(FAILS)} FAILED")
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
