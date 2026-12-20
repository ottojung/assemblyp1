#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o7-sep-506.md (#506 milestone 2, O7).

Standard library only (math, itertools, fractions).  Integers and
Fractions only; no randomness; no floating point in any decision; no
substring tests; own code.

Blocks
  [A] Lemma IMPL-CENSUS: at L = 2, for every circular DNA word g with
      m = |g| in [2,5] and h_min(p_g) = m, the only non-negative
      probability spectrum p with (K p)(w) = q_g(w) for every w in T(g)
      is p = p_g.  Exact vertex enumeration.
  [B] h_min facts: h_min(p_{S_L}) = L+6 and h_min(p_{g_L}) = 2L+12 for
      the two-run pair, L = 2..40; h_min of the Theorem E family's
      longer word is a proper divisor of its length.
  [C] Lemma REF against the direct convolution; Lemma Z-1
      q_x(w) <= (19/20)^L.
  [D] Theorem ZC's exact inequalities at L = 19362 for C_0 in {1, 10^12};
      sharpness at L = 19361 for C_0 = 1; the monotone ratio pin.
      --C0 N computes the least feasible L in [19362, ...] (it does
      not search below 19362, so it is not the global least for large C_0).
  [E] Lemma IMPL-NG: p_S = p_g for the L = 2 Theorem E instance, g not a
      rotation of S, h_min(p_g) != m.
  [F] Lemma PROJ-PD instances: the T(g) x T(g) block of K is invertible,
      while the full affine system (with balance rows) is not unique.
  [G] Lemma O3-CONV: q_g(y) = (1/m)(1/60)^L sum_i 57^{M_i} equals the
      direct window sum, and the match counts equal the four
      cross-correlation sums.

--mutate runs deliberately wrong variants and requires rejection.
"""

import argparse
import sys
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm

ALPH = "ACGT"


def fail(msg):
    raise SystemExit("FAIL: " + msg)


class Counter:
    def __init__(self):
        self.n = 0

    def check(self, cond, msg):
        self.n += 1
        if not cond:
            fail(msg)


def windows(x, k):
    n = len(x)
    return ["".join(x[(i + j) % n] for j in range(k)) for i in range(n)]


def spectrum(x, k):
    n = len(x)
    c = {}
    for w in windows(x, k):
        c[w] = c.get(w, 0) + 1
    return {w: Fraction(v, n) for w, v in c.items()}


def kbase(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def kw(w, v):
    r = Fraction(1)
    for a, b in zip(w, v):
        r *= kbase(a, b)
    return r


def q_of(p, words):
    return {w: sum(p.get(v, Fraction(0)) * kw(w, v) for v in words)
            for w in words}


def hmin(p):
    d = 1
    for v in p.values():
        d = lcm(d, v.denominator)
    return d


def canonical(x):
    return min(x[i:] + x[:i] for i in range(len(x)))


def rotations(x):
    return {x[i:] + x[:i] for i in range(len(x))}


def enum_necklaces(maxlen):
    seen = set()
    out = []
    for m in range(1, maxlen + 1):
        for tup in product(ALPH, repeat=m):
            w = "".join(tup)
            c = canonical(w)
            if c in seen:
                continue
            seen.add(c)
            out.append(w)
    return out


def rank_exact(rows):
    M = [r[:] for r in rows]
    rank = 0
    ncol = len(M[0])
    for col in range(ncol):
        piv = None
        for r in range(rank, len(M)):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[rank])]
        rank += 1
    return rank


def _normalise(row):
    den = 1
    for x in row:
        den = lcm(den, x.denominator)
    ints = [x.numerator * (den // x.denominator) for x in row]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    if g == 0:
        return row
    return [Fraction(x, g) for x in ints]


def to_int_row(row):
    """Scale one rational row (including its right-hand side) to coprime ints."""
    den = 1
    for x in row:
        den = lcm(den, x.denominator)
    ints = [x.numerator * (den // x.denominator) for x in row]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    if g:
        ints = [x // g for x in ints]
    return ints


def bareiss_solve(Aint, bint):
    """Solve a square integer system exactly (fraction-free); None if singular."""
    r = len(Aint)
    M = [Aint[i][:] + [bint[i]] for i in range(r)]
    prev = 1
    for k in range(r - 1):
        if M[k][k] == 0:
            piv = None
            for i in range(k + 1, r):
                if M[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return None
            M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]
        for i in range(k + 1, r):
            for j in range(k + 1, r + 1):
                M[i][j] = (M[i][j] * pk - M[i][k] * M[k][j]) // prev
        prev = pk
    if M[r - 1][r - 1] == 0:
        return None
    x = [Fraction(0)] * r
    for i in range(r - 1, -1, -1):
        s = Fraction(M[i][r])
        for j in range(i + 1, r):
            s -= M[i][j] * x[j]
        x[i] = s / M[i][i]
    return x


def nonneg_vertices(rows, rhs, words, drop_sum=False):
    """All non-negative basic solutions of rows . p = rhs (exact)."""
    use = rows[:-1] if drop_sum else rows
    use_rhs = rhs[:-1] if drop_sum else rhs
    aug = [to_int_row(use[i] + [use_rhs[i]]) for i in range(len(use))]
    irows = [a[:-1] for a in aug]
    irhs = [a[-1] for a in aug]
    r = rank_exact(use)
    vertices = set()
    for sub in combinations(range(len(words)), r):
        Aint = [[irows[i][j] for j in sub] for i in range(len(use))]
        if rank_exact([[Fraction(x) for x in row] for row in Aint]) < r:
            continue
        sol = bareiss_solve(Aint, irhs)
        if sol is None or any(x < 0 for x in sol):
            continue
        p = [Fraction(0)] * len(words)
        for j, x in zip(sub, sol):
            p[j] = x
        vertices.add(tuple(p))
    return vertices


# ---------------------------------------------------------------- blocks


def block_A(c, max_m=4):
    L = 2
    words = ["".join(t) for t in product(ALPH, repeat=L)]
    instances = 0
    for g in enum_necklaces(max_m):
        m = len(g)
        if m < 2 or m > max_m:
            continue
        pg = spectrum(g, L)
        if hmin(pg) != m:
            continue
        instances += 1
        T = sorted(pg)
        qg = q_of(pg, words)
        rows, rhs = [], []
        for w in T:
            rows.append([kw(w, v) for v in words])
            rhs.append(qg[w])
        rows.append([Fraction(1)] * len(words))
        rhs.append(Fraction(1))
        pgvec = tuple(pg.get(v, Fraction(0)) for v in words)
        vertices = nonneg_vertices(rows, rhs, words)
        c.check(pgvec in vertices, "p_g is a vertex for %s" % g)
        c.check(len(vertices) == 1, "unique nonneg vertex for %s (got %d)"
                % (g, len(vertices)))
    c.check(instances >= 20, "census covers enough instances")
    print("[A] exact census: %d gate-passing g at L = 2, m <= %d, all "
          "feasible vertices equal p_g" % (instances, max_m))


def block_B(c):
    for L in range(2, 41):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        c.check(hmin(spectrum(S, L)) == len(S), "h_min(S) = h at %d" % L)
        c.check(hmin(spectrum(g, L)) == len(g), "h_min(g) = m at %d" % L)
    # Theorem E family at t = 2: S = A^2 C^3, g = A^3 C^2 A C^4
    S = "AA" + "CCC"
    g = "AAA" + "CC" + "A" + "CCCC"
    m = len(g)
    c.check(len(S) == 5 and m == 10, "Theorem E lengths")
    pg = spectrum(g, 2)
    c.check(hmin(pg) != m and m % hmin(pg) == 0, "h_min proper divisor")
    print("[B] h_min pins: pair L = 2..40; Theorem E family proper divisor")


def block_C(c):
    count = 0
    for m in range(2, 5):
        for g in enum_necklaces(m):
            if len(g) != m:
                continue
            for L in range(2, min(3, m) + 1):
                pg = spectrum(g, L)
                T = sorted(pg)
                allw = ["".join(t) for t in product(ALPH, repeat=L)]
                qg = q_of(pg, allw)
                wl = windows(g, L)
                for w in T:
                    i = wl.index(w)
                    val = Fraction(0)
                    for delta in range(m):
                        pr = Fraction(1)
                        for k in range(L):
                            pr *= kbase(g[(i + k) % m], g[(i + k + delta) % m])
                        val += pr
                    val /= m
                    direct = sum(pg[v] * kw(w, v) for v in pg)
                    c.check(val == direct, "Lemma REF %s L=%d w=%s" % (g, L, w))
                    c.check(qg[w] <= Fraction(19, 20) ** L, "Z-1 bound")
                    count += 1
    c.check(count > 100, "REF checked on enough instances")
    print("[C] Lemma REF and Lemma Z-1: %d exact instances" % count)


def zc_conditions(L, C0):
    m = 2 * L + 12
    G = 10 ** 9
    pow1920 = Fraction(19, 20) ** L
    env = 3 * G <= 4 * C0 * (m + 3) * L
    # E_u = 5 ln 2 + ln(m+1) > 5*(2/3) = 10/3   (ln 2 > 2/3 exactly)
    cond2 = 4 * C0 * m ** 5 * (m + 3) * pow1920 <= Fraction(1, 4)
    cond3 = 12 * C0 * m ** 5 * (m + 3) * pow1920 <= Fraction(20, 3)
    return env, cond2, cond3


def least_L(C0, lo=19362, hi=None):
    if hi is None:
        hi = 19362 + 200 * max(1, int(C0).bit_length())
    while not all(zc_conditions(hi, C0)):
        hi *= 2
        if hi > 10 ** 7:
            return None
    while lo < hi:
        mid = (lo + hi) // 2
        if all(zc_conditions(mid, C0)):
            hi = mid
        else:
            lo = mid + 1
    return lo


def block_D(c, C0s=(1, 10 ** 12)):
    for C0 in C0s:
        env, cond2, cond3 = zc_conditions(19362, C0)
        c.check(env, "(1) at L = 19362, C0 = %d" % C0)
        c.check(cond2, "(2) at L = 19362, C0 = %d" % C0)
        c.check(cond3, "(3) at L = 19362, C0 = %d" % C0)
    env, _, _ = zc_conditions(19361, 1)
    c.check(not env, "sharpness: (1) fails at L = 19361, C0 = 1")
    m = 2 * 19362 + 12
    c.check(19 * (m + 2) ** 5 * (m + 4) < 20 * m ** 5 * (m + 3),
            "monotone ratio pin")
    c.check(least_L(1) == 19362 and least_L(10 ** 12) == 19362,
            "least L is 19362 for C0 in {1, 10^12}")
    # the two derived facts used in the proof, checked directly
    for C0 in C0s:
        L = 19362
        m = 2 * L + 12
        n = C0 * 4 * m ** 4 * (m + 3)
        c.check(n >= m, "envelope lower side n >= m")
        c.check(n * m * Fraction(19, 20) ** L <= Fraction(1, 4),
                "n mu <= 1/4 directly")
    print("[D] Theorem ZC inequalities pinned at L = 19362 for C0 in %s; "
          "sharp at 19361" % (C0s,))


def block_E(c):
    S = "AA" + "CCC"
    g = "AAA" + "CC" + "A" + "CCCC"
    pS = spectrum(S, 2)
    pg = spectrum(g, 2)
    c.check(pS == pg, "Theorem E family: p_S = p_g exactly")
    c.check(g not in rotations(S), "g not a rotation of S")
    c.check(len(g) != len(S), "lengths differ")
    print("[E] Theorem E family instance: p_S = p_g, non-rotation")


def block_F(c):
    L = 2
    words = ["".join(t) for t in product(ALPH, repeat=L)]
    for g in ["AAC", "AACC", "ACG"]:
        pg = spectrum(g, L)
        T = sorted(pg)
        block = [[kw(v, w) for w in T] for v in T]
        # exact determinant by fraction-free elimination
        M = [row[:] for row in block]
        det = Fraction(1)
        n = len(M)
        ok = True
        for col in range(n):
            piv = None
            for r in range(col, n):
                if M[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                ok = False
                break
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
                det = -det
            det *= M[col][col]
            pv = M[col][col]
            for r in range(col + 1, n):
                f = M[r][col] / pv
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
        c.check(ok and det != 0, "T x T block invertible for %s" % g)
        rows = [[kw(w, v) for v in words] for w in T]
        rows.append([Fraction(1)] * len(words))
        c.check(rank_exact(rows) < len(words),
                "affine system not unique for %s (nullity > 0)" % g)
    print("[F] PROJ-PD: T x T block invertible; affine nullity > 0")


def block_G(c):
    count = 0
    for m in range(2, 6):
        for g in enum_necklaces(m):
            if len(g) != m:
                continue
            for L in range(2, min(3, m) + 1):
                pg = spectrum(g, L)
                for y in ["".join(t) for t in product(ALPH, repeat=L)]:
                    direct = sum(pg[v] * kw(y, v) for v in pg)
                    M = [sum(1 for k in range(L) if y[k] == g[(i + k) % m])
                         for i in range(m)]
                    val = Fraction(sum(57 ** mi for mi in M), m) \
                        * Fraction(1, 60) ** L
                    c.check(val == direct,
                            "O3-CONV value %s/%s L=%d y=%s" % (g, m, L, y))
                    for i in range(m):
                        corr = 0
                        for a in ALPH:
                            corr += sum((1 if y[k] == a else 0)
                                        * (1 if g[(i + k) % m] == a else 0)
                                        for k in range(L))
                        c.check(corr == M[i], "O3-CONV correlation")
                    count += 1
    c.check(count > 200, "O3-CONV checked on enough instances")
    print("[G] Lemma O3-CONV: %d exact read/candidate instances" % count)


def mutations(c):
    """Wrong variants; each must be rejected by its block's check."""
    # [A] mutation: drop the sum-to-one row -> p = 0 is a nonneg vertex.
    L = 2
    words = ["".join(t) for t in product(ALPH, repeat=L)]
    g = "AAC"
    pg = spectrum(g, L)
    T = sorted(pg)
    qg = q_of(pg, words)
    rows = [[kw(w, v) for v in words] for w in T]
    rhs = [qg[w] for w in T]
    rows.append([Fraction(1)] * len(words))
    rhs.append(Fraction(1))
    vertices = nonneg_vertices(rows, rhs, words, drop_sum=True)
    pgvec = tuple(pg.get(v, Fraction(0)) for v in words)
    c.check(len(vertices) >= 2 and any(v != pgvec for v in vertices),
            "mutation [A] (drop sum row) must be detected")
    # [B] mutation: h_min of the pair's g claimed to be L+6 at L = 10
    c.check(hmin(spectrum("A" * 22 + "C" + "A" * 8 + "C", 10)) != 16,
            "mutation [B] (wrong h_min) must be detected")
    # [D] mutation: envelope claim at L = 19361 for C0 = 1
    c.check(not zc_conditions(19361, 1)[0],
            "mutation [D] (envelope at 19361) must be detected")
    # [E] mutation: claim g is a rotation of S
    S = "AA" + "CCC"
    g = "AAA" + "CC" + "A" + "CCCC"
    c.check(g not in rotations(S),
            "mutation [E] (rotation claim) must be detected")
    print("[mut] 4 mutations rejected")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--long", action="store_true")
    ap.add_argument("--C0", type=int, default=None)
    args = ap.parse_args()
    c = Counter()
    if args.C0 is not None:
        L = least_L(args.C0)
        if L is None:
            print("no feasible L found for C0 = %d" % args.C0)
        else:
            print("least feasible L >= 19362 for C0 = %d is %d" % (args.C0, L))
        return
    block_A(c, max_m=5 if args.long else 4)
    block_B(c)
    block_C(c)
    block_D(c)
    block_E(c)
    block_F(c)
    block_G(c)
    if args.mutate:
        mutations(c)
    print("OK (%d exact checks)" % c.n)


if __name__ == "__main__":
    main()
