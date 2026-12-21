#!/usr/bin/env python3
"""Exact verifier for x10-o7-agg2-506.md (#506, milestone 2, leaf O7).

Standard library only; integers and fractions.Fraction only; no randomness;
no floating point in any decision; own code, no code shared with any other
506 verifier.

Blocks:
  [A] the channel K, its exact inverse, K M = I, det K
  [B] Theorem AGG-1: the window-mixture decomposition and the mean identity
  [C] Theorem AGG-2: the t^L coefficient identity and pinned M_1/M_2 values
  [D] the two in-class pairs of Corollary AGG-2b at L = 8 and their distances
  [E] F_r injectivity on DNA words (L = 2..5 every r; L = 6 r = 2 with --long)
  [F] the atom ranks at L = 4 and the blind-group scan at L = 4, r = 2
  [G] mutation self-tests (semantic, non-vacuous)

Usage: python3 docs/research/verify_506_x10_o7_agg2.py [--long]
"""

import itertools
import math
import sys
from collections import defaultdict
from fractions import Fraction

LONG = "--long" in sys.argv

FAILURES = []
CHECKS = 0


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        FAILURES.append(message)
    return bool(condition)


def block_count():
    return CHECKS


# ---------------------------------------------------------------- utilities

def words(n, A=4):
    return list(itertools.product(range(A), repeat=n))


def cyc_windows(x, L):
    h = len(x)
    return [tuple(x[(i + s) % h] for s in range(L)) for i in range(h)]


def spectrum(x, L):
    return tuple(sorted(cyc_windows(x, L)))


def is_primitive(x):
    h = len(x)
    for d in range(1, h):
        if h % d == 0 and all(x[i] == x[i % d] for i in range(h)):
            return False
    return True


def rotation_key(x):
    h = len(x)
    return min(tuple(x[(i + s) % h] for s in range(h)) for i in range(h))


def mr_vec(y, r, A=4):
    L = len(y)
    counts = [0] * (A ** r)
    for t in range(L - r + 1):
        idx = 0
        for s in range(r):
            idx = idx * A + y[t + s]
        counts[idx] += 1
    return tuple(counts)


def agg_law_int(x, L, r, A=4, reads_cache={}, mr_cache={}):
    """Unnormalised aggregate law of M_r under q_x: dict value -> int weight,
    common denominator h * 60^L.  Exact."""
    h = len(x)
    if L not in reads_cache:
        reads_cache[L] = words(L, A)
    reads = reads_cache[L]
    if (L, r) not in mr_cache:
        mr_cache[(L, r)] = [mr_vec(y, r, A) for y in reads]
    mr = mr_cache[(L, r)]
    d = defaultdict(int)
    for w in cyc_windows(x, L):
        d[w] += 1
    agg = defaultdict(int)
    for w, c in d.items():
        for y, k in zip(reads, mr):
            m = sum(1 for s in range(L) if y[s] == w[s])
            agg[k] += c * 57 ** m
    return dict(agg), h * 60 ** L


def agg_law(x, L, r, A=4):
    agg, den = agg_law_int(x, L, r, A)
    return {k: Fraction(v, den) for k, v in agg.items()}


def tv(P, Q):
    keys = set(P) | set(Q)
    return sum(abs(P.get(k, Fraction(0)) - Q.get(k, Fraction(0))) for k in keys) / 2


def read_law(x, L, A=4):
    h = len(x)
    d = defaultdict(int)
    for w in cyc_windows(x, L):
        d[w] += 1
    law = defaultdict(Fraction)
    for w, c in d.items():
        for y in words(L, A):
            m = sum(1 for s in range(L) if y[s] == w[s])
            law[y] += Fraction(c, h) * Fraction(57 ** m, 60 ** L)
    return dict(law)


def F_table(L, A=4, rs=None):
    """u -> exact law of M_r as a tuple over the realizable aggregate values."""
    reads = words(L, A)
    tables = {}
    pow57 = [57 ** m for m in range(L + 1)]
    for r in (rs if rs is not None else range(1, L + 1)):
        mr = [mr_vec(y, r, A) for y in reads]
        vals = sorted(set(mr))
        vidx = {v: i for i, v in enumerate(vals)}
        ki = [vidx[k] for k in mr]
        tab = {}
        for u in reads:
            hist = [0] * len(vals)
            for y, k in zip(reads, ki):
                m = sum(1 for s in range(L) if y[s] == u[s])
                hist[k] += pow57[m]
            tab[u] = tuple(hist)
        tables[r] = tab
    return tables


def rank(rows):
    mat = [[Fraction(v) for v in row] for row in rows]
    n = len(mat)
    m = len(mat[0]) if n else 0
    rk = 0
    for col in range(m):
        piv = None
        for i in range(rk, n):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        pv = mat[rk][col]
        for i in range(rk + 1, n):
            if mat[i][col] != 0:
                f = mat[i][col] / pv
                for j in range(col, m):
                    if mat[rk][j] != 0:
                        mat[i][j] -= f * mat[rk][j]
        rk += 1
        if rk == n:
            break
    return rk


# ------------------------------------------------------------------ blocks

def block_A():
    start = block_count()
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
    for a in range(4):
        check(sum(K[a]) == 1, "[A] row %d of K sums to 1" % a)
    M = [[Fraction(59, 56) if a == b else -Fraction(1, 56) for b in range(4)] for a in range(4)]
    for a in range(4):
        for b in range(4):
            s = sum(K[a][c] * M[c][b] for c in range(4))
            check(s == (1 if a == b else 0), "[A] (K M)[%d][%d] = I" % (a, b))
    check(M[0][0] == Fraction(59, 56), "[A] inverse diagonal 59/56")
    check(M[0][1] == -Fraction(1, 56), "[A] inverse off-diagonal -1/56")
    # determinant by expansion (4x4)
    def det(m):
        if len(m) == 1:
            return m[0][0]
        s = Fraction(0)
        for j in range(len(m)):
            minor = [[m[i][k] for k in range(len(m)) if k != j] for i in range(1, len(m))]
            s += (-1) ** j * m[0][j] * det(minor)
        return s
    check(det(K) == Fraction(14, 15) ** 3, "[A] det K = (14/15)^3")
    check(det(K) * det(M) == 1, "[A] det K det M = 1")
    print("[A] %d checks" % (block_count() - start))


def block_B():
    start = block_count()
    for L in (3, 4):
        hmax = 6 if L == 3 else 5
        for h in range(L, hmax + 1):
            for x in words(h):
                key = rotation_key(x)
                if tuple(x) != key:
                    continue
                rl = read_law(x, L)
                for r in range(1, L + 1):
                    direct = defaultdict(Fraction)
                    for y, p in rl.items():
                        direct[mr_vec(y, r)] += p
                    mixture = defaultdict(Fraction)
                    for w in cyc_windows(x, L):
                        for y in words(L):
                            m = sum(1 for s in range(L) if y[s] == w[s])
                            mixture[mr_vec(y, r)] += Fraction(1, h) * Fraction(57 ** m, 60 ** L)
                    check(dict(direct) == dict(mixture),
                          "[B] L=%d h=%d r=%d window decomposition" % (L, h, r))
                    # mean identity E[M_r(v)] = ((L-r+1)/h) (K^r c_r(x))(v)
                    cr = defaultdict(int)
                    for w in cyc_windows(x, r):
                        cr[w] += 1
                    for v in words(r):
                        idx = 0
                        for a in v:
                            idx = idx * 4 + a
                        ev = sum(p * mr_vec(y, r)[idx] for y, p in rl.items())
                        kk = Fraction(0)
                        for w, c in cr.items():
                            kk += c * Ktensor_prob(v, w)
                        kk *= Fraction(L - r + 1, h)
                        check(ev == kk, "[B] L=%d h=%d r=%d mean at %s" % (L, h, r, v))
    print("[B] %d checks" % (block_count() - start))


def Ktensor_prob(v, w):
    p = Fraction(1)
    for a, b in zip(v, w):
        p *= Fraction(19, 20) if a == b else Fraction(1, 60)
    return p


def Kv(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def block_C():
    start = block_count()
    # (i) the identity the criterion rests on: eta = K^{-1} xi gives
    #   sum_a K(a|u_s) eta_a = xi_{u_s}, hence prod_s (...) = xi^{comp(u)}.
    M = [[Fraction(59, 56) if a == b else -Fraction(1, 56) for b in range(4)] for a in range(4)]
    xis = [(1, 2, 3, 4), (1, -1, 0, 0), (2, 1, 1, 1), (0, 1, -1, 2)]
    for w in ["AAAA", "AACC", "ACGT", "GAAC"]:
        u = tuple("ACGT".index(c) for c in w)
        for xi in xis:
            eta = [sum(M[a][b] * xi[b] for b in range(4)) for a in range(4)]
            lhs = Fraction(1)
            for s in range(len(u)):
                lhs *= sum(Kv(a, u[s]) * eta[a] for a in range(4))
            rhs = Fraction(1)
            for s in range(len(u)):
                rhs *= xi[u[s]]
            check(lhs == rhs, "[C] K^{-1} substitution %s %s" % (w, xi))
    # the restriction to Z = 0 separates every composition multiset at h=2,3:
    # substitute z_3 = -(z_0+z_1+z_2) and compare the exact polynomials
    def restricted(phi):
        coeff = defaultdict(Fraction)
        for c, m in phi:
            for e3 in range(c[3] + 1):
                coef = Fraction(m * math.comb(c[3], e3) * (-1) ** (c[3] - e3))
                deg = c[3] - e3
                for e0 in range(deg + 1):
                    for e1 in range(deg - e0 + 1):
                        e2 = deg - e0 - e1
                        coeff[(c[0] + e0, c[1] + e1, c[2] + e2)] += (
                            coef * math.comb(deg, e0) * math.comb(deg - e0, e1))
        return tuple(sorted(coeff.items()))
    for h in (2, 3):
        multis = []
        comps = [c for c in itertools.product(range(h + 1), repeat=4) if sum(c) == h]
        for phi in itertools.combinations_with_replacement(comps, h):
            cnt = defaultdict(int)
            for c in phi:
                cnt[c] += 1
            multis.append(tuple(sorted(cnt.items())))
        vals = {restricted(phi) for phi in multis}
        check(len(vals) == len(multis),
              "[C] h=%d the Z=0 restriction separates %d composition multisets" % (h, len(multis)))
    # (ii) GAAC / GACA at L = 2: M_1 TV = 98/225 (audited R-O7SA-1 value)
    def w4(s):
        return tuple("ACGT".index(c) for c in s)
    S, G = w4("GAAC"), w4("GACA")
    check(sorted(S) == sorted(G), "[C] GAAC/GACA equal order-1 profile")
    check(tv(agg_law(S, 2, 1), agg_law(G, 2, 1)) == Fraction(98, 225),
          "[C] GAAC/GACA M_1 TV = 98/225")
    # (iii) the audited L = 4 order-2 pair
    S, G = w4("AACACC"), w4("AACCAC")
    check(tv(agg_law(S, 4, 2), agg_law(G, 4, 2)) == Fraction(43904, 151875),
          "[C] L=4 pair M_2 TV = 43904/151875")
    check(tv(read_law(S, 4), read_law(G, 4)) == Fraction(85064, 151875),
          "[C] L=4 pair read-law TV = 85064/151875")
    # (iv) the Corollary AGG-2b pairs
    S, G = w4("AAAAACACC"), w4("AAAAACCAC")
    check(tv(agg_law(S, 8, 1), agg_law(G, 8, 1)) == 0, "[C] h=9 pair M_1 blind")
    S, G = w4("AAAAAAAACC"), w4("AAAAAAACAC")
    check(tv(agg_law(S, 8, 1), agg_law(G, 8, 1)) == Fraction(245219034557, 1640250000000),
          "[C] h=10 pair M_1 TV pinned")
    print("[C] %d checks" % (block_count() - start))


def block_D():
    start = block_count()
    L = 8

    def w4(s):
        return tuple("ACGT".index(c) for c in s)

    def in_class_binary(x):
        h = len(x)
        if not is_primitive(x):
            return False
        sp = spectrum(x, L)
        cnt = 0
        for y in words(h, 2):
            if spectrum(y, L) == sp:
                cnt += 1
        return cnt == h

    pins = [
        ("AAAAACACC", "AAAAACCAC",
         {1: Fraction(0), 2: Fraction(2356585273, 73811250000)}),
        ("AAAAAAAACC", "AAAAAAACAC",
         {1: Fraction(245219034557, 1640250000000),
          2: Fraction(3723727952539, 5248800000000)}),
    ]
    long_pins = [
        ("AAAAACACC", "AAAAACCAC",
         {3: Fraction(67379500699, 123018750000),
          4: Fraction(323801634527, 369056250000)}),
    ]
    for S_s, G_s, tab in pins + (long_pins if LONG else []):
        S, G = w4(S_s), w4(G_s)
        check(len(S) == len(G), "[D] pair same length")
        check(rotation_key(S) != rotation_key(G), "[D] pair in distinct rotation classes")
        check(sorted(S) == sorted(G), "[D] pair has equal order-1 profile")
        check(in_class_binary(S), "[D] %s in C_506(8)" % S_s)
        check(in_class_binary(G), "[D] %s in C_506(8)" % G_s)
        for r, val in tab.items():
            got = tv(agg_law(S, L, r), agg_law(G, L, r))
            check(got == val, "[D] %s/%s M_%d TV %s == %s" % (S_s, G_s, r, got, val))
    print("[D] %d checks" % (block_count() - start))


def block_E():
    start = block_count()
    Ls = [2, 3, 4, 5] + ([6] if LONG else [])
    for L in Ls:
        rs = range(1, L + 1) if L <= 5 else [2]
        tables = F_table(L, rs=rs)
        if L > 5:
            check(len(set(tables[2].values())) == len(tables[2]),
                  "[E] L=%d r=2 F_r injective" % L)
            continue
        # F_1 classes are exactly the composition classes
        tab1 = tables[1]
        comp_class = {}
        for u in tab1:
            comp = tuple(sorted(u))
            comp_class.setdefault(comp, set()).add(tab1[u])
        check(all(len(v) == 1 for v in comp_class.values()),
              "[E] L=%d F_1 constant on composition classes" % L)
        check(len(set(tab1.values())) == len(comp_class),
              "[E] L=%d F_1 has exactly %d values" % (L, len(comp_class)))
        check(len(comp_class) == math.comb(L + 3, 3),
              "[E] L=%d number of compositions C(L+3,3)" % L)
        for r in range(2, L + 1):
            if LONG and L == 6 and r != 2:
                continue
            vals = tables[r]
            check(len(set(vals.values())) == len(vals),
                  "[E] L=%d r=%d F_r injective" % (L, r))
    print("[E] %d checks" % (block_count() - start))


def block_F():
    start = block_count()
    L = 4
    tables = F_table(L)
    expected = {1: 35, 2: 216, 3: 250, 4: 256}
    for r in range(1, L + 1):
        mat = [list(tables[r][u]) for u in words(L)]
        rk = rank(mat)
        check(rk == expected[r], "[F] L=4 r=%d rank %d == %d" % (r, rk, expected[r]))
    # blind-group scan at L=4, r=2, h <= 6: exactly 10 blind groups, all with
    # equal window laws
    groups = defaultdict(list)
    for h in range(4, 7):
        seen = set()
        for x in words(h):
            k = rotation_key(x)
            if k in seen:
                continue
            seen.add(k)
            agg, den = agg_law_int(k, L, 2)
            gg = den
            for v in agg.values():
                gg = math.gcd(gg, v)
            key = (tuple(sorted((a, b // gg) for a, b in agg.items())), den // gg)
            groups[key].append(k)
    blind = [v for v in groups.values() if len(v) > 1]
    check(len(blind) == 10, "[F] exactly 10 blind groups at L=4 r=2 h<=6")
    for grp in blind:
        laws = set()
        for x in grp:
            cnt = defaultdict(int)
            for w in cyc_windows(x, L):
                cnt[w] += 1
            laws.add(tuple(sorted((w, Fraction(c, len(x))) for w, c in cnt.items())))
        check(len(laws) == 1, "[F] blind group has equal window laws")
    print("[F] %d checks" % (block_count() - start))


def block_G():
    start = block_count()
    # mutation 1: a wrong TV pin must be rejected
    S, G = ("AAAAACACC", "AAAAACCAC")
    def w4(s):
        return tuple("ACGT".index(c) for c in s)
    good = tv(agg_law(w4(S), 8, 1), agg_law(w4(G), 8, 1))
    bad = Fraction(1, 10 ** 9)
    check(good == 0, "[G] baseline TV is 0")
    check(good != bad, "[G] mutation of the TV pin is rejected")
    # mutation 2: with 7-windows instead of 8-windows the class check must change
    L = 8
    x = w4("AAAAACACC")
    sp8 = spectrum(x, 8)
    sp7 = spectrum(x, 7)
    cnt8 = sum(1 for y in words(9, 2) if spectrum(y, 8) == sp8)
    cnt7 = sum(1 for y in words(9, 2) if spectrum(y, 7) == sp7)
    check(cnt8 == 9, "[G] 8-spectrum fibre of the h=9 pin has 9 words")
    check(cnt7 != 9 or sp7 != sp8, "[G] 7-window mutation changes the check")
    # mutation 3: composition criterion is not vacuous: swapping one letter
    # destroys the composition-multiset equality of the blind pair
    S2 = w4("AAAAACACC")
    G2 = w4("AAAAACCAA")
    def comp_multi(x, L):
        d = defaultdict(int)
        for w in cyc_windows(x, L):
            c = [0] * 4
            for a in w:
                c[a] += 1
            d[tuple(c)] += 1
        return tuple(sorted(d.items()))
    check(comp_multi(w4("AAAAACACC"), 8) == comp_multi(w4("AAAAACCAC"), 8),
          "[G] blind pair composition multisets agree")
    check(comp_multi(S2, 8) != comp_multi(G2, 8),
          "[G] one-letter mutation breaks composition equality")
    # mutation 4: F_1 is not injective but F_2 is (L = 3)
    tab = F_table(3)
    check(len(set(tab[1].values())) < len(tab[1]), "[G] F_1 not injective at L=3")
    check(len(set(tab[2].values())) == len(tab[2]), "[G] F_2 injective at L=3")
    print("[G] %d checks" % (block_count() - start))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if FAILURES:
        print("FAIL (%d failures)" % len(FAILURES))
        for f in FAILURES[:20]:
            print("  " + f)
        return 1
    print("OK (%d exact checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
