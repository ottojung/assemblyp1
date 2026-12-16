#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-c2-506.md (#506 milestone 2).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.  Blocks:

  A. C2-FORM and C2-DEFECT on displayed examples: the reduction S = X A,
     T = X X with A an anagram of X, and the exact defect equations
     n11(S,s) - n11(T,s) = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}.
  B. The anagram strengthening is false: exact m = 7, L = 6 witness, its
     minimality for m <= 6, and that it is not in the arc family for any d.
  C. Regime G >= L: on the checked range every lag-valid gap word z is a
     rotation of P (finite evidence), the m = 19 instance has exactly three
     lag-valid z, and a rotation of P with a bad spectrum exists.
  D. Regime G < L: the K = 0 case (G = L-1) is spectrum-proportional for
     every u, and a prefix instance with K >= 1 is spectrum-bad without the
     lag hypothesis (so the lags do real work there).
  E. c = 3 setup identities on a displayed configuration: the period
     relations and the gap/overlap balance.
"""

import itertools
import sys
from collections import Counter

CHECKS = 0
FAILS = 0


def check(cond, msg):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        print("FAIL:", msg)


def spectrum(w, L):
    m = len(w)
    return Counter(tuple(w[(i + j) % m] for j in range(L)) for i in range(m))


def lag_pairs(w, s):
    m = len(w)
    return Counter((w[i], w[(i + s) % m]) for i in range(m))


def n11(w, s):
    m = len(w)
    return sum(1 for i in range(m) if w[i] == 1 and w[(i + s) % m] == 1)


def primitive(w):
    n = len(w)
    return all(w != w[:p] * (n // p) for p in range(1, n) if n % p == 0)


def anagrams(P):
    G = len(P)
    ones = sum(P)
    for pos in itertools.combinations(range(G), ones):
        z = [0] * G
        for i in pos:
            z[i] = 1
        yield tuple(z)


def rotations(P):
    G = len(P)
    return {tuple(P[(i + j) % G] for j in range(G)) for i in range(G)}


def arc_data(m, d, u):
    """Return (w, P, v, r) for the two-arc classification data."""
    r = m % d
    q = m // d
    w = tuple((u * (q + 2))[:m])
    G = m - d
    return w, w[:G], w[G:m], r


# ---------------------------------------------------------------------------
# Block A: C2-FORM and C2-DEFECT
# ---------------------------------------------------------------------------

def block_A():
    # The m = 19 end-swap example of the two-arc note (G >= L).
    m, d, L = 19, 2, 16
    u = (1, 0)
    w, P, v, r = arc_data(m, d, u)
    z = tuple(map(int, "10101010101010110"))
    X = w
    A = v + z
    S = w + v + z
    T = w + w
    check(len(S) == 2 * m and len(T) == 2 * m, "A: lengths")
    check(sorted(A) == sorted(X), "A: A is an anagram of X")
    check(S == X + A and T == X + X, "A: S = XA, T = XX")
    p = lambda i: u[i % d]
    check(all(w[i] == p(i) for i in range(m)), "A: w = p[0:m]")
    check(all(P[i] == p(i) for i in range(len(P))), "A: P = p[0:G]")
    check(all(v[i] == u[(i + r) % d] for i in range(d)), "A: v = rot_r(u)")
    check(S == tuple(p(i) for i in range(m + d)) + z, "A: S = p[0:m+d] + z")
    check(spectrum(S, L) == spectrum(T, L), "A: spectrum proportional (m=19)")
    check(all(lag_pairs(S, s) == lag_pairs(T, s) for s in range(L)),
          "A: lag-valid (m=19)")

    # C2-DEFECT: n11 difference equals the defect expression, for every
    # (m, d, u, z) with m <= 8.
    for m in range(2, 9):
        for d in range(1, m):
            for u in itertools.product((0, 1), repeat=d):
                w, P, v, r = arc_data(m, d, u)
                T = w + w
                for z in anagrams(P):
                    S = w + v + z
                    A = v + z
                    b = [A[j] - w[j] for j in range(m)]
                    check(sum(b) == 0, "A: defect sums to zero")
                    for s in range(1, m):
                        lhs = n11(S, s) - n11(T, s)
                        lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
                        quad = sum(b[j] * b[j + s] for j in range(m - s))
                        check(lhs == lin + quad,
                              "A: defect equation m=%d d=%d u=%s z=%s s=%d" % (m, d, u, z, s))


# ---------------------------------------------------------------------------
# Block B: the anagram strengthening is false
# ---------------------------------------------------------------------------

def block_B():
    X = tuple(map(int, "0001011"))
    A = tuple(map(int, "0001101"))
    m, L = 7, 6
    S, T = X + A, X + X
    check(L * 6 > 5 * m, "B: L = 6 is above the 5m/6 threshold")
    check(sorted(A) == sorted(X), "B: A is an anagram of X")
    check(all(lag_pairs(S, s) == lag_pairs(T, s) for s in range(L)),
          "B: every lag s < L agrees with XX")
    check(spectrum(S, L) != spectrum(T, L), "B: the length-L spectra differ")
    check(primitive(X), "B: X is primitive")
    # not in the two-arc family for any d
    in_family = False
    for d in range(1, m):
        w, P, v, r = arc_data(m, d, X)
        if X != w:
            continue
        if A[:d] == v and sorted(A[d:]) == sorted(P):
            in_family = True
    check(not in_family, "B: not a two-arc tuple for any d")
    # minimality: no counterexample for m <= 6
    for mm in range(2, 7):
        for Xt in itertools.product((0, 1), repeat=mm):
            Xc = tuple(Xt)
            if Xc != min(tuple(Xc[i:] + Xc[:i]) for i in range(mm)):
                continue
            for Ac in anagrams(Xc):
                Sc, Tc = Xc + Ac, Xc + Xc
                for Ll in range((5 * mm) // 6 + 1, mm + 1):
                    if all(lag_pairs(Sc, s) == lag_pairs(Tc, s) for s in range(Ll)):
                        check(spectrum(Sc, Ll) == spectrum(Tc, Ll),
                              "B: minimality m=%d" % mm)


# ---------------------------------------------------------------------------
# Block C: regime G >= L
# ---------------------------------------------------------------------------

def block_C():
    # (1) every lag-valid z is a rotation of P, for m <= 18.
    instances = 0
    for m in range(4, 19):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    T = w + w
                    t11 = [n11(T, s) for s in range(L)]
                    RR = rotations(P)
                    for z in anagrams(P):
                        S = w + v + z
                        if all(n11(S, s) == t11[s] for s in range(L)):
                            check(z in RR, "C: lag-valid z not a rotation of P m=%d L=%d d=%d" % (m, L, d))
                    instances += 1
    check(instances == 54, "C: rotation check covers 54 instances")

    # (2) m = 19, L = 16, d = 2, u = 10: exactly three lag-valid z, all rotations.
    m, L, d, u = 19, 16, 2, (1, 0)
    w, P, v, r = arc_data(m, d, u)
    T = w + w
    t11 = [n11(T, s) for s in range(L)]
    valid = [z for z in anagrams(P) if all(n11(w + v + z, s) == t11[s] for s in range(L))]
    check(len(valid) == 3, "C: exactly three lag-valid z at m=19,L=16,d=2")
    check(set(valid) == rotations(P) & set(valid), "C: all three are rotations of P")
    check(all(spectrum(w + v + z, L) == spectrum(T, L) for z in valid),
          "C: all three have proportional spectrum")

    # (3) a rotation of P whose spectrum is bad: P's circular L-spectrum is
    # not sufficient (m = 13, L = 11, d = 2, u = 01).
    m, L, d, u = 13, 11, 2, (0, 1)
    w, P, v, r = arc_data(m, d, u)
    T = w + w
    fib = [z for z in anagrams(P) if spectrum(z, L) == spectrum(P, L)]
    bad = [z for z in fib if spectrum(w + v + z, L) != spectrum(T, L)]
    check(len(fib) == 11, "C: eleven words share P's circular 11-spectrum")
    check(len(bad) == 10, "C: ten fibre members have a bad spectrum")
    check(P not in bad, "C: the prefix itself is not bad")


# ---------------------------------------------------------------------------
# Block D: regime G < L
# ---------------------------------------------------------------------------

def block_D():
    # (1) K = 0 (G = L-1): prefix case, spectrum proportional with no lag use.
    tot = 0
    for m in range(2, 15):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G != L - 1:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    S = w + v + P
                    T = w + w
                    check(spectrum(S, L) == spectrum(T, L),
                          "D: K=0 prefix case m=%d L=%d d=%d" % (m, L, d))
                    tot += 1
    check(tot > 0, "D: K=0 range nonempty")

    # (2) a prefix instance with K >= 1 and a bad spectrum (lags are needed).
    found = None
    for m in range(3, 12):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L:
                    continue
                K = d - (m - L) - 1
                if K < 1:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    S = w + v + P
                    T = w + w
                    if spectrum(S, L) != spectrum(T, L) and found is None:
                        found = (m, L, d, u)
    check(found is not None, "D: a prefix instance with K >= 1 is spectrum-bad")

    # (3) the high lags s = G+1..L-1 alone force z = P, for m <= 12.
    instances = 0
    with_sol = 0
    for m in range(3, 13):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L:
                    continue
                K = d - (m - L) - 1
                if K < 1:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    T = w + w
                    t11 = [n11(T, s) for s in range(L)]
                    high = range(G + 1, L)
                    sols = {z for z in anagrams(P)
                            if all(n11(w + v + z, s) == t11[s] for s in high)}
                    check(sols <= {P}, "D: high lags allow z != P m=%d L=%d d=%d" % (m, L, d))
                    if sols:
                        with_sol += 1
                    instances += 1
    check(instances == 2102, "D: high-lag range covers 2102 instances")
    check(with_sol == 307, "D: 307 instances have a high-lag solution")


# ---------------------------------------------------------------------------
# Block E: c = 3 setup identities
# ---------------------------------------------------------------------------

def block_E():
    # Three arcs of length m on a circle of length 3m spelling w, on a
    # consistent configuration: m = 6, w = 001001, starts 0, 3, 12, S = w^3.
    m = 6
    w = tuple(map(int, "001001"))
    starts = (0, 3, 12)
    S = w * 3
    check(len(S) == 3 * m, "E: length 3m")
    cover = [0] * (3 * m)
    for s in starts:
        for x in range(m):
            y = (s + x) % (3 * m)
            check(S[y] == w[x], "E: arc at %d spells w" % s)
            cover[y] += 1
    gaps = [y for y in range(3 * m) if cover[y] == 0]
    extras = []
    for y in range(3 * m):
        extras.extend([S[y]] * max(0, cover[y] - 1))
    check(sorted(S[y] for y in gaps) == sorted(extras), "E: gap/overlap balance")
    check(len(gaps) > 0, "E: the example has a gap")
    # period relations: pairwise start distances below m
    rels = 0
    for i, j in itertools.combinations(range(3), 2):
        delta = (starts[j] - starts[i]) % (3 * m)
        delta = min(delta, 3 * m - delta)
        if 0 < delta < m:
            for x in range(delta, m):
                check(w[x] == w[x - delta], "E: period relation delta=%d" % delta)
            rels += 1
    check(rels == 1, "E: exactly one overlapping pair")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    if FAILS:
        print("FAILED: %d of %d checks failed" % (FAILS, CHECKS))
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
