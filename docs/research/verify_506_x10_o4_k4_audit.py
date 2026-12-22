#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-k4-506.md.

Order-4 collisions on the RES \\ H_R1 slice (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O4, E22).  Written from scratch for the independent
audit: no code is shared with the packet verifier verify_506_x10_o4_k4.py.
Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision.  Every block failure is fatal, the total
check count is asserted per mode, and the note pins are exact whole-line
blocks (not substrings) with statement-level mutations that must be caught.

Usage:
    python3 verify_506_x10_o4_k4_audit.py            # default
    python3 verify_506_x10_o4_k4_audit.py --long     # full censuses
"""

import sys
from fractions import Fraction
from itertools import combinations, product

HERE = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
NOTE = HERE + "/x10-o4-k4-506.md"
GAPMAP = HERE + "/m2-gap-map-506.md"

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL: " + msg)
        sys.exit(1)


def eq(got, want, msg):
    check(got == want, "%s (got %.160r, want %.160r)" % (msg, got, want))


# --------------------------------------------------------------------------
# exact set / word utilities (re-derived, not shared with the packet)
# --------------------------------------------------------------------------

def anchored_deck(A, R, k):
    """Multiset of k-subsets of A, each anchored at one of its points."""
    out = []
    for T in combinations(A, k):
        for u in T:
            out.append(tuple(sorted((t - u) % R for t in T)))
    out.sort()
    return tuple(out)


def translate_class(A, R):
    return min(tuple(sorted((a + t) % R for a in A)) for t in range(R))


def difference_multiset(A, R):
    """D(d) = # ordered pairs (x,y) in A^2 with y - x = d (the order-2 deck)."""
    D = [0] * R
    for x in A:
        for y in A:
            D[(y - x) % R] += 1
    return tuple(D)


def copy_counts(A, R, k):
    """c(D) = # translates of D contained in A, for every k-subset D."""
    out = {}
    for D in combinations(range(R), k):
        ds = set(D)
        out[D] = sum(1 for x in range(R) if {(d + x) % R for d in ds} <= set(A))
    return out


def word_deck(w, L, k):
    """Anchored order-k profile: for every D containing 0, the sorted list of
    observed letter patterns (encoded as integers)."""
    out = []
    for D in combinations(range(1, L), k - 1):
        DD = (0,) + D
        pats = []
        for i in range(L):
            code = 0
            for d in DD:
                code = code * 4 + w[(i + d) % L]
            pats.append(code)
        pats.sort()
        out.append(tuple(pats))
    return tuple(out)


def word_class(w):
    L = len(w)
    return min(tuple(w[(i + t) % L] for i in range(L)) for t in range(L))


def periods(A, L):
    S = set(A)
    return {s for s in range(L) if {(x + s) % L for x in S} == S}


def aperiodic(A, L):
    return periods(A, L) == {0}


# --------------------------------------------------------------------------
# exact polynomial arithmetic over Q (units of Q[x]/(x^L - 1))
# --------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_rem(a, b):
    a = poly_trim([Fraction(x) for x in a])
    b = poly_trim([Fraction(x) for x in b])
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        f = a[-1] / b[-1]
        sh = len(a) - len(b)
        for i in range(len(b)):
            a[i + sh] -= f * b[i]
        a = poly_trim(a)
    return a


def poly_gcd(a, b):
    a = poly_trim([Fraction(x) for x in a])
    b = poly_trim([Fraction(x) for x in b])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_rem(a, b)
    return a


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def x_pow_minus_one(L):
    return [-1] + [0] * (L - 1) + [1]


def indicator(A, L):
    p = [0] * L
    for a in A:
        p[a] = 1
    return p


def is_unit(A, L):
    return len(poly_gcd(indicator(A, L), x_pow_minus_one(L))) == 1


def rank_over_q(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    n = len(a)
    m = len(a[0]) if n else 0
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if a[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        pv = a[r][c]
        a[r] = [x / pv for x in a[r]]
        for i in range(n):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


# --------------------------------------------------------------------------
# [A] read law, deck/correlation duality, deck hierarchy
# --------------------------------------------------------------------------

def ordered_pair_counts(C, E, L):
    return tuple(sum(1 for x in C if (x + d) % L in E) for d in range(L))


def block_A():
    eq(Fraction(19, 20) + 3 * Fraction(1, 60), 1, "the channel row sums to one")
    eq(Fraction(19, 20), 1 - Fraction(1, 20), "match probability is 1 - eps")
    eq(3 * Fraction(1, 60), Fraction(1, 20), "the three mismatches total eps")
    eq(Fraction(1, 60), Fraction(1, 20) / 3, "mismatches are uniform")

    # the anchored deck and the correlation tuple are the same data
    R = 6
    for k in (2, 3):
        def corr(A):
            return tuple(sorted(
                (ts, sum(1 for x in range(R) if x in A and all((x + t) % R in A for t in ts)))
                for ts in product(range(R), repeat=k - 1)))
        for A, B in combinations(combinations(range(R), 3), 2):
            eq(anchored_deck(A, R, k) == anchored_deck(B, R, k), corr(A) == corr(B),
               "deck and correlations agree at k=%d for %r/%r" % (k, A, B))

    # M_k determines M_j for j < k (for sets of equal size m >= k)
    R = 7
    for k in (2, 3, 4):
        groups = {}
        for m in range(k, R):
            for A in combinations(range(R), m):
                groups.setdefault(anchored_deck(A, R, k), []).append(A)
        for g in groups.values():
            for A, B in combinations(g, 2):
                for j in range(1, k):
                    eq(anchored_deck(A, R, j), anchored_deck(B, R, j),
                       "M_%d equal forces M_%d at %r/%r" % (k, j, A, B))


# --------------------------------------------------------------------------
# [B] controls
# --------------------------------------------------------------------------

def block_B():
    A, B, R = (0, 1, 4, 6), (0, 2, 5, 6), 8
    eq(anchored_deck(A, R, 2), anchored_deck(B, R, 2), "Z_8 pair is 2-homometric")
    check(anchored_deck(A, R, 3) != anchored_deck(B, R, 3), "Z_8 pair is not 3-homometric")
    check(translate_class(A, R) != translate_class(B, R), "Z_8 pair is non-congruent")

    D, Dp, R = (0, 1, 2, 4, 5, 9), (0, 1, 2, 5, 9, 10), 12
    eq(anchored_deck(D, R, 3), anchored_deck(Dp, R, 3), "Z_12 pair is 3-homometric")
    check(anchored_deck(D, R, 4) != anchored_deck(Dp, R, 4), "Z_12 pair is not 4-homometric")
    check(translate_class(D, R) != translate_class(Dp, R), "Z_12 pair is non-congruent")
    eq(sorted(set(Dp) - set(D)), [10], "Z_12 pair: one point added")
    eq(sorted(set(D) - set(Dp)), [4], "Z_12 pair: one point removed")
    eq((10 - 4) % 12, 6, "Z_12 pair: the move is by Z_6")


# --------------------------------------------------------------------------
# [C] exhaustive set censuses (every row of the note's table)
# --------------------------------------------------------------------------

def set_census(R, m):
    """Return (number of translation classes, number of non-congruent
    4-homometric pairs).  Complete: 2-deck then 3-deck then 4-deck pruning,
    every pair inside a final class compared."""
    groups = {}
    classes = 0
    for A in combinations(range(R), m):
        if A[0] != 0:
            continue
        classes += 1
        groups.setdefault(difference_multiset(A, R), []).append(A)
    pairs = 0
    for g in groups.values():
        if len(g) < 2:
            continue
        g3 = {}
        for A in g:
            g3.setdefault(anchored_deck(A, R, 3), []).append(A)
        for h in g3.values():
            if len(h) < 2:
                continue
            g4 = {}
            for A in h:
                g4.setdefault(anchored_deck(A, R, 4), []).append(A)
            for z in g4.values():
                for A, B in combinations(z, 2):
                    if translate_class(A, R) != translate_class(B, R):
                        pairs += 1
    return classes, pairs


def set_table():
    rows = [(R, m) for R in range(8, 25) for m in range(5, 8)]
    rows += [(R, 8) for R in range(9, 20)]
    rows += [(20, 10)]
    return rows


def set_table_extra():
    # the note's "For 5-sets it is exhausted up to R = 40 there"
    return [(R, 5) for R in range(25, 41)]


def block_C(long_mode):
    rows = set_table()
    if not long_mode:
        rows = [x for x in rows if x[0] <= 19]
        extras = []
    else:
        extras = set_table_extra()
    for (R, m) in rows + extras:
        classes, pairs = set_census(R, m)
        eq(classes, binomial(R - 1, m - 1),
           "all translation classes of %d-sets in Z_%d enumerated" % (m, R))
        eq(pairs, 0, "no non-congruent 4-homometric %d-set pair in Z_%d" % (m, R))

    # positive control: the same code at k = 3 recovers the Z_12 pair
    R = 12
    found = []
    groups = {}
    for A in combinations(range(R), 6):
        if A[0] != 0:
            continue
        groups.setdefault(difference_multiset(A, R), []).append(A)
    for g in groups.values():
        g3 = {}
        for A in g:
            g3.setdefault(anchored_deck(A, R, 3), []).append(A)
        for h in g3.values():
            for A, B in combinations(h, 2):
                if translate_class(A, R) != translate_class(B, R):
                    found.append((frozenset(A), frozenset(B)))
    check(any({x, y} == {frozenset((0, 1, 2, 4, 5, 9)), frozenset((0, 1, 2, 5, 9, 10))}
              for x, y in found), "the k=3 set census recovers the Z_12 pair")


def binomial(n, r):
    if r < 0 or r > n:
        return 0
    num = 1
    for i in range(r):
        num = num * (n - i) // (i + 1)
    return num


# --------------------------------------------------------------------------
# [D] exhaustive word censuses
# --------------------------------------------------------------------------

def word_census(L, q, k=4):
    """Return (words in non-singleton order-2 classes, non-congruent
    k-homometric pairs).  2-deck then 3-deck then 4-deck pruning."""
    groups = {}
    for w in product(range(q), repeat=L):
        groups.setdefault(word_deck(w, L, 2), []).append(w)
    scanned = sum(len(g) for g in groups.values() if len(g) > 1)
    pairs = 0
    for g in groups.values():
        if len(g) < 2:
            continue
        g3 = {}
        for w in g:
            g3.setdefault(word_deck(w, L, 3), []).append(w)
        for h in g3.values():
            if len(h) < 2:
                continue
            g4 = {}
            for w in h:
                g4.setdefault(word_deck(w, L, k), []).append(w)
            for z in g4.values():
                for a, b in combinations(z, 2):
                    if word_class(a) != word_class(b):
                        pairs += 1
    return scanned, pairs


def block_D(long_mode):
    rows = [(8, 4), (10, 3)]
    if long_mode:
        rows.append((11, 3))
    pins = {(8, 4): 65532, (10, 3): 59046, (11, 3): 177144}
    for (L, q) in rows:
        scanned, pairs = word_census(L, q)
        eq(scanned, pins[(L, q)],
           "words in non-singleton order-2 classes at L=%d over %d letters" % (L, q))
        eq(pairs, 0, "no non-congruent 4-homometric word pair at L=%d over %d letters" % (L, q))


# --------------------------------------------------------------------------
# [E] split-shift search, |C| = |G| = 4
# --------------------------------------------------------------------------

def marker_word(L, P, Q):
    w = ['A'] * L
    for p in P:
        w[p] = 'C'
    for q in Q:
        w[q] = 'G'
    return tuple(w)


def block_E():
    for L in (10, 12, 14):
        raw = 0
        invalid = 0
        noncong = 0
        real = 0
        for P in combinations(range(L), 4):
            if P[0] != 0:
                continue
            pset = set(P)
            for Q in combinations([x for x in range(L) if x not in pset], 4):
                delta = [0] * L
                for c in P:
                    for g in Q:
                        delta[(g - c) % L] += 1
                for s in range(1, L):
                    if any(delta[(d + s) % L] != delta[d] for d in range(L)):
                        continue
                    raw += 1
                    Q2 = tuple(sorted((q + s) % L for q in Q))
                    if len(set(Q2)) != 4 or set(Q2) & pset:
                        invalid += 1
                        continue
                    congruent = any({(x + t) % L for x in pset} == pset and
                                    {(x + t) % L for x in Q} == set(Q2) for t in range(L))
                    if congruent:
                        continue
                    noncong += 1
                    if word_deck(marker_word(L, P, Q), L, 4) == word_deck(marker_word(L, P, Q2), L, 4):
                        real += 1
        eq(invalid, 0, "every s-periodic cross-difference shift at L=%d stays a valid marker (no overlap)" % L)
        eq(noncong, 0, "no non-congruent candidate split shift at L=%d" % L)
        eq(real, 0, "no 4-homometric split shift at L=%d" % L)
        check(raw > 0, "the split-shift search at L=%d is non-vacuous (%d shifts)" % (L, raw))
    # base case: the s=7 shift at L=14 is a congruence
    P, Q = (0, 1, 7, 8), (2, 6, 10, 12)
    Q2 = tuple(sorted((q + 7) % 14 for q in Q))
    check(any({(x + t) % 14 for x in set(P)} == set(P) and
              {(x + t) % 14 for x in Q} == set(Q2) for t in range(14)),
         "L=14 s=7 is a congruence (base case)")


# --------------------------------------------------------------------------
# [F] Lemma 3.1: units versus aperiodicity
# --------------------------------------------------------------------------

def block_F():
    nonunit_aperiodic = []
    for L in (8, 10):
        for m in range(0, L + 1):
            for A in combinations(range(L), m):
                if is_unit(A, L):
                    check(aperiodic(A, L), "unit implies aperiodic for %r in Z_%d" % (A, L))
                elif aperiodic(A, L):
                    nonunit_aperiodic.append((A, L))
    check(len(nonunit_aperiodic) > 0,
          "aperiodic non-units exist (%d among subsets of Z_8, Z_10)" % len(nonunit_aperiodic))
    check(((0, 1), 8) in nonunit_aperiodic, "the witness {0,1} in Z_8 is aperiodic and not a unit")
    eq(periods((0, 1), 8), {0}, "the only period of {0,1} in Z_8 is 0")
    q = poly_rem(x_pow_minus_one(8), [1, 1])
    eq(q, [0], "1 + x divides x^8 - 1 exactly")

    # at prime L every nonempty set with |A| < L-1 is a unit
    for m in range(1, 10):
        for A in combinations(range(11), m):
            check(is_unit(A, 11), "every %d-set is a unit in Z_11" % m)

    # a non-unit has a nonzero annihilator in the ring
    L = 8
    C = indicator((0, 1), L)
    Crev = [C[(-i) % L] for i in range(L)]
    H = poly_mul(poly_mul([-1, 1], [1, 0, 1]), [1, 0, 0, 0, 1])
    eq(poly_mul(H, [1, 1]), x_pow_minus_one(L), "H = (x-1)(x^2+1)(x^4+1) satisfies (1+x) H = x^8 - 1")
    check(any(h != 0 for h in H), "the annihilator H = (x^8-1)/(x+1) is nonzero")
    prod = [sum(Crev[i] * H[(d - i) % L] for i in range(L)) for d in range(L)]
    eq(prod, [0] * L, "the non-unit {0,1} in Z_8 is annihilated by H")

    # the primitive witness C A^6 G has an aperiodic non-unit A-class
    W = ('C',) + ('A',) * 6 + ('G',)
    Ac = tuple(i for i, c in enumerate(W) if c == 'A')
    eq(Ac, (1, 2, 3, 4, 5, 6), "the A-class of C A^6 G is {1,...,6}")
    check(is_primitive(W), "C A^6 G of length 8 is primitive")
    eq(periods(Ac, 8), {0}, "the A-class of C A^6 G is aperiodic")
    check(not is_unit(Ac, 8), "the A-class of C A^6 G is not a unit")
    eq(poly_rem(indicator(Ac, 8), [1, 1]), [0], "1 + x divides the A-class polynomial")


def is_primitive(w):
    L = len(w)
    return all(any(w[i] != w[(i + p) % L] for i in range(L)) for p in range(1, L) if L % p == 0)


# --------------------------------------------------------------------------
# [G] Theorem 3.1 and Proposition 3.4: every use covered by a unit
# --------------------------------------------------------------------------

def block_G():
    # (1) for k <= 4 the k-deck determines a k-set up to translation
    for L in range(8, 13):
        for k in range(1, 5):
            groups = {}
            for A in combinations(range(L), k):
                groups.setdefault(anchored_deck(A, L, k), []).append(A)
            for g in groups.values():
                for A, B in combinations(g, 2):
                    eq(translate_class(A, L), translate_class(B, L),
                       "the %d-deck pins the translate class at L=%d" % (k, L))

    # (2) copy counts of a 4-set are the 4-deck: equality iff congruence
    for L in range(8, 11):
        sets = list(combinations(range(L), 4))
        cc = {A: copy_counts(A, L, 4) for A in sets}
        for A, B in combinations(sets, 2):
            eq(cc[A] == cc[B], translate_class(A, L) == translate_class(B, L),
               "4-set copy counts equal iff congruent at L=%d for %r/%r" % (L, A, B))

    # (3) pair-count forcing: E -> N_d(C,E) is injective iff C is a unit
    for L in range(8, 12):
        for m in range(1, 5):
            for C in combinations(range(L), m):
                M = [[1 if ((e - d) % L) in set(C) else 0 for e in range(L)] for d in range(L)]
                eq(rank_over_q(M) == L, is_unit(C, L),
                   "the pair-count map from C=%r in Z_%d is injective iff C is a unit" % (C, L))

    # (4) direct instance check: equal pair counts force E = E'
    L = 10
    C = (0, 1, 3, 7)
    check(is_unit(C, L), "C = {0,1,3,7} is a unit in Z_10")
    for E in ((0, 2), (1, 4, 5), (0, 2, 3, 6, 9)):
        found = [Ep for Ep in combinations(range(L), len(E))
                 if ordered_pair_counts(C, E, L) == ordered_pair_counts(C, Ep, L)]
        eq(found, [tuple(E)], "pair counts with a unit class determine E=%r" % (E,))

    # (5) exhaustive small-word check of Theorem 3.1's conclusion
    for (L, q) in [(6, 2), (7, 2), (8, 2), (5, 3), (6, 3), (4, 4), (5, 4)]:
        groups = {}
        for w in product(range(q), repeat=L):
            groups.setdefault(word_deck(w, L, 4), []).append(w)
        pairs = 0
        for g in groups.values():
            for a, b in combinations(g, 2):
                if word_class(a) == word_class(b):
                    continue
                pairs += 1
                for w in (a, b):
                    for c in range(q):
                        Ac = tuple(i for i, x in enumerate(w) if x == c)
                        check(not (1 <= len(Ac) <= 4 and is_unit(Ac, L)),
                              "no 4-homometric non-congruent pair at L=%d q=%d has a unit class" % (L, q))
        eq(pairs, 0, "no non-congruent 4-homometric word pair at L=%d q=%d" % (L, q))


# --------------------------------------------------------------------------
# [H] Lemma 2.3: the marker lift on the known homometric pairs
# --------------------------------------------------------------------------

def block_H():
    # the Z_8 order-2 pair embedded at L=16
    L = 16
    P, Pp = (0, 1, 4, 6), (0, 2, 5, 6)
    sigma = 8
    check(not (set(P) & {(p + sigma) % L for p in P}), "Z_8 pair marker is disjoint at sigma=8")
    check(not (set(Pp) & {(p + sigma) % L for p in Pp}), "Z_8 pair marker is disjoint at sigma=8 (P')")
    w = [0] * L
    v = [0] * L
    for p in P:
        w[p] = 1
        w[(p + sigma) % L] = 2
    for p in Pp:
        v[p] = 1
        v[(p + sigma) % L] = 2
    w, v = tuple(w), tuple(v)
    eq(word_deck(w, L, 2), word_deck(v, L, 2), "the lift of the Z_8 2-homometric pair is 2-homometric")
    check(word_deck(w, L, 3) != word_deck(v, L, 3), "the lift is not 3-homometric (order 2 only)")
    check(word_class(w) != word_class(v), "the lift of the Z_8 pair is non-congruent")

    # without the disjointness hypothesis the marker word is not defined:
    # {0,1,4,6} in Z_8 meets itself shifted by 1
    P = {0, 1, 4, 6}
    check(len(P & {(p + 1) % 8 for p in P}) > 0,
          "the disjointness hypothesis of Lemma 2.3 is necessary (overlap at sigma=1)")


# --------------------------------------------------------------------------
# [I] scope and forbidden content
# --------------------------------------------------------------------------

def block_I():
    text = " ".join(open(NOTE, encoding="utf-8").read().split())
    for phrase in ("O4 stays **OPEN**", "E22 stays **OPEN**",
                   "`(Info-Upper)` stays a **conjecture**",
                   "Milestone 2 is not complete",
                   "Exactly `eps = 1/20`",
                   "No `k >= 4` collision is constructed and none is refuted"):
        check(phrase in text, "scope phrase present: %r" % phrase)
    lowered = text.lower()
    for bad in ("axiom", "sorry", "admit"):
        check(bad not in lowered, "no %r in the note" % bad)
    for bad in ("i am now closing", "milestone 2 is complete", "proves a k >= 4 collision"):
        check(bad not in lowered, "no overclaim %r" % bad)


# --------------------------------------------------------------------------
# [J] exact whole-line pins and statement-level mutations
# --------------------------------------------------------------------------

PINS = [
    # Theorem 2.1 (exact reduction)
    '''**Theorem 2.1 (proved here).** *Let `K` be a class of words of length `L`
closed under rotation, and `k >= 1`. The full order-`k` profile separates `K`
if and only if no two distinct rotation classes of `K` are `k`-homometric.*''',
    # Lemma 2.2 (letter classes inherit homometry)
    '''**Lemma 2.2 (proved here).** *Let `w, v` be `k`-homometric words of length
`L` and `a` a letter. Then `A_a(w)` and `A_a(v)` are `k`-homometric sets.*

*Proof.* For every `j`-subset `D` of `Z_L` with `j <= k`, the pattern''',
    # Lemma 2.3 (marker lift, with the disjointness hypothesis)
    '''**Lemma 2.3 (marker lift; proved here).** *Let `P, P' subset Z_L` be
`k`-homometric sets, `sigma != 0` with `P cap (P + sigma) = empty` and
`P' cap (P' + sigma) = empty`, and let `w` have `C` at `P` and `G` at
`P + sigma` and `A` elsewhere, `v` the same with `P'`. Then `w` and `v` are
`k`-homometric.*
''',
    # Lemma 3.1 (unit versus aperiodic)
    '''**Lemma 3.1 (proved here).** *(i) If `A subset Z_L` is a unit of
`Q[x]/(x^L - 1)` then `A` is aperiodic. (ii) The converse fails: `{0,1}` in
`Z_8` is aperiodic and `1 + x` divides `x^8 - 1`.*
''',
    # Theorem 3.1 (order-4 separation, unit hypothesis)
    '''**Theorem 3.1 (proved here).** *Let `w` be a word of length `L` with a letter
`c` such that `1 <= m_c <= 4` and `A_c(w)` is a unit of `Q[x]/(x^L - 1)`.
Then every word `v` of length `L` that is `4`-homometric to `w` is a
rotation of `w`.*
''',
    # Conjecture 3.3 (D4) and the R = 40 extension
    '''**Conjecture 3.3 (D4: the `4`-deck determines a set).** *Every pair of
`4`-homometric subsets of a cyclic group is congruent.* It is open; the
searches of Section 4 find no counterexample in their ranges. For `5`-sets it
is exhausted up to `R = 40` there.
''',
    # Proposition 3.4 (conditional on D4, all classes units)
    '''**Proposition 3.4 (proved here, conditional on Conjecture 3.3).** *Assume
(D4). Let `w, v` be `4`-homometric words of length `L` whose every letter
class is a unit of `Q[x]/(x^L - 1)`. Then `v` is a rotation of `w`.*
''',
    # Section 4.1 set table
    '''| `R` | `m` | sets | non-congruent `4`-homometric pairs |
|---|---|---|---|
| `8..24` | `5..7` (each, `m < R`) | exhaustive | none |
| `9..19` | `8` | exhaustive | none |
| `20` | `10` | `92378` | none |''',
    # Section 4.2 word table
    '''| `L` | alphabet | words | non-congruent `4`-homometric pairs |
|---|---|---|---|
| `8` | `4` letters | `65536` | none |
| `10` | `3` letters | `59049` | none |
| `11` | `3` letters | `177147` | none |''',
    # Section 4.3 split shift
    '''`L = 10, 12, 14` there is **no** `s != 0` with an `s`-periodic cross-difference
multiset that is not already a congruence (the exact count of such candidate
shifts is `0`), so no such collision exists there.''',
    # Scope paragraph
    '''O4 stays **OPEN**: the full statement (an `O(nL)` slice decoder with a
`VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)`
uniformly in `B >= L`) is not proved and not audited. E22 stays **OPEN**.
Milestone 2 is not complete. `(Info-Upper)` stays a **conjecture**.''',
    # Result: what remains
    '''* **What remains (Section 5).** Whether a non-congruent `4`-homometric pair
  exists at all is **open**; no `k >= 4` collision in `RES \\ H_R1` is
  constructed and none is refuted. The order-`3` collision of''',
    # Section 5 summary
    '''**Proved or computed exact in this note.** The reduction (Theorem 2.1,
Lemmas 2.2, 2.3). The separation theorem (Lemma 3.1, Theorem 3.1) for words
with an invertible (unit) class of multiplicity at most `4`. The exhaustive
deck searches of Section 4 (evidence).''',
    # Ledger Result
    '''- **Result.** Neither is obtained. Proved here: the exact reduction to
  non-congruent `k`-homometric pairs and to `k`-homometric letter classes
  (Theorem 2.1, Lemmas 2.2, 2.3), and order-`4` separation for words with an
  invertible (unit) class of multiplicity at most `4` (Lemma 3.1, Theorem 3.1).
  Computed exact: no non-congruent `4`-homometric pair in the set, word and
  split-shift ranges of Section 4; the known order-`2` and order-`3` pairs are
  recovered by the same code. Whether a non-congruent `4`-homometric pair
  exists is **open**. O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is''',
    # Section 7 [C]
    '''* [C] the set censuses of Section 4.1 on a subset by default (`--long` adds
  `(13,6)`, `(14,7)`, `(16,8)`; the full table is not run by this verifier),
  with the exact number of translation classes enumerated asserted and no''',
    # Section 7 [H]
    '''* [H] normalized substring pins of this note with asserted occurrence counts
  and statement-level mutations of the note text, each caught.''',
    # Remark 3.5 (the primitive witness with an aperiodic non-unit class)
    '''*Remark 3.5.* Conjecture 3.3 is not proved and (D4) is not enough for
`H_10` as a whole: `H_10` words may have letter classes that are not units
even when the word is primitive and the class is aperiodic (`C A^6 G` at
`L = 8`: the `A`-class is aperiodic and `1 + x` divides its polynomial), and
Proposition 3.4 assumes a unit for every class. It is also not a `k >= 4`''',
]

MUTATIONS = [
    ("multiplicity at most `4`", "multiplicity at most `5`"),
    ("`1 <= m_c <= 4` and `A_c(w)` is a unit", "`1 <= m_c <= 4` and `A_c(w)` is aperiodic"),
    ("rotation of `w`", "congruence of `w`"),
    ("then `A` is aperiodic", "then `A` is periodic"),
    ("divides `x^8 - 1`", "divides `x^8 + 1`"),
    ("| `20` | `10` | `92378` | none |", "| `20` | `10` | `92379` | none |"),
    ("| `11` | `3` letters | `177147` | none |", "| `11` | `3` letters | `177146` | none |"),
    ("E22 stays **OPEN**", "E22 stays **CLOSED**"),
    ("no `k >= 4` collision in `RES \\ H_R1` is", "a `k >= 4` collision in `RES \\ H_R1` is"),
    ("`4`-homometric subsets of a cyclic group is congruent",
     "`5`-homometric subsets of a cyclic group is congruent"),
    ("`P cap (P + sigma) = empty`", "`P cap (P + sigma) != empty`"),
    ("shifts is `0`", "shifts is `1`"),
    ("exhausted up to `R = 40`", "exhausted up to `R = 39`"),
    ("the full table is not run by this verifier", "the full table is run by this verifier"),
    ("normalized substring pins", "exact sentence pins"),
    ("the `A`-class is aperiodic and `1 + x` divides its polynomial",
     "the `A`-class is a unit"),
    ("O4 stays **OPEN**", "O4 stays **CLOSED**"),
]


def note_lines():
    return [ln.rstrip() for ln in open(NOTE, encoding="utf-8").read().splitlines()]


def occurrences(lines, block):
    n = 0
    for i in range(len(lines) - len(block) + 1):
        if lines[i:i + len(block)] == block:
            n += 1
    return n


def block_J():
    lines = note_lines()
    for pin in PINS:
        block = pin.split("\n")
        eq(occurrences(lines, block), 1, "exact line-block pin occurs once: %.60r" % pin)
    text = "\n".join(lines)
    for old, new in MUTATIONS:
        check(old in text, "mutation applies: %r" % old)
        mutated = [ln.rstrip() for ln in text.replace(old, new).splitlines()]
        caught = any(occurrences(mutated, pin.split("\n")) != 1 for pin in PINS)
        check(caught, "statement-level mutation caught: %r -> %r" % (old, new))


# --------------------------------------------------------------------------
# [K] gap map: O4/E22 stay OPEN, the packet paragraph is unaudited
# --------------------------------------------------------------------------

def block_K():
    text = open(GAPMAP, encoding="utf-8").read()
    lines = text.splitlines()
    labels = {}
    cur = None
    for ln in lines:
        if ln.startswith("ENTRY "):
            cur = ln.split()[1]
        elif cur and ln.startswith("LABEL:"):
            labels[cur] = ln.split(":", 1)[1].strip()
    eq(labels.get("E22"), "OPEN", "gap map E22 stays OPEN")
    eq(labels.get("E23"), "OPEN", "gap map E23 stays OPEN")
    # the O4 section still carries the order-4 paragraph, labelled unaudited,
    # followed by an audit status
    start = text.find("### O4.")
    check(start >= 0, "the gap map has the O4 section")
    rest = text[start:]
    nxt = rest.find("\n### ", 1)
    section = rest if nxt < 0 else rest[:nxt]
    check("x10-o4-k4-506.md" in section, "the O4 section cites the order-4 note")
    check("O4 order-4 deck packet; unaudited" in section,
          "the order-4 paragraph is labelled unaudited")
    check("AUDIT-STATUS (2026-12-21, O4 order-4 deck audit)" in section,
          "the O4 section has the order-4 audit status")
    check("O4 stays **OPEN**" in section, "the O4 section keeps O4 OPEN")


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv):
    long_mode = "--long" in argv
    only = None
    for a in argv:
        if a.startswith("--only="):
            only = set(a.split("=", 1)[1].split(","))
    blocks = [
        ("A", block_A),
        ("B", block_B),
        ("C", lambda: block_C(long_mode)),
        ("D", lambda: block_D(long_mode)),
        ("E", block_E),
        ("F", block_F),
        ("G", block_G),
        ("H", block_H),
        ("I", block_I),
        ("J", block_J),
        ("K", block_K),
    ]
    for name, fn in blocks:
        if only is None or name in only:
            print("block %s" % name, file=sys.stderr)
            fn()
    expected = 49082
    if long_mode:
        expected = 49148
    if only is None and expected:
        eq(CHECKS + 1, expected, "pinned total check count (%s mode)" % ("long" if long_mode else "default"))
    print("OK: %d exact checks passed%s" % (CHECKS, " (--long)" if long_mode else ""))


if __name__ == "__main__":
    main(sys.argv[1:])
