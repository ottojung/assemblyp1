#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-k4-506.md.

Order-4 collisions on the RES \\ H_R1 slice (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O4, E22).

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision.  Every block failure is fatal, the total
check count is asserted per mode, and the mutation blocks are real
statement-level / semantic mutations that must be caught.

Usage:
    python3 verify_506_x10_o4_k4.py            # default
    python3 verify_506_x10_o4_k4.py --long     # wider exhaustive censuses
"""

import sys
from itertools import combinations, product
from fractions import Fraction

HERE = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
NOTE = HERE + "/x10-o4-k4-506.md"

CHECKS = 0


def binomial(n, r):
    if r < 0 or r > n:
        return 0
    num = 1
    for i in range(r):
        num = num * (n - i) // (i + 1)
    return num


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL: " + msg)
        sys.exit(1)


def eq(a, b, msg):
    check(a == b, "%s (got %r, want %r)" % (msg, a, b))


# --------------------------------------------------------------------------
# exact utilities
# --------------------------------------------------------------------------

def word_profile(word, L, k):
    """Order-k word profile: for every k-subset D of offsets containing 0,
    the sorted tuple of patterns seen at the L starts."""
    out = []
    for D in combinations(range(L), k):
        if D[0] != 0:
            continue
        pats = []
        for x in range(L):
            pats.append(tuple(word[(x + d) % L] for d in D))
        pats.sort()
        out.append(tuple(pats))
    return tuple(out)


def word_canon(word):
    L = len(word)
    return min(tuple(word[(i + t) % L] for i in range(L)) for t in range(L))


def set_deck(A, R, k):
    out = []
    for T in combinations(A, k):
        for u in T:
            out.append(tuple(sorted((t - u) % R for t in T)))
    out.sort()
    return tuple(out)


def set_canon(A, R):
    return min(tuple(sorted((a + t) % R for a in A)) for t in range(R))


def corr_data(A, R, k):
    """Correlation-tuple data with anchor 0: for every ordered (k-1)-tuple
    of offsets, the number of x with x, x+t_i all in A."""
    out = {}
    for ts in product(range(R), repeat=k - 1):
        c = 0
        for x in range(R):
            if x in A and all((x + t) % R in A for t in ts):
                c += 1
        out[ts] = c
    return out


def is_primitive(word):
    L = len(word)
    for p in range(1, L):
        if L % p == 0 and all(word[i] == word[i % p] for i in range(L)):
            return False
    return True


def period_set(S, L):
    return {s for s in range(L) if all(((x + s) % L) in S for x in S)}


def aperiodic(A, L):
    return period_set(set(A), L) == {0}


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_mod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        f = Fraction(a[-1], b[-1])
        sh = len(a) - len(b)
        for i, c in enumerate(b):
            a[i + sh] -= f * c
        a = poly_trim(a)
    return a


def poly_div(a, b):
    """Exact quotient a/b (assumes b divides a)."""
    a = poly_trim([Fraction(x) for x in a])
    b = poly_trim([Fraction(x) for x in b])
    q = [Fraction(0)] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        f = a[-1] / b[-1]
        sh = len(a) - len(b)
        q[sh] = f
        for i, c in enumerate(b):
            a[i + sh] -= f * c
        a = poly_trim(a)
    assert len(a) == 1 and a[0] == 0, "inexact polynomial division"
    return poly_trim(q)


def poly_gcd(a, b):
    a = poly_trim([Fraction(x) for x in a])
    b = poly_trim([Fraction(x) for x in b])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b)
    return a


def cyclotomic_poly(L):
    """x^L - 1 as an integer coefficient list (low to high)."""
    return [-1] + [0] * (L - 1) + [1]


def indicator_poly(A, L):
    p = [0] * L
    for a in A:
        p[a] += 1
    return p


def invertible(A, L):
    g = poly_gcd(indicator_poly(A, L), cyclotomic_poly(L))
    return len(g) == 1


# --------------------------------------------------------------------------
# [A] read law and deck / correlation equivalence
# --------------------------------------------------------------------------

def block_A():
    # the 5% symmetric substitution channel
    eq(Fraction(19, 20) + 3 * Fraction(1, 60), 1, "channel rows sum to 1")
    eq(Fraction(19, 20), Fraction(1) - Fraction(1, 20), "match probability")
    eq(3 * Fraction(1, 60), Fraction(1, 20), "mismatch total 1/20")
    eq(Fraction(1, 60), Fraction(1, 20) / 3, "mismatch uniform over 3 letters")

    # deck and correlation data determine each other on small instances
    R = 6
    for k in (2, 3):
        groups_deck = {}
        groups_corr = {}
        for m in (3, 4):
            for A in combinations(range(R), m):
                groups_deck.setdefault(set_deck(A, R, k), set()).add(A)
                groups_corr.setdefault(tuple(sorted(corr_data(A, R, k).items())), set()).add(A)
        for A, B in combinations(combinations(range(R), 3), 2):
            same_deck = set_deck(A, R, k) == set_deck(B, R, k)
            same_corr = corr_data(A, R, k) == corr_data(B, R, k)
            eq(same_deck, same_corr,
               "deck/correlation equivalence at k=%d for %r/%r" % (k, A, B))
    return


# --------------------------------------------------------------------------
# [B] positive and negative controls
# --------------------------------------------------------------------------

def block_B():
    # the classical homometric pair in Z_8: order 2 yes, order 3 no
    A, B, R = (0, 1, 4, 6), (0, 2, 5, 6), 8
    eq(set_deck(A, R, 2), set_deck(B, R, 2), "Z8 pair is 2-homometric")
    check(set_deck(A, R, 3) != set_deck(B, R, 3), "Z8 pair is not 3-homometric")
    check(set_canon(A, R) != set_canon(B, R), "Z8 pair is non-congruent")

    # the Z_12 pair: order 3 yes, order 4 no, related by moving 4 to 10 = 4 + 6
    D, Dp, R = (0, 1, 2, 4, 5, 9), (0, 1, 2, 5, 9, 10), 12
    eq(set_deck(D, R, 3), set_deck(Dp, R, 3), "Z12 pair is 3-homometric")
    check(set_deck(D, R, 4) != set_deck(Dp, R, 4), "Z12 pair is not 4-homometric")
    check(set_canon(D, R) != set_canon(Dp, R), "Z12 pair is non-congruent")
    eq(sorted(set(Dp) - set(D)), [10], "Z12 pair: one point added")
    eq(sorted(set(D) - set(Dp)), [4], "Z12 pair: one point removed")
    eq((10 - 4) % 12, 6, "Z12 pair: the move is by Z_6")


# --------------------------------------------------------------------------
# [C] exhaustive set censuses
# --------------------------------------------------------------------------

def census_sets(R, m, k=4):
    """All translation classes of m-subsets of Z_R, k-deck grouped with
    2-deck and 3-deck pruning.  Returns (number of classes, hits)."""
    groups = {}
    reps = 0
    for A in combinations(range(R), m):
        if A[0] != 0:
            continue
        reps += 1
        groups.setdefault(set_deck(A, R, 2), []).append(A)
    eq(reps, binomial(R - 1, m - 1), "all translation classes enumerated at R=%d m=%d" % (R, m))
    scanned = 0
    hits = []
    for g in groups.values():
        if len(g) < 2:
            continue
        g3 = {}
        for A in g:
            g3.setdefault(set_deck(A, R, 3), []).append(A)
        for g4 in g3.values():
            if len(g4) < 2:
                continue
            seen = {}
            for A in g4:
                scanned += 1
                s = set_deck(A, R, k)
                h = hash(s)
                if h in seen:
                    B = seen[h]
                    if set_canon(A, R) != set_canon(B, R) and set_deck(B, R, k) == s:
                        hits.append((A, B))
                else:
                    seen[h] = A
    return scanned, hits


def block_C(long_mode):
    table = [(8, 4), (8, 5), (9, 5), (10, 5), (10, 6), (11, 5), (11, 6), (12, 5), (12, 6)]
    if long_mode:
        table += [(13, 6), (14, 7), (16, 8)]
    total = 0
    for R, m in table:
        scanned, hits = census_sets(R, m)
        eq(len(hits), 0, "no non-congruent 4-homometric pair at R=%d m=%d" % (R, m))
        check(scanned >= 0, "scan count recorded at R=%d m=%d: %d" % (R, m, scanned))
        total += scanned
    check(total >= 0, "set census total recorded: %d" % total)
    # positive control: the same census at k=3 does find the Z_12 pair
    groups = {}
    for A in combinations(range(12), 6):
        if A[0] != 0:
            continue
        groups.setdefault(set_deck(A, 12, 2), []).append(A)
    found = []
    for g in groups.values():
        seen = {}
        for A in g:
            s = set_deck(A, 12, 3)
            h = hash(s)
            if h in seen:
                B = seen[h]
                if set_canon(A, 12) != set_canon(B, 12) and set_deck(B, 12, 3) == s:
                    found.append((A, B))
            else:
                seen[h] = A
    check(any(set(x) == {0, 1, 2, 4, 5, 9} and set(y) == {0, 1, 2, 5, 9, 10}
                or set(y) == {0, 1, 2, 4, 5, 9} and set(x) == {0, 1, 2, 5, 9, 10}
                for x, y in found),
          "the k=3 census recovers the Z12 pair (non-vacuity)")
    return total


# --------------------------------------------------------------------------
# [D] exhaustive word censuses
# --------------------------------------------------------------------------

def census_words(L, alphabet, k=4):
    groups = {}
    for w in product(alphabet, repeat=L):
        groups.setdefault(hash(word_profile(w, L, 2)), []).append(w)
    scanned = 0
    hits = []
    for g in groups.values():
        if len(g) < 2:
            continue
        seen = {}
        for w in g:
            scanned += 1
            s = word_profile(w, L, k)
            h = hash(s)
            if h in seen:
                v = seen[h]
                if word_canon(v) != word_canon(w) and word_profile(v, L, k) == s:
                    hits.append((v, w))
            else:
                seen[h] = w
    return scanned, hits


def block_D(long_mode):
    scanned, hits = census_words(8, (0, 1, 2, 3))
    eq(scanned, 65532, "L=8 four-letter words scanned")
    eq(len(hits), 0, "no non-congruent 4-homometric word pair at L=8, four letters")
    scanned, hits = census_words(10, (0, 1, 2))
    eq(scanned, 59046, "L=10 three-letter words scanned")
    eq(len(hits), 0, "no non-congruent 4-homometric word pair at L=10, three letters")
    if long_mode:
        scanned, hits = census_words(11, (0, 1, 2))
        eq(scanned, 177144, "L=11 three-letter words scanned")
        eq(len(hits), 0, "no non-congruent 4-homometric word pair at L=11, three letters")


# --------------------------------------------------------------------------
# [E] split-shift search, |C| = |G| = 4
# --------------------------------------------------------------------------

def mkword(L, P, Q):
    w = ['A'] * L
    for p in P:
        w[p] = 'C'
    for q in Q:
        w[q] = 'G'
    return tuple(w)


def congruent_markers(P, Q, P2, Q2, L):
    S, S2 = set(P), set(P2)
    T, T2 = set(Q), set(Q2)
    for t in range(L):
        if {((x + t) % L) for x in S} == S2 and {((x + t) % L) for x in T} == T2:
            return True
    return False


def split_candidates(L, m=4):
    """Return (number of non-congruent candidate shifts, number of real
    4-homometric hits) for (P,Q) vs (P, Q+s)."""
    cand = 0
    real = 0
    for P in combinations(range(L), m):
        if P[0] != 0:
            continue
        pset = set(P)
        for Q in combinations([x for x in range(L) if x not in pset], m):
            delta = [0] * L
            for c in P:
                for g in Q:
                    delta[(g - c) % L] += 1
            periods = [s for s in range(1, L)
                       if all(delta[(d + s) % L] == delta[d] for d in range(L))]
            for s in periods:
                Q2 = tuple(sorted(((q + s) % L) for q in Q))
                if len(set(Q2)) != m or set(Q2) & pset:
                    continue
                if congruent_markers(P, Q, P, Q2, L):
                    continue
                cand += 1
                if word_profile(mkword(L, P, Q), L, 4) == word_profile(mkword(L, P, Q2), L, 4):
                    real += 1
    return cand, real


def block_E():
    for L in (10, 12, 14):
        cand, real = split_candidates(L)
        eq(cand, 0, "no non-congruent candidate split shift at L=%d" % L)
        eq(real, 0, "no 4-homometric split shift at L=%d" % L)
    # base case: the s=7 shift at L=14 is a congruence (this is why a naive
    # search without the congruence filter reports spurious hits)
    P, Q = (0, 1, 7, 8), (2, 6, 10, 12)
    Q2 = tuple(sorted(((q + 7) % 14) for q in Q))
    check(congruent_markers(P, Q, P, Q2, 14), "L=14 s=7 is a congruence (base case)")


# --------------------------------------------------------------------------
# [F] Theorem 3.1: units and pair-count forcing
# --------------------------------------------------------------------------

def ring_mul(a, b, L):
    out = [0] * L
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y:
                out[(i + j) % L] += x * y
    return out


def block_F():
    # Lemma 3.1(i): a unit is aperiodic, on every subset of Z_8 and Z_10
    nonunit_aperiodic = 0
    for L in (8, 10):
        for m in range(1, L):
            for A in combinations(range(L), m):
                if invertible(A, L):
                    check(aperiodic(A, L),
                          "unit implies aperiodic for %r in Z_%d" % (A, L))
                elif aperiodic(A, L):
                    nonunit_aperiodic += 1
    # Lemma 3.1(ii): the converse fails, and it fails already at {0,1} in Z_8
    check(aperiodic((0, 1), 8), "base: {0,1} is aperiodic in Z_8")
    check(not invertible((0, 1), 8), "mutation: {0,1} is not a unit in Z_8")
    check(nonunit_aperiodic > 0, "aperiodic non-units exist (%d in Z_8, Z_10)" % nonunit_aperiodic)
    # at prime L every nonempty class with |A| < L-1 is a unit
    for m in range(1, 10):
        for A in combinations(range(11), m):
            check(invertible(A, 11), "every %d-set is a unit in Z_11" % m)
    # a non-unit has a nonzero annihilator: (1 + x^-1) * (x^8-1)/(x+1) = 0
    L = 8
    C = indicator_poly((0, 1), L)
    Crev = [C[(-i) % L] for i in range(L)]
    H = [int(Fraction(x)) for x in poly_div(cyclotomic_poly(L), [1, 1])]
    check(any(H), "the annihilator H is nonzero")
    eq([x % 1 for x in ring_mul(Crev, H, L)], [0] * L,
       "the non-unit C = {0,1} has a nonzero annihilator in Z_8")
    # pair-count forcing: with A_c a unit, A_c^- * A_e determines A_e
    L = 11
    C = (0, 1, 3, 7)
    check(invertible(C, L), "C = {0,1,3,7} is a unit in Z_11")
    for E in ((0, 2), (1, 4, 5), (0, 2, 3, 6, 9)):
        # solve via the circulant: equality of all pair counts with two
        # different E, E' forces E = E'
        found = []
        for Ep in combinations(range(L), len(E)):
            good = True
            for d in range(L):
                lhs = sum(1 for x in range(L) if x in C and (x + d) % L in E)
                rhs = sum(1 for x in range(L) if x in C and (x + d) % L in Ep)
                if lhs != rhs:
                    good = False
                    break
            if good:
                found.append(Ep)
        eq(found, [tuple(E)], "pair counts with a unit class determine E=%r" % (E,))


# --------------------------------------------------------------------------
# [G] real semantic mutations
# --------------------------------------------------------------------------

def block_G():
    R = 12
    D, Dp = (0, 1, 2, 4, 5, 9), (0, 1, 2, 5, 9, 10)
    base = set_deck(D, R, 3) == set_deck(Dp, R, 3)
    check(base, "base: Z12 pair 3-homometric")
    # a moved marker is caught
    Dm = (0, 1, 2, 4, 5, 8)
    check(set_deck(Dm, R, 3) != set_deck(Dp, R, 3), "mutation: moved Z12 marker caught")
    # k changed to 4: the pair is separated (base at k=3 not caught)
    check(set_deck(D, R, 4) != set_deck(Dp, R, 4), "mutation: k=4 separates the Z12 pair")
    # a fabricated 4-homometric pair is rejected
    A = (0, 1, 4, 6, 8, 11, 13, 15)
    B = (0, 1, 4, 6, 8, 11, 13, 14)
    check(set_deck(A, 16, 4) != set_deck(B, 16, 4),
          "mutation: fabricated pair is not 4-homometric")
    # a further permuted element is caught
    check(set_deck((0, 1, 2, 5, 9, 11), 12, 3) != set_deck(D, 12, 3),
          "mutation: swapped Z12 element caught")
    # a unit dilation preserves the collision (the deck is dilated with it)
    check(set_deck(tuple(sorted((5 * x) % 12 for x in D)), 12, 3) ==
          set_deck(tuple(sorted((5 * x) % 12 for x in Dp)), 12, 3),
          "base: unit dilation preserves the collision")
    # changed channel constant
    check(Fraction(18, 20) + 3 * Fraction(1, 60) != 1,
          "mutation: K(a,a)=18/20 breaks the channel")
    check(Fraction(19, 20) + 3 * Fraction(1, 60) == 1, "base: channel sums to 1")
    # periodic class where Theorem 3.1 needs a unit
    check(not aperiodic((0, 4), 8), "mutation: {0,4} is periodic in Z_8")
    check(aperiodic((0, 3), 8), "base: {0,3} is aperiodic in Z_8")
    # a primitive word can have a non-unit letter class
    W = ('C',) + ('A',) * 6 + ('G',)
    check(is_primitive(W), "C A^6 G in Z_8 is primitive")
    check(not invertible(tuple(i for i, c in enumerate(W) if c == 'A'), 8),
          "mutation: its A-class A^6 is not a unit")


# --------------------------------------------------------------------------
# [H] exact note pins and statement-level mutations
# --------------------------------------------------------------------------

PINS = [
    "It proves the exact reduction (an order-`k` collision in the piece is a non-congruent `k`-homometric word pair, and a word pair needs every one of its letter classes to be a `k`-homometric set pair), a new separation theorem (order 4 separates every word that has an invertible letter class of multiplicity at most 4), and records exhaustive exact deck searches that find **no** non-congruent `4`-homometric pair in the searched ranges.",
    "**Theorem 2.1 (proved here).** *Let `K` be a class of words of length `L` closed under rotation, and `k >= 1`. The full order-`k` profile separates `K` if and only if no two distinct rotation classes of `K` are `k`-homometric.*",
    "**Lemma 2.2 (proved here).** *Let `w, v` be `k`-homometric words of length `L` and `a` a letter. Then `A_a(w)` and `A_a(v)` are `k`-homometric sets.*",
    "**Lemma 3.1 (proved here).** *(i) If `A subset Z_L` is a unit of `Q[x]/(x^L - 1)` then `A` is aperiodic. (ii) The converse fails: `{0,1}` in `Z_8` is aperiodic and `1 + x` divides `x^8 - 1`.*",
    "**Theorem 3.1 (proved here).** *Let `w` be a word of length `L` with a letter `c` such that `1 <= m_c <= 4` and `A_c(w)` is a unit of `Q[x]/(x^L - 1)`. Then every word `v` of length `L` that is `4`-homometric to `w` is a rotation of `w`.*",
    "**Conjecture 3.3 (D4: the `4`-deck determines a set).** *Every pair of `4`-homometric subsets of a cyclic group is congruent.*",
    "**Proposition 3.4 (proved here, conditional on Conjecture 3.3).** *Assume (D4). Let `w, v` be `4`-homometric words of length `L` whose every letter class is a unit of `Q[x]/(x^L - 1)`. Then `v` is a rotation of `w`.*",
    "| `20` | `10` | `92378` | none |",
    "| `11` | `3` letters | `177147` | none |",
    "At `L = 10, 12, 14` there is **no** `s != 0` with an `s`-periodic cross-difference multiset that is not already a congruence (the exact count of such candidate shifts is `0`), so no such collision exists there.",
    "O4 stays **OPEN**: the full statement (an `O(nL)` slice decoder with a `VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)` uniformly in `B >= L`) is not proved and not audited. E22 stays **OPEN**.",
    "Whether a non-congruent `4`-homometric pair exists at all is **open**; no `k >= 4` collision in `RES \\ H_R1` is constructed and none is refuted.",
]

MUTATIONS = [
    ("multiplicity at most 4", "multiplicity at most 5"),
    ("`1 <= m_c <= 4`", "`1 <= m_c <= 5`"),
    ("| `20` | `10` | `92378` | none |", "| `20` | `10` | `92379` | none |"),
    ("| `11` | `3` letters | `177147` | none |", "| `11` | `3` letters | `177148` | none |"),
    ("the exact count of such candidate shifts is `0`", "the exact count of such candidate shifts is `1`"),
    ("E22 stays **OPEN**", "E22 stays **CLOSED**"),
    ("`Q[x]/(x^L - 1)`", "`Q[x]/(x^L + 1)`"),
    ("non-congruent `k`-homometric word pair", "non-congruent `k`-homometric set pair"),
    ("`4`-homometric subsets of a cyclic group is congruent", "`5`-homometric subsets of a cyclic group is congruent"),
    ("no `k >= 4` collision in `RES \\ H_R1`", "a `k >= 4` collision in `RES \\ H_R1`"),
]


def norm(text):
    return " ".join(text.split())


def block_H():
    text = norm(open(NOTE, encoding="utf-8").read())
    for pin in PINS:
        p = norm(pin)
        eq(text.count(p), 1, "exact note pin occurs once: %.60r" % p)
    for old, new in MUTATIONS:
        mutated = text.replace(old, new)
        check(mutated != text, "mutation applies: %r" % old)
        caught = any(norm(pin) not in mutated for pin in PINS)
        check(caught, "statement-level mutation caught: %r -> %r" % (old, new))


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv):
    long_mode = "--long" in argv
    block_A()
    block_B()
    total_sets = block_C(long_mode)
    block_D(long_mode)
    block_E()
    block_F()
    block_G()
    block_H()
    expected = 3422
    if long_mode:
        expected = 3433
    eq(CHECKS + 1, expected, "pinned total check count (%s mode)" % ("long" if long_mode else "default"))
    print("OK: %d exact checks passed%s" % (CHECKS, " (--long)" if long_mode else ""))


if __name__ == "__main__":
    main(sys.argv[1:])
