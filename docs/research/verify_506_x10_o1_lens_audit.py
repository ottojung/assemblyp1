#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-lens-506.md (#506, M2, O1).

Written from the definitions for this audit; no code is imported from the
packet verifier [verify_506_x10_o1_lens.py] and none of its routines are
reused.  Standard library only; exact integers, tuples and Fractions; no
floating point in any decision.  Every check is fatal on failure, and the
mutation block feeds each mutated datum to the *same* assertion function
that accepts the true datum (the assertion must raise).

What is checked, independently of the packet verifier:

  [A] Fine-Wilf: the classical statement over all binary words of length
      <= 5 (every shift), then the shared-one constraint
      ``p + q - gcd(p,q) >= L`` of Lemma 3.1 over the complete de Bruijn
      universe ``B(2,L)`` for L = 2..5 and over all short cycles for
      L = 6..10 (``--deep``: 11..13), its sharpness (``p + q - d = L`` is
      attained), and the constant-vertex counterexample to the proof's
      sentence "the only outgoing edge is the loop a^L".
  [B] Count-one transfer (Lemma 3.3 / Corollary 3.4): on every unequal
      length pair of the L = 5 census, p' divides every count of the
      short word and q' every count of the long word at degrees 2, 3, and
      the long word has no count-one pattern; the 12/16 pair at degree 2;
      the L = 6 shared-one degree-2 pair and its exact degree-3
      separating witnesses; and the literal zero counts that the
      unqualified phrase "every count is at least 2" misses.
  [C] The L = 5 census over all primitive binary necklaces to length 16
      (own FKM generation, exact reduced-fraction signatures, grouping by
      a digest then re-checking exactly): 8800 words, 4032 equal-(2,3)
      pairs, none sharing exactly one vertex, 38 unequal-length pairs,
      histogram (6,12):2, (7,14):12, (8,16):24, all q = 2p, the pinned
      canonical digest of the full list, and the multiplicity witness
      that distinguishes the exact comparison from a distinct-pattern
      (parallel-arc) one.  ``--deep`` repeats the census to length 18.
  [D] The complete B(2,4) universe: 179 simple cycles, 353 equal degree-2
      pairs, no unequal-length group, 12 equal-(2,3) pairs with length
      histogram 12:1, 13:2, 14:3, 15:4, 16:2, no shared-one pair.
  [E] The two exact obstructions: the 6/12 pair has gcd 6 <= 2L-1 = 9,
      equal normalized degree-(2,3) marginals, G zero on [-4,4] and G
      *not* 6-periodic; the 12/16 pair is degree-2 homometric only.
  [F] Statement-level mutations of the [C]/[D]/[E] data, each rejected
      by the same assertion that accepts the true datum.
  [G] Scope: the note's text keeps exactly epsilon = 1/20 (no other rate,
      no 5%), introduces no sorry/axiom/admit, keeps O1 OPEN, TB neither
      empty nor nonempty, milestone 2 not claimed; the gap-map O1 entry
      labels the lens paragraph as not independently audited and keeps the
      OPEN label.

Run:  python3 docs/research/verify_506_x10_o1_lens_audit.py
      python3 docs/research/verify_506_x10_o1_lens_audit.py --deep [--with-packet]
"""

import argparse
import hashlib
import subprocess
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent

CHECKS = 0
TOTAL_PINNED = 41984  # pinned: exact default-run count


def count():
    global CHECKS
    CHECKS += 1


def check(cond, label):
    count()
    if not cond:
        raise AssertionError("FAILED: " + label)


def check_eq(got, want, label):
    count()
    if got != want:
        raise AssertionError("FAILED: %s: got %r want %r" % (label, got, want))


def must_reject(label, fn, *args):
    """The same assertion function that accepts the true datum must reject
    the mutated one (it must raise AssertionError)."""
    count()
    try:
        fn(*args)
    except AssertionError:
        return
    raise AssertionError("FAILED: mutation not rejected: " + label)


# ------------------------------------------------------------------ primitives
def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def necklaces(nmax, q=2, primitive_only=True):
    """All q-ary necklaces of length <= nmax (FKM recursion).

    A necklace is primitive iff its FKM period equals its length.
    """
    out = []
    a = [0] * (nmax + 1)

    def rec(t, p, n):
        if t > n:
            if n % p == 0 and (not primitive_only or p == n):
                out.append(tuple(a[1:n + 1]))
        else:
            a[t] = a[t - p]
            rec(t + 1, p, n)
            for j in range(a[t - p] + 1, q):
                a[t] = j
                rec(t + 1, t, n)

    for n in range(1, nmax + 1):
        rec(1, 1, n)
    return out


def windows(word, k):
    n = len(word)
    return [tuple(word[(x + i) % n] for i in range(k)) for x in range(n)]


def vertex_set(word, L):
    return set(windows(word, L - 1))


def shared_vertices(w1, w2, L):
    return len(vertex_set(w1, L) & vertex_set(w2, L))


def is_simple(word, L):
    return len(vertex_set(word, L)) == len(word)


def pattern_counts(word, A):
    n = len(word)
    out = {}
    for x in range(n):
        pat = tuple(word[(x + a) % n] for a in A)
        out[pat] = out.get(pat, 0) + 1
    return out


def marginal_key(word, r, L):
    """Exact normalised degree-r marginals: per offset set (in a fixed
    order) the sorted (pattern, reduced numerator, reduced denominator)."""
    n = len(word)
    parts = []
    for A in combinations(range(L), r):
        c = pattern_counts(word, A)
        for pat in sorted(c):
            g = gcd(c[pat], n)
            parts.append((pat, c[pat] // g, n // g))
    return tuple(parts)


def key_digest(key):
    return hashlib.sha256(repr(key).encode()).hexdigest()


def normalized_equal(w1, w2, r, L):
    """Exact cross-multiplied comparison, no hashing."""
    n1, n2 = len(w1), len(w2)
    for A in combinations(range(L), r):
        c1 = pattern_counts(w1, A)
        c2 = pattern_counts(w2, A)
        for pat in set(c1) | set(c2):
            if c1.get(pat, 0) * n2 != c2.get(pat, 0) * n1:
                return False
    return True


def equal_23(w1, w2, L):
    return normalized_equal(w1, w2, 2, L) and normalized_equal(w1, w2, 3, L)


def simple_cycles_necklaces(L, q=2):
    """Complete de Bruijn universe B(q, L-1) by necklace enumeration; only
    affordable for q^(L-1) <= 2^16 (used for L = 2..5 binary)."""
    return [w for w in necklaces(q ** (L - 1), q) if is_simple(w, L)]


def simple_cycles_short(L, q=2):
    """All simple cycles of B(q, L-1) with length < L (the only cycles that
    could violate p+q-d >= L), by primitive-necklace enumeration."""
    out = []
    for k in range(1, L):
        for w in necklaces(k, q):
            if len(w) == k and is_simple(w, L):
                out.append(w)
    return out


def canonical_pair(w1, w2):
    return tuple(sorted((w1, w2), key=lambda w: (len(w), w)))


# ---------------------------------------------------------------- shared census
_CENSUS = {}


def census(nmax=16, L=5):
    """All equal-(2,3) classes of primitive binary necklaces to nmax at L.

    Grouping uses a digest of the exact degree-2 key for memory, then every
    candidate pair is re-checked exactly (no hash is trusted).
    """
    if (nmax, L) in _CENSUS:
        return _CENSUS[(nmax, L)]
    words = necklaces(nmax)
    buckets = {}
    for w in words:
        buckets.setdefault(key_digest(marginal_key(w, 2, L)), []).append(w)
    pairs = 0
    shared_one = 0
    unequal = []
    for bucket in buckets.values():
        exact = {}
        for w in bucket:
            exact.setdefault(marginal_key(w, 2, L), []).append(w)
        for group in exact.values():
            by3 = {}
            for w in group:
                by3.setdefault(marginal_key(w, 3, L), []).append(w)
            for cls in by3.values():
                # exact recheck of every pair in the class
                for i in range(len(cls)):
                    for j in range(i + 1, len(cls)):
                        w1, w2 = cls[i], cls[j]
                        if not equal_23(w1, w2, L):
                            raise AssertionError(
                                "census hash collision: %r %r" % (w1, w2))
                        pairs += 1
                        if shared_vertices(w1, w2, L) == 1:
                            shared_one += 1
                        if len(w1) != len(w2):
                            unequal.append(canonical_pair(w1, w2))
    unequal.sort()
    result = {
        "words": len(words),
        "pairs": pairs,
        "shared_one": shared_one,
        "unequal": unequal,
        "histogram": {},
    }
    for a, b in unequal:
        key = (min(len(a), len(b)), max(len(a), len(b)))
        result["histogram"][key] = result["histogram"].get(key, 0) + 1
    _CENSUS[(nmax, L)] = result
    return result


# --------------------------------------------------------------------- block A
def fine_wilf_pair(u, v, s):
    """True iff agreement on p+q-d positions (from shift s) forces the two
    infinite periodic words to agree everywhere."""
    p, q = len(u), len(v)
    d = gcd(p, q)
    need = p + q - d
    per = p * q // d
    if all(u[(s + t) % p] == v[(s + t) % q] for t in range(need)):
        return all(u[(s + t) % p] == v[(s + t) % q] for t in range(per))
    return True


def assert_shared_one_bound(L, cycles):
    pairs = 0
    sharp = False
    for i in range(len(cycles)):
        for j in range(i + 1, len(cycles)):
            w1, w2 = cycles[i], cycles[j]
            if shared_vertices(w1, w2, L) != 1:
                continue
            pairs += 1
            p, q = len(w1), len(w2)
            if p + q - gcd(p, q) < L:
                raise AssertionError(
                    "shared-one violation at L=%d: %r %r" % (L, w1, w2))
            if p + q - gcd(p, q) == L:
                sharp = True
    return pairs, sharp


def block_A(deep):
    # the classical Fine-Wilf statement over all binary words of length <= 5
    words = {}
    for n in range(1, 6):
        words[n] = [tuple((x >> i) & 1 for i in range(n)) for x in range(2 ** n)]
    tested = 0
    for p in words:
        for q in words:
            per = p * q // gcd(p, q)
            for u in words[p]:
                for v in words[q]:
                    for s in range(per):
                        if any(u[(s + t) % p] == v[(s + t) % q]
                               for t in range(p + q - gcd(p, q))):
                            tested += 1
                            check(fine_wilf_pair(u, v, s),
                                  "A: Fine-Wilf p=%d q=%d shift=%d" % (p, q, s))
    check(tested > 0, "A: Fine-Wilf instances non-vacuous")

    # Lemma 3.1 over complete B(2,L), L = 2..5
    for L in range(2, 6):
        cycles = simple_cycles_necklaces(L)
        pairs, sharp = assert_shared_one_bound(L, cycles)
        check(pairs > 0, "A: shared-one pairs exist at L=%d" % L)
        check(sharp, "A: the bound p+q-d >= L is attained at L=%d" % L)
    # short cycles for larger L: a violation needs both lengths < L
    top = 13 if deep else 10
    for L in range(6, top + 1):
        cycles = simple_cycles_short(L)
        pairs, sharp = assert_shared_one_bound(L, cycles)
        check(pairs > 0, "A: shared-one short pairs exist at L=%d" % L)
        if L <= 10:
            check(sharp, "A: the bound is attained at L=%d" % L)

    # the parenthetical "q >= L always holds for simple cycles" is false
    L = 5
    check(is_simple((0,), L) and len((0,)) < L,
          "A: the loop is a simple cycle shorter than L")
    check(is_simple((0, 1), L) and len((0, 1)) < L,
          "A: the 2-cycle 01 is simple and shorter than L")

    # equality p+q-d = L is attained with a non-constant shared vertex too
    u, v = (0, 0, 0, 1, 1), (0, 1, 0, 1, 1)
    check(shared_vertices(u, v, L) == 1, "A: (00011,01011) shares one vertex")
    check(len(u) + len(v) - gcd(len(u), len(v)) == L,
          "A: (00011,01011) has p+q-d = L")
    check(u != v, "A: (00011,01011) are distinct")

    # the proof's constant-vertex sentence is false: from a^{L-1} both
    # a^{L-1}0 and a^{L-1}1 are outgoing edges, and (loop 0, 00001) at L = 5
    # shares exactly one vertex, has p+q-d = L and different infinite words
    L = 5
    loop = (0,)
    y = (0, 0, 0, 0, 1)
    check(shared_vertices(loop, y, L) == 1, "A: (0,00001) shares one vertex")
    check(len(loop) + len(y) - gcd(1, 5) == L, "A: (0,00001) has p+q-d = L")
    check(windows(loop, L - 1)[0] == (0,) * (L - 1)
          and windows(y, L - 1)[0] == (0,) * (L - 1),
          "A: both contain the constant vertex")
    check(windows(y, L)[0] == (0, 0, 0, 0, 1)
          and windows(y, L)[1] == (0, 0, 0, 1, 0),
          "A: 00001 has the non-loop edge 00001 out of 0000")
    check(windows(loop, L)[0] == (0, 0, 0, 0, 0),
          "A: the loop has the loop edge 00000 out of 0000")
    check(loop != y and (0,) * 6 != y, "A: different infinite words")


# --------------------------------------------------------------------- block B
def assert_divisibility(w1, w2, r, L):
    """p' | every count of w1 and q' | every count of w2 at degree r."""
    p, q = len(w1), len(w2)
    d = gcd(p, q)
    pp, qq = p // d, q // d
    for A in combinations(range(L), r):
        for v in pattern_counts(w1, A).values():
            if v % pp:
                raise AssertionError("p' does not divide a count")
        for v in pattern_counts(w2, A).values():
            if v % qq:
                raise AssertionError("q' does not divide a count")


def block_B():
    L = 5
    result = census()
    unequal = result["unequal"]
    check_eq(len(unequal), 38, "B: unequal pairs of the census")
    for a, b in unequal:
        p, q = len(a), len(b)
        check(p < q and q == 2 * p, "B: unequal pair has q = 2p")
        check(p % q != 0 and q % p == 0, "B: shorter length divides longer")
        check(not is_simple(a, L) and not is_simple(b, L),
              "B: both words of an unequal pair are non-simple")
        for r in (2, 3):
            assert_divisibility(a, b, r, L)
            count()
        for r in (2, 3):
            ones = sum(1 for A in combinations(range(L), r)
                       for v in pattern_counts(b, A).values() if v == 1)
            check_eq(ones, 0, "B: no count-one pattern in the longer word")

    # the rig note's 12/16 pair at degree 2: p' = 3, q' = 4
    RC = tuple(map(int, "000010111011"))
    RY = tuple(map(int, "0000011010111011"))
    check_eq(gcd(len(RC), len(RY)), 4, "B: gcd(12,16)")
    assert_divisibility(RC, RY, 2, L)
    count()
    # positive counts are divisible by p'=3 and q'=4; absent patterns are 0,
    # so the unqualified "every count >= 2" can only mean positive counts
    check(all(v % 3 == 0 for A in combinations(range(L), 2)
              for v in pattern_counts(RC, A).values()),
          "B: 12-word positive degree-2 counts divisible by 3")
    check(all(v % 4 == 0 for A in combinations(range(L), 2)
              for v in pattern_counts(RY, A).values()),
          "B: 16-word positive degree-2 counts divisible by 4")
    # a 6-word cannot realise all 8 binary triple patterns at one offset set
    six = min((w for pair in unequal for w in pair), key=len)
    check_eq(len(six), 6, "B: a 6-word in the census")
    A = (0, 1, 2)
    check(8 - len(pattern_counts(six, A)) >= 2,
          "B: a 6-word has a zero triple count")

    # the L = 6 shared-one degree-2 pair and its degree-3 witnesses
    L6 = 6
    C6 = tuple(map(int, "0001011"))
    Y6 = tuple(map(int, "0001101"))
    check_eq(len(C6), 7, "B: L=6 pair lengths")
    check(is_simple(C6, L6) and is_simple(Y6, L6), "B: L=6 pair simple")
    check(normalized_equal(C6, Y6, 2, L6), "B: L=6 pair degree-2 equal")
    check(not normalized_equal(C6, Y6, 3, L6),
          "B: L=6 pair degree-3 unequal")
    check_eq(shared_vertices(C6, Y6, L6), 1, "B: L=6 pair shares one vertex")
    check_eq(len(set(windows(C6, L6)) & set(windows(Y6, L6))), 0,
             "B: L=6 pair shares no edge (shared-path r = 0)")
    A = (0, 1, 3)
    m1 = pattern_counts(C6, A)
    m2 = pattern_counts(Y6, A)
    check_eq((m1.get((1, 0, 1), 0), m2.get((1, 0, 1), 0)), (1, 0),
             "B: witness (1,0,1)")
    check_eq((m1.get((0, 1, 0), 0), m2.get((0, 1, 0), 0)), (1, 2),
             "B: witness (0,1,0)")


# --------------------------------------------------------------------- block C
def assert_census_summary(res):
    if res["words"] != 8800:
        raise AssertionError("census words")
    if res["pairs"] != 4032:
        raise AssertionError("census pairs")
    if res["shared_one"] != 0:
        raise AssertionError("census shared-one")
    if len(res["unequal"]) != 38:
        raise AssertionError("census unequal")
    if res["histogram"] != {(6, 12): 2, (7, 14): 12, (8, 16): 24}:
        raise AssertionError("census histogram")
    if not all(len(b) == 2 * len(a) for a, b in res["unequal"]):
        raise AssertionError("census q=2p")


def block_C(deep):
    L = 5
    res = census()
    assert_census_summary(res)
    count()
    digest = hashlib.sha256(repr(res["unequal"]).encode()).hexdigest()
    check_eq(digest,
             "71b14a70421b5063c0eca16d054b3f109ce8cce9aacdc0949eb247bdb224001e",
             "C: canonical digest of the full unequal-pair list")
    check((tuple(map(int, "000001")), tuple(map(int, "000000100001")))
          in res["unequal"], "C: the note's first pair is in the list")
    for w in (tuple(map(int, "000001")), tuple(map(int, "000000100001"))):
        n = 5 if len(w) == 6 else 5
        check_eq(len(vertex_set(w, L)), n, "C: vertex count of the first pair")

    # multiplicity witness: a distinct-pattern (parallel-arc) signature
    # would equate these two words at degree 2, the exact counts do not
    w1 = tuple(map(int, "00001"))
    w2 = tuple(map(int, "000001"))
    setkey1 = {(A, pat) for A in combinations(range(L), 2)
               for pat in pattern_counts(w1, A)}
    setkey2 = {(A, pat) for A in combinations(range(L), 2)
               for pat in pattern_counts(w2, A)}
    check(setkey1 == setkey2, "C: distinct-pattern signature equates the pair")
    check(not normalized_equal(w1, w2, 2, L),
          "C: exact counts distinguish the pair")
    check(pattern_counts(w1, (0, 1))[(0, 1)] * len(w2)
          != pattern_counts(w2, (0, 1))[(0, 1)] * len(w1),
          "C: the distinguishing count is 1/5 vs 1/6")

    if deep:
        res18 = census(18)
        print("deep: L=5 census to length 18: %d words, %d equal-(2,3) pairs,"
              " %d shared-one, %d unequal pairs, histogram %r"
              % (res18["words"], res18["pairs"], res18["shared_one"],
                 len(res18["unequal"]), res18["histogram"]))
        check(all(not (is_simple(a, L) and is_simple(b, L))
                  for a, b in res18["unequal"]),
              "C deep: no unequal pair is simple-simple")


# --------------------------------------------------------------------- block D
def assert_b24(summary):
    if summary["cycles"] != 179:
        raise AssertionError("B(2,4) cycles")
    if summary["d2"] != 353:
        raise AssertionError("B(2,4) degree-2 pairs")
    if summary["d2_unequal"] != 0:
        raise AssertionError("B(2,4) unequal degree-2 group")
    if summary["d23"] != 12:
        raise AssertionError("B(2,4) degree-(2,3) pairs")
    if summary["d23_hist"] != {12: 1, 13: 2, 14: 3, 15: 4, 16: 2}:
        raise AssertionError("B(2,4) length histogram")
    if summary["shared_one2"] != 0 or summary["shared_one23"] != 0:
        raise AssertionError("B(2,4) shared-one")


def b24_summary():
    L = 5
    cycles = simple_cycles_necklaces(L)
    d2 = d2_unequal = d23 = shared_one2 = shared_one23 = 0
    hist = {}
    for i in range(len(cycles)):
        for j in range(i + 1, len(cycles)):
            w1, w2 = cycles[i], cycles[j]
            if not normalized_equal(w1, w2, 2, L):
                continue
            d2 += 1
            k = shared_vertices(w1, w2, L)
            if k == 1:
                shared_one2 += 1
            if len(w1) != len(w2):
                d2_unequal += 1
            if normalized_equal(w1, w2, 3, L):
                d23 += 1
                hist[len(w1)] = hist.get(len(w1), 0) + 1
                if k == 1:
                    shared_one23 += 1
    return {"cycles": len(cycles), "d2": d2, "d2_unequal": d2_unequal,
            "d23": d23, "d23_hist": hist, "shared_one2": shared_one2,
            "shared_one23": shared_one23}


def block_D():
    summary = b24_summary()
    assert_b24(summary)
    count()


# --------------------------------------------------------------------- block E
def periodic_equal(u, v, per):
    return all(u[t % len(u)] == v[t % len(v)] for t in range(per))


def M_t(word, t):
    """Pair-count matrix M_t(word)(a,b) = #{x : word_x = a, word_{x+t} = b}."""
    n = len(word)
    out = {}
    for x in range(n):
        key = (word[x], word[(x + t) % n])
        out[key] = out.get(key, 0) + 1
    return out


def g_function(C, Y, a, b, t):
    from fractions import Fraction
    return (Fraction(M_t(C, t).get((a, b), 0), len(C))
            - Fraction(M_t(Y, t).get((a, b), 0), len(Y)))


def block_E():
    L = 5
    check_eq(2 * L - 1, 9, "E: 2L-1 at L=5")
    C = tuple(map(int, "000001"))
    Y = tuple(map(int, "000000100001"))
    check_eq((len(C), len(Y)), (6, 12), "E: 6/12 lengths")
    check_eq(gcd(6, 12), 6, "E: gcd(6,12)")
    check(gcd(6, 12) <= 2 * L - 1, "E: 6/12 gcd within 2L-1")
    check(equal_23(C, Y, L), "E: 6/12 is degree-(2,3) homometric")
    # M_t(C) is p-periodic and M_t(Y) is q-periodic
    for t in range(24):
        check(M_t(C, t) == M_t(C, t + 6), "E: M_t(C) is 6-periodic")
        check(M_t(Y, t) == M_t(Y, t + 12), "E: M_t(Y) is 12-periodic")
    for a in (0, 1):
        for b in (0, 1):
            for t in range(12):
                check(g_function(C, Y, a, b, -t) == g_function(C, Y, b, a, t),
                      "E: transpose symmetry of G")
    for a in (0, 1):
        for b in (0, 1):
            for t in range(-(L - 1), L):
                check(g_function(C, Y, a, b, t) == 0,
                      "E: G vanishes on [-(L-1),L-1]")
    check(not all(g_function(C, Y, a, b, t) == g_function(C, Y, a, b, t + 6)
                  for a in (0, 1) for b in (0, 1) for t in range(12)),
          "E: G is not 6-periodic")
    check(C != Y and len(C) != len(Y), "E: 6/12 unequal")

    RC = tuple(map(int, "000010111011"))
    RY = tuple(map(int, "0000011010111011"))
    check_eq((len(RC), len(RY)), (12, 16), "E: 12/16 lengths")
    check_eq(gcd(12, 16), 4, "E: gcd(12,16)")
    check(normalized_equal(RC, RY, 2, L), "E: 12/16 degree-2 equal")
    check(not normalized_equal(RC, RY, 3, L), "E: 12/16 degree-3 unequal")


# --------------------------------------------------------------------- block F
def assert_pair_histogram(hist):
    if hist != {(6, 12): 2, (7, 14): 12, (8, 16): 24}:
        raise AssertionError("histogram")


def assert_shared_zero(k):
    if k != 0:
        raise AssertionError("shared-one")


def assert_gcd(g):
    if g != gcd(6, 12):
        raise AssertionError("gcd")


def assert_periodic(flag):
    if flag:
        raise AssertionError("G periodic")


def assert_degree3_equal(flag):
    if flag:
        raise AssertionError("degree-3 equal")


def block_F():
    true_hist = {(6, 12): 2, (7, 14): 12, (8, 16): 24}
    assert_pair_histogram(true_hist)
    count()
    must_reject("histogram entry", assert_pair_histogram,
                {(6, 12): 2, (7, 14): 11, (8, 16): 24})
    must_reject("histogram entry 2", assert_pair_histogram,
                {(6, 12): 1, (7, 14): 12, (8, 16): 24})
    must_reject("shared-one count", assert_shared_zero, 1)
    assert_shared_zero(0)
    count()
    must_reject("gcd of the 6/12 pair", assert_gcd, 5)
    assert_gcd(6)
    count()
    must_reject("G periodicity", assert_periodic, True)
    assert_periodic(False)
    count()
    must_reject("12/16 degree-3", assert_degree3_equal, True)
    assert_degree3_equal(False)
    count()
    summary = b24_summary()
    mutated = dict(summary)
    mutated["cycles"] = 180
    must_reject("B(2,4) cycle count", assert_b24, mutated)
    mutated = dict(summary)
    mutated["d2"] = 352
    must_reject("B(2,4) degree-2 count", assert_b24, mutated)
    mutated = dict(summary)
    mutated["d23"] = 11
    must_reject("B(2,4) degree-(2,3) count", assert_b24, mutated)
    mutated = dict(summary)
    mutated["d23_hist"] = {12: 1, 13: 2, 14: 3, 15: 4, 16: 1}
    must_reject("B(2,4) histogram", assert_b24, mutated)
    mutated = dict(summary)
    mutated["shared_one2"] = 1
    must_reject("B(2,4) shared-one", assert_b24, mutated)
    res = census()
    for label, mutation in (
        ("census pairs", {"pairs": 4031}),
        ("census shared-one", {"shared_one": 1}),
        ("census unequal", {"unequal": res["unequal"][:-1]}),
        ("census histogram", {"histogram": {(6, 12): 2, (7, 14): 11,
                                            (8, 16): 24}}),
        ("census q=2p", {"unequal": [res["unequal"][0]]}),
    ):
        mutated = dict(res)
        mutated.update(mutation)
        must_reject(label, assert_census_summary, mutated)


# --------------------------------------------------------------------- block G
def note_text(name):
    return (HERE / name).read_text()


def flat(text):
    import re
    return re.sub(r"\s+", " ", text)


def block_G():
    note = note_text("x10-o1-lens-506.md")
    fnote = flat(note)
    check("epsilon = 1/20" in fnote, "G: exactly epsilon = 1/20 is stated")
    for bad in ("epsilon = 1/10", "epsilon = 1/4", "epsilon = 1/100", "5%"):
        check(bad not in fnote, "G: no other noise rate (%s)" % bad)
    import re as _re
    for token in ("sorry", "axiom", "admit"):
        check(not _re.search(r"\b" + token + r"\b", note),
              "G: no %s in the note" % token)
    check("OPEN" in fnote, "G: the note states OPEN")
    check("Milestone 2 is **not** claimed" in fnote
          or "milestone 2 is not claimed" in fnote
          or "Milestone 2 is not claimed" in fnote,
          "G: milestone 2 not claimed")
    check("`TB` is neither shown empty nor nonempty" in fnote,
          "G: TB neither empty nor nonempty")
    gap = flat(note_text("m2-gap-map-506.md"))
    check("not independently audited" in gap,
          "G: the lens paragraph is labelled unaudited")
    check("[x10-o1-lens-506.md](x10-o1-lens-506.md)" in gap,
          "G: the gap map cites the lens note")
    check("O1` stays **OPEN** on `Res400`" in gap
          or "O1 stays **OPEN** on `Res400`" in gap,
          "G: the gap map keeps O1 OPEN on Res400")


# ------------------------------------------------------------------------ main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true",
                    help="longer runs: census to length 18, short-cycle "
                         "shared-one to L = 13")
    ap.add_argument("--with-packet", action="store_true",
                    help="also execute the packet verifier as a subprocess "
                         "(a rerun, not a code import)")
    args = ap.parse_args()

    block_A(args.deep)
    block_B()
    block_C(args.deep)
    block_D()
    block_E()
    block_F()
    block_G()
    if args.with_packet:
        out = subprocess.run(
            [sys.executable, str(HERE / "verify_506_x10_o1_lens.py")],
            capture_output=True, text=True)
        check_eq(out.stdout.strip(), "OK 214 checks passed",
                 "packet verifier rerun")
    if not args.deep and not args.with_packet:
        if CHECKS != TOTAL_PINNED:
            raise AssertionError("FAILED: pinned total %d != %d"
                                 % (CHECKS, TOTAL_PINNED))
    print("OK %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
