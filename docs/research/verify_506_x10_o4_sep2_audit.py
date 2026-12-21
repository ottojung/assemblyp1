#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-sep2-506.md.

Written from the definitions; it shares no code with the audited note's
verifier verify_506_x10_o4_sep2.py.  Standard library only, exact integers
and Fractions, no randomness, no floating point in any decision.  Every
check is fatal on failure and the per-block check counts are pinned.

Blocks
  [A] the read-law constants
  [B] the displayed pair at L = 2000, rebuilt from Definition 5.1
  [C] the triple and five-point counts of Theorem 5.3, with the projection
      identity
  [D] the cross-difference multiset and its aperiodicity
  [E] the dilation family
  [F] exhaustive censuses (independent engines; --long for the slower rows)
  [G] Theorem 4.1: exhaustive small-scale checks, the k > L counterexample
      (repair R-O4S2-1), non-vacuity
  [H] Theorem 2.1: the first sentence, and the counterexample to the original
      general clause (repair R-O4S2-2)
  [I] Lemmas 3.1/3.2 and Theorem 3.3: the expansion identity, an end-to-end
      instance, and the disjointness gap (repair R-O4S2-3)
  [J] exact parsing of the note (whole statements, table, ledger,
      cross-references); --mutations adds statement-level note mutations
  [K] --mutations: mutations of the packet verifier run on copies
  [L] scope pins

Usage: verify_506_x10_o4_sep2_audit.py [--long] [--mutations]
"""

import contextlib
import io
import itertools
import re
import resource
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from hashlib import sha1
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-sep2-506.md"
PACKET = HERE / "verify_506_x10_o4_sep2.py"

CHECKS = 0
COUNTS = {}


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def require(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        fail(msg)


def equal(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        fail("%s: got %r, want %r" % (msg, got, want))


def block(name, fn, *args):
    global CHECKS
    before = CHECKS
    fn(*args)
    COUNTS[name] = CHECKS - before
    print("[ok] [%s]" % name)


# ------------------------------------------------------------- word tools ---

DNA = "ACGT"


def make_word(L, markers):
    """Circular word of length L; markers is [(position, letter)]."""
    slots = [None] * L
    for pos, letter in markers:
        pos %= L
        if slots[pos] is not None and slots[pos] != letter:
            fail("conflicting letters at position %d" % pos)
        slots[pos] = letter
    return "".join(s if s is not None else "A" for s in slots)


def rotations(w):
    n = len(w)
    return (w[i:] + w[:i] for i in range(n))


def canonical(w):
    return min(rotations(w))


def is_rotation(a, b):
    return len(a) == len(b) and b in set(rotations(a))


def divisors(n):
    return [q for q in range(1, n + 1) if n % q == 0]


def is_primitive(w):
    n = len(w)
    for q in divisors(n):
        if q < n and w == w[:q] * (n // q):
            return False
    return True


def windows(w, k):
    n = len(w)
    return Counter("".join(w[(i + j) % n] for j in range(k)) for i in range(n))


def pair_table(w, d):
    n = len(w)
    return Counter((w[i], w[(i + d) % n]) for i in range(n))


def pair_tables(w):
    return [pair_table(w, d) for d in range(1, len(w))]


def fold_defect(w, q):
    n = len(w)
    return sum(1 for i in range(n) if w[i] != w[(i + q) % n])


def nonloop_out_multiplicity(w, k=9):
    out = Counter()
    for mer, mult in windows(w, k).items():
        if mer[:k - 1] != mer[1:]:
            out[mer[:k - 1]] += mult
    return max(out.values())


def pattern_count(w, offsets, letters):
    n = len(w)
    return sum(1 for i in range(n)
               if all(w[(i + d) % n] == c for d, c in zip(offsets, letters)))


def deck(w, k):
    """Multiset of (offsets from the minimum, letters) over all k-subsets.

    This is the order-k profile of Definition 1.1 in translated form: the
    multiplicity of ((d_1,...,d_k), (p_1,...,p_k)) is T_D(p; w) for
    D = {d_1,...,d_k} with d_1 = 0.
    """
    n = len(w)
    items = []
    for sub in itertools.combinations(range(n), k):
        base = sub[0]
        items.append((tuple(x - base for x in sub), tuple(w[x] for x in sub)))
    return tuple(sorted(Counter(items).items()))


def literal_profile(w, k):
    """Definition 1.1 literally: {(D, p): T_D(p; w)} for D containing 0."""
    n = len(w)
    letters = sorted(set(w))
    out = {}
    for D in itertools.combinations(range(n), k):
        for p in itertools.product(letters, repeat=k):
            out[(D, p)] = pattern_count(w, D, p)
    return out


def profile_from_deck(d):
    """The literal Definition 1.1 profile recovered from a deck."""
    out = {}
    for (offsets, letters), mult in d:
        out[(offsets, letters)] = mult
    return out


def hash_groups(items, keyfn):
    """Group items by a 64-bit digest of keyfn, then split every bucket exactly.

    A hash coincidence can neither create nor hide a group: equal keys always
    share the digest, and every bucket with two or more members is split again
    by the exact key.
    """
    buckets = {}
    for it in items:
        digest = sha1(repr(keyfn(it)).encode("ascii")).digest()[:8]
        buckets.setdefault(digest, []).append(it)
    groups = []
    for bucket in buckets.values():
        if len(bucket) == 1:
            groups.append(bucket)
            continue
        exact = {}
        for it in bucket:
            exact.setdefault(keyfn(it), []).append(it)
        groups.extend(exact.values())
    return groups


def class_count(words):
    seen = set()
    count = 0
    for w in words:
        if w in seen:
            continue
        seen.update(rotations(w))
        count += 1
    return count


def exp_upper(x, terms=40):
    """Rigorous rational upper bound of e^x for x >= 0."""
    x = Fraction(x)
    total = Fraction(0)
    term = Fraction(1)
    for j in range(terms + 1):
        total += term
        term = term * x / (j + 1)
    # tail <= x^(terms+1)/(terms+1)! * 1/(1 - x/(terms+2))
    return total + term / (1 - x / (terms + 2))


def no_period(mult, L):
    """True iff no nonzero t in Z_L satisfies mult + t = mult."""
    for t in range(1, L):
        if Counter({(d + t) % L: m for d, m in mult.items()}) == mult:
            return False
    return True


# ------------------------------------------------------------------ data ---

L0 = 2000
P0 = (0, 100, 400, 600)
P1 = (0, 200, 500, 600)
DELTA = 50


def collision_words(P=P0, Q=P1, delta=DELTA, L=L0):
    S = make_word(L, [(p, "C") for p in P] + [((p + delta) % L, "G") for p in P])
    T = make_word(L, [(p, "C") for p in Q] + [((p + delta) % L, "G") for p in Q])
    return S, T


S0, S0p = collision_words()


# ----------------------------------------------------------------- [A] -----

def block_A():
    k = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
         for a in DNA for b in DNA}
    for a in DNA:
        equal(sum(k[(a, b)] for b in DNA), 1, "[A] row %s sums to 1" % a)
    equal(k[("A", "A")] - k[("A", "C")], Fraction(28, 30), "[A] match - mismatch")
    equal(Fraction(19, 20) + 3 * Fraction(1, 60), 1, "[A] 19/20 + 3/60 = 1")


# ----------------------------------------------------------------- [B] -----

def block_B():
    L = L0
    S, T = collision_words()
    equal((len(S), len(T)), (L, L), "[B] lengths")
    require(set(S) <= set(DNA) and set(T) <= set(DNA), "[B] DNA letters")
    equal(Counter(S), Counter({"A": L - 8, "C": 4, "G": 4}), "[B] counts S")
    equal(Counter(T), Counter({"A": L - 8, "C": 4, "G": 4}), "[B] counts S'")
    d9, d9p = windows(S, 9), windows(T, 9)
    equal(d9, d9p, "[B] D_9 equal")
    equal(windows(S, 10), windows(T, 10), "[B] D_10 equal")
    equal(len(d9), 19, "[B] 19 distinct 9-mers")
    equal(min(d9.values()), 4, "[B] no unique 9-mer")
    equal(max(d9.values()), L - 72, "[B] A^9 multiplicity L - 72")
    pt, ptp = pair_tables(S), pair_tables(T)
    differing = [d for d in range(1, L) if pt[d - 1] != ptp[d - 1]]
    equal(differing, [], "[B] all labelled pair counts equal")
    equal(16 * (L - 1), 31984, "[B] 16 x 1999 = 31984")
    require(is_primitive(S) and is_primitive(T), "[B] both primitive")
    require(canonical(S) != canonical(T), "[B] distinct rotation classes")
    equal(nonloop_out_multiplicity(S), 8, "[B] R1mult fails (non-loop out 8)")
    # NP1-home needs a divisor p with p <= sqrt(L/ln L); since ln L > 7,
    # sqrt(L/ln L) < 17, so every divisor <= 16 must be excluded.
    require(exp_upper(7) < 2000, "[B] e^7 < 2000 hence ln L > 7")
    bad = [q for q in divisors(L) if q <= 16 and fold_defect(S, q) < 4]
    equal(bad, [], "[B] fold defect >= 4 at every divisor p <= 16")
    equal([q for q in divisors(L) if q <= 16],
          [1, 2, 4, 5, 8, 10, 16], "[B] the candidate divisor list")
    runs = len(re.findall(r"(.)\1*", S))
    require(runs != 4, "[B] not a four-block word (H_ACAG^bal excluded)")
    counts = sorted(Counter(S).values(), reverse=True)
    require(min(counts) >= 2 and not ({2, 3} & set(counts)),
            "[B] not SING, C2odd or C3neq by multiplicities")


# ----------------------------------------------------------------- [C] -----

def block_C():
    S, T = collision_words()
    for letters, cs, ct in (("CCC", 1, 0), ("GGG", 1, 0), ("CCG", 0, 0)):
        equal(pattern_count(S, (0, 100, 400), letters), cs, "[C] %s in S" % letters)
        equal(pattern_count(T, (0, 100, 400), letters), ct, "[C] %s in S'" % letters)
    equal(pattern_count(S, (0, 200, 600), "CCC"), 0, "[C] CCC at (0,200,600) S")
    equal(pattern_count(T, (0, 200, 600), "CCC"), 1, "[C] CCC at (0,200,600) S'")
    off5 = (0, 100, 400, 500, 700)
    a = pattern_count(S, off5, "CCCAA")
    b = pattern_count(T, off5, "CCCAA")
    equal((a, b), (1, 0), "[D] five-point CCCAA")
    equal(abs(a - b), 1, "[D] margin exactly 1")
    equal(pattern_count(S, (0, 100, 400, 600), "CCCC"), 1, "[D] CCCC in S")
    equal(pattern_count(T, (0, 100, 400, 600), "CCCC"), 0, "[D] CCCC in S'")
    equal(pattern_count(S, (0, 100, 400, 600, 700), "CCCCC"), 0, "[D] CCCCC in S")
    equal(pattern_count(T, (0, 100, 400, 600, 700), "CCCCC"), 0, "[D] CCCCC in S'")
    for w, name in ((S, "S"), (T, "S'")):
        total = sum(pattern_count(w, off5, "CCC" + x + y)
                    for x in DNA for y in DNA)
        equal(total, pattern_count(w, (0, 100, 400), "CCC"),
              "[D] projection identity in %s" % name)


# ----------------------------------------------------------------- [D] -----

def block_D():
    L = L0
    S, _ = collision_words()
    A = [i for i, c in enumerate(S) if c == "C"]
    B = [i for i, c in enumerate(S) if c == "G"]
    delta = Counter((b - a) % L for a in A for b in B)
    pp = Counter((b - a) % L for a in P0 for b in P0)
    equal(delta, Counter({(d + DELTA) % L: m for d, m in pp.items()}),
          "[D] Delta = 50 + (P - P)")
    equal(pp[0], 4, "[D] zero difference has multiplicity 4")
    equal(sorted(pp.values()), [1] * 12 + [4], "[D] every nonzero once")
    nonzero = {x % L for x in (100, -100, 400, -400, 600, -600,
                               300, -300, 500, -500, 200, -200)}
    equal(sorted(d for d in pp if d), sorted(nonzero),
          "[D] the twelve nonzero differences (mod L)")
    equal(sorted(d for d in Counter(b - a for a in P0 for b in P0) if d),
          [-600, -500, -400, -300, -200, -100, 100, 200, 300, 400, 500, 600],
          "[D] the twelve nonzero differences (in Z)")
    require(no_period(pp, L), "[D] P - P aperiodic in Z_2000")
    require(no_period(delta, L), "[D] 50 + (P - P) aperiodic in Z_2000")
    int_mult = Counter(b - a for a in P0 for b in P0)
    require(all(Counter({d + t: m for d, m in int_mult.items()}) != int_mult
                for t in range(1, 1301)), "[D] P - P aperiodic in Z")


# ----------------------------------------------------------------- [E] -----

def block_E():
    L = L0
    S, _ = collision_words()
    d9 = windows(S, 9)
    diff_counts = {3: 22, 7: 20, 9: 24, 11: 24}
    for a in (3, 7, 9, 11):
        equal(gcd(a, L), 1, "[E] a=%d is a unit" % a)
        Sa = "".join(S[(a * i) % L] for i in range(L))
        require(canonical(Sa) != canonical(S), "[E] a=%d: distinct class" % a)
        equal(windows(Sa, 9), d9, "[E] a=%d: equal 9-mer spectrum" % a)
        equal(nonloop_out_multiplicity(Sa), 8, "[E] a=%d: R1mult fails" % a)
        equal(min(windows(Sa, 9).values()), 4, "[E] a=%d: no unique 9-mer" % a)
        equal([fold_defect(Sa, q) for q in divisors(L) if q <= 16],
              [16] * 7, "[E] a=%d: fold defects" % a)
        equal(all(pair_table(Sa, d) == pair_table(S, (a * d) % L)
                  for d in range(1, L)), True,
              "[E] a=%d: N_d(Sa) = N_{ad}(S)" % a)
        diffs = [d for d in range(1, L) if pair_table(Sa, d) != pair_table(S, d)]
        equal(len(diffs), diff_counts[a], "[E] a=%d: differing lags" % a)
        equal(diffs[0], DELTA, "[E] a=%d: first differing lag 50" % a)


# ----------------------------------------------------------------- [F] -----

def word_census(alpha, p, k):
    words = ["".join(t) for t in itertools.product(alpha, repeat=p)]
    groups = hash_groups(words, lambda w: deck(w, k))
    multi = sum(1 for g in groups if len(g) > 1 and class_count(g) >= 2)
    return len(groups), multi


def set_deck(s, k):
    return tuple(sorted(tuple(x - sub[0] for x in sub)
                        for sub in itertools.combinations(sorted(s), k)))


def set_census(m, R, k):
    sets = list(itertools.combinations(range(R), m))
    groups = hash_groups(sets, lambda s: set_deck(s, k))
    multi = 0
    for g in groups:
        if len(g) < 2:
            continue
        if len({tuple(x - s[0] for x in s) for s in g}) >= 2:
            multi += 1
    return len(groups), multi


def pair_deck(w):
    return tuple(tuple(sorted(pair_table(w, d).items())) for d in range(1, len(w)))


def pair_census(alpha, p):
    words = ["".join(t) for t in itertools.product(alpha, repeat=p)]
    groups = hash_groups(words, pair_deck)
    multi = sum(1 for g in groups if len(g) > 1 and class_count(g) >= 2)
    return len(groups), multi


# The census table of the note, Section 7 (default rows first).
CENSUS = {
    ("words", "AC", 10, 5): (1024, 0),
    ("words", "ACGT", 7, 5): (16384, 0),
    ("words", "AC", 12, 3): (4096, 0),
    ("words", "AC", 14, 5): (16384, 0),
    ("words", "ACGT", 9, 5): (262144, 0),
    ("sets", 4, 8, 3): (35, 0),
    ("sets", 7, 16, 5): (5005, 0),
    ("sets", 8, 18, 5): (19448, 0),
    ("pairs", "AC", 8): (29, 7),
}
CENSUS_DEFAULT = [("words", "AC", 10, 5), ("words", "ACGT", 7, 5),
                  ("sets", 4, 8, 3), ("sets", 7, 16, 5), ("pairs", "AC", 8)]
CENSUS_LONG = [("words", "AC", 14, 5), ("words", "ACGT", 9, 5),
               ("words", "AC", 12, 3), ("sets", 8, 18, 5)]


def census_row(key):
    if key[0] == "words":
        return word_census(key[1], key[2], key[3])
    if key[0] == "sets":
        return set_census(key[1], key[2], key[3])
    return pair_census(key[1], key[2])


def block_F(long):
    for key in CENSUS_DEFAULT + (CENSUS_LONG if long else []):
        equal(census_row(key), CENSUS[key], "[F] census %r" % (key,))


# ----------------------------------------------------------------- [G] -----

def satisfies_thm41(w, k):
    """None, or (a, b) with the Theorem 4.1 hypotheses (k <= L assumed)."""
    L = len(w)
    if k > L:
        return None
    cnt = Counter(w)
    if len(cnt) > 3:
        return None
    letters = sorted(cnt)
    for a, b in itertools.permutations(letters, 2):
        if cnt[a] <= k and cnt[b] <= k:
            A = [i for i, x in enumerate(w) if x == a]
            B = [i for i, x in enumerate(w) if x == b]
            delta = Counter((y - x) % L for x in A for y in B)
            if no_period(delta, L):
                return (a, b)
    return None


def thm41_case(alpha, L, k):
    words = ["".join(t) for t in itertools.product(alpha, repeat=L)]
    groups = {}
    for w in words:
        groups.setdefault(deck(w, k), []).append(w)
    sat = 0
    bad = []
    for g in groups.values():
        classes = {canonical(w) for w in g}
        holders = [w for w in g if satisfies_thm41(w, k) is not None]
        sat += len(holders)
        if holders and len(classes) >= 2:
            bad.append((holders[0], sorted(classes)))
    equal(bad, [], "[G] Theorem 4.1 at alpha=%r L=%d k=%d" % (alpha, L, k))
    require(sat > 0, "[G] non-vacuous at alpha=%r L=%d k=%d" % (alpha, L, k))


def block_G(long):
    cases = [("ACG", 4, 2), ("ACG", 4, 3), ("ACG", 5, 2), ("ACG", 5, 5),
             ("ACG", 6, 2), ("ACG", 6, 3), ("ACG", 6, 5),
             ("ACGT", 5, 2), ("ACGT", 5, 4)]
    if long:
        cases += [("ACG", 7, 3), ("ACG", 8, 2), ("ACG", 7, 5),
                  ("ACGT", 6, 2), ("ACGT", 6, 5)]
    for case in cases:
        thm41_case(*case)
    # repair R-O4S2-1: the hypothesis k <= L is needed
    for X, Y, Lw in (("AC", "AA", 2), ("AAC", "ACC", 3)):
        k = 5
        require(k > Lw, "[G] counterexample has k > L")
        equal(deck(X, k), (), "[G] empty profile of %r at k=%d" % (X, k))
        equal(deck(Y, k), (), "[G] empty profile of %r at k=%d" % (Y, k))
        require(not is_rotation(X, Y), "[G] %r not a rotation of %r" % (Y, X))
        cnt = Counter(X)
        letters = sorted(cnt)
        require(len(cnt) <= 3 and all(cnt[z] <= k for z in letters),
                "[G] multiplicity hypotheses hold for %r" % X)
        A = [i for i, x in enumerate(X) if x == letters[0]]
        B = [i for i, x in enumerate(X) if x == letters[1]]
        delta = Counter((b - a) % Lw for a in A for b in B)
        require(no_period(delta, Lw), "[G] Delta aperiodic for %r" % X)


# ----------------------------------------------------------------- [H] -----

def homometric(w1, w2, k):
    return deck(w1, k) == deck(w2, k)


def separates(F, K, k):
    for x, y in itertools.combinations(K, 2):
        if all(entry(x) == entry(y) for entry in F):
            return False
    return True


def block_H():
    K = ["AAAAC", "AAACC"]
    x, y = K
    equal(homometric(x, y, 2), False, "[H] the pair is not 2-homometric")
    equal(sum(1 for a, b in itertools.combinations(K, 2) if homometric(a, b, 2)),
          0, "[H] no 2-homometric pair in K")
    entry = lambda w: pattern_count(w, (0, 1), "AC")
    F = [entry]
    equal((entry(x), entry(y)), (1, 1), "[H] the family agrees on the pair")
    equal(separates(F, K, 2), False, "[H] but the family does not separate K")
    # ... so "every k-homometric pair differs on F" held vacuously while F
    # did not separate: the original general clause was false (R-O4S2-2).
    equal(pair_table(x, 1)[("A", "A")], 3, "[H] AA count in AAAAC")
    equal(pair_table(y, 1)[("A", "A")], 2, "[H] AA count in AAACC")
    # the first sentence of Theorem 2.1 on a larger class
    K2 = ["".join(t) for t in itertools.product("AC", repeat=4)]
    equal(separates([lambda w: deck(w, 2)], K2, 2),
          not any(homometric(a, b, 2)
                  for a, b in itertools.combinations(K2, 2)
                  if canonical(a) != canonical(b)),
          "[H] first sentence on the binary length-4 class")


# ----------------------------------------------------------------- [I] -----

D_CLASSIC = (0, 1, 4, 10, 12, 17)
D_CLASSIC_P = (0, 1, 8, 11, 13, 17)


def corr(D, t):
    """k-point correlation of a finite set; the range covers every hit."""
    lo = min(D) - max(abs(ti) for ti in t) - 1
    hi = max(D) + max(abs(ti) for ti in t) + 2
    return sum(1 for x in range(lo, hi) if all(x + ti in D for ti in t))


def labelled_corr(M, lam, t, req, L):
    """Correlations in Z_L: x runs over the circle, offsets are modular."""
    total = 0
    for x in range(L):
        ok = True
        for ti, r in zip(t, req):
            y = (x + ti) % L
            if y not in M or (r is not None and lam[y] != r):
                ok = False
                break
        if ok:
            total += 1
    return total


def block_I():
    D, Dp = set(D_CLASSIC), set(D_CLASSIC_P)
    equal(all(corr(D, t) == corr(Dp, t) for t in itertools.product(range(-25, 26), repeat=2)),
          True, "[I] classic pair is 2-homometric")
    equal(any(Dp == {d + t for d in D} for t in range(-24, 25)), False,
          "[I] classic pair is non-congruent")
    require(set_deck(D, 3) != set_deck(Dp, 3), "[I] classic pair is not 3-homometric")
    # Lemma 3.1 on instances: direct sums agree ...
    for C in ({0}, {0, 40}):
        P = {c + d for c in C for d in D}
        Pp = {c + d for c in C for d in Dp}
        equal(len(P) == len(C) * len(D) and len(Pp) == len(C) * len(Dp), True,
              "[I] C=%r gives direct sums" % (C,))
        equal(all(corr(P, t) == corr(Pp, t)
                  for t in itertools.product(range(-8, 9), repeat=2)),
              True, "[I] Lemma 3.1 at C=%r" % (C,))
    # ... and the lemma fails without directness (repair R-O4S2-4)
    C = {0, 7}
    P = {c + d for c in C for d in D}
    Pp = {c + d for c in C for d in Dp}
    equal(len(P) < len(C) * len(D), True, "[I] C={0,7}: C + D is not direct")
    bad = [t for t in itertools.product(range(-8, 9), repeat=2)
           if corr(P, t) != corr(Pp, t)]
    equal(len(bad), 148, "[I] set correlations of C + D differ (148 tuples)")
    equal(corr(P, (-8, -7)), 4, "[I] set correlation at (-8,-7) for C + D")
    equal(corr(Pp, (-8, -7)), 3, "[I] set correlation at (-8,-7) for C + D'")
    MP = Counter(c + d for c in C for d in D)
    MPp = Counter(c + d for c in C for d in Dp)
    equal(all(sum(MP[x + t[0]] * MP[x + t[1]] for x in range(-80, 80))
              == sum(MPp[x + t[0]] * MPp[x + t[1]] for x in range(-80, 80))
              for t in itertools.product(range(-8, 9), repeat=2)),
          True, "[I] multiset correlations agree")
    # Lemma 3.2: the expansion identity, exhaustively at L = 13, k = 4
    L = 13
    M = {0, 3, 7, 11}
    lam = {0: "C", 3: "G", 7: "C", 11: "G"}
    w = "".join(lam[i] if i in M else "A" for i in range(L))
    k = 4
    for Dset in itertools.combinations(range(L), k):
        if Dset[0] != 0:
            continue
        for p in itertools.product("ACG", repeat=k):
            dA = [d for d, c in zip(Dset, p) if c == "A"]
            dM = [d for d, c in zip(Dset, p) if c != "A"]
            total = 0
            for j in range(len(dA) + 1):
                for E in itertools.combinations(dA, j):
                    t = tuple(dM) + E
                    req = tuple(c for c in p if c != "A") + (None,) * j
                    total += (-1) ** j * labelled_corr(M, lam, t, req, L)
            equal(total, pattern_count(w, Dset, p),
                  "[I] Lemma 3.2 expansion at D=%r p=%r" % (Dset, p))
    # the same identity at the note's parameters, on a sample
    L = 101
    M = {0, 3, 17, 50, 61, 88}
    lam = {0: "C", 3: "G", 17: "C", 50: "G", 61: "C", 88: "G"}
    w = "".join(lam[i] if i in M else "A" for i in range(L))
    for Dset in ((0, 1, 2, 3, 4), (0, 10, 20, 30, 40), (0, 3, 17, 50, 61)):
        for p in itertools.product("ACG", repeat=5):
            dA = [d for d, c in zip(Dset, p) if c == "A"]
            dM = [d for d, c in zip(Dset, p) if c != "A"]
            total = 0
            for j in range(len(dA) + 1):
                for E in itertools.combinations(dA, j):
                    t = tuple(dM) + E
                    req = tuple(c for c in p if c != "A") + (None,) * j
                    total += (-1) ** j * labelled_corr(M, lam, t, req, L)
            equal(total, pattern_count(w, Dset, p),
                  "[I] Lemma 3.2 expansion at L=101 D=%r p=%r" % (Dset, p))
    # Theorem 3.3 end to end at k = 2
    L = 101
    S = make_word(L, [(c, "C") for c in D] + [(c + 50, "G") for c in D])
    Sp = make_word(L, [(c, "C") for c in Dp] + [(c + 50, "G") for c in Dp])
    equal([pair_table(S, d) for d in range(1, L)],
          [pair_table(Sp, d) for d in range(1, L)],
          "[I] Theorem 3.3 instance: equal pair counts at every lag")
    equal(Counter(S), Counter(Sp), "[I] Theorem 3.3 instance: equal counts")
    require(is_primitive(S) and is_primitive(Sp), "[I] Theorem 3.3 instance: primitive")
    require(canonical(S) != canonical(Sp), "[I] Theorem 3.3 instance: distinct")
    # the disjointness gap of R-O4S2-3: C = {0, 50} makes a position both C and G
    C = (0, 50)
    P = {c + d for c in C for d in D}
    Q = {c + d + 50 for c in C for d in D}
    require(P & Q, "[I] overlapping marker sets with C = {0, 50}")
    equal(sorted(P & Q)[0], 50, "[I] position 50 is both C and G")


# ----------------------------------------------------------------- [J] -----

def normalize(text):
    return re.sub(r"\s+", " ", text).strip()


def ledger_items(text):
    items = {}
    key = None
    for line in text.splitlines():
        m = re.match(r"^- \*\*(.+?)\.\*\*\s*(.*)$", line)
        if m:
            key = m.group(1)
            items[key] = [m.group(2)]
        elif key is not None and line.startswith("  ") and line.strip():
            items[key].append(line.strip())
        elif not line.strip():
            key = None
    return {k: normalize(" ".join(v)) for k, v in items.items()}


def census_table(text):
    rows = {}
    for line in text.splitlines():
        m = re.match(r"^\| (.+?) \| (\d+) \| (.+?) \| (.+?) \|$", line)
        if not m:
            continue
        rows[(normalize(m.group(1)), int(m.group(2)), normalize(m.group(3)))] = normalize(m.group(4))
    return rows


# Exact whole lines of the note.  Each must occur exactly once, as a full line
# (after trailing-whitespace removal), so a changed digit, word or hypothesis
# is caught; this is exact parsing, not a substring test.
PINNED_LINES = [
    # status and scope
    "Status: **research note; partial and unaudited.** It works in the slice",
    "goal stops at a documented obstruction. O4 stays **OPEN**; E22 stays",
    "**OPEN**; milestone 2 is not complete. Not Lean-checked. Exactly",
    "`eps = 1/20` symmetric substitution; no other noise rate is considered. No",
    "general lower bound and no milestone completion is claimed.",
    # Result
    "Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),",
    "`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC).",
    "* **Proved here (Theorem 4.1, Corollary 4.2):** for every `2 <= k <= L`, the",
    "  words that use at most three distinct letters and have two letters of",
    "  multiplicity at most `k` whose cross-difference multiset is aperiodic. At",
    "* **Proved here (Theorem 2.1):** full-piece order-`k` separation is exactly",
    "* **Proved here (Theorem 3.3, from Lemmas 3.1 and 3.2):** if any non-congruent",
    "  `k`-homometric words in `H_10` exist at every large enough length.",
    "* **Computed exact (Section 7, evidence only):** exhaustive searches find no",
    "  non-congruent `5`-homometric circular word at binary lengths `p = 10` and",
    "  `p = 14` or DNA lengths `p = 7` and `p = 9`, and no non-congruent",
    "  **not refuted** at these sizes either. Whole-piece order-`5` separation",
    "  remains **OPEN**.",
    "here. E22 stays **OPEN**. No leaf is upgraded. `(Info-Upper)` stays a",
    # imports
    "| (I-SLICE-COLL) | at `L = 2000`, `S`/`S'` with `C` at `P`/`P'`, `G` at `P+50`/`P'+50`: primitive, distinct classes, in `RES \\ H_R1`, equal `D_9`, equal `D_10`, equal pair counts at every lag | [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 + [review](x10-o4-slice-506-review.md) (R-O4SL-1--7) | imported audited |",
    # Theorem 2.1 (repaired)
    "**Theorem 2.1 (proved here).** *Fix `L` and a class `K` of circular words of",
    "length `L`. The full order-`k` profile separates `K` if and only if no two",
    "distinct rotation classes in `K` are `k`-homometric. More generally, a family",
    "`F` of order `k` separates `K` if and only if every two distinct rotation",
    "classes in `K` differ on some entry of `F`; in particular a separating `F`",
    "leaves no `k`-homometric pair of distinct classes in `K`.*",
    # Theorem 3.3 (repaired)
    "**Theorem 3.3 (proved here).** *Suppose there is a non-congruent",
    "`k`-homometric pair of finite sets `D, D' subset Z` (i.e. equal `k`-point",
    "correlations and `D' != D + t` for every `t`). Then for every `C` for which",
    "the sums `C + D` and `C + D'` are direct, `C + D` and `C + D'` are",
    "non-congruent, and the marker sets `(C + D)` and `(C + D + 50)` are disjoint",
    "(and likewise for `D'`), the words `S` and `S'` with `C` at `C + D` resp.",
    "`C + D'`, `G` at the same positions `+50`, and `A` elsewhere, have equal",
    "order-`k` profiles. In particular non-congruent",
    "`k`-homometric words in `H_10` exist at every length where those words are",
    "primitive.*",
    # Lemma 4.1 and Theorem 4.1 (repaired)
    "**Lemma 4.1 (proved here).** *Let `X` be a circular DNA word of length `L >= k`,",
    "`z` a letter with `m_z = m_z(X) <= k`. Then the order-`k` profile of `X`",
    "determines the position set `Z = {i : X_i = z}` up to translation.*",
    "`Z' = Z + t`. `[]`",
    "*Then for every finite `C subset Z` for which the sums `C + D` and `C + D'` are direct (no `c + d = c' + d'` with `(c, d) != (c', d')`), the sets `C + D` and `C + D'` have equal `k`-point correlations.*",
    "**Theorem 4.1 (proved here).** *Let `2 <= k <= L` and let `X` be a circular DNA",
    "word of length `L` that uses at most three distinct letters and has two distinct",
    "letters `a, b` with `m_a, m_b <= k` and `Delta = {beta - alpha : alpha in A, beta in B}`",
    "aperiodic. Then any circular DNA word `Y` of length `L` with the same order-`k`",
    "profile as `X` is a rotation of `X`.*",
    # Corollary 4.2
    "**Corollary 4.2 (proved here; exact instance computed).** *With `k = 5`, the",
    "full order-`5` profile is injective on rotation classes among three-letter",
    "words of length `L >= 5` with two letters of multiplicity at most `5` and",
    "aperiodic cross-difference multiset. `S` of the displayed collision pair",
    "`S, S'` of Section 5 is such a word: `m_C = m_G = 4` and",
    "`Delta = 50 + (P - P)` where `P - P` has `0` with multiplicity `4` and every",
    # Theorem 5.3 display
    "T_{(100,400)}(C,C,C; S)  = 1,   T_{(100,400)}(C,C,C; S')  = 0,",
    "T_{(100,400)}(G,G,G; S)  = 1,   T_{(100,400)}(G,G,G; S')  = 0,",
    "T_{(100,400)}(C,C,G; S)  = 0,   T_{(100,400)}(C,C,G; S')  = 0,",
    "T_{(0,100,400,500,700)}(C,C,C,A,A; S)  = 1,",
    "T_{(0,100,400,500,700)}(C,C,C,A,A; S') = 0,",
    "T_{(0,100,400,600)}(C,C,C,C; S)        = 1,",
    "T_{(0,100,400,600)}(C,C,C,C; S')       = 0,",
    "T_{(0,100,400,600,700)}(C,C,C,C,C; S)  = 0,",
    "T_{(0,100,400,600,700)}(C,C,C,C,C; S') = 0.",
    # Section 6
    "preserved (the dilated distances are `a d`): the pair counts differ at",
    "`22, 20, 24, 24` lags for `a = 3, 7, 9, 11`. So `S` and `S^(a)` are **not** a",
    # Section 8 and Section 10
    "Section 7 find none in their ranges). By Theorem 2.1 the exact remaining",
    "question for the first piece is the existence of a non-congruent",
    "`5`-homometric pair in `RES \\ H_R1`; Theorem 3.3 shows a set-level pair would",
    "  `16 x 1999 = 31984` labelled pair-count equalities at every lag, primitivity,",
]

LEDGER_PINS = {
    "Question": "At exactly `eps = 1/20`, gap-map leaf O4, E22, first piece `RES \\ H_R1` at `B = L`: construct a separating family of order `>= 5` statistics (or a non-marginal test) with exact parameters and a proved distance, or refute it at a concrete instance (a homometric pair with exact witness).",
    "Result": "Neither the whole-piece order-`5` family nor its refutation is obtained. Proved: Theorem 4.1 (an order-`k` separating family on the three-letter subclass with two small multiplicities and aperiodic cross-differences; `k = 5` includes the displayed pair), Theorem 2.1 (separation = absence of homometric pairs), Theorem 3.3 (set-level homometry inherits to `H_10` words). Computed exact: the `(C,C,C,A,A)` order-5 pattern at `(0,100,400,500,700)` separates the displayed pair with margin exactly `1`; the dilation family is not blind; the exhaustive searches find no non-congruent `5`-homometric pair in their ranges. O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete; `(Info-Upper)` stays a conjecture.",
    "Epistemic class": "Analytical research note: new theorems proved from the literal read law and audited imports; computed-exact finite verification as evidence; not Lean-checked; unaudited.",
    "Assumptions": "Exactly `eps = 1/20`; the #506 scope lock; the slice `B = L`; `u >= 3`; Definition P/V; the Section 1 imports at their audited scopes with their repairs in force. No claim removed by an earlier audit is reintroduced.",
    "Evidence": "Sections 2-4 (proofs); Sections 5-7 and `verify_506_x10_o4_sep2.py` blocks [A]-[I].",
    "Failed approaches": "Pair-only separation (slice Theorem 5.1); `10`-mer plus fixed lag family (ho Theorem 2.5); order-3 as a whole-piece closure (open); order-5 refutation by exhaustive search in the listed ranges (no pair found); dilation (Section 6).",
    "Recommended next packet": "An independent audit of this note; then decide the existence of a non-congruent `5`-homometric pair (construct one by extending Theorem 3.3, or prove none exists and derive fixed-order separation), or attack the `E <= 1` intersection with the piece, or O5 / the `B > L` slice half.",
}
LEDGER_OPENERS = {
    "Branch and commit": "`research/506-s50-o4sep2-20261221`, based on `origin/optimal-noisy` (`f28e88e5`); signed commits per `AGENTS.md`, pushed",
}

# The census table of the note, Section 7, exactly as printed.
NOTE_CENSUS = [
    ("circular words, 2 letters, full deck", 5, "`p = 10` ; `p = 14`", "`0`"),
    ("circular words, 4 letters, full deck", 5, "`p = 7` ; `p = 9`", "`0`"),
    ("circular words, 2 letters, full deck", 3, "`p = 12` (`--long`)", "`0`"),
    ("set decks (all `k`-subsets)", 5, "`(m, R) = (7,16)` ; `(8,18)` (`--long`)", "`0`"),
    ("set decks (all `k`-subsets)", 3, "`(m, R) = (4,8)`", "`0`"),
    ("labelled pair deck, base case", 2, "binary `p = 8`", "`7` groups with `>= 2` classes"),
]


def check_note(text):
    """Exact parsing of the note; every check fatal."""
    global CHECKS
    lines = [ln.rstrip() for ln in text.splitlines()]
    for pin in PINNED_LINES:
        CHECKS += 1
        if lines.count(pin) != 1:
            fail("[J] exact line %r occurs %d times" % (pin, lines.count(pin)))
    items = ledger_items(text)
    for key, want in LEDGER_PINS.items():
        CHECKS += 1
        if items.get(key) != want:
            fail("[J] ledger row %r differs: %r" % (key, items.get(key)))
    for key, want in LEDGER_OPENERS.items():
        CHECKS += 1
        if not items.get(key, "").startswith(want):
            fail("[J] ledger row %r changed: %r" % (key, items.get(key)))
    CHECKS += 1
    if set(items) != set(LEDGER_PINS) | set(LEDGER_OPENERS):
        fail("[J] ledger keys changed: %r" % sorted(items))
    rows = census_table(text)
    CHECKS += 1
    if len(rows) != len(NOTE_CENSUS):
        fail("[J] census table has %d rows, want %d" % (len(rows), len(NOTE_CENSUS)))
    for name, order, rng, hits in NOTE_CENSUS:
        CHECKS += 1
        if rows.get((name, order, rng)) != hits:
            fail("[J] census row %r changed: %r"
                 % ((name, order, rng), rows.get((name, order, rng))))
    for expr, value in (("16 x 1999", 31984),):
        CHECKS += 1
        if expr not in text or eval(expr.replace(" x ", "*")) != value:
            fail("[J] arithmetic claim %r" % expr)
    for token in ("O4 stays **OPEN**", "E22 stays **OPEN**",
                  "milestone 2 is not complete", "eps = 1/20"):
        CHECKS += 1
        if token not in text:
            fail("[J] scope token missing: %r" % token)
    for forbidden in (r"\baxiom\b", r"\bsorry\b", r"\badmit\b"):
        CHECKS += 1
        if re.search(forbidden, text):
            fail("[J] forbidden token %r" % forbidden)


def block_J(long):
    check_note(NOTE.read_text())


# ----------------------------------------------------- note mutations ------

NOTE_MUTATIONS = [
    ("at most three distinct letters", "at most four distinct letters"),
    ("`Delta = {beta - alpha : alpha in A, beta in B}`\naperiodic",
     "`Delta = {beta - alpha : alpha in A, beta in B}`\nperiodic"),
    ("Let `2 <= k <= L` and let `X`", "Let `k >= 2` and let `X`"),
    ("`m_a, m_b <= k`", "`m_a, m_b <= k + 1`"),
    ("* **Proved here (Theorem 2.1):**", "* **Proved here (Theorem 2.2):**"),
    ("16 x 1999 = 31984", "16 x 1999 = 32000"),
    ("T_{(0,100,400,500,700)}(C,C,C,A,A; S)  = 1,",
     "T_{(0,100,400,500,700)}(C,C,C,A,A; S)  = 0,"),
    ("`22, 20, 24, 24` lags", "`23, 20, 24, 24` lags"),
    ("E22 stays **OPEN**", "E22 is **CLOSED**"),
    ("`eps = 1/20`, `K(a,a) = 19/20`", "`eps = 1/10`, `K(a,a) = 9/10`"),
    ("| circular words, 2 letters, full deck | 5 | `p = 10` ; `p = 14` | `0` |",
     "| circular words, 2 letters, full deck | 5 | `p = 10` ; `p = 13` | `0` |"),
    ("| set decks (all `k`-subsets) | 5 | `(m, R) = (7,16)` ; `(8,18)` (`--long`) | `0` |",
     "| set decks (all `k`-subsets) | 5 | `(m, R) = (7,17)` ; `(8,18)` (`--long`) | `0` |"),
    ("`Delta = 50 + (P - P)`", "`Delta = 49 + (P - P)`"),
    ("| (I-SLICE-COLL) | at `L = 2000`", "| (I-SLICE-COLL) | at `L = 2001`"),
    ("`(C + D + 50)` are disjoint", "`(C + D + 51)` are disjoint"),
    ("the sums `C + D` and `C + D'` are direct", "the sums `C + D` and `C + D'` are arbitrary"),
    ("`Z' = Z + t`. `[]`", "`Z' = Z + 2t`. `[]`"),
]


def block_J_mutations():
    global CHECKS
    text = NOTE.read_text()
    for old, new in NOTE_MUTATIONS:
        require(old in text, "[J-mut] mutation anchor present: %r" % old)
        mutated = text.replace(old, new, 1)
        require(mutated != text, "[J-mut] mutation changes the note: %r" % old)
        before = CHECKS
        caught = False
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                check_note(mutated)
        except SystemExit:
            caught = True
        CHECKS = before + 1
        if not caught:
            fail("[J-mut] mutation survived: %r -> %r" % (old, new))


# ----------------------------------------------------------------- [K] -----

VERIFIER_MUTATIONS = [
    ("Fraction(19, 20) + 3 * Fraction(1, 60), 1,", "Fraction(19, 20) + 3 * Fraction(1, 6), 1,"),
    ("DELTA = 50", "DELTA = 49"),
    ("P0 = [0, 100, 400, 600]", "P0 = [0, 100, 400, 601]"),
    ("eq((g, m), (1024, 0)", "eq((g, m), (1023, 0)"),
    ("eq(len(d9), 19", "eq(len(d9), 18"),
    ("eq(diffs[0], 50", "eq(diffs[0], 51"),
    ("eq(Counter(S), Counter({\"A\": L - 8, \"C\": 4, \"G\": 4})", "eq(Counter(S), Counter({\"A\": L - 7, \"C\": 4, \"G\": 4})"),
    ("for a in (3, 7, 9, 11):", "for a in (3, 7, 9):"),
    ("pinned = 2083 + (13 if mutations else 0) + (4 if long else 0)",
     "pinned = 2082 + (13 if mutations else 0) + (4 if long else 0)"),
]

# Mutations expected to survive: removing or weakening a check that is true.
VERIFIER_SURVIVORS = [
    ("eq(periods, [], \"[E] no nonzero period of 50 + (P - P)\")",
     "eq(periods[:0], [], \"[E] no nonzero period of 50 + (P - P)\")"),
    ("check(primitive(S) and primitive(Sp), \"[B] both primitive\")",
     "check(primitive(S), \"[B] both primitive\")"),
]


def run_packet(source, note, want_ok, tag):
    with tempfile.TemporaryDirectory(prefix="o4sep2audit-") as tmp:
        tmp = Path(tmp)
        (tmp / "verify_506_x10_o4_sep2.py").write_text(source)
        (tmp / "x10-o4-sep2-506.md").write_text(note)
        res = subprocess.run([sys.executable, str(tmp / "verify_506_x10_o4_sep2.py")],
                             capture_output=True, text=True, timeout=900)
    return res


def block_K():
    source = PACKET.read_text()
    note = NOTE.read_text()
    for old, new in VERIFIER_MUTATIONS:
        require(old in source, "[K] anchor present: %r" % old)
        res = run_packet(source.replace(old, new, 1), note, False, old)
        require(res.returncode != 0, "[K] mutation caught: %r" % old)
    for old, new in VERIFIER_SURVIVORS:
        require(old in source, "[K] survivor anchor present: %r" % old)
        res = run_packet(source.replace(old, new, 1), note, True, old)
        require(res.returncode == 0,
                "[K] pinned survivor still passes: %r (%s)" % (old, res.stdout[-200:]))
    # statement-level note mutations: the packet verifier's [I] pins are
    # substring pins, so every one of these survives (repair R-O4S2-5).
    for old, new in NOTE_MUTATIONS:
        require(old in note, "[K] note mutation anchor present: %r" % old)
        res = run_packet(source, note.replace(old, new, 1), True, old)
        require(res.returncode == 0,
                "[K] pinned note-mutation survivor: %r (%s)" % (old, res.stdout[-200:]))


# ----------------------------------------------------------------- [L] -----

def block_L():
    text = normalize(NOTE.read_text())
    for pin in ("O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete.",
                "Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone",
                "No general lower bound and no milestone completion is claimed.",
                "No leaf is upgraded."):
        require(pin in text, "[L] scope pin %r" % pin)
    for bad in ("milestone 2 is complete", "O4 is **CLOSED**", "E22 is **CLOSED**",
                "new axiom", "sorry", "admit"):
        require(bad not in text, "[L] absent %r" % bad)
    require("1/10" not in text, "[L] no other noise rate")
    source = PACKET.read_text()
    for bad in (r"\baxiom\b", r"\bsorry\b", r"\badmit\b"):
        require(not re.search(bad, source), "[L] packet verifier has no %r" % bad)


# ---------------------------------------------------------------- main -----

def main(argv):
    long = "--long" in argv
    mutations = "--mutations" in argv
    block("A", block_A)
    block("B", block_B)
    block("C", block_C)
    block("D", block_D)
    block("E", block_E)
    block("F", block_F, long)
    block("G", block_G, long)
    block("H", block_H)
    block("I", block_I)
    block("J", block_J, long)
    if mutations:
        block("J-mut", block_J_mutations)
        block("K", block_K)
    block("L", block_L)
    expected = {
        "A": 6, "B": 19, "C": 16, "D": 8, "E": 36,
        "F": 5 + (4 if long else 0), "G": 30 + (10 if long else 0), "H": 7, "I": 18567, "J": 91,
        "L": 14,
    }
    if mutations:
        expected["J-mut"] = 51
        expected["K"] = 56
    mismatch = [(name, COUNTS[name], expected.get(name))
                for name in COUNTS if COUNTS[name] != expected.get(name)]
    if mismatch:
        fail("block counts (name, ran, pinned) %r" % (mismatch,))
    peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if peak_kb >= 1500000:
        fail("peak memory %d KB exceeds 1.5 GB" % peak_kb)
    print("OK: %d exact checks, peak %d MB" % (CHECKS, peak_kb // 1024))


if __name__ == "__main__":
    main(sys.argv[1:])
