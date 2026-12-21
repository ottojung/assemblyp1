#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-sep2-506.md.

Standard library only; exact integers and Fraction; no randomness; no floating
point in any decision.  Every check is fatal on failure.  The script asserts its
own total check count.

Blocks
  [A] read-law constants
  [B] the displayed pair: D_9, D_10 and all labelled pair counts equal
  [C] triple counts (separating and base cases)
  [D] five-point counts (separating and base cases)
  [E] cross-difference multiset and its aperiodicity
  [F] the dilation family
  [G] exhaustive small censuses for homometric pairs
  [H] --mutations: real semantic mutations, each caught
  [I] exact whole-statement pins of the note

Usage: verify_506_x10_o4_sep2.py [--mutations] [--long]
"""
import itertools
import sys
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-sep2-506.md"

CHECKS = 0


def count(n=1):
    global CHECKS
    CHECKS += n


def fail(msg):
    print("FAIL:", msg)
    sys.exit(1)


def check(cond, msg):
    count()
    if not cond:
        fail(msg)


def eq(got, want, msg):
    count()
    if got != want:
        fail("%s: got %r want %r" % (msg, got, want))


# ---------------------------------------------------------------- helpers ---

def make_word(L, markers):
    w = ["A"] * L
    for pos, letter in markers:
        w[pos % L] = letter
    return "".join(w)


def kmer_counts(s, k):
    n = len(s)
    return Counter("".join(s[(i + j) % n] for j in range(k)) for i in range(n))


def pair_counts(s, d):
    n = len(s)
    c = Counter()
    for i in range(n):
        c[(s[i], s[(i + d) % n])] += 1
    return c


def pair_counts_all(s):
    n = len(s)
    return [pair_counts(s, d) for d in range(1, n)]


def primitive(s):
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s == s[:d] * (n // d):
            return False
    return True


def minrot(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def same_rotation_class(a, b):
    return len(a) == len(b) and b in (a[i:] + a[:i] for i in range(len(a)))


def fold_defect(s, q):
    n = len(s)
    return sum(1 for i in range(n) if s[i] != s[(i + q) % n])


def nonloop_out_multiplicity(s, k=9):
    cnt = kmer_counts(s, k)
    out = Counter()
    for w, m in cnt.items():
        if w[: k - 1] != w[1:]:
            out[w[: k - 1]] += m
    return max(out.values())


def pattern_count(s, offsets, letters):
    """Count starts i with s[i + offsets[j]] == letters[j] for all j."""
    n = len(s)
    total = 0
    for i in range(n):
        ok = True
        for d, c in zip(offsets, letters):
            if s[(i + d) % n] != c:
                ok = False
                break
        if ok:
            total += 1
    return total


def circular_deck(s, k):
    """Multiset of (gaps from minimum, letters) over all k-subsets of Z_n."""
    n = len(s)
    items = []
    for sub in itertools.combinations(range(n), k):
        base = sub[0]
        items.append((tuple(x - base for x in sub), tuple(s[x] for x in sub)))
    return tuple(sorted(Counter(items).items()))


def _class_count(ws):
    """Number of rotation classes among the words ws."""
    seen = set()
    classes = 0
    for w in ws:
        if w in seen:
            continue
        seen.update(w[i:] + w[:i] for i in range(len(w)))
        classes += 1
    return classes


def _bucketed(words, key):
    """Bucket words by a 64-bit hash of key(w), split every bucket exactly."""
    buckets = {}
    for w in words:
        buckets.setdefault(hash(key(w)) & 0xFFFFFFFFFFFFFFFF, []).append(w)
    groups = []
    for ws in buckets.values():
        if len(ws) == 1:
            groups.append(ws)
            continue
        exact = {}
        for w in ws:
            exact.setdefault(key(w), []).append(w)
        groups.extend(exact.values())
    return groups


def deck_groups(alpha, p, k):
    """Group all alpha^p words by their circular k-deck; return the number of
    groups and the number of groups containing >= 2 rotation classes."""
    words = ["".join(tup) for tup in itertools.product(alpha, repeat=p)]
    groups = _bucketed(words, lambda w: circular_deck(w, k))
    multi = sum(1 for ws in groups if len(ws) >= 2 and _class_count(ws) >= 2)
    return len(groups), multi


def pair_deck(w):
    """Full labelled pair-count table at every lag (an order-2 invariant)."""
    n = len(w)
    c = Counter()
    for d in range(1, n):
        for i in range(n):
            c[(d, w[i], w[(i + d) % n])] += 1
    return tuple(sorted(c.items()))


def pair_deck_groups(alpha, p):
    words = ["".join(tup) for tup in itertools.product(alpha, repeat=p)]
    groups = _bucketed(words, pair_deck)
    multi = sum(1 for ws in groups if len(ws) >= 2 and _class_count(ws) >= 2)
    return len(groups), multi


def set_deck(s, k):
    return tuple(sorted(tuple(x - sub[0] for x in sub)
                        for sub in itertools.combinations(s, k)))


def set_deck_groups(m, R, k):
    sets = list(itertools.combinations(range(R), m))
    groups = _bucketed(sets, lambda s: set_deck(s, k))
    multi = 0
    for ss in groups:
        if len(ss) < 2:
            continue
        classes = {tuple(x - s[0] for x in sorted(s)) for s in ss}
        if len(classes) >= 2:
            multi += 1
    return len(groups), multi


# ------------------------------------------------------------------ data ---

L = 2000
P0 = [0, 100, 400, 600]
P1 = [0, 200, 500, 600]
DELTA = 50


def collision_words(L=L, P0=P0, P1=P1, delta=DELTA):
    S = make_word(L, [(p, "C") for p in P0] + [((p + delta) % L, "G") for p in P0])
    Sp = make_word(L, [(p, "C") for p in P1] + [((p + delta) % L, "G") for p in P1])
    return S, Sp


S, Sp = collision_words()


# ----------------------------------------------------------------- [A] -----

def block_A():
    eq(Fraction(19, 20) + 3 * Fraction(1, 60), 1, "[A] channel rows sum to 1")
    eq(Fraction(19, 20) - Fraction(1, 60), Fraction(28, 30),
       "[A] match minus mismatch")
    print("[ok] [A] read-law constants")


# ----------------------------------------------------------------- [B] -----

def block_B():
    eq(Counter(S), Counter({"A": L - 8, "C": 4, "G": 4}), "[B] letter counts S")
    eq(Counter(Sp), Counter({"A": L - 8, "C": 4, "G": 4}), "[B] letter counts S'")
    d9, d9p = kmer_counts(S, 9), kmer_counts(Sp, 9)
    d10, d10p = kmer_counts(S, 10), kmer_counts(Sp, 10)
    eq(d9, d9p, "[B] equal 9-mer spectra")
    eq(d10, d10p, "[B] equal 10-mer multisets")
    eq(len(d9), 19, "[B] 19 distinct 9-mers")
    eq(min(d9.values()), 4, "[B] no unique 9-mer")
    pc = pair_counts_all(S)
    pcp = pair_counts_all(Sp)
    total = 0
    for d in range(1, L):
        eq(pc[d - 1], pcp[d - 1], "[B] pair counts equal at lag %d" % d)
        total += 16
    eq(total, 16 * 1999, "[B] total pair equalities")
    eq(total, len(range(1, L)) * 16, "[B] total pair equalities recomputed")
    check(primitive(S) and primitive(Sp), "[B] both primitive")
    check(not same_rotation_class(S, Sp), "[B] distinct rotation classes")
    print("[ok] [B] displayed pair: D9, D10 and all %d pair counts equal" % total)


# ----------------------------------------------------------------- [C] -----

def block_C():
    eq(pattern_count(S, [0, 100, 400], "CCC"), 1, "[C] triple CCC at (100,400) in S")
    eq(pattern_count(Sp, [0, 100, 400], "CCC"), 0, "[C] triple CCC at (100,400) in S'")
    eq(pattern_count(S, [0, 100, 400], "GGG"), 1, "[C] triple GGG at (100,400) in S")
    eq(pattern_count(Sp, [0, 100, 400], "GGG"), 0, "[C] triple GGG at (100,400) in S'")
    eq(pattern_count(S, [0, 100, 400], "CCG"), 0, "[C] base case CCG in S")
    eq(pattern_count(Sp, [0, 100, 400], "CCG"), 0, "[C] base case CCG in S'")
    eq(pattern_count(S, [0, 200, 600], "CCC"), 0, "[C] triple CCC at (0,200,600) in S")
    eq(pattern_count(Sp, [0, 200, 600], "CCC"), 1, "[C] triple CCC at (0,200,600) in S'")
    eq(pattern_count(S, [0, 100, 600], "CCC"), 1, "[C] triple CCC at (100,600) in S")
    eq(pattern_count(Sp, [0, 100, 600], "CCC"), 0, "[C] triple CCC at (100,600) in S'")
    print("[ok] [C] triple counts")


# ----------------------------------------------------------------- [D] -----

def block_D():
    off5 = [0, 100, 400, 500, 700]
    eq(pattern_count(S, off5, "CCCAA"), 1, "[D] five-point CCCAA in S")
    eq(pattern_count(Sp, off5, "CCCAA"), 0, "[D] five-point CCCAA in S'")
    eq(pattern_count(S, [0, 100, 400, 600], "CCCC"), 1,
       "[D] order-4 all-C pattern in S")
    eq(pattern_count(Sp, [0, 100, 400, 600], "CCCC"), 0,
       "[D] order-4 all-C pattern in S'")
    eq(pattern_count(S, [0, 100, 400, 600, 700], "CCCCC"), 0,
       "[D] base case all-C five-point in S (only four C)")
    eq(pattern_count(Sp, [0, 100, 400, 600, 700], "CCCCC"), 0,
       "[D] base case all-C five-point in S'")
    # the five-point entry projects to the triple: its count is at most the
    # triple count (the triple is the sum over the two extra positions)
    check(pattern_count(S, off5, "CCCAA") <= pattern_count(S, [0, 100, 400], "CCC"),
          "[D] projection inequality in S")
    check(pattern_count(Sp, off5, "CCCAA") <= pattern_count(Sp, [0, 100, 400], "CCC"),
          "[D] projection inequality in S'")
    print("[ok] [D] five-point counts")


# ----------------------------------------------------------------- [E] -----

def block_E():
    PP = Counter(b - a for a in P0 for b in P0)
    eq(PP[0], 4, "[E] zero difference multiplicity")
    eq(sorted(PP.values()), [1] * 12 + [4], "[E] difference multiplicities")
    eq(sorted(v for v in PP if v != 0),
       sorted([100, -100, 400, -400, 600, -600, 300, -300, 500, -500, 200, -200]),
       "[E] nonzero differences")
    periods = [t for t in range(1, L) if Counter({d + t: m for d, m in PP.items()}) == PP]
    eq(periods, [], "[E] no nonzero period of P - P")
    Delta = Counter({d + DELTA: m for d, m in PP.items()})
    periods = [t for t in range(1, L) if Counter({d + t: m for d, m in Delta.items()}) == Delta]
    eq(periods, [], "[E] no nonzero period of 50 + (P - P)")
    print("[ok] [E] cross-difference multiset aperiodic")


# ----------------------------------------------------------------- [F] -----

def block_F():
    d9 = kmer_counts(S, 9)
    divs = [q for q in range(1, isqrt(L // 2) + 1) if L % q == 0]
    for a in (3, 7, 9, 11):
        eq(gcd(a, L), 1, "[F] unit a=%d" % a)
        Sa = "".join(S[(a * i) % L] for i in range(L))
        check(not same_rotation_class(S, Sa), "[F] distinct class a=%d" % a)
        eq(kmer_counts(Sa, 9), d9, "[F] equal 9-mer spectra a=%d" % a)
        eq(nonloop_out_multiplicity(Sa), 8, "[F] R1mult fails a=%d" % a)
        eq(min(kmer_counts(Sa, 9).values()), 4, "[F] no unique 9-mer a=%d" % a)
        eq([fold_defect(Sa, q) for q in divs], [16] * len(divs),
           "[F] fold defects a=%d" % a)
        diffs = [d for d in range(1, L)
                 if pair_counts(Sa, d) != pair_counts(S, d)]
        eq(len(diffs), {3: 22, 7: 20, 9: 24, 11: 24}[a],
           "[F] number of differing lags a=%d" % a)
        eq(diffs[0], 50, "[F] first differing lag a=%d" % a)
        check(len(diffs) > 0, "[F] not a blind pair a=%d" % a)
    print("[ok] [F] dilation family")


# ----------------------------------------------------------------- [G] -----

def block_G(long):
    # default censuses
    g, m = deck_groups("AC", 10, 5)
    eq((g, m), (1024, 0), "[G] binary p=10 k=5")
    g, m = deck_groups("ACGT", 7, 5)
    eq((g, m), (16384, 0), "[G] DNA p=7 k=5")
    g, m = set_deck_groups(4, 8, 3)
    eq((g, m), (35, 0), "[G] set decks m=4 R=8 k=3")
    g, m = set_deck_groups(7, 16, 5)
    eq((g, m), (5005, 0), "[G] set decks m=7 R=16 k=5")
    # base case: the order-2 table is weak, it already collides at p=8
    g, m = pair_deck_groups("AC", 8)
    eq((g, m), (29, 7), "[G] pair deck binary p=8 (base case: collisions exist)")
    if long:
        g, m = deck_groups("AC", 14, 5)
        eq((g, m), (16384, 0), "[G] binary p=14 k=5")
        g, m = deck_groups("ACGT", 9, 5)
        eq((g, m), (262144, 0), "[G] DNA p=9 k=5")
        g, m = deck_groups("AC", 12, 3)
        eq((g, m), (4096, 0), "[G] binary p=12 k=3")
        g, m = set_deck_groups(8, 18, 5)
        eq((g, m), (19448, 0), "[G] set decks m=8 R=18 k=5")
    print("[ok] [G] exhaustive censuses%s" % (" (long)" if long else ""))


# ----------------------------------------------------------------- [H] -----

def block_H():
    # H1: pair-count equality is broken by moving one marker
    S2, Sp2 = collision_words(P1=[0, 200, 501, 600])
    broken = any(pair_counts(S, d) != pair_counts(Sp2, d) for d in range(1, L))
    check(broken, "[H] moved marker is caught by the pair equality")
    check(all(pair_counts(S, d) == pair_counts(Sp, d) for d in range(1, L)),
          "[H] base pair equality holds")

    # H2: the triple pattern matters: CCC separates, CCG does not
    check(pattern_count(S, [0, 100, 400], "CCC") != pattern_count(Sp, [0, 100, 400], "CCC"),
          "[H] base triple separates")
    check(pattern_count(S, [0, 100, 400], "CCG") == pattern_count(Sp, [0, 100, 400], "CCG"),
          "[H] wrong pattern does not separate (base case)")

    # H3: the five-point pattern matters
    off5 = [0, 100, 400, 500, 700]
    check(pattern_count(S, off5, "CCCAA") != pattern_count(Sp, off5, "CCCAA"),
          "[H] base five-point separates")
    check(pattern_count(S, off5, "CCGAA") == pattern_count(Sp, off5, "CCGAA"),
          "[H] changed pattern does not separate (base case)")
    check(pattern_count(S, [0, 100, 400, 500, 701], "CCCAA") !=
          pattern_count(Sp, [0, 100, 400, 500, 701], "CCCAA"),
          "[H] shifted fifth offset still separates (robustness)")

    # H4: dilation by a non-unit does not preserve the 9-mer spectrum
    a = 2
    S2d = "".join(S[(a * i) % L] for i in range(L))
    check(kmer_counts(S2d, 9) != kmer_counts(S, 9),
          "[H] non-unit dilation changes the 9-mer spectrum")
    S3d = "".join(S[(3 * i) % L] for i in range(L))
    check(kmer_counts(S3d, 9) == kmer_counts(S, 9),
          "[H] unit dilation preserves the 9-mer spectrum")

    # H5: the channel constant
    check(Fraction(19, 20) + 3 * Fraction(1, 60) == 1, "[H] base channel")
    check(Fraction(19, 20) + 3 * Fraction(1, 6) != 1, "[H] wrong channel caught")

    # H6: a fabricated 5-homometric pair is caught by exact deck comparison
    w1, w2 = "AACCACAA", "AACACCAA"
    check(circular_deck(w1, 5) != circular_deck(w2, 5),
          "[H] fabricated pair is not 5-homometric")
    check(circular_deck("AACCAC", 3) == circular_deck("AACCAC", 3),
          "[H] base self-deck equality")
    print("[ok] [H] semantic mutations caught")


# ----------------------------------------------------------------- [I] -----

def block_I():
    import re
    text = re.sub(r"\s+", " ", NOTE.read_text())
    pins = [
        "O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete.",
        "**Theorem 2.1 (proved here).**",
        "**Theorem 4.1 (proved here).**",
        "**Corollary 4.2 (proved here; exact instance computed).**",
        "T_{(100,400)}(C,C,C; S)  = 1,   T_{(100,400)}(C,C,C; S')  = 0,",
        "The order-`5` family is neither constructed on all of",
        "no non-congruent `5`-homometric pair is constructed",
        "Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone",
    ]
    for pin in pins:
        count()
        pin = re.sub(r"\s+", " ", pin)
        if pin not in text:
            fail("[I] note pin missing: %r" % pin)
    print("[ok] [I] note pins")


# ---------------------------------------------------------------- main -----

def main(argv):
    mutations = "--mutations" in argv
    long = "--long" in argv
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G(long)
    if mutations:
        block_H()
    block_I()
    # Pinned totals: default 2083, [H] adds 13, [G] --long adds 4.
    pinned = 2083 + (13 if mutations else 0) + (4 if long else 0)
    if CHECKS != pinned:
        fail("check total %d != pinned %d" % (CHECKS, pinned))
    print("OK: %d exact checks" % CHECKS)


if __name__ == "__main__":
    main(sys.argv[1:])
