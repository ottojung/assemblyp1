#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-e1-506.md (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O4, E22: the E <= 1 stratum at B = L).

Written from the definitions by the auditor; it reuses no code from the packet
verifier verify_506_x10_o4_e1.py. Standard library only, exact integers and
fractions.Fraction, no randomness in any decision, no floating point in any
decision. Every failure is fatal (SystemExit) and the exact check total is
asserted per mode.

Modes
  python3 verify_506_x10_o4_e1_audit.py             (default)
  python3 verify_506_x10_o4_e1_audit.py --long      (binary censuses to L = 15)
  python3 verify_506_x10_o4_e1_audit.py --mutations (mutation blocks only)

Blocks
  [A] the tag-22 gate arithmetic: b(400), b(4^9), T22 values, exact rational
      e and ln brackets, the coefficient absorption actually needed, the
      yardstick conversion, W_max and 2^8 <= 400 < 3^8.
  [B] the 10-mer candidate census of binary primitive words L = 10..14
      (L = 15 with --long): group counts, 9-mer-excess group counts, and the
      singleton property at the *audited* hypothesis E <= 1. It also records
      that the singleton property at E(T) <= 1 (what the packet verifier
      checks) is false: at L = 17 two primitive classes share their 10-mer
      multiset with E(T) = 0 and E = 2.
  [C] the excess identities and the distance-1 sharing bound/identity on all
      binary words L = 10..12 and all ternary words L = 10, plus the
      counterexample A^4 C A^4 to the "every out-edge" quantifier of
      Proposition 5.4(3).
  [D] a 400-edge Eulerian 10-mer multiset with 400 distinct edges and a
      vertex of out-degree 3, realizing two primitive L = 400 words with the
      same 10-mer multiset in distinct rotation classes (E(T) = 0): the
      singleton step of the target's Theorem 3.1 fails at its own L = 400.
  [E] the exhaustive binary E = 1 census L = 11..14 (L = 15 with --long):
      exact maxima of min_a W(a) scaled by 60^9, pinned and <= 1/20.
  [F] the pinned L = 400 word WORD_E1: length, E = 1, exact min W and argmin,
      counts, primitivity, both R1mult readings, multiplicity histogram and
      400 distinct 10-mers.
  [G] exact whole-statement pins of the audited note and statement-level note
      mutations, each asserted to break its pin.
  [H] source mutations of the packet verifier, each run and asserted to fail.
"""

import collections
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-e1-506.md"
PACKET_VERIFIER = HERE / "verify_506_x10_o4_e1.py"

LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}
SCALE = 60 ** 9              # W(a) is compared as an integer multiple of 60^-9
HALF = 3 * 60 ** 8           # 1/20 in the same scale

N = 0


def ok(cond, msg):
    global N
    N += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def eq(got, want, msg):
    ok(got == want, "%s: got %r, want %r" % (msg, got, want))


# ---------------------------------------------------------------- word tools

def as_ints(word):
    return tuple(IDX[c] for c in word)


def kmer_multiset(word, k):
    L = len(word)
    return collections.Counter(tuple(word[(i + j) % L] for j in range(k))
                               for i in range(L))


def excess(word, k):
    return len(word) - len(kmer_multiset(word, k))


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def false_match_weight(word, a, d9=None):
    """60^9 * W(a), W over the cyclic windows, exact integer."""
    if d9 is None:
        d9 = kmer_multiset(word, 9)
    total = 0
    for w, m in d9.items():
        if w == a:
            continue
        total += m * 60 ** (9 - hamming(w, a))
    return total


def min_unique_weight(word):
    d9 = kmer_multiset(word, 9)
    best = None
    arg = None
    for a, m in d9.items():
        if m != 1:
            continue
        w = false_match_weight(word, a, d9)
        if best is None or w < best:
            best, arg = w, a
    return best, arg


def rotation_class(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def primitive(word):
    L = len(word)
    for d in range(1, L):
        if L % d == 0 and all(word[i] == word[i % d] for i in range(L)):
            return False
    return True


def counts_acgt(word):
    c = collections.Counter(word)
    return tuple(c.get(i, 0) for i in range(4))


def r1_readings(word):
    """(multiplicity reading fails, distinct-edge reading fails)."""
    d9 = kmer_multiset(word, 9)
    succ = collections.defaultdict(collections.Counter)
    for e, m in d9.items():
        succ[e[:8]][e[1:]] += m
    mult_fail = any(sum(m for w, m in s.items() if w != v) > 1
                    for v, s in succ.items())
    edge_fail = any(sum(1 for w in s if w != v) > 1
                    for v, s in succ.items())
    return mult_fail, edge_fail


def ceil_log2(n):
    b = 0
    while (1 << b) < n:
        b += 1
    return b


def t22(u, L):
    return 14000 * L * (u + 2) + 9800 * L * ceil_log2(L)


# ---------------------------------------------------------------- e and ln

def exp_brackets(terms=14):
    """Rational brackets for e from sum 1/k! with a geometric tail."""
    s = Fraction(0)
    fact = 1
    for k in range(terms):
        if k:
            fact *= k
        s += Fraction(1, fact)
    fact_next = fact * terms
    tail = Fraction(1, fact_next) * Fraction(terms, terms - 1)
    return s, s + tail


def ln2_brackets(terms=20):
    """ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^(2k+1)/(2k+1), exact tail."""
    x = Fraction(1, 3)
    s = Fraction(0)
    for k in range(terms):
        s += x ** (2 * k + 1) / (2 * k + 1)
    s *= 2
    # remaining terms <= 2 * x^(2 terms+1)/((2 terms+1)(1-x^2))
    rem = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return s, s + rem


# ---------------------------------------------------------------- blocks

def block_a():
    eq(ceil_log2(400), 9, "[A] b(400)")
    eq(ceil_log2(4 ** 9), 18, "[A] b(4^9)")
    eq(t22(3, 400), 63280000, "[A] T22(3,400)")
    eq(t22(4, 400), 68880000, "[A] T22(4,400)")
    eq(t22(3, 4 ** 9), 64592281600, "[A] T22(3,4^9)")

    e_lo, e_hi = exp_brackets()
    ok(e_lo > Fraction(2718, 1000), "[A] e > 2.718")
    ok(e_hi < Fraction(272, 100), "[A] e < 2.72")
    # 8 > e^2  <=> ln 2 > 2/3 ;  2^10 < e^7 <=> ln 2 < 7/10
    ok(8 > e_hi ** 2, "[A] ln 2 > 2/3")
    ok(1024 < e_lo ** 7, "[A] ln 2 < 7/10")
    # ln 400 in (5, 6)
    ok(e_hi ** 5 < 400, "[A] ln 400 > 5")
    ok(e_lo ** 6 > 400, "[A] ln 400 < 6")
    l2_lo, l2_hi = ln2_brackets()
    ok(l2_lo > Fraction(2, 3) and l2_hi < Fraction(7, 10), "[A] ln 2 bracket")

    # T22 <= 14000 Lu + 28000 L + 9800 L(1 + 1.5 ln L)
    #     <= 30000 L(u + ln L) for u >= 3
    ok(14000 <= 30000, "[A] coefficient of L u")
    ok(28000 + 9800 <= (30000 - 14000) * 3, "[A] constant absorbed at u = 3")
    ok(Fraction(9800 * 3, 2) <= 30000, "[A] coefficient of L ln L")
    # the verifier's weaker version is true but does not imply the one above
    ok(28000 + 9800 <= 30000 * 3, "[A] the packet verifier's weaker check")
    eq(Fraction(3 * 10 ** 12) * Fraction(1, 10 ** 8), Fraction(3 * 10 ** 4),
       "[A] yardstick conversion")
    # W_max = 48001 n L >= |C| L for |C| = 1 and n >= 1
    ok(48001 * 1 * 400 >= 400, "[A] W_max covers one class")
    eq(2 ** 8, 256, "[A] 2^8")
    eq(3 ** 8, 6561, "[A] 3^8")
    ok(2 ** 8 <= 400 < 3 ** 8, "[A] min out-degree at most 2 at L = 400")


def census_groups(L):
    groups = collections.defaultdict(set)
    for x in range(2 ** L):
        w = "".join("AC"[(x >> i) & 1] for i in range(L))
        if not primitive(w):
            continue
        key = tuple(sorted(kmer_multiset(w, 10).items()))
        groups[key].add(rotation_class(w))
    return groups


def block_b(long_run):
    group_pins = {10: 99, 11: 186, 12: 335, 13: 630, 14: 1161, 15: 2182}
    e9_pins = {10: 0, 11: 10, 12: 6, 13: 18, 14: 36, 15: 106}
    for L in range(10, 16 if long_run else 15):
        groups = census_groups(L)
        eq(len(groups), group_pins[L], "[B] group count L=%d" % L)
        n_e9 = 0
        for key, classes in groups.items():
            e10 = L - len(key)
            m9 = len({u[:9] for (u, m) in key})
            e9 = L - m9
            ok(e10 >= 0 and e10 <= e9, "[B] E(T) <= E at L=%d" % L)
            if e9 <= 1:
                eq(len(classes), 1, "[B] singleton at E <= 1, L=%d" % L)
            if e9 == 1:
                n_e9 += 1
        eq(n_e9, e9_pins[L], "[B] E=1 group count L=%d" % L)

    # The E(T) <= 1 singleton claim is false in general.
    w = as_ints("AAAAAACAAAAACAAAC")
    T = kmer_multiset(w, 10)
    eq(len(w), 17, "[B] witness length")
    ok(primitive(w), "[B] witness primitive")
    eq(len(T), 17, "[B] witness E(T) = 0")
    eq(excess(w, 9), 2, "[B] witness E = 2")
    mates = set()
    for x in range(2 ** 17):
        v = tuple((x >> i) & 1 for i in range(17))
        if primitive(v) and kmer_multiset(v, 10) == T:
            mates.add(rotation_class(v))
    eq(len(mates), 2, "[B] two classes share the 10-mer multiset")


def block_c():
    for alphabet, lengths in (((0, 1), range(10, 13)), ((0, 1, 2), range(10, 11))):
        n = len(alphabet)
        for L in lengths:
            for x in range(n ** L):
                w = []
                y = x
                for _ in range(L):
                    w.append(alphabet[y % n])
                    y //= n
                w = tuple(w)
                d9 = kmer_multiset(w, 9)
                d8 = kmer_multiset(w, 8)
                M9, V8 = len(d9), len(d8)
                E9, E8 = L - M9, L - V8
                eq(E8, E9 + (M9 - V8), "[C] E8 identity")
                ok(E8 >= E9, "[C] E8 >= E9")
                outm = collections.Counter()
                succ = collections.defaultdict(set)
                inm = collections.Counter()
                pred = collections.defaultdict(set)
                for e, m in d9.items():
                    outm[e[:8]] += m
                    succ[e[:8]].add(e[1:])
                    inm[e[1:]] += m
                    pred[e[1:]].add(e[:8])
                dmin = min(len(succ[v]) for v in d8)
                ok(V8 >= dmin ** 8, "[C] reachability")
                eq(dmin, 1, "[C] reachability is vacuous below L = 256")
                lhs = 0
                for a, m in d9.items():
                    if m != 1:
                        continue
                    b1 = (outm[a[:8]] - 1) + (outm[a[1:]] - 1)
                    lhs += b1
                    ok(false_match_weight(w, a, d9) >= b1 * 60 ** 8,
                       "[C] W(a) >= b1/60")
                rhs = (sum(d * (len(succ[v]) - 1) for v, d in outm.items())
                       + sum(d * (len(pred[v]) - 1) for v, d in outm.items()))
                for a, m in d9.items():
                    if m >= 2:
                        rhs -= (outm[a[:8]] - m) + (outm[a[1:]] - m)
                eq(lhs, rhs, "[C] sharing sum identity")

    # Proposition 5.4(3) "every out-edge": the doubled edge is a counterexample.
    w = as_ints("CAAAACAAAAA")
    d9 = kmer_multiset(w, 9)
    eq(excess(w, 9), 1, "[C] counterexample E = 1")
    doubled = [a for a, m in d9.items() if m == 2]
    eq(len(doubled), 1, "[C] counterexample has one doubled 9-mer")
    a = doubled[0]
    eq(a, as_ints("AAAACAAAA"), "[C] counterexample doubled 9-mer")
    outm = collections.Counter()
    succ = collections.defaultdict(set)
    for e, m in d9.items():
        outm[e[:8]] += m
        succ[e[:8]].add(e[1:])
    eq(outm[a[:8]], 2, "[C] counterexample occ8(prefix)")
    eq(outm[a[1:]], 2, "[C] counterexample occ8(suffix)")
    eq(len(succ[a[:8]]), 1, "[C] counterexample s_v")
    c1 = sum(m for e, m in d9.items() if e != a and hamming(e, a) == 1)
    eq(c1, 0, "[C] counterexample c_1")
    eq((outm[a[:8]] - 1) + (outm[a[1:]] - 1), 2, "[C] counterexample b_1")


def find_cycle(start, length, forbidden_v, forbidden_e):
    """A simple cycle of `length` edges from start back to start, or None."""
    path = [start]
    visited = {start}

    def dfs():
        cur = path[-1]
        for c in range(4):
            nxt = cur[1:] + (c,)
            edge = (cur, c)
            if edge in forbidden_e:
                continue
            if nxt == start and len(path) == length:
                return list(path) + [start]
            if nxt in visited or nxt in forbidden_v or len(path) >= length:
                continue
            visited.add(nxt)
            path.append(nxt)
            got = dfs()
            if got:
                return got
            path.pop()
            visited.discard(nxt)
        return None

    return dfs()


def block_d():
    v0 = as_ints("ACACACACA")
    p = as_ints("CACACACAC")
    # 2-cycle v0 -> p -> v0
    eq(v0[1:], p[:8], "[D] 2-cycle edge v0 -> p")
    eq(p[1:], v0[:8], "[D] 2-cycle edge p -> v0")
    cyc9 = find_cycle(v0, 9, {p}, set())
    ok(cyc9 is not None, "[D] 9-cycle through v0")
    main = find_cycle(v0, 389, {p} | set(cyc9[1:-1]), set())
    ok(main is not None, "[D] 389-cycle through v0")
    det2 = [(v0, 1), (p, 0)]
    det9 = [(cyc9[i], cyc9[i + 1][8]) for i in range(9)]
    mainE = [(main[i], main[i + 1][8]) for i in range(389)]
    edges = mainE + det2 + det9
    eq(len(edges), 400, "[D] edge count")
    eq(len(set(edges)), 400, "[D] distinct edges")
    eq(sum(1 for t, c in edges if t == v0), 3, "[D] out-degree 3 at v0")

    def letters(seq):
        return "".join(LETTERS[c] for t, c in seq)

    w1 = letters(mainE + det2 + det9)
    w2 = letters(mainE + det9 + det2)
    eq(len(w1), 400, "[D] first word length")
    eq(len(w2), 400, "[D] second word length")
    ok(w1 != w2, "[D] the two words differ")
    eq(kmer_multiset(as_ints(w1), 10), kmer_multiset(as_ints(w2), 10),
       "[D] same 10-mer multiset")
    eq(excess(as_ints(w1), 10), 0, "[D] E(T) = 0")
    ok(primitive(as_ints(w1)) and primitive(as_ints(w2)), "[D] both primitive")
    ok(rotation_class(w1) != rotation_class(w2), "[D] distinct classes")


def block_e(long_run):
    pins = {11: 358318080000000, 12: 179159040014520,
            13: 170855088487320, 14: 193295808000000,
            15: 339098140800000}
    for L in range(11, 16 if long_run else 15):
        best = None
        seen = 0
        for x in range(2 ** L):
            w = tuple((x >> i) & 1 for i in range(L))
            if excess(w, 9) != 1:
                continue
            seen += 1
            mw, _ = min_unique_weight(w)
            if best is None or mw > best:
                best = mw
        ok(seen > 0, "[E] there are E = 1 words at L=%d" % L)
        eq(best, pins[L], "[E] max min-W at L=%d" % L)
        ok(best <= HALF, "[E] max min-W <= 1/20 at L=%d" % L)
    # no binary E = 1 word at L = 10
    ok(all(excess(tuple((x >> i) & 1 for i in range(10)), 9) != 1
           for x in range(2 ** 10)), "[E] no E = 1 word at L = 10")


def block_f():
    word = (
        "CTACTAGGGCGGCATTTACAAACGATTGCATTGATCCATTCACAAAGCACGGCGTGCTTCACATCCGAATACAC"
        "AGAGGTCGCTGCGGCGCATTCAGGATGTCTGGTAGTGCTGGTGAGCCTGGAGAGGTATGCGGTACTAGCGTAC"
        "GTTGTCGCCCGGACGACATTCCGAAGTTGATTCTAGAGGCACCACGACCCTGAAGATACCTGTGACAGTCTC"
        "GCTAGGTTTAATTCCTTCAGTAGTCAAAACGATTTGGGCATAGGCCTGGGGAGAGGCGAGCTAGCTACCTG"
        "TGCCTCGAATCGTATTCCACCGCCGGCTACGGGCCTGCGTTCAAAACGACAACTATCCCGGACGGAAAAAC"
        "GGGACTGAAGCGATCTTTTCCGGCCGTACACTGTGTAGT")
    w = as_ints(word)
    eq(len(w), 400, "[F] length")
    eq(excess(w, 9), 1, "[F] E = 1")
    mw, arg = min_unique_weight(w)
    eq(mw, 13836327992, "[F] exact min W")
    eq(arg, as_ints("ACGGAAAAA"), "[F] argmin")
    ok(mw <= HALF, "[F] in A_dag")
    eq(counts_acgt(w), (95, 103, 111, 91), "[F] counts")
    ok(primitive(w), "[F] primitive")
    eq(r1_readings(w), (True, True), "[F] fails R1mult in both readings")
    d9 = kmer_multiset(w, 9)
    eq(dict(sorted(collections.Counter(d9.values()).items())), {1: 398, 2: 1},
       "[F] multiplicity histogram")
    eq(len(kmer_multiset(w, 10)), 400, "[F] 400 distinct 10-mers")
    eq(excess(w, 10), 0, "[F] E(T) = 0")


# ---------------------------------------------------------------- mutations

def block_g():
    text = re.sub(r"\s+", " ", NOTE.read_text())
    pins = {
        "open-o4": "O4 stays **OPEN**",
        "open-e22": "E22 stays **OPEN**",
        "info-upper": "`(Info-Upper)` stays a **conjecture**",
        "milestone": "Milestone 2 is not complete.",
        "eps": "Exactly `eps = 1/20`",
        "nonempty": "`L = 4^9`, hence at some `L >= 400` (repair R-O4E1-5); this decides the",
        "home": "class `H_{E<=1} = {S in C_506 : |S| = L, E(S) <= 1}` with constants",
        "psound": "1. *(P-sound) for every `L >= 400`, every `S in C_506` with `|S| = L` and `E(T_S) <= 1`, every",
        "lemma22": "union), and `H_T = {E = 0} cap (RES \\ H_R1)`. Moreover `H_T` is contained in",
        "prop54": "`occ8(v) <= 2`, then every out-edge `a` of `v` with `m_a = 1` has",
        "e1open": "`{E = 1} cap (RES \\ H_R1)` stays **OPEN**.",
        "gate": "T22(u,L) = 14000 L(u+2) + 9800 L b <= 3 x 10^4 L(u + ln L) <= 3 x 10^12",
        "repair1": "R-O4E1-1",
        "repair2": "R-O4E1-2",
        "repair3": "R-O4E1-3",
        "repair4": "R-O4E1-4",
        "repair5": "R-O4E1-5",
        "repair6": "R-O4E1-6",
        "repair7": "R-O4E1-7",
        "repair8": "R-O4E1-8",
    }
    counts = {}
    for name, pin in pins.items():
        c = text.count(pin)
        ok(c >= 1, "[G] pin present: %s" % name)
        counts[name] = c
    # statement-level mutations: each must change its pin's occurrence count
    mutations = [
        ("open-o4", "O4 stays **OPEN**", "O4 stays **CLOSED**"),
        ("open-e22", "E22 stays **OPEN**", "E22 is **CLOSED**"),
        ("info-upper", "`(Info-Upper)` stays a **conjecture**", "`(Info-Upper)` is proved"),
        ("milestone", "Milestone 2 is not complete.", "Milestone 2 is complete."),
        ("eps", "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"),
        ("nonempty", "`L = 4^9`, hence at some `L >= 400`", "every `L >= 400`"),
        ("home", "`H_{E<=1} = {S in C_506 : |S| = L, E(S) <= 1}`", "`H_{E<=1} = {S in C_506 : |S| = L, E(T_S) <= 1}`"),
        ("psound", "for every `L >= 400`", "for every `L >= 2`"),
        ("lemma22", "`H_T = {E = 0} cap (RES \\ H_R1)`. Moreover `H_T` is contained in", "`H_T = {E(T) = 0} cap (RES \\ H_R1)`."),
        ("prop54", "every out-edge `a` of `v` with `m_a = 1`", "every out-edge `a` of `v`"),
        ("e1open", "`{E = 1} cap (RES \\ H_R1)` stays **OPEN**.", "`{E = 1} cap (RES \\ H_R1)` is decoded."),
        ("gate", "<= 3 x 10^12", "<= 10^9"),
    ]
    for name, old, new in mutations:
        ok(text.count(old) >= 1, "[G] mutation source present: %s" % name)
        mutated = text.replace(old, new)
        ok(mutated != text, "[G] mutation changes the text: %s" % name)
        changed = any(mutated.count(p) != c for p, c in
                      ((pins[name], counts[name]),))
        ok(changed, "[G] pin catches the mutation: %s" % name)


def block_h():
    source = PACKET_VERIFIER.read_text()
    ok("try:" not in source, "[H] no try/except around the blocks")
    mutations = [
        ("eq((400 - 1).bit_length(), 9, 'b(400)')",
         "eq((400 - 1).bit_length(), 8, 'b(400)')", ()),
        ("eq(T22(3, 400), 63280000, 'T22(3,400)')",
         "eq(T22(3, 400), 63280001, 'T22(3,400)')", ()),
        ("ok(2 ** 8 <= 400 < 3 ** 8,", "ok(2 ** 9 <= 400 < 3 ** 8,", ()),
        ("pinned_groups = {10: 99,", "pinned_groups = {10: 98,", ()),
        ("E9 = L - len({u[:9] for (u, m) in key})",
         "E9 = L - len({u[:8] for (u, m) in key})", ()),
        ("eq(E8, E9 + (M9 - V8), 'E8 = E9 + (M9 - V8)')",
         "eq(E8, E9 + (M9 - V8) + 1, 'E8 = E9 + (M9 - V8)')", ()),
        ("- corr,", "- corr + 1,", ()),
        ("eq(best, pinned_max[L], 'binary E=1 max min-W at L=%d' % L)",
         "eq(best, pinned_max[L] + 1, 'binary E=1 max min-W at L=%d' % L)", ()),
        ("ok(THR == 3 * 60 ** 8, 'F2 base threshold is 1/20')",
         "ok(THR == 6 * 60 ** 8, 'F2 base threshold is 1/20')", ("--mutations",)),
        ("ok(not (2 ** 9 <= 400), 'F3 2^9 = 512 <= 400 is false')",
         "ok(not (2 ** 8 <= 400), 'F3 2^9 = 512 <= 400 is false')", ("--mutations",)),
    ]
    caught = 0
    with tempfile.TemporaryDirectory() as td:
        for i, (old, new, args) in enumerate(mutations):
            ok(source.count(old) == 1,
               "[H] mutation %d has a unique source site" % i)
            path = Path(td) / ("mut%d.py" % i)
            path.write_text(source.replace(old, new))
            try:
                run = subprocess.run([sys.executable, str(path)] + list(args),
                                     capture_output=True, text=True, timeout=600)
            except subprocess.TimeoutExpired:
                ok(False, "[H] mutation %d timed out" % i)
            ok(run.returncode != 0, "[H] mutation %d is caught" % i)
            ok("FAIL" in (run.stdout + run.stderr),
               "[H] mutation %d fails through an assertion" % i)
            caught += 1
    eq(caught, len(mutations), "[H] all packet-verifier mutations caught")


def main(argv):
    long_run = "--long" in argv
    only_mut = "--mutations" in argv
    if not only_mut:
        block_a()
        block_b(long_run)
        block_c()
        block_d()
        block_e(long_run)
        block_f()
    block_g()
    block_h()
    totals = {(False, False): 1004123, (True, False): 1008412,
              (False, True): 88, (True, True): 88}
    if N != totals[(long_run, only_mut)]:
        raise SystemExit("FAIL: exact check total: got %d, want %d"
                         % (N, totals[(long_run, only_mut)]))
    print("OK: %d exact checks" % N)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
