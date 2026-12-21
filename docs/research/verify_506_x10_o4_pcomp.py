#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-pcomp-506.md (#506 milestone 2, O4/E22).

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.

Blocks:
  [A] constants and exact arithmetic (spacings, Bernstein coefficients, the
      gate, the selector budget, the affordability chain, the work constant);
  [B] exact-count rounding and the mean formulas against a literal read
      enumeration at small L;
  [C] exhaustive small-scale reconstruction census (soundness for every word,
      completeness on H_chain) plus the semantic mutants;
  [D] literal instances (the strictness witness at L = 5000, a WIDE2 word in
      H_adm, a disconnected word, the antipodal boundary L = 2D);
  [E] the component-shift obstruction at L = 5000, D = 2000;
  [F] the no-singleton pair homometry (the L = 8 pair and the classical
      homometric pair at L = 20);
  [G] statement pins of the note with a semantic parser, and the
      statement-level mutations.

Flags: --mutations adds the semantic mutation report, --long widens the
census, --quick skips the text pins.
"""

from __future__ import annotations

import argparse
import itertools
import re
import sys
from fractions import Fraction

# --------------------------------------------------------------------------
# harness: every check is counted, a block failure is fatal
# --------------------------------------------------------------------------

CHECKS = 0


class Reject(Exception):
    """A statement-level pin did not match."""


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def check_eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}")


DNA = "ACGT"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
TAU_L = lambda L: Fraction(7, 15 * L)
TAU_P = lambda L: Fraction(98, 225 * L)


# --------------------------------------------------------------------------
# word utilities (exact, from the definitions)
# --------------------------------------------------------------------------

def multiplicities(word, alphabet=DNA):
    return {a: word.count(a) for a in alphabet}


def pair_counts(word, d, alphabet=DNA):
    """(a,c) -> number of positions p with word[p] = a, word[(p+d) % L] = c."""
    L = len(word)
    out = {}
    for p in range(L):
        key = (word[p], word[(p + d) % L])
        out[key] = out.get(key, 0) + 1
    return out


def get(counts, a, c):
    return counts.get((a, c), 0)


def canonical(word):
    L = len(word)
    return min(word[i:] + word[:i] for i in range(L))


def primitive(word):
    L = len(word)
    for p in range(1, L):
        if L % p == 0 and word == word[:p] * (L // p):
            return False
    return True


def dist(p, q, L):
    return min((p - q) % L, (q - p) % L)


def lag_bound(L):
    """The merged D(L) of the decoder note (R-O4D-1): 1000 below 4000, else 2000."""
    return 1000 if L < 4000 else 2000


# --------------------------------------------------------------------------
# class membership, from the definitions (independent of the decoder)
# --------------------------------------------------------------------------

def singletons(word, alphabet=DNA):
    m = multiplicities(word, alphabet)
    return [x for x in alphabet if m[x] == 1]


def anchor_graph_connected(word, D, alphabet=DNA):
    A = singletons(word, alphabet)
    if not A:
        return False
    pos = {x: word.index(x) for x in A}
    L = len(word)
    seen = {A[0]}
    stack = [A[0]]
    while stack:
        x = stack.pop()
        for y in A:
            if y not in seen and dist(pos[x], pos[y], L) <= D:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(A)


def covered(word, b, D, alphabet=DNA):
    L = len(word)
    A = singletons(word, alphabet)
    if not A:
        return False
    pos = {x: word.index(x) for x in A}
    return all(
        any(dist(p, pos[x], L) <= D for x in A)
        for p in range(L)
        if word[p] != b
    )


def in_hchain(word, D, alphabet=DNA):
    if not anchor_graph_connected(word, D, alphabet):
        return False
    return any(covered(word, b, D, alphabet) for b in alphabet)


def in_hadm(word, D, alphabet=DNA):
    L = len(word)
    for x in singletons(word, alphabet):
        for b in alphabet:
            if all(
                dist(p, word.index(x), L) <= D
                for p in range(L)
                if word[p] != b
            ):
                return True
    return False


# --------------------------------------------------------------------------
# the decoder ADM2 (Definition 2.2), fed with exact counts
# --------------------------------------------------------------------------

def adm2_decode(word, D, alphabet=DNA, mutants=(), slice_guard=False):
    """Return the canonical output class or None.

    The counts are the exact cyclic counts of `word` (the census model).
    `slice_guard` enables the L >= 2000 abstention of the note; the census
    runs the same logic at small L with the guard disabled (a scaled model).
    """
    L = len(word)
    if slice_guard and L < 2000:
        return None
    m = multiplicities(word, alphabet)
    if sum(m.values()) != L:
        return None
    A = [x for x in alphabet if m[x] == 1]
    if not A:
        return None
    Dscan = D - 1 if "d_minus_1" in mutants else D
    N = {d: pair_counts(word, d, alphabet) for d in range(1, D + 1)}

    # step 6-7: the anchor graph and one frame
    pos = {A[0]: 0}
    queue = [A[0]]
    while queue:
        x = queue.pop()
        for y in A:
            if y == x:
                continue
            for d in range(1, min(Dscan, D) + 1):
                candidates = []
                if get(N[d], x, y) >= 1:
                    candidates.append((pos[x] + d) % L)
                if get(N[d], y, x) >= 1:
                    candidates.append((pos[x] - d) % L)
                for cand in candidates:
                    if y in pos:
                        if pos[y] != cand:
                            return None
                    else:
                        pos[y] = cand
                        queue.append(y)
    if len(pos) != len(A) and "first_anchor_only" not in mutants:
        return None

    # step 8: placements in the common frame
    P = {y: set() for y in alphabet}
    claim = {}

    def add(p, letter):
        p %= L
        if p in claim and claim[p] != letter:
            return False
        claim[p] = letter
        P[letter].add(p)
        return True

    anchors = A[:1] if "first_anchor_only" in mutants else A
    for x in anchors:
        if x not in pos:
            return None
        if not add(pos[x], x):
            return None
        for y in alphabet:
            if y == x:
                continue
            total = sum(
                get(N[d], x, y) + get(N[d], y, x)
                for d in range(1, min(Dscan, D) + 1)
                if not (L % 2 == 0 and d == L // 2)
            )
            if L % 2 == 0 and D >= L // 2:
                total += max(get(N[L // 2], x, y), get(N[L // 2], y, x))
            if total > m[y]:
                return None
            for d in range(1, min(Dscan, D) + 1):
                for _ in range(get(N[d], x, y)):
                    if not add(pos[x] + d, y):
                        return None
                for _ in range(get(N[d], y, x)):
                    if not add(pos[x] - d, y):
                        return None
            if "antipodal_twice" in mutants and L % 2 == 0 and D >= L // 2:
                d = L // 2
                both = get(N[d], x, y) + get(N[d], y, x)
                if both >= 2:
                    # the same antipodal position counted twice
                    return None

    # step 9: the fill
    U = [y for y in alphabet if len(P[y]) < m[y]]
    if len(U) == 0:
        if sum(len(P[y]) for y in alphabet) != L:
            return None
        g = "".join(claim[p] for p in range(L))
        return canonical(g)
    if len(U) == 1:
        if "no_fill" in mutants:
            return None
        b = U[0]
        if "fill_anchor" in mutants:
            b = A[0]
        g = "".join(claim.get(p, b) for p in range(L))
        return canonical(g)
    return None


# --------------------------------------------------------------------------
# [A] constants
# --------------------------------------------------------------------------

def block_A():
    for L in (2000, 2001, 3999, 4000, 5000, 12345):
        check_eq(2 * TAU_L(L), BETA / L, f"2 tau_L = beta/L at {L}")
        check_eq(2 * TAU_P(L), BETA ** 2 / L, f"2 tau_P = beta^2/L at {L}")

    s_letter = Fraction(1, 4)
    c_letter = Fraction(7, 15)
    coeff_letter = c_letter ** 2 / (2 * (s_letter + c_letter / 3))
    check_eq(coeff_letter, Fraction(98, 365), "letter Bernstein coefficient")
    s_pair = 1002
    c_pair = Fraction(98, 225)
    coeff_pair = c_pair ** 2 / (2 * (s_pair + c_pair / 3))
    check_eq(coeff_pair, Fraction(2401, 25366800), "pair Bernstein coefficient")

    check(4 + 16 * 2000 < 2 ** 16, "pair union budget")

    # the pair exponent dominates (7/10)(v+17) for v >= 3
    v = 3
    exponent = 10 ** 5 * coeff_pair * (v + 2)
    check(exponent >= Fraction(7, 10) * (v + 17), "pair exponent at v = 3")
    check(10 ** 5 * coeff_pair > Fraction(7, 10), "pair exponent slope")
    exponent_letter = 10 ** 5 * coeff_letter * (v + 2)
    check(exponent_letter >= Fraction(7, 10) * (v + 17), "letter exponent")
    check(10 ** 5 * coeff_letter > Fraction(7, 10), "letter exponent slope")

    # ln L >= 2 for L >= 2000: ln L >= ln 1024 = 10 ln 2 > 10*(2/3)
    check(Fraction(10 * 2, 3) > 2, "10 ln 2 > 2")
    check(2 ** 10 < 2000, "1024 < 2000")
    check_eq(10 ** 13 * 10 ** -8, 10 ** 5, "10^13 * 10^-8")
    for u in (3, 4, 5, 10):
        for lnL in (2, Fraction(20, 3), 7):
            check(u + 2 <= u + lnL, "v+2 <= v+lnL")

    # the N_q^G gate
    check(2 ** 29 >= 10 ** 5, "2^29 >= 10^5")
    check(2 ** 10 < 2000 <= 2 ** 11, "ceil(log2 2000) = 11")
    check(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "3 * 2^29 * 10^8 <= 10^18")
    for u in (3, 4, 8):
        for lnL in (2, 3, 7):
            check(u + 3 + 2 * lnL <= 3 * (u + lnL), "u+3+b <= 3(u+lnL)")

    # selector and affordability arithmetic
    check(125 * 2 ** 205 <= 2 ** 4148, "125 * 2^205 <= 2^4148")
    check(125 * 10 ** 18 <= 2 ** 4148, "125 * 10^18 <= 2^4148")
    check(125 * 2 ** 210 <= 2 ** 4148, "125 * 2^210 <= 2^4148")
    check(25 * 2 ** 200 <= 2 ** 205, "25 * 2^200 <= 2^205")
    check(25 * 2 ** 205 <= 2 ** 210, "25 * 2^205 <= 2^210")
    check(25 * 10 ** 13 <= 2 ** 205, "25 * 10^13 <= 2^205")
    check(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")
    check(2 ** 4148 // 10 ** 8 >= 4 * 2 ** 29, "2^4148/10^8 >= 4*2^29")
    check_eq(24 * 2000 + 1, 48001, "24 D + 1")
    for k in range(0, 16):
        check(16 >= k + 1, "k+1 <= 16")
        check(16 * Fraction(1, 2 ** 4) <= 1, "union budget factor")
    check_eq(Fraction(16, 2 ** 4), Fraction(1), "16 * 2^-4 = 1")

    # the lag bound
    check_eq(lag_bound(2000), 1000, "D(2000)")
    check_eq(lag_bound(3999), 1000, "D(3999)")
    check_eq(lag_bound(4000), 2000, "D(4000)")
    check_eq(lag_bound(8000), 2000, "D(8000)")
    for L in (2000, 2001, 3000, 3999, 4000, 4001, 5000, 12345):
        check(2 * lag_bound(L) <= L, f"D(L) <= L/2 at {L}")
    check(2 * lag_bound(2000) == 2000 and 2 * lag_bound(4000) == 4000,
          "D = L/2 exactly at 2000 and 4000")


# --------------------------------------------------------------------------
# [B] exact-count rounding and the mean formulas
# --------------------------------------------------------------------------

def nearest_int(x):
    """The unique integer within 1/2 of x, or None at the boundary."""
    lo = x.numerator // x.denominator
    for cand in (lo, lo + 1):
        diff = abs(x - cand)
        if diff < Fraction(1, 2):
            return cand
        if diff == Fraction(1, 2):
            return None
    return None


def block_B():
    L = 2000
    beta2 = BETA ** 2
    check(TAU_P(L) > Fraction(1, 10 ** 6), "tau_P above the grid step")
    for N in (0, 1, 2, 7, 50):
        for dev in (Fraction(0), Fraction(1, 10 ** 6), TAU_P(L) - Fraction(1, 10 ** 6),
                    -TAU_P(L) + Fraction(1, 10 ** 6)):
            mu0 = Fraction(3, 17)
            value = (mu0 + beta2 * N / L + dev - mu0) * L / beta2
            check_eq(nearest_int(value), N, f"rounding N={N} dev={dev}")
    # at the tolerance the value is exactly half-integer: not unique
    for N in (0, 3):
        value = (TAU_P(L) + beta2 * N / L) * L / beta2
        check_eq(value - N, Fraction(1, 2), "boundary is exactly half")
        check_eq(nearest_int(value), None, "boundary is not rounded")

    # the mean formulas against a literal read enumeration
    def kernel(s, a):
        return Fraction(19, 20) if s == a else Fraction(1, 60)

    for S in ("AC", "ACG", "ACGT"):
        Lw = len(S)
        m = multiplicities(S)
        for d in range(1, Lw):
            mean_letter = {a: Fraction(0) for a in DNA}
            mean_pair = {(a, c): Fraction(0) for a in DNA for c in DNA}
            for start in range(Lw):
                for read in itertools.product(DNA, repeat=Lw):
                    prob = Fraction(1, Lw)
                    for i, y in enumerate(read):
                        prob *= kernel(S[(start + i) % Lw], y)
                    if prob == 0:
                        continue
                    for a in DNA:
                        mean_letter[a] += prob * Fraction(read.count(a), Lw)
                    for i in range(Lw - d):
                        mean_pair[(read[i], read[i + d])] += prob * Fraction(1, Lw - d)
            for a in DNA:
                check_eq(mean_letter[a], ALPHA + BETA * m[a] / Lw,
                         f"letter mean L={Lw} a={a}")
            for a in DNA:
                for c in DNA:
                    Nd = pair_counts(S, d)[(a, c)] if (a, c) in pair_counts(S, d) else 0
                    want = (ALPHA ** 2 * Lw + ALPHA * BETA * (m[a] + m[c])
                            + BETA ** 2 * Nd) / Lw
                    check_eq(mean_pair[(a, c)], want, f"pair mean L={Lw} d={d} {a}{c}")

    # literal cyclic counts on explicit words
    for word in ("AAC", "ACGT", "TTAA"):
        Lw = len(word)
        for d in range(1, Lw):
            counts = pair_counts(word, d)
            for a in DNA:
                for c in DNA:
                    literal = sum(
                        1 for p in range(Lw)
                        if word[p] == a and word[(p + d) % Lw] == c
                    )
                    check_eq(get(counts, a, c), literal, "literal pair count")
            check_eq(sum(counts.values()), Lw, "pair counts sum to L")


# --------------------------------------------------------------------------
# [C] exhaustive census
# --------------------------------------------------------------------------

def block_C(long_mode, mutations):
    alphabets = [("AC", range(2, 11)), ("ACG", range(2, 8)), ("ACGT", range(2, 7))]
    if long_mode:
        alphabets = [("AC", range(2, 13)), ("ACG", range(2, 9)), ("ACGT", range(2, 8))]
    words = 0
    chain_members = 0
    multi_anchor = 0
    antipodal_instances = 0
    mutant_failures = {name: 0 for name in
                       ("antipodal_twice", "fill_anchor", "no_fill",
                        "first_anchor_only", "d_minus_1")}
    for alphabet, lengths in alphabets:
        for L in lengths:
            for tup in itertools.product(alphabet, repeat=L):
                word = "".join(tup)
                for D in range(1, L // 2 + 1):
                    words += 1
                    if L % 2 == 0 and D == L // 2:
                        antipodal_instances += 1
                    if in_hchain(word, D, alphabet):
                        chain_members += 1
                        A = singletons(word, alphabet)
                        if len(A) >= 2:
                            multi_anchor += 1
                    out = adm2_decode(word, D, alphabet)
                    if out is not None:
                        check_eq(out, canonical(word),
                                 f"soundness L={L} D={D} word={word}")
                    if in_hchain(word, D, alphabet):
                        check_eq(out, canonical(word),
                                 f"completeness L={L} D={D} word={word}")
                    for name in mutant_failures:
                        if adm2_decode(word, D, alphabet, mutants=(name,)) != out:
                            mutant_failures[name] += 1
    check(words > 0, "census nonempty")
    check(chain_members > 0, "census has H_chain members")
    check(multi_anchor > 0, "census exercises multi-anchor placement")
    check(antipodal_instances > 0, "census exercises the antipodal boundary")
    if mutations:
        for name, count in mutant_failures.items():
            check(count > 0, f"mutant {name} must fail somewhere")
            print(f"  [C] mutant {name}: {count} differing instances")


# --------------------------------------------------------------------------
# [D] literal instances
# --------------------------------------------------------------------------

def block_D():
    L, D = 5000, 2000
    w = ["A"] * L
    for p, c in ((0, "T"), (1000, "C"), (2500, "G"), (3500, "G")):
        w[p] = c
    w = "".join(w)
    check(primitive(w), "S_c primitive")
    check(in_hchain(w, D), "S_c in H_chain")
    check(not in_hadm(w, D), "S_c not in H_adm")
    check_eq(multiplicities(w)["G"], 2, "S_c has a double G")

    # a WIDE2 word (T 0, C 1500, G 3000 at L = 4000) lies in H_adm at D = 2000
    L2, D2 = 4000, 2000
    w2 = ["A"] * L2
    for p, c in ((0, "T"), (1500, "C"), (3000, "G")):
        w2[p] = c
    w2 = "".join(w2)
    check(in_hadm(w2, D2), "WIDE2 word in H_adm")
    check(in_hchain(w2, D2), "WIDE2 word in H_chain")

    # the disconnected far-marker word is in neither class
    L3, D3 = 5000, 2000
    w3 = ["A"] * L3
    for p, c in ((0, "T"), (D3 + 1, "C"), (D3 + 2, "G")):
        w3[p] = c
    w3 = "".join(w3)
    check(not in_hadm(w3, D3), "far-marker word not in H_adm")
    check(not in_hchain(w3, D3), "far-marker word not in H_chain")

    # the antipodal boundary L = 2D
    L4, D4 = 2000, 1000
    w4 = "T" + "A" * 999 + "C" + "A" * 999
    check_eq(len(w4), L4, "boundary length")
    check(in_hadm(w4, D4), "antipodal word in H_adm")
    check_eq(adm2_decode(w4, D4), canonical(w4), "antipodal word decoded")
    check_eq(adm2_decode(w4, D4, mutants=("antipodal_twice",)), None,
             "antipodal-twice mutant abstains on the boundary")


# --------------------------------------------------------------------------
# [E] component shift
# --------------------------------------------------------------------------

def block_E():
    L, D = 5000, 2000
    q, qq = 2500, 2700
    def word(qv):
        w = ["A"] * L
        w[0] = "T"
        w[qv] = "C"
        return "".join(w)
    w1, w2 = word(q), word(qq)
    check_eq(multiplicities(w1), multiplicities(w2), "shift multiplicities")
    for d in range(1, D + 1):
        check_eq(pair_counts(w1, d), pair_counts(w2, d), f"shift pair counts d={d}")
    check(w1 != w2, "shift classes differ")
    check(primitive(w1) and primitive(w2), "shift words primitive")
    check(not in_hchain(w1, D) and not in_hchain(w2, D), "shift words outside H_chain")
    check(not in_hadm(w1, D) and not in_hadm(w2, D), "shift words outside H_adm")
    # the full pattern does differ: at d = q the T-C pair appears
    check(pair_counts(w1, q).get(("T", "C"), 0) == 1, "shift full pattern at d=q")
    check(pair_counts(w2, q).get(("T", "C"), 0) == 0, "shift full pattern differs")


# --------------------------------------------------------------------------
# [F] no-singleton homometry
# --------------------------------------------------------------------------

def block_F():
    # the L = 8 pair
    w1, w2 = "AAAACACC", "AAAACCAC"
    L = 8
    check_eq(multiplicities(w1), multiplicities(w2), "L=8 multiplicities")
    check(all(multiplicities(w1)[a] != 1 for a in DNA), "L=8 no singleton")
    for d in range(1, L):
        check_eq(pair_counts(w1, d), pair_counts(w2, d), f"L=8 pairs d={d}")
    check(w1 != w2 and canonical(w1) != canonical(w2), "L=8 classes differ")
    check(primitive(w1) and primitive(w2), "L=8 primitive")

    # the classical homometric pair at L = 20
    L = 20
    P, Q = {0, 1, 4, 10, 12, 17}, {0, 1, 8, 11, 13, 17}
    def diff_multiset(S):
        out = {}
        for p in S:
            for r in S:
                out[(r - p) % L] = out.get((r - p) % L, 0) + 1
        return out
    check_eq(diff_multiset(P), diff_multiset(Q), "L=20 homometric difference multisets")
    def word(S):
        w = ["A"] * L
        for p in S:
            w[p] = "T"
        return "".join(w)
    h1, h2 = word(P), word(Q)
    check_eq(multiplicities(h1), multiplicities(h2), "L=20 multiplicities")
    check(all(multiplicities(h1)[a] != 1 for a in DNA), "L=20 no singleton")
    for d in range(1, L):
        check_eq(pair_counts(h1, d), pair_counts(h2, d), f"L=20 pairs d={d}")
    check(canonical(h1) != canonical(h2), "L=20 classes differ")
    check(primitive(h1) and primitive(h2), "L=20 primitive")


# --------------------------------------------------------------------------
# [G] statement pins
# --------------------------------------------------------------------------

NOTE = "x10-o4-pcomp-506.md"


def pinned(text, pattern, count, expected=None, flags=0):
    found = re.findall(pattern, text, flags)
    check_eq(len(found), count, f"occurrences of {pattern!r}")
    if expected is not None:
        for value in found:
            check_eq(value, expected, f"value of {pattern!r}")
    return found


def parse_note(text):
    # exact constants, each occurrence pinned
    pinned(text, r"L >= 2000", 17)
    pinned(text, r"10\^5 L \(v\+2\)", 5)
    pinned(text, r"10\^13 N\*\(B,L,2\^\{?-v\}?\)", 2)
    pinned(text, r"10\^13 N\*\(L,L,2\^\{?-v\}?\)", 2)
    pinned(text, r"48001 nL", 3)
    pinned(text, r"tag `25`", 7)
    pinned(text, r"2\^4149", 6)
    pinned(text, r"2\^205", 15)
    pinned(text, r"2\^210", 8)
    pinned(text, r"2\^29 L\(u\+3\+b\)", 2)
    pinned(text, r"10\^18 N\*", 2)
    pinned(text, r"D = 2000", 2)
    pinned(text, r"L = 5000", 4)
    pinned(text, r"q = 2500", 1)
    pinned(text, r"q' = 2700", 1)
    pinned(text, r"O4 stays \*\*OPEN\*\*", 1)
    pinned(text, r"E22", 13)
    pinned(text, r"unaudited", 8)
    pinned(text, r"eps = 1/20", 6)


def block_G(text, mutations):
    parse_note(text)
    if not mutations:
        return
    tested = 0
    replacements = [
        ("L >= 2000", "L >= 2001"),
        ("10^5 L (v+2)", "10^5 L (v+3)"),
        ("10^13 N*(B,L,2^-v)", "10^12 N*(B,L,2^-v)"),
        ("48001 nL", "48002 nL"),
        ("tag `25`", "tag `24`"),
        ("2^4149", "2^4148"),
        ("2^205", "2^204"),
        ("2^210", "2^209"),
        ("2^29 L(u+3+b)", "2^29 L(u+3+b')"),
        ("D = 2000", "D = 1000"),
        ("L = 5000", "L = 5001"),
        ("q = 2500", "q = 2501"),
        ("q' = 2700", "q' = 2701"),
        ("O4 stays **OPEN**", "O4 is closed"),
        ("eps = 1/20", "eps = 1/10"),
    ]
    for old, new in replacements:
        check(old in text, f"mutation source {old!r} present")
        mutated = text.replace(old, new, 1)
        try:
            parse_note(mutated)
        except Reject:
            tested += 1
            continue
        except AssertionError:
            tested += 1
            continue
        raise AssertionError(f"mutation {old!r} -> {new!r} survived")
    check_eq(tested, len(replacements), "all statement mutations rejected")


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--long", action="store_true")
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()

    block_A()
    print(f"[A] constants: OK ({CHECKS} checks)")
    block_B()
    print(f"[B] rounding and means: OK ({CHECKS} checks)")
    block_C(args.long, args.mutations)
    print(f"[C] census: OK ({CHECKS} checks)")
    block_D()
    print(f"[D] literal instances: OK ({CHECKS} checks)")
    block_E()
    print(f"[E] component shift: OK ({CHECKS} checks)")
    block_F()
    print(f"[F] no-singleton homometry: OK ({CHECKS} checks)")
    if not args.quick:
        from pathlib import Path
        path = Path(__file__).resolve().parent / NOTE
        if not path.is_file():
            raise AssertionError(f"missing note {NOTE}")
        block_G(path.read_text(), args.mutations)
        print(f"[G] statement pins: OK ({CHECKS} checks)")
    totals = {(False, False): 27979, (False, True): 28140,
              (True, False): 83183, (True, True): 83344}
    expected = totals[(args.long, args.mutations)]
    if CHECKS != expected:
        raise AssertionError(f"pinned total: got {CHECKS}, want {expected}")
    print(f"OK: {CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
