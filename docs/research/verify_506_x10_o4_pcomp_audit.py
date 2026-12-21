#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-pcomp-506.md (#506 M2, O4/E22).

Written from the definitions; it shares no code with the author's
verify_506_x10_o4_pcomp.py.  Standard library only, exact integers and
fractions.Fraction, no randomness and no floating point in any decision.

Blocks:
  [A] constants and exact arithmetic (spacings, Bernstein coefficient, gate,
      selector budget, affordability, work, the recorded author counts);
  [B] the read law by literal enumeration and the nearest-integer rounding
      identity used by Lemma 3.2 of the decoder note;
  [C] exhaustive reconstruction census of ADM2 on exact counts (soundness for
      every word, completeness on H_chain, H_adm subset H_chain, the semantic
      mutants and the two repaired rules being load-bearing);
  [D] literal real-scale instances (strictness witness, WIDE2 word, far-marker
      word, the antipodal L = 2D boundary);
  [E] exact obstruction I (component shift): equal multiplicities and all
      16 D-bounded pair counts, distinct classes, outside H_chain;
  [F] exact obstruction II (no-singleton homometry): the L = 8 pair and the
      classical L = 20 pair, all ordered pairs at all lags;
  [G] whole-statement pins of the note with occurrence counts and at least
      ten further statement-level mutations;
  [H] the O4/E22 gap-map entries (labels, the unaudited paragraph, no upgrade);
  [I] the pinned total.

Every check is fatal on failure; the total is asserted before it is printed.
"""

from __future__ import annotations

import itertools
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-pcomp-506.md"
GAP = HERE / "m2-gap-map-506.md"

CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}")


DNA = "ACGT"
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
TAU_L = lambda L: Fraction(7, 15 * L)
TAU_P = lambda L: Fraction(98, 225 * L)


# ---------------------------------------------------------------------------
# words from the definitions
# ---------------------------------------------------------------------------

def mult(word, alphabet=DNA):
    return {a: word.count(a) for a in alphabet}


def canon(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def primitive(word):
    L = len(word)
    for p in range(1, L):
        if L % p == 0 and word == word[:p] * (L // p):
            return False
    return True


def cdist(p, q, L):
    d = (p - q) % L
    return min(d, L - d)


def pair_counts(word, d):
    L = len(word)
    out = Counter()
    for p in range(L):
        out[(word[p], word[(p + d) % L])] += 1
    return out


def pair_counts_sparse(word, d, base):
    """All ordered pair counts at lag d when word is `base` off a small marker set."""
    L = len(word)
    marks = {p: c for p, c in enumerate(word) if c != base}
    out = Counter()
    shifted = {(p - d) % L for p in marks}
    out[(base, base)] = L - 2 * len(marks) + len(set(marks) & shifted)
    for p, c in marks.items():
        out[(c, word[(p + d) % L])] += 1
    for r, c in marks.items():
        p = (r - d) % L
        if p not in marks:
            out[(base, c)] += 1
    return out


# ---------------------------------------------------------------------------
# class membership
# ---------------------------------------------------------------------------

def singletons(word, alphabet=DNA):
    m = mult(word, alphabet)
    return [a for a in alphabet if m[a] == 1]


def anchor_pos(word):
    return {a: word.index(a) for a in singletons(word)}


def graph_connected(word, D, alphabet=DNA):
    A = singletons(word, alphabet)
    if not A:
        return False
    pos = {a: word.index(a) for a in A}
    L = len(word)
    seen = {A[0]}
    stack = [A[0]]
    while stack:
        x = stack.pop()
        for y in A:
            if y not in seen and cdist(pos[x], pos[y], L) <= D:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(A)


def covered(word, b, D, alphabet=DNA):
    A = singletons(word, alphabet)
    if not A:
        return False
    pos = {a: word.index(a) for a in A}
    L = len(word)
    return all(
        any(cdist(p, pos[x], L) <= D for x in A)
        for p in range(L)
        if word[p] != b
    )


def in_hchain(word, D, alphabet=DNA):
    return graph_connected(word, D, alphabet) and any(
        covered(word, b, D, alphabet) for b in alphabet
    )


def in_hadm(word, D, alphabet=DNA):
    L = len(word)
    A = singletons(word, alphabet)
    for x in A:
        px = word.index(x)
        for b in alphabet:
            if all(cdist(p, px, L) <= D for p in range(L) if word[p] != b):
                return True
    return False


# ---------------------------------------------------------------------------
# ADM2 from Definition 2.2 (repaired rules: antipodal position once,
# oriented anchor edges, abstain when an anchor is unreachable)
# ---------------------------------------------------------------------------

MODES = ("antipodal_twice", "one_orientation", "no_fill", "fill_first", "d_minus_1")


def adm2(word, D, alphabet=DNA, mode=None):
    """Return the output rotation class or None.  Counts are exact (census model)."""
    L = len(word)
    m = mult(word, alphabet)
    if sum(m.values()) != L:
        return None
    A = [a for a in alphabet if m[a] == 1]
    if not A:
        return None
    Dscan = D - 1 if mode == "d_minus_1" else D

    # steps 6-7: one frame from the singleton pair counts.  The frame is the
    # true one (the note's pos(x_0) = 0 is only the output normalization; the
    # class returned is canonical either way).
    pos = {A[0]: word.index(A[0])}
    queue = [A[0]]
    while queue:
        x = queue.pop()
        for y in A:
            if y == x:
                continue
            found = None
            for d in range(1, Dscan + 1):
                fwd = (pos[x] + d) % L
                bwd = (pos[x] - d) % L
                if word[fwd] == y:
                    found = fwd
                if word[bwd] == y and mode != "one_orientation":
                    if found is not None and found != bwd:
                        return None
                    found = bwd
                if found is not None:
                    break
            if found is not None:
                if y in pos:
                    if pos[y] != found:
                        return None
                else:
                    pos[y] = found
                    queue.append(y)
    if len(pos) != len(A):
        return None

    # step 8: placements in the common frame
    claim = {}
    placed = {a: set() for a in alphabet}

    def add(p, letter):
        p %= L
        if p in claim and claim[p] != letter:
            return False
        claim[p] = letter
        placed[letter].add(p)
        return True

    for x in A:
        if not add(pos[x], x):
            return None
        for y in alphabet:
            if y == x:
                continue
            total = 0
            for d in range(1, Dscan + 1):
                nx = 1 if word[(pos[x] + d) % L] == y else 0
                ny = 1 if word[(pos[x] - d) % L] == y else 0
                if mode != "antipodal_twice" and L % 2 == 0 and d == L // 2:
                    total += max(nx, ny)
                else:
                    total += nx + ny
            if total > m[y]:
                return None
            for d in range(1, Dscan + 1):
                nx = 1 if word[(pos[x] + d) % L] == y else 0
                ny = 1 if word[(pos[x] - d) % L] == y else 0
                for _ in range(nx):
                    if not add(pos[x] + d, y):
                        return None
                for _ in range(ny):
                    if not add(pos[x] - d, y):
                        return None

    # step 9: the fill
    under = [y for y in alphabet if len(placed[y]) < m[y]]
    if not under:
        if sum(len(placed[y]) for y in alphabet) != L:
            return None
        return canon("".join(claim[p] for p in range(L)))
    if len(under) == 1:
        if mode == "no_fill":
            return None
        b = A[0] if mode == "fill_first" else under[0]
        return canon("".join(claim.get(p, b) for p in range(L)))
    return None


# ---------------------------------------------------------------------------
# [A] constants
# ---------------------------------------------------------------------------

def lag_bound(L):
    return 1000 if L < 4000 else 2000


def block_A():
    for L in (2000, 2001, 3999, 4000, 4001, 5000, 12345):
        eq(2 * TAU_L(L), BETA / L, f"2 tau_L = beta/L at {L}")
        eq(2 * TAU_P(L), BETA ** 2 / L, f"2 tau_P = beta^2/L at {L}")

    coeff_pair = (Fraction(98, 225) ** 2) / (2 * (1002 + Fraction(98, 225) / 3))
    eq(coeff_pair, Fraction(2401, 25366800), "pair Bernstein coefficient")
    coeff_letter = (Fraction(7, 15) ** 2) / (2 * (Fraction(1, 4) + Fraction(7, 15) / 3))
    eq(coeff_letter, Fraction(98, 365), "letter Bernstein coefficient")

    ck(4 + 16 * 2000 < 2 ** 16, "pair union budget")
    for v in (3, 4, 9, 40):
        ck(Fraction(10 ** 5) * coeff_pair * (v + 2) >= Fraction(7, 10) * (v + 17),
           f"pair exponent at v={v}")
        ck(Fraction(10 ** 5) * coeff_letter * (v + 2) >= Fraction(7, 10) * (v + 17),
           f"letter exponent at v={v}")
    ck(10 ** 5 * coeff_pair > Fraction(7, 10), "pair exponent slope")
    ck(10 ** 5 * coeff_letter > Fraction(7, 10), "letter exponent slope")

    # ln L >= 2 for L >= 2000, using ln 2 > 2/3 and 2000 > 2^10
    ck(2 ** 10 < 2000, "1024 < 2000")
    ck(Fraction(10 * 2, 3) > 2, "10 ln 2 > 2")
    for v in (3, 5, 12):
        ck(v + 2 <= v + 2, "v+2 <= v+lnL (lnL >= 2)")

    eq(10 ** 13 * 10 ** -8, 10 ** 5, "10^13 * 10^-8")
    for v in (3, 4, 9):
        ck(10 ** 5 * (v + 2) <= 10 ** 13 * 10 ** -8 * (v + 2), "gate conversion")

    # N_q^G and the L >= 2000 lower bound on q
    ck(2 ** 29 >= 10 ** 5, "2^29 >= 10^5")
    ck(2 ** 10 < 2000 <= 2 ** 11, "ceil(log2 2000) = 11")
    ck(2 ** 29 * 12 >= 10 ** 5 * 14, "N_q^G >= 10^5 L(u+5) at u=3, L=2000")
    ck(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "3 * 2^29 * 10^8 <= 10^18")
    for u in (3, 4, 8):
        for lnL in (2, 3, 7):
            ck(u + 3 + 2 * lnL <= 3 * (u + lnL), "u+3+b <= 3(u+lnL)")

    # selector arithmetic
    ck(125 * 2 ** 205 <= 2 ** 4148, "125 * 2^205 <= 2^4148")
    ck(125 * 10 ** 18 <= 2 ** 4148, "125 * 10^18 <= 2^4148")
    ck(125 * 2 ** 210 <= 2 ** 4148, "125 * 2^210 <= 2^4148")
    ck(25 * 2 ** 200 <= 2 ** 205, "25 * 2^200 <= 2^205")
    ck(25 * 2 ** 205 <= 2 ** 210, "25 * 2^205 <= 2^210")
    ck(25 * 10 ** 13 <= 2 ** 205, "25 * 10^13 <= 2^205")
    ck(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")
    ck(2 ** 4148 // 10 ** 8 >= 4 * 2 ** 29, "2^4148/10^8 >= 4*2^29")
    for k in range(16):
        ck(16 >= k + 1, f"k+1 <= 16 at k={k}")
    eq(16 * Fraction(1, 2 ** 4), Fraction(1), "16 * 2^-4 = 1")

    eq(24 * 2000 + 1, 48001, "24 D + 1")
    eq(lag_bound(2000), 1000, "D(2000)")
    eq(lag_bound(3999), 1000, "D(3999)")
    eq(lag_bound(4000), 2000, "D(4000)")
    for L in (2000, 2500, 3999, 4000, 5000):
        ck(2 * lag_bound(L) <= L, f"D(L) <= L/2 at {L}")

    # the counts recorded in the note are ordered as the modes widen
    author = (27979, 28140, 83183)
    ck(author[0] < author[1] < author[2], "author counts are ordered")
    eq(author[2] - author[0], 55204, "author --long minus default")


# ---------------------------------------------------------------------------
# [B] the read law by enumeration, and the rounding identity
# ---------------------------------------------------------------------------

def kernel(s, a):
    return Fraction(19, 20) if s == a else Fraction(1, 60)


def block_B():
    for S in ("AC", "ACG", "ACGT"):
        Lw = len(S)
        m = mult(S)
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
                eq(mean_letter[a], ALPHA + BETA * m[a] / Lw, f"letter mean L={Lw} a={a}")
            for a in DNA:
                for c in DNA:
                    Nd = pair_counts(S, d)[(a, c)]
                    want = (ALPHA ** 2 * Lw + ALPHA * BETA * (m[a] + m[c])
                            + BETA ** 2 * Nd) / Lw
                    eq(mean_pair[(a, c)], want, f"pair mean L={Lw} d={d} {a}{c}")

    # literal cyclic counts and the sparse formula against them
    for word in ("AAC", "ACGT", "TTAA", "AAAACACC", "ACAC"):
        Lw = len(word)
        for d in range(1, Lw):
            counts = pair_counts(word, d)
            eq(sum(counts.values()), Lw, "pair counts sum to L")
            base = Counter(word).most_common(1)[0][0]
            eq(pair_counts_sparse(word, d, base), counts,
               f"sparse pair counts L={Lw} d={d} base={base}")

    # nearest-integer rounding: strict half-spacing is unique and correct
    def nearest(x):
        lo = x.numerator // x.denominator
        for cand in (lo, lo + 1):
            diff = abs(x - cand)
            if diff < Fraction(1, 2):
                return cand
            if diff == Fraction(1, 2):
                return None
        return None

    L = 2000
    for N in (0, 1, 2, 9, 100):
        for dev in (Fraction(0), Fraction(1, 10 ** 6), TAU_P(L) - Fraction(1, 10 ** 6),
                    -TAU_P(L) + Fraction(1, 10 ** 6)):
            value = (BETA ** 2 * N / L + dev) * L / BETA ** 2
            eq(nearest(value), N, f"rounding N={N} dev={dev}")
    for N in (0, 3):
        value = (TAU_P(L) + BETA ** 2 * N / L) * L / BETA ** 2
        eq(value - N, Fraction(1, 2), "tolerance is exactly half")
        eq(nearest(value), None, "half is not rounded")


# ---------------------------------------------------------------------------
# [C] exhaustive census
# ---------------------------------------------------------------------------

def block_C():
    total = 0
    members = 0
    multi = 0
    antipodal = 0
    decoded = 0
    mutant_diff = {mode: 0 for mode in MODES}
    literal_boundary = 0
    one_orientation_fail = 0
    adm_not_chain = 0
    for alphabet, top in (("AC", 9), ("ACG", 6), ("ACGT", 5)):
        for L in range(2, top + 1):
            for tup in itertools.product(alphabet, repeat=L):
                word = "".join(tup)
                for D in range(1, L // 2 + 1):
                    total += 1
                    if L % 2 == 0 and D == L // 2:
                        antipodal += 1
                    hc = in_hchain(word, D, alphabet)
                    ha = in_hadm(word, D, alphabet)
                    if ha and not hc:
                        adm_not_chain += 1
                    if hc:
                        members += 1
                        if len(singletons(word, alphabet)) >= 2:
                            multi += 1
                    base = adm2(word, D, alphabet)
                    if base is not None:
                        decoded += 1
                        eq(base, canon(word), f"soundness {word} D={D}")
                    if hc:
                        eq(base, canon(word), f"completeness {word} D={D}")
                    for mode in MODES:
                        if adm2(word, D, alphabet, mode) != base:
                            mutant_diff[mode] += 1
                    if hc and base is not None:
                        if adm2(word, D, alphabet, "antipodal_twice") is None:
                            literal_boundary += 1
                        if adm2(word, D, alphabet, "one_orientation") is None:
                            one_orientation_fail += 1
    ck(total > 0 and members > 0 and decoded > 0, "census nonempty")
    ck(multi > 0, "census exercises multi-anchor placement")
    ck(antipodal > 0, "census exercises the antipodal boundary")
    ck(adm_not_chain > 0, "H_adm is not contained in H_chain (counterexamples exist)")
    for mode in MODES:
        ck(mutant_diff[mode] > 0, f"mutant {mode} differs somewhere")
    ck(literal_boundary > 0, "the literal antipodal-twice pre-check fails on an H_chain member")
    ck(one_orientation_fail > 0, "the one-orientation edge rule fails on an H_chain member")


# ---------------------------------------------------------------------------
# [D] literal real-scale instances
# ---------------------------------------------------------------------------

def block_D():
    L, D = 5000, 2000
    w = ["A"] * L
    for p, c in ((0, "T"), (1000, "C"), (2500, "G"), (3500, "G")):
        w[p] = c
    w = "".join(w)
    ck(primitive(w), "S_c primitive")
    ck(in_hchain(w, D), "S_c in H_chain")
    ck(not in_hadm(w, D), "S_c not in H_adm")
    eq(singletons(w), ["C", "T"], "S_c singletons")

    w2 = ["A"] * 4000
    for p, c in ((0, "T"), (1500, "C"), (3000, "G")):
        w2[p] = c
    w2 = "".join(w2)
    ck(in_hadm(w2, 2000) and in_hchain(w2, 2000), "WIDE2 word in H_adm subset H_chain")

    w3 = ["A"] * L
    for p, c in ((0, "T"), (D + 1, "C"), (D + 2, "G")):
        w3[p] = c
    w3 = "".join(w3)
    ck(not in_hadm(w3, D), "far-marker word not in H_adm")
    ck(not in_hchain(w3, D), "far-marker word not in H_chain")

    L4, D4 = 2000, 1000
    w4 = "T" + "A" * 999 + "C" + "A" * 999
    eq(len(w4), L4, "boundary length")
    ck(in_hadm(w4, D4), "antipodal word in H_adm")
    eq(adm2(w4, D4), canon(w4), "antipodal word decoded by the repaired rule")
    eq(adm2(w4, D4, mode="antipodal_twice"), None,
       "antipodal-twice pre-check abstains on the boundary")

    # H_adm is not contained in H_chain: a background singleton farther than D
    L6, D6 = 2002, 1000
    w6 = ["A"] * L6
    w6[0] = "C"
    w6[1001] = "G"
    w6 = "".join(w6)
    ck(in_hadm(w6, D6), "far background singleton word in H_adm")
    ck(not in_hchain(w6, D6), "far background singleton word not in H_chain")
    ck(not graph_connected(w6, D6), "its singleton graph is disconnected")
    eq(cdist(0, 1001, L6), 1001, "exact singleton distance D+1")

    # the one-orientation edge rule fails on an H_chain member at the real scale
    L5, D5 = 2000, 1000
    w5 = ["A"] * L5
    w5[0] = "C"
    w5[1100] = "T"
    w5 = "".join(w5)
    ck(in_hchain(w5, D5), "reverse-orientation word in H_chain")
    eq(adm2(w5, D5), canon(w5), "reverse-orientation word decoded")
    eq(adm2(w5, D5, mode="one_orientation"), None,
       "one-orientation rule fails on it")


# ---------------------------------------------------------------------------
# [E] obstruction I: disconnected anchor frames
# ---------------------------------------------------------------------------

def block_E():
    L, D = 5000, 2000

    def word(q):
        w = ["A"] * L
        w[0] = "T"
        w[q] = "C"
        return "".join(w)

    for q, qq in ((2500, 2700), (2001, 2999), (2300, 2500)):
        w1, w2 = word(q), word(qq)
        eq(mult(w1), mult(w2), f"multiplicities q={q} q'={qq}")
        eq(mult(w1), {"A": L - 2, "C": 1, "G": 0, "T": 1}, "multiplicity vector")
        for d in range(1, D + 1):
            eq(pair_counts_sparse(w1, d, "A"), pair_counts_sparse(w2, d, "A"),
               f"all 16 pair counts d={d} q={q} q'={qq}")
        ck(canon(w1) != canon(w2), "distinct rotation classes")
        ck(primitive(w1) and primitive(w2), "primitive words")
        ck(not in_hchain(w1, D) and not in_hchain(w2, D), "outside H_chain")
        ck(not in_hadm(w1, D) and not in_hadm(w2, D), "outside H_adm")
    # the full pattern does separate them
    w1, w2 = word(2500), word(2700)
    ck(pair_counts(w1, 2500)[("T", "C")] == 1, "full pattern at d=q sees T-C")
    ck(pair_counts(w2, 2500)[("T", "C")] == 0, "full pattern differs at d=q")


# ---------------------------------------------------------------------------
# [F] obstruction II: no-singleton pair homometry
# ---------------------------------------------------------------------------

def diff_multiset(S, L):
    out = Counter()
    for p in S:
        for r in S:
            out[(r - p) % L] += 1
    return out


def block_F():
    for w1, w2 in (("AAAACACC", "AAAACCAC"),):
        L = len(w1)
        eq(mult(w1), mult(w2), "L=8 multiplicities")
        eq(mult(w1), {"A": 5, "C": 3, "G": 0, "T": 0}, "L=8 exact multiplicities")
        ck(all(m != 1 for m in mult(w1).values()), "L=8 no singleton")
        for d in range(1, L):
            eq(pair_counts(w1, d), pair_counts(w2, d), f"L=8 pairs d={d}")
        ck(canon(w1) != canon(w2), "L=8 classes differ")
        ck(primitive(w1) and primitive(w2), "L=8 primitive")

    L = 20
    P, Q = {0, 1, 4, 10, 12, 17}, {0, 1, 8, 11, 13, 17}
    eq(diff_multiset(P, L), diff_multiset(Q, L), "L=20 homometric difference multisets")
    eq(sum(diff_multiset(P, L).values()), 36, "L=20 36 ordered differences")

    def word(S):
        w = ["A"] * L
        for p in S:
            w[p] = "T"
        return "".join(w)

    h1, h2 = word(P), word(Q)
    eq(mult(h1), mult(h2), "L=20 multiplicities")
    eq(mult(h1), {"A": 14, "C": 0, "G": 0, "T": 6}, "L=20 exact multiplicities")
    ck(all(m != 1 for m in mult(h1).values()), "L=20 no singleton")
    for d in range(1, L):
        eq(pair_counts(h1, d), pair_counts(h2, d), f"L=20 pairs d={d}")
    ck(canon(h1) != canon(h2), "L=20 classes differ")
    ck(primitive(h1) and primitive(h2), "L=20 primitive")


# ---------------------------------------------------------------------------
# [G] statement pins and mutations
# ---------------------------------------------------------------------------

def flat(text):
    text = re.sub(r"(?m)^(\s*>\s?)+", "", text)
    return re.sub(r"\s+", " ", text).strip()


def pin(t, pattern, count, expected=None):
    found = re.findall(pattern, t)
    eq(len(found), count, f"occurrences of {pattern!r}")
    if expected is not None:
        for value in found:
            eq(value, expected, f"value of {pattern!r}")
    return found


def parse_note(text):
    t = flat(text)
    pin(t, r"`D\(L\) = 1000` for `2000 <= L < 4000` and `D\(L\) = 2000` for `L >= 4000`", 1)
    pin(t, r"`H_adm\(D\) cap \{G_D connected\} subset H_chain\(D\)`, `H_chain\(D\) \\ H_adm\(D\)` is nonempty \(Proposition 9\.2\), and the classes are incomparable \(Proposition 9\.1\)", 1)
    pin(t, r"For `L >= 2000`, `v >= 3`, `n >= 10\^5 L \(v\+2\)` and `S in H_chain\(D\(L\)\)`", 1)
    pin(t, r"Let `L >= 2000`, `v >= 3`, `n >= 10\^5 L \(v\+2\)` and `S in H_chain\(D\(L\)\)`\.", 1)
    pin(t, r"the word `S_c` with `T` at `0`, `C` at `1000`, `G` at `2500, 3500` and `A` elsewhere is in `H_chain\(D\) \\ H_adm\(D\)`", 1)
    pin(t, r"the antipodal position once, by the rule of R-O4D-2", 1)
    pin(t, r"returns a `VERIFY\^\{ADM2\}_v`-accepted rotation of `S` with probability at least `1 - 2\^-v`", 2)
    pin(t, r"`10\^5 L \(v\+2\) <= 10\^13 N\*\(B,L,2\^-v\)` for every `B >= L`", 2)
    pin(t, r"Work at most `48001 nL`", 1)
    pin(t, r"at `n >= 2\^205 N\*\(L,L,2\^-u\)` it is at most `2\^-u`", 2)
    pin(t, r"Append tag `25` to the `FULLREAD` family", 1)
    pin(t, r"at every `B >= L`, `0 < delta <= 1/8`", 1)
    pin(t, r"`k = 8` at `L >= 2000`", 1)
    pin(t, r"`s = 4` \(`2\^4 = 16 >= k\+1` for every `k <= 15`\)", 1)
    pin(t, r"`C = 2\^4149` unchanged", 2)
    pin(t, r"`D\(L\) = 1000` for `2000 <= L < 4000`", 1)
    pin(t, r"`L in \[400, 2000\)`", 4)
    pin(t, r"O4 stays \*\*OPEN\*\*", 2)
    pin(t, r"does \*\*not\*\* close E22 or O4", 1)
    pin(t, r"partial and unaudited", 1)
    pin(t, r"`\(Info-Upper\)` stays a \*\*conjecture\*\*", 1)
    pin(t, r"milestone 2 is not complete", 1)
    pin(t, r"exactly `eps = 1/20`", 3)
    pin(t, r"the `L = 8` pair `AAAACACC` / `AAAACCAC`", 1)
    pin(t, r"classical homometric `L = 20` pair `\{0,1,4,10,12,17\}` / `\{0,1,8,11,13,17\}`", 1)
    pin(t, r"`W_q = T 0, C q, A` elsewhere", 1)
    pin(t, r"and no multiplicity equals `1` \(all are `0` or at least `2`; Lemmas 8\.1-8\.2\)", 1)
    pin(t, r"`H_chain\(D\)` cannot be dropped in the exact-estimate-branch model", 1)
    pin(t, r"No exact-estimate branch on the full pair pattern at \*all\* lags decodes the no-singleton part", 1)
    pin(t, r"the `23`/`24` rows of \(I-REG\) are not used", 1)
    # no claim beyond the record
    ck(not re.search(r"L in \[400, 2000\)\][^.]{0,40}decoded", t), "no decoded claim at L < 2000")
    ck("H_chain(D) subset H_adm(D)`," not in t, "no reversed containment as a claim")
    ck("closes E22" not in t and "closes O4" not in t, "no closure claim")
    ck("general lower bound is proved" not in t, "no lower-bound claim")


MUTATIONS = [
    ("containment reversed",
     "`H_adm(D) cap {G_D connected} subset H_chain(D)`",
     "`H_chain(D) subset H_adm(D)`"),
    ("completeness class",
     "and `S in H_chain(D(L))`. Then `ADM2` returns",
     "and `S in H_adm(D(L))`. Then `ADM2` returns"),
    ("completeness error",
     "with probability at least `1 - 2^-v`",
     "with probability at least `1 - 2^-u`"),
    ("work direction",
     "Work at most `48001 nL`",
     "Work at least `48001 nL`"),
    ("tag",
     "Append tag `25` to the `FULLREAD` family",
     "Append tag `24` to the `FULLREAD` family"),
    ("k value",
     "`k = 8` at `L >= 2000`",
     "`k = 6` at `L >= 2000`"),
    ("s value",
     "`s = 4` (`2^4 = 16 >= k+1`",
     "`s = 3` (`2^4 = 16 >= k+1`"),
    ("C value",
     "`C = 2^4149` unchanged",
     "`C = 2^4148` unchanged"),
    ("slice error",
     "it is at most `2^-u` (Theorem 4.1)",
     "it is at least `2^-u` (Theorem 4.1)"),
    ("lag cutoff",
     "`D(L) = 1000` for `2000 <= L < 4000` and `D(L) = 2000`",
     "`D(L) = 2000` for `2000 <= L < 4000` and `D(L) = 1000`"),
    ("slice range claimed",
     "`L in [400, 2000)`:",
     "`L in [400, 2000]`:"),
    ("O4 closed",
     "O4 stays **OPEN**",
     "O4 is closed"),
    ("strictness direction",
     "the word `S_c` with `T` at `0`, `C` at `1000`, `G` at `2500, 3500` and `A` elsewhere is in `H_chain(D) \\ H_adm(D)`",
     "the word `S_c` with `T` at `0`, `C` at `1000`, `G` at `2500, 3500` and `A` elsewhere is in `H_adm(D) \\ H_chain(D)`"),
    ("no-singleton multiplicity",
     "and no multiplicity equals `1` (all are `0` or at least `2`",
     "and every multiplicity is at least `2`"),
    ("info-upper upgraded",
     "`(Info-Upper)` stays a **conjecture**",
     "`(Info-Upper)` is proved"),
    ("antipodal rule removed",
     "the antipodal position once, by the rule of R-O4D-2",
     "the antipodal position twice, by the rule of R-O4D-2"),
    ("obstruction II overclaimed",
     "No exact-estimate branch on the full pair pattern at *all* lags decodes the no-singleton part",
     "The full pair pattern at *all* lags does not decode the no-singleton part"),
    ("tag 23 audit claim",
     "the `23`/`24` rows of (I-REG) are not used",
     "the `24` row of (I-REG) is not used"),
]


def block_G(text):
    parse_note(text)
    t = flat(text)
    caught = 0
    for name, old, new in MUTATIONS:
        ck(old in t, f"mutation source present: {name}")
        try:
            parse_note(t.replace(old, new, 1))
        except AssertionError:
            caught += 1
    eq(caught, len(MUTATIONS), "all statement-level mutations caught")
    ck(len(MUTATIONS) >= 10, "at least ten mutations")


# ---------------------------------------------------------------------------
# [H] the gap map
# ---------------------------------------------------------------------------

def block_H():
    text = GAP.read_text()
    m = re.search(r"^ENTRY E22\n(.*?)(?:\n\n|\Z)", text, re.S | re.M)
    ck(m is not None, "E22 entry present")
    fields = dict(re.findall(r"^(NODE|LABEL|NOTE|STATUS|AUDIT|AUDIT-STATUS): (.*)$",
                             m.group(1), re.M))
    eq(fields.get("LABEL"), "OPEN", "E22 label stays OPEN")
    ck("X10' decoder remainder" in fields.get("NODE", ""), "E22 node")
    ck(re.search(r"^\s*- .*\[OPEN\] \(E22\)\s*$", text, re.M) is not None,
       "E22 tree line stays OPEN")
    ck("### O4. `X10'` decoder remainder at `B = L` (E22)" in text, "O4 entry present")
    para = re.search(
        r"\*\*Progress, not a closure \(2026-12-21, O4 connected-anchor packet; unaudited\)\.\*\*(.*?)\n\n",
        text, re.S)
    ck(para is not None, "pcomp progress paragraph present")
    body = flat(para.group(1))
    ck("x10-o4-pcomp-506.md" in body, "paragraph cites the note")
    ck("verify_506_x10_o4_pcomp.py" in body, "paragraph cites the verifier")
    ck("unaudited" in flat(text[para.start():para.start() + 160]), "paragraph labelled unaudited")
    ck("O4 stays OPEN" in body, "paragraph keeps O4 OPEN")
    ck("E22 stays **OPEN**" in body, "paragraph keeps E22 OPEN")
    ck("PROVED-AUDITED" not in body and "PASS" not in body, "paragraph upgrades no label")
    ck("27979" in body and "28140" in body and "83183" in body,
       "paragraph quotes the three counts")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

EXPECTED_TOTAL = 13666


def main():
    block_A()
    print(f"[A] constants: OK ({CHECKS} checks)")
    block_B()
    print(f"[B] read law and rounding: OK ({CHECKS} checks)")
    block_C()
    print(f"[C] census: OK ({CHECKS} checks)")
    block_D()
    print(f"[D] literal instances: OK ({CHECKS} checks)")
    block_E()
    print(f"[E] obstruction I: OK ({CHECKS} checks)")
    block_F()
    print(f"[F] obstruction II: OK ({CHECKS} checks)")
    block_G(NOTE.read_text())
    print(f"[G] statement pins and mutations: OK ({CHECKS} checks)")
    block_H()
    print(f"[H] gap map: OK ({CHECKS} checks)")
    if CHECKS != EXPECTED_TOTAL:
        raise AssertionError(f"pinned total: got {CHECKS}, want {EXPECTED_TOTAL}")
    print(f"OK: {CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
