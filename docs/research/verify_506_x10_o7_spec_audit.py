#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-spec-506.md.

Written for the `o7specaudit` packet (#506, milestone 2, leaf O7, E27).  It
shares no code with verify_506_x10_o7_spec.py or with any other 506
verifier: the channel, the read weights, the aggregate laws, the fibre
test, the profile test and the note/gap-map parsers are re-implemented here
from the definitions, with a different internal representation (plain
strings, per-start window lists, integer weights over 60^L and a direct
mixture formula).

Standard library only.  Integers and fractions.Fraction only; no floating
point enters any decision; no randomness.  It checks the repaired note, so
it expects the R-O7SA repair markers.

Run:  python3 docs/research/verify_506_x10_o7_spec_audit.py
      python3 docs/research/verify_506_x10_o7_spec_audit.py --long
Exit status 0 and the line OK (<n> exact checks) on success.

The default run checks every finite claim and every text pin of the note.
--long additionally computes the full aggregated-spectrum table of the
order-5 instance at h = 20, L = 9, which the note does not claim (its
verifier stops at structural checks); this is an audit extension, not a
requirement of the note.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o7-spec-506.md"
REVIEW = HERE / "x10-o7-spec-506-review.md"
GAPMAP = HERE / "m2-gap-map-506.md"

ALPHABET = "ACGT"
LETTERS = {a: i for i, a in enumerate(ALPHABET)}
MATCH = Fraction(19, 20)
MISMATCH = Fraction(1, 60)

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def check_eq(got, want, msg):
    check(got == want, "%s: got %r, want %r" % (msg, got, want))


def check_ne(got, forbidden, msg):
    check(got != forbidden, "%s: unexpectedly equal to %r" % (msg, forbidden))


def mutation(name, good, bad, expected):
    """A decision and its one-input mutation: good must decide, bad must flip."""
    check(good == expected, "%s [decision]" % name)
    check(bad != expected, "%s [mutation must flip]" % name)


def norm(text):
    return " ".join(text.split())


# --------------------------------------------------------------- channel ---

def k_matrix():
    return {(a, b): (MATCH if a == b else MISMATCH)
            for a in ALPHABET for b in ALPHABET}


def gauss_jordan_inverse():
    """Invert K by exact Gauss-Jordan elimination (own implementation)."""
    k = k_matrix()
    rows = []
    for a in ALPHABET:
        row = [k[(a, b)] for b in ALPHABET]
        row += [Fraction(1) if a == c else Fraction(0) for c in ALPHABET]
        rows.append(row)
    for col in range(4):
        pivot = next(i for i in range(col, 4) if rows[i][col] != 0)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        p = rows[col][col]
        rows[col] = [x / p for x in rows[col]]
        for i in range(4):
            if i != col and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[col])]
    return {(a, b): rows[LETTERS[a]][4 + LETTERS[b]]
            for a in ALPHABET for b in ALPHABET}


def matmul(x, y):
    return {(a, c): sum(x[(a, b)] * y[(b, c)] for b in ALPHABET)
            for a in ALPHABET for c in ALPHABET}


# ------------------------------------------------------- exact read laws ---

def cyclic_window(word, start, length):
    h = len(word)
    return "".join(word[(start + j) % h] for j in range(length))


def read_weights(word, L):
    """Integer N(y) with q_word(y) = N(y) / (h * 60^L)."""
    h = len(word)
    windows = [cyclic_window(word, i, L) for i in range(h)]
    powers = [57 ** k for k in range(L + 1)]
    weights = {}
    for letters in product(ALPHABET, repeat=L):
        read = "".join(letters)
        total = 0
        for u in windows:
            matches = 0
            for a, b in zip(read, u):
                if a == b:
                    matches += 1
            total += powers[matches]
        weights[read] = total
    return weights


def aggregate(read, r):
    """Sparse count vector of the r-mers of the linear read positions."""
    L = len(read)
    counts = Counter(read[t:t + r] for t in range(L - r + 1))
    return tuple(sorted(counts.items()))


def aggregate_law(weights, r):
    law = defaultdict(int)
    for read, w in weights.items():
        law[aggregate(read, r)] += w
    return law


def total_variation(a, b, denominator):
    keys = set(a) | set(b)
    return Fraction(sum(abs(a.get(k, 0) - b.get(k, 0)) for k in keys),
                   2 * denominator)


def mean_vector(weights, r):
    out = defaultdict(int)
    for read, w in weights.items():
        for v, c in aggregate(read, r):
            out[v] += w * c
    return dict(out)


def second_matrix(weights, r):
    out = defaultdict(int)
    for read, w in weights.items():
        entries = aggregate(read, r)
        for i, ci in entries:
            for j, cj in entries:
                out[(i, j)] += w * ci * cj
    return dict(out)


# ----------------------------------------------------------- word helpers ---

def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def rotation_class(word):
    return min(rotations(word))


def primitive(word):
    return len(rotations(word)) == len(word)


def cyclic_spectrum(word, r):
    h = len(word)
    return Counter(cyclic_window(word, t, r) for t in range(h))


def distinct_cyclic_windows(word, r):
    return len(cyclic_spectrum(word, r)) == len(word)


def profile(word, shape):
    h = len(word)
    d = Counter(tuple(word[(t + j) % h] for j in shape) for t in range(h))
    return tuple(sorted(d.items()))


def all_shapes(L, order):
    shapes = []
    for size in range(1, order + 1):
        for J in combinations(range(L), size):
            shapes.append(J)
    return shapes


def class_table(alphabet, L, h):
    """Exact C_506(L) membership at length h over the given alphabet.

    Groups all words by their cyclic L-spectrum; a word is in the class iff
    its fibre is one rotation class of primitive words.
    """
    groups = defaultdict(list)
    for letters in product(alphabet, repeat=h):
        w = "".join(letters)
        groups[tuple(sorted(cyclic_spectrum(w, L).items()))].append(w)
    table = {}
    for members in groups.values():
        classes = {rotation_class(w) for w in members}
        single = len(classes) == 1
        prim = all(primitive(w) for w in members)
        for w in members:
            table[w] = single and prim
    return table


def composition_law(weights):
    return aggregate_law(weights, 1)


# ---------------------------------------------------------------- pins ---

H19_S = "AAAAAAACAACAAAAACCC"
H19_G = "AAAAAAACCCAAAAACAAC"
H19_L = 8

H19_TV = {
    1: Fraction(0),
    2: Fraction(69922648817, 779118750000),
    3: Fraction(35549703007, 259706250000),
    4: Fraction(170128, 961875),
    5: Fraction(137310119807, 779118750000),
    6: Fraction(732496051, 4155300000),
    7: Fraction(61242489133, 346275000000),
}
H19_READ_TV = Fraction(170128, 961875)
H19_4MER_DISPLAY = ("{AAAA: 6, AAAC: 2, AACA: 2, AACC: 1, ACAA: 2, "
                    "ACCC: 1, CAAA: 2, CAAC: 1, CCAA: 1, CCCA: 1}")

L4_S = "AACACC"
L4_G = "AACCAC"
L4_L = 4
L4_READ_TV = Fraction(85064, 151875)
L4_M2_TV = Fraction(43904, 151875)
L4_M3_TV = Fraction(13034, 30375)

S5 = "AAAAAAAACAAAAAACCACC"
G5 = "AAAAAAAACCACCAAAAAAC"
S5_L = 9

GAAC = "GAAC"
GACA = "GACA"
GAAC_L = 2
GAAC_TV = Fraction(98, 225)

R2_S = "AAAAACCCACCC"
R2_G = "AAACAAACCCCC"
R2_L = 4
R2_TV = Fraction(13034, 30375)


# ---------------------------------------------------------------- blocks ---

def block_A():
    K = k_matrix()
    for a in ALPHABET:
        check_eq(sum(K[(a, b)] for b in ALPHABET), Fraction(1),
                 "row %s of K sums to one" % a)
    M = gauss_jordan_inverse()
    KM = matmul(K, M)
    for a in ALPHABET:
        for b in ALPHABET:
            check_eq(KM[(a, b)], Fraction(1 if a == b else 0),
                     "K M at (%s,%s)" % (a, b))
    # the integer read weights are a probability law
    for L in (2, 3):
        for h in range(L, 6):
            for letters in product(ALPHABET, repeat=h):
                w = "".join(letters)
                check_eq(sum(read_weights(w, L).values()), h * 60 ** L,
                         "read-law normalisation %s L=%d" % (w, L))


def block_B():
    # Repaired Theorem Spec-1: equal L-window composition multisets suffice.
    def composition_multiset(word, L):
        h = len(word)
        return Counter(tuple(sorted(Counter(cyclic_window(word, i, L)).items()))
                       for i in range(h))

    for s, g, L in ((L4_S, L4_G, L4_L), ("AACC", "ACAC", 3)):
        check_eq(composition_multiset(s, L), composition_multiset(g, L),
                 "L-window composition multisets of %s/%s" % (s, g))
        ws, wg = read_weights(s, L), read_weights(g, L)
        check_eq(composition_law(ws), composition_law(wg),
                 "M_1 law of %s/%s" % (s, g))

    # R-O7SA-1: the order-1 hypothesis is insufficient, even in class.
    table4 = class_table(ALPHABET, 2, 4)
    check(table4[GAAC] and table4[GACA],
          "GAAC and GACA are in C_506(2)")
    check_eq(cyclic_spectrum(GAAC, 1), cyclic_spectrum(GACA, 1),
             "GAAC/GACA order-1 profiles")
    wg1, wg2 = read_weights(GAAC, GAAC_L), read_weights(GACA, GAAC_L)
    den = len(GAAC) * 60 ** GAAC_L
    check_eq(total_variation(composition_law(wg1), composition_law(wg2), den),
             GAAC_TV, "M_1 total variation GAAC/GACA")
    mutation("M_1 counterexample is not vacuous",
             total_variation(composition_law(wg1), composition_law(wg2), den),
             total_variation(composition_law(wg1), composition_law(wg1), den),
             GAAC_TV)

    # Further audit evidence: order-2 profile equality also does not suffice.
    # The pair is binary; for a binary word every 4-window of a DNA word with
    # the same 4-spectrum is binary, and 4 consecutive positions cover the
    # circle, so the DNA fibre equals the binary fibre.
    btable = class_table("AC", R2_L, len(R2_S))
    check(btable[R2_S] and btable[R2_G],
          "the h=12 order-2 pair is in the binary (hence DNA) class")
    for J in all_shapes(R2_L, 2):
        check_eq(profile(R2_S, J), profile(R2_G, J),
                 "order-2 profile %s at the h=12 pair" % (J,))
    wr1, wr2 = read_weights(R2_S, R2_L), read_weights(R2_G, R2_L)
    denr = len(R2_S) * 60 ** R2_L
    check_eq(total_variation(composition_law(wr1), composition_law(wr2), denr),
             R2_TV, "M_1 total variation at the h=12 order-2 pair")


def block_C():
    # Theorem Spec-2: M_L is the read itself, and q_S != q_g on the pairs.
    for read in ("ACGT", "AAAA", "ACAC"):
        check_eq(aggregate(read, len(read)), ((read, 1),),
                 "M_L is the read %s" % read)
    for s, g, L in ((H19_S, H19_G, H19_L), (L4_S, L4_G, L4_L)):
        ws, wg = read_weights(s, L), read_weights(g, L)
        den = len(s) * 60 ** L
        check_ne(total_variation(ws, wg, den), Fraction(0),
                 "read laws of %s/%s differ" % (s, g))


def block_D():
    # Theorem Spec-3 at finite instances.
    ws, wg = read_weights(L4_S, L4_L), read_weights(L4_G, L4_L)
    check_eq(mean_vector(ws, 2), mean_vector(wg, 2),
             "k=1, r=2: dimer mean agrees")
    check_eq(second_matrix(ws, 1), second_matrix(wg, 1),
             "k=2, r=1: second moment of M_1 agrees (k r = 2 <= R)")
    check_ne(second_matrix(ws, 2), second_matrix(wg, 2),
             "k=2, r=2: dimer second moment differs (k r = 4 > R)")
    mutation("dimer second moment check is not vacuous",
             second_matrix(ws, 2) != second_matrix(wg, 2),
             second_matrix(ws, 2) != second_matrix(ws, 2),
             True)
    # h = 19 pair: the 4-mer multiset gives equal means for r <= 4.
    w19s, w19g = read_weights(H19_S, H19_L), read_weights(H19_G, H19_L)
    for r in range(1, 5):
        check_eq(mean_vector(w19s, r), mean_vector(w19g, r),
                 "mean of M_%d at the h=19 pair" % r)


def block_E():
    # Proposition Spec-4.
    table = class_table(ALPHABET, L4_L, 6)
    check(table[L4_S] and table[L4_G],
          "AACACC/AACCAC are in C_506(4), exhaustively")
    for J in all_shapes(L4_L, 2):
        check_eq(profile(L4_S, J), profile(L4_G, J),
                 "order-<=2 profile %s" % (J,))
    ws, wg = read_weights(L4_S, L4_L), read_weights(L4_G, L4_L)
    den = 6 * 60 ** L4_L
    check_eq(total_variation(ws, wg, den), L4_READ_TV,
             "read-law total variation of the L=4 pair")
    check_eq(composition_law(ws), composition_law(wg),
             "M_1 is blind on the L=4 pair (direct)")
    check_eq(total_variation(aggregate_law(ws, 2), aggregate_law(wg, 2), den),
             L4_M2_TV, "M_2 total variation of the L=4 pair")
    check_eq(total_variation(aggregate_law(ws, 3), aggregate_law(wg, 3), den),
             L4_M3_TV, "M_3 total variation of the L=4 pair")
    check_eq(mean_vector(ws, 2), mean_vector(wg, 2), "dimer mean of the L=4 pair")
    check_ne(second_matrix(ws, 2), second_matrix(wg, 2),
             "dimer second moment of the L=4 pair differs")
    # mutations
    mut = "C" + L4_S[1:]
    mutation("order-2 profile equality is not vacuous",
             all(profile(L4_S, J) == profile(L4_G, J)
                 for J in all_shapes(L4_L, 2)),
             all(profile(mut, J) == profile(L4_G, J)
                 for J in all_shapes(L4_L, 2)),
             True)
    mutation("M_2 pin is not vacuous",
             total_variation(aggregate_law(ws, 2), aggregate_law(wg, 2), den),
             total_variation(aggregate_law(ws, 2), aggregate_law(wg, 2), den + 1),
             L4_M2_TV)


def block_F():
    # Explicit h = 19, L = 8 pair.
    check_eq(cyclic_spectrum(H19_S, 4), cyclic_spectrum(H19_G, 4),
             "equal cyclic 4-mer multisets")
    display = "{" + ", ".join("%s: %d" % (k, c) for k, c
                              in sorted(cyclic_spectrum(H19_S, 4).items())) + "}"
    check_eq(display, H19_4MER_DISPLAY, "4-mer multiset display")
    check_eq(sum(cyclic_spectrum(H19_S, 4).values()), 19, "4-mer total")
    for w in (H19_S, H19_G):
        check(distinct_cyclic_windows(w, 7), "19 distinct 7-windows of " + w)
    check_ne(rotation_class(H19_S), rotation_class(H19_G),
             "h=19 pair is in distinct rotation classes")

    ws, wg = read_weights(H19_S, H19_L), read_weights(H19_G, H19_L)
    den = 19 * 60 ** H19_L
    check_eq(composition_law(ws), composition_law(wg), "M_1 blind at h=19")
    for r in range(1, H19_L):
        a, b = aggregate_law(ws, r), aggregate_law(wg, r)
        tv = total_variation(a, b, den)
        check_eq(tv, H19_TV[r], "aggregate TV at r=%d" % r)
        if r == 1:
            check_eq(a, b, "aggregate r=1 law is blind")
        else:
            check_ne(a, b, "aggregate r=%d separates" % r)
    check_eq(total_variation(ws, wg, den), H19_READ_TV, "h=19 read-law TV")

    # mutations of the explicit-pair decisions
    mutated = H19_S[:6] + "G" + H19_S[7:]
    mutation("4-mer multiset pin",
             cyclic_spectrum(H19_S, 4) == cyclic_spectrum(H19_G, 4),
             cyclic_spectrum(mutated, 4) == cyclic_spectrum(H19_G, 4),
             True)
    mutation("distinct 7-windows pin",
             distinct_cyclic_windows(H19_S, 7),
             distinct_cyclic_windows("A" * 19, 7),
             True)
    mutation("rotation-class pin",
             rotation_class(H19_S) != rotation_class(H19_G),
             rotation_class(H19_S) != rotation_class(H19_S[3:] + H19_S[:3]),
             True)
    mutation("aggregate TV pin",
             total_variation(aggregate_law(ws, 2), aggregate_law(wg, 2), den),
             total_variation(aggregate_law(ws, 2), aggregate_law(wg, 2), den + 1),
             H19_TV[2])

    # Order-5 instance (structural checks only in the note).
    check_eq(cyclic_spectrum(S5, 5), cyclic_spectrum(G5, 5),
             "equal cyclic 5-mer multisets")
    check_eq(sum(cyclic_spectrum(S5, 5).values()), 20, "5-mer total")
    for w in (S5, G5):
        check(distinct_cyclic_windows(w, 8), "20 distinct 8-windows of " + w)
    check_ne(rotation_class(S5), rotation_class(G5),
             "order-5 pair is in distinct rotation classes")
    check_ne(cyclic_spectrum(S5, S5_L), cyclic_spectrum(G5, S5_L),
             "order-5 9-spectra differ")
    mut5 = S5[:9] + "G" + S5[10:]
    mutation("5-mer multiset pin",
             cyclic_spectrum(S5, 5) == cyclic_spectrum(G5, 5),
             cyclic_spectrum(mut5, 5) == cyclic_spectrum(G5, 5),
             True)


def block_G():
    # Text pins: the repaired note.
    check(NOTE.exists(), "note present")
    text = NOTE.read_text(encoding="utf-8")
    n = norm(text)
    for marker in ("R-O7SA-1", "R-O7SA-2", "R-O7SA-3", "R-O7SA-4"):
        check(marker in n, "repair marker " + marker)
    for withdrawn in ("blind on every order-`R` blind pair",
                      "In particular this holds for the FO-R pair",
                      "2 <= r <= L-1"):
        check(withdrawn not in n, "withdrawn claim absent: " + withdrawn)
    for required in ("P^{[0,L-1]}", "for `1 <= r <= L-1`",
                     "the `r = 1` case at the FO-R pair is **OPEN**",
                     "O7 stays **OPEN**", "E27 keeps its label",
                     "milestone 2 is not claimed complete",
                     "no general word-RAM lower bound"):
        check(required in n, "note says: " + required)
    eps = re.findall(r"epsilon\s*=\s*([0-9]+/[0-9]+)", n)
    check(eps and all(e == "1/20" for e in eps), "every epsilon is 1/20")
    mutation("epsilon pin", all(e == "1/20" for e in eps),
             all(e == "1/20" for e in eps + ["1/10"]), True)
    for forbidden in (r"\baxiom\b", r"\bsorry\b", r"\badmit\b"):
        check(re.search(forbidden, n, re.I) is None,
              "note contains no " + forbidden)
    check("**CLOSED**" not in n, "no O7 closure claim")

    # Exact fraction tokens and the Section 0 table.
    tokens = {Fraction(t) for t in re.findall(r"(?<![\d/])(\d+/\d+)(?![\d/])", text)}
    for value in (H19_READ_TV, L4_READ_TV, L4_M2_TV, L4_M3_TV, GAAC_TV,
                  *H19_TV.values()):
        if value != 0:
            check(value in tokens, "note pins " + str(value))
    mutation("fraction pin is exact",
             Fraction("43904/151875") in tokens,
             Fraction("43904/151876") in tokens,
             True)
    rows = {int(k): Fraction(0) if v == "0" else Fraction(v)
            for k, v in re.findall(r"r=(\d+): TV = (0|\d+/\d+)", text)}
    check_eq(rows, H19_TV, "Section 0 aggregate table")
    m = re.search(r"read-law TV = (\d+/\d+)", text)
    check(m is not None, "Section 0 read-law TV present")
    if m:
        check_eq(Fraction(m.group(1)), H19_READ_TV, "Section 0 read-law TV")

    # Failed approaches: recorded, and BEST only used as recorded context.
    failed = text.split("**Failed approaches.**", 1)[1].split(
        "**Recommended next packet.**", 1)[0]
    for phrase in ("false at `r = 1`", "same pair is the counterexample",
                   "BEST's formula directly to certify singleton fibres",
                   "equal `r`-mer multisets give aggregated blindness",
                   "full-order-4 explicit pair from a 4-mer multiset"):
        check(phrase in norm(failed), "failed approach recorded: " + phrase)
    construction = text.split("## 6.", 1)[1].split("## 7.", 1)[0]
    allowed = construction + failed
    for m in re.finditer("BEST", text):
        check(m.group(0) in allowed, "BEST is not used in a proof")


def block_H():
    # The gap-map O7 entry and the audit status.
    gm = GAPMAP.read_text(encoding="utf-8")
    m = re.search(r"^\*\*Aggregated spectrum:.*$", gm, re.M)
    check(m is not None, "O7 aggregated-spectrum paragraph present")
    if not m:
        return
    para = m.group(0)
    check("unaudited" in para, "the packet paragraph keeps its unaudited label")
    for required in ("O7 remains **OPEN**", "E27 keeps its label",
                     "1 <= r <= L-1", "R-O7SA-1", "R-O7SA-2", "2795"):
        check(required in para, "O7 entry says: " + required)
    check("2 <= r <= L-1" not in para, "O7 entry has the corrected open range")
    check("CLOSED" not in para and "PROVED-AUDITED" not in para,
          "O7 entry upgrades no label")
    after = gm[m.end():m.end() + 6000]
    am = re.search(r"AUDIT-STATUS: <<(.*?)>>", after, re.S)
    check(am is not None, "audit status follows the O7 paragraph")
    if am:
        audit = am.group(1)
        for required in ("o7specaudit-20261220", "PASS with repairs",
                         "O7 remains **OPEN**", "E27 keeps its label",
                         "milestone 2 not claimed complete",
                         "epsilon = 1/20"):
            check(required in audit, "audit status says: " + required)


def block_I(long):
    # The review file and its final line.
    check(REVIEW.exists(), "review present")
    if not REVIEW.exists():
        return
    review = REVIEW.read_text(encoding="utf-8")
    last = [line for line in review.splitlines() if line.strip()][-1]
    check(re.match(r"^Overall for merge into `optimal-noisy`: \*\*.+\*\*$", last)
          is not None, "review ends with the required overall line")
    check("R-O7SA-1" in review and "R-O7SA-4" in review,
          "review records the repairs")

    if not long:
        return
    # Audit extension: the full aggregate table of the order-5 instance,
    # which the note leaves at structural checks only.
    ws, wg = read_weights(S5, S5_L), read_weights(G5, S5_L)
    den = len(S5) * 60 ** S5_L
    check_eq(composition_law(ws), composition_law(wg),
             "order-5 M_1 law: blind (audit extension)")
    for r in range(1, S5_L):
        a, b = aggregate_law(ws, r), aggregate_law(wg, r)
        tv = total_variation(a, b, den)
        print("order-5 extension r=%d TV=%s" % (r, tv))
        if r == 1:
            check_eq(a, b, "order-5 extension r=1 blind")
        else:
            check_ne(a, b, "order-5 extension r=%d separates" % r)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--long", action="store_true",
                        help="add the order-5 aggregate extension")
    args = parser.parse_args()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I(args.long)
    print("OK (%d exact checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
