#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-spec-506.md.

Checks every computed claim of the note with exact integer and Fraction
arithmetic: no floating point enters any decision, no randomness, no
substring tests (fractions are pinned by exact tokenisation and comparison
as Fractions). Standard library only. Own code, no code shared with any
other 506 verifier.

Run:  python3 docs/research/verify_506_x10_o7_spec.py
Exit status 0 and the line OK (<n> exact checks) on success.
"""

from fractions import Fraction
from itertools import product
from collections import defaultdict
from pathlib import Path
import re
import sys

ALPHABET = "ACGT"
NOTE = Path(__file__).resolve().parent / "x10-o7-spec-506.md"
CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def check_false(cond, msg):
    """Mutation companion of check: the decision must flip."""
    global CHECKS
    if cond:
        raise AssertionError("mutation survived: " + msg)
    CHECKS += 1


# ---------------------------------------------------------------- channel ---

def channel():
    k = {}
    for a in ALPHABET:
        for b in ALPHABET:
            k[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
    return k


K = channel()


def k_inverse():
    # symmetric 4x4 with diagonal p and off-diagonal q: the inverse has
    # diagonal (p+2q)/((p-q)(p+3q)) and off-diagonal -q/((p-q)(p+3q))
    # (eigenvalues 1/(p+3q) on the all-ones vector, 1/(p-q) on its
    # orthogonal complement).
    p, q = Fraction(19, 20), Fraction(1, 60)
    d = (p - q) * (p + 3 * q)
    m = {}
    for a in ALPHABET:
        for b in ALPHABET:
            m[(a, b)] = (p + 2 * q) / d if a == b else -q / d
    return m


def matmul(x, y):
    return {(a, c): sum(x[(a, b)] * y[(b, c)] for b in ALPHABET)
            for a in ALPHABET for c in ALPHABET}


# ------------------------------------------------------- exact read laws ---

LETTER = {c: i for i, c in enumerate(ALPHABET)}
ZERO_PAIRS = [sum(1 for j in range(4) if ((b >> (2 * j)) & 3) == 0)
              for b in range(256)]


def encode(word):
    v = 0
    for c in word:
        v = (v << 2) | LETTER[c]
    return v


def rotations(value, h):
    out = []
    v = value
    for _ in range(h):
        out.append(v)
        v = ((v >> 2) | ((v & 3) << (2 * (h - 1))))
    return out


def match_count(y, x, length):
    """Number of matching positions of two 2-bit encoded words."""
    z = y ^ x
    total = 0
    pos = 0
    while pos + 4 <= length:
        total += ZERO_PAIRS[z & 255]
        z >>= 8
        pos += 4
    for _ in range(length - pos):
        if (z & 3) == 0:
            total += 1
        z >>= 2
    return total


def read_weights(word, L):
    """Integer weights N(y) with q_word(y) = N(y) / (h * 60^L)."""
    h = len(word)
    rots = rotations(encode(word), h)
    powers = [57 ** k for k in range(L + 1)]
    weights = {}
    for y in range(4 ** L):
        s = 0
        for x in rots:
            s += powers[match_count(y, x, L)]
        weights[y] = s
    return weights


def aggregate(read, L, r):
    """Sparse count vector of the r-mers of the length-L read.

    A tuple of (code, count) pairs sorted by code; at most L-r+1 entries,
    so the memory is O(L) per read and does not grow with 4^r.
    """
    counts = {}
    mask = 4 ** r - 1
    for t in range(L - r + 1):
        v = (read >> (2 * (L - r - t))) & mask
        counts[v] = counts.get(v, 0) + 1
    return tuple(sorted(counts.items()))


def aggregate_law(weights, L, r):
    law = defaultdict(int)
    for y, w in weights.items():
        law[aggregate(y, L, r)] += w
    return law


def law_tv(a, b, den):
    keys = set(a) | set(b)
    return Fraction(sum(abs(a.get(k, 0) - b.get(k, 0)) for k in keys), 2 * den)


def composition_law(weights, L):
    law = defaultdict(int)
    for y, w in weights.items():
        c = [0] * 4
        for _ in range(L):
            c[y & 3] += 1
            y >>= 2
        law[tuple(c)] += w
    return law


def mean_moment(weights, L, r):
    """Exact unnormalised first moment of the r-mer aggregate."""
    out = defaultdict(int)
    for y, w in weights.items():
        for v, c in aggregate(y, L, r):
            out[v] += w * c
    return dict(out)


def second_moment(weights, L, r):
    """Exact unnormalised second moment matrix of the r-mer aggregate."""
    out = defaultdict(int)
    for y, w in weights.items():
        entries = aggregate(y, L, r)
        for i, ci in entries:
            for j, cj in entries:
                out[(i, j)] += w * ci * cj
    return dict(out)


# ----------------------------------------------------------- word helpers ---

def cyclic_spec(word, r):
    h = len(word)
    d = defaultdict(int)
    for t in range(h):
        d[tuple(word[(t + j) % h] for j in range(r))] += 1
    return dict(d)


def distinct_windows(word, r):
    h = len(word)
    return len({tuple(word[(t + j) % h] for j in range(r)) for t in range(h)}) == h


def rotations_set(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def class_member(word):
    """Exact fibre membership: group all words of length h by L-spectrum."""
    return word


def fibre_table(L, h):
    groups = defaultdict(set)
    for w in ("".join(t) for t in product(ALPHABET, repeat=h)):
        groups[tuple(sorted(cyclic_spec(w, L).items()))].add(w)
    table = {}
    for members in groups.values():
        classes = {min(rotations_set(w)) for w in members}
        single = len(classes) == 1
        primitive = all(len(rotations_set(w)) == h for w in members)
        for w in members:
            table[w] = single and primitive
    return table


def profile(word, shape):
    h = len(word)
    d = defaultdict(int)
    for t in range(h):
        d[tuple(word[(t + j) % h] for j in shape)] += 1
    return tuple(sorted(d.items()))


def all_shapes(L, R):
    from itertools import combinations
    shapes = []
    for size in range(1, R + 1):
        for J in combinations(range(L), size):
            if J and J[0] == 0:
                shapes.append(J)
    return shapes


# ------------------------------------------------------------------ blocks ---

def block_A():
    # channel rows sum to one
    for a in ALPHABET:
        check(sum(K[(a, b)] for b in ALPHABET) == 1, f"row {a} sums to 1")
    inv = k_inverse()
    prod = matmul(K, inv)
    for a in ALPHABET:
        for b in ALPHABET:
            check(prod[(a, b)] == (1 if a == b else 0), f"K M ({a},{b})")
    # the read law is a probability law: integer weights sum to h*60^L
    for L in (2, 3):
        for h in range(L, 6):
            for w in ("".join(t) for t in product(ALPHABET, repeat=h)):
                weights = read_weights(w, L)
                check(sum(weights.values()) == h * 60 ** L, f"normalisation {w} L={L}")
    # a 2-bit match counter is exact against a letter-by-letter count
    for x, y in (("ACGT", "ACGT"), ("AACC", "ACAC"), ("AAAAC", "CAAAA")):
        enc = encode
        check(match_count(enc(x), enc(y), len(x)) == sum(a == b for a, b in zip(x, y)),
              f"match counter {x} {y}")


def block_B():
    # Theorem Spec-1 (r = 1 blindness) on explicit pairs.
    pairs = [("AACACC", "AACCAC", 4), ("AACC", "ACAC", 3)]
    for s, g, L in pairs:
        check(cyclic_spec(s, 1) == cyclic_spec(g, 1), f"composition of {s},{g} equal")
        ws = read_weights(s, L)
        wg = read_weights(g, L)
        den = len(s) * 60 ** L
        check(composition_law(ws, L) == composition_law(wg, L),
              f"M_1 blind on {s},{g}")
        # mutation: one letter changed makes the composition law differ
        mut = "C" + g[1:] if g[0] != "C" else "A" + g[1:]
        wm = read_weights(mut, L)
        check_false(composition_law(ws, L) == composition_law(wm, L),
                    f"M_1 blindness after mutating {g} -> {mut}")


def block_C():
    s = "AAAAAAACAACAAAAACCC"
    g = "AAAAAAACCCAAAAACAAC"
    h, L = 19, 8
    check(cyclic_spec(s, 4) == cyclic_spec(g, 4), "equal 4-mer multisets")
    check(sum(cyclic_spec(s, 4).values()) == h, "4-mer multiset total")
    for w in (s, g):
        check(distinct_windows(w, 7), f"distinct 7-windows of {w}")
    check(rotations_set(s) != rotations_set(g), "distinct classes")
    check(cyclic_spec(s, L) != cyclic_spec(g, L), "different 8-spectra")
    ws = read_weights(s, L)
    wg = read_weights(g, L)
    den = h * 60 ** L
    pinned = {
        1: Fraction(0),
        2: Fraction(69922648817, 779118750000),
        3: Fraction(35549703007, 259706250000),
        4: Fraction(170128, 961875),
        5: Fraction(137310119807, 779118750000),
        6: Fraction(732496051, 4155300000),
        7: Fraction(61242489133, 346275000000),
    }
    for r in range(1, L):
        a = aggregate_law(ws, L, r)
        b = aggregate_law(wg, L, r)
        tv = law_tv(a, b, den)
        check(tv == pinned[r], f"pinned aggregate TV at r={r}: {tv}")
        if r == 1:
            check(a == b, "aggregate r=1 blind")
        else:
            check(a != b, f"aggregate r={r} separates")
    check(law_tv(ws, wg, den) == Fraction(170128, 961875), "pinned read-law TV")
    # order-5 instance at h = 20, L = 9
    s5 = "AAAAAAAACAAAAAACCACC"
    g5 = "AAAAAAAACCACCAAAAAAC"
    check(cyclic_spec(s5, 5) == cyclic_spec(g5, 5), "equal 5-mer multisets")
    check(sum(cyclic_spec(s5, 5).values()) == 20, "5-mer multiset total")
    for w in (s5, g5):
        check(distinct_windows(w, 8), f"distinct 8-windows of {w}")
    check(rotations_set(s5) != rotations_set(g5), "order-5 classes differ")
    check(cyclic_spec(s5, 9) != cyclic_spec(g5, 9), "order-5 9-spectra differ")
    # mutation: a one-letter change breaks the 5-mer multiset equality
    mut5 = s5[:9] + "G" + s5[10:]
    check_false(cyclic_spec(mut5, 5) == cyclic_spec(g5, 5), "5-mer multiset mutation")
    # mutation: a one-letter change breaks the 4-mer multiset equality
    mut = s[:6] + "G" + s[7:]
    check_false(cyclic_spec(mut, 4) == cyclic_spec(g, 4), "4-mer multiset mutation")
    # mutation: replacing g by a rotation of s makes the class check fail
    check_false(rotations_set(s) != rotations_set(s[3:] + s[:3]), "rotation mutation")
    # mutation: a wrong pinned value is rejected
    check_false(law_tv(aggregate_law(ws, L, 2), aggregate_law(wg, L, 2), den)
                == Fraction(69922648817, 779118750001), "pin mutation")


def block_D():
    L, h = 4, 6
    s, g = "AACACC", "AACCAC"
    table = fibre_table(L, h)
    check(table[s] and table[g], "both in C_506(4), exhaustively")
    for J in all_shapes(L, 2):
        check(profile(s, J) == profile(g, J), f"order-2 profile {J}")
    ws = read_weights(s, L)
    wg = read_weights(g, L)
    den = h * 60 ** L
    check(law_tv(ws, wg, den) == Fraction(85064, 151875), "read-law TV pinned")
    check(composition_law(ws, L) == composition_law(wg, L), "M_1 blind")
    a2, b2 = aggregate_law(ws, L, 2), aggregate_law(wg, L, 2)
    check(law_tv(a2, b2, den) == Fraction(43904, 151875), "M_2 TV pinned")
    a3, b3 = aggregate_law(ws, L, 3), aggregate_law(wg, L, 3)
    check(law_tv(a3, b3, den) == Fraction(13034, 30375), "M_3 TV pinned")
    # the dimer mean agrees and the dimer second moment does not
    m1s, m1g = mean_moment(ws, L, 2), mean_moment(wg, L, 2)
    m2s, m2g = second_moment(ws, L, 2), second_moment(wg, L, 2)
    check(m1s == m1g, "dimer mean equal")
    check(m2s != m2g, "dimer second moment differs")
    # mutation: a one-letter change breaks order-2 profile equality
    mut = "C" + s[1:]
    check_false(all(profile(mut, J) == profile(g, J) for J in all_shapes(L, 2)),
                "profile mutation")


def block_E():
    # Theorem Spec-3 finite instances on the L = 4 pair, R = 2.
    L, h = 4, 6
    s, g = "AACACC", "AACCAC"
    ws, wg = read_weights(s, L), read_weights(g, L)
    # k = 1, r = 2: k*r = 2 <= R  ->  the first moment agrees
    check(mean_moment(ws, L, 2) == mean_moment(wg, L, 2), "k r = 2 <= R mean")
    # k = 2, r = 2: k*r = 4 > R   ->  the second moment need not agree
    check(second_moment(ws, L, 2) != second_moment(wg, L, 2),
          "k r = 4 > R second moment")
    # r = 4 at the h = 19 pair, k = 1: the single 4-window has span 4, mean agrees
    s2, g2 = "AAAAAAACAACAAAAACCC", "AAAAAAACCCAAAAACAAC"
    w2, w3 = read_weights(s2, 8), read_weights(g2, 8)
    check(mean_moment(w2, 8, 4) == mean_moment(w3, 8, 4), "span-4 mean of M_4")


def fraction_tokens(text):
    return {Fraction(t) for t in re.findall(r"(?<!\d)\d+/\d+(?!\d)", text)}


def block_F():
    check(NOTE.exists(), "note present in the repository")
    text = NOTE.read_text(encoding="utf-8")
    pinned = [
        "43904/151875", "13034/30375", "85064/151875",
        "69922648817/779118750000", "35549703007/259706250000",
        "170128/961875", "137310119807/779118750000",
        "732496051/4155300000", "61242489133/346275000000",
    ]
    tokens = fraction_tokens(text)
    for p in pinned:
        check(Fraction(p) in tokens, f"note pins {p} exactly")
    for word in ("AACACC", "AACCAC", "AAAAAAACAACAAAAACCC", "AAAAAAACCCAAAAACAAC"):
        check(re.search(r"(?<![A-Za-z])" + word + r"(?![A-Za-z])", text) is not None,
              f"note names {word} exactly")
    # exact parsing is not substring matching: a wrong fraction is not pinned
    check(Fraction("43904/151876") not in tokens, "no substring-style pin")
    check(Fraction("1303/430375") not in tokens, "no digit-substring pin")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print(f"OK ({CHECKS} exact checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
