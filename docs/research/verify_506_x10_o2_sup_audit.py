#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o2-sup-506.md (#506 M2, O2/E13).

Written by the auditor of the packet; it shares no code with the audited
verifier ``verify_506_x10_o2_sup.py`` (the pair datum ``V_BLOCK`` is a
398-mer carried as data, not code).  Standard library only; exact ``int``
and ``Fraction`` arithmetic; no floating point in any decision; no
randomness; every block is fatal (the first failed check exits nonzero).

It checks the finite instances and the exact arithmetic that the note
claims, validates the total-variation identity by brute force on a small
instance, and ends with a mutation section that requires the real checks
to fail on semantically changed inputs.
"""

import itertools
import sys
from collections import Counter
from fractions import Fraction

L = 400
TAU = 8 * L // 25 - 1  # 127
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
CONNECTOR = ("AC", "GT", "CA", "TG")
LETTERS = "ACGT"
CODE = {ch: i for i, ch in enumerate(LETTERS)}

# bit 2i set for i < L: one marker bit per 2-bit letter field
FIELD_MARK = sum(1 << (2 * i) for i in range(L))

CHECKS = 0


class Refuted(Exception):
    """A check failed."""


def want(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise Refuted(label)


def expect_refuted(fn, label):
    """Run fn; require that one of its checks fails."""
    global CHECKS
    try:
        fn()
    except Refuted:
        CHECKS += 1
        return
    raise Refuted("mutation survived: " + label)


# ---------------------------------------------------------------------------
# exact word utilities (own implementation)
# ---------------------------------------------------------------------------


def cyclic_counts(word, k):
    """Multiset of the |word| cyclic k-mers, as a dict."""
    h = len(word)
    doubled = word + word
    seen = {}
    for start in range(h):
        token = doubled[start:start + k]
        seen[token] = seen.get(token, 0) + 1
    return seen


def spectrum_set(word, k=None):
    return frozenset(cyclic_counts(word, k if k is not None else len(word)))


def pack(word):
    value = 0
    for ch in word:
        value = (value << 2) | CODE[ch]
    return value


def distance(p, q):
    """Hamming distance of two equal-length packed words."""
    mixed = p ^ q
    return ((mixed | (mixed >> 1)) & FIELD_MARK).bit_count()


def is_primitive(word):
    h = len(word)
    for period in range(1, h):
        if h % period == 0 and word == word[:period] * (h // period):
            return False
    return True


def blocks_of(word, ell=L):
    """The (ell-2)-blocks of the de Bruijn graph, as {z: (lefts, rights)}."""
    profile = cyclic_counts(word, ell - 1)
    blocks = {}
    for left in profile:
        blocks.setdefault(left[1:], [[], []])[0].append(left)
    for right in profile:
        blocks.setdefault(right[:-1], [[], []])[1].append(right)
    return blocks


def enumerate_circulations(word, ell=L):
    """All perfect matchings of the de Bruijn graph (every (ell-1)-mer once)."""
    blocks = blocks_of(word, ell)
    for z, (left, right) in blocks.items():
        if len(left) != len(right):
            raise Refuted("unbalanced block " + z)
    special = sorted(z for z, (left, _) in blocks.items() if len(left) > 1)
    forced = {}
    for z, (left, right) in blocks.items():
        if len(left) == 1:
            forced[left[0]] = right[0]
    result = []
    permutations = [list(itertools.permutations(blocks[z][1])) for z in special]
    for choice in itertools.product(*permutations):
        matching = dict(forced)
        for z, order in zip(special, choice):
            for x, y in zip(blocks[z][0], order):
                matching[x] = y
        if len(set(matching.values())) != len(matching):
            raise Refuted("matching is not injective")
        result.append(matching)
    return result


def cycle_lengths(matching):
    seen = set()
    lengths = []
    for start in matching:
        if start in seen:
            continue
        run = 0
        current = start
        while current not in seen:
            seen.add(current)
            run += 1
            current = matching[current]
        lengths.append(run)
    return sorted(lengths, reverse=True)


def matching_spectrum(matching):
    return frozenset(x + y[-1] for x, y in matching.items())


def spell_circular(matching, ell):
    """The circular word of a single-cycle matching at read length ell, or None.

    With the cycle x_1 -> x_2 -> ... -> x_h -> x_1 the L-windows are
    x_i + last(x_{i+1}); the word has W[i + ell - 1 mod h] = last(x_{i+1})
    and W[0:ell-1] = x_1.
    """
    if len(cycle_lengths(matching)) != 1:
        return None
    start = min(matching)
    order = []
    current = start
    while True:
        order.append(current)
        current = matching[current]
        if current == start:
            break
    h = len(order)
    word = [None] * h
    for j, ch in enumerate(order[0]):
        word[j] = ch
    for i, x in enumerate(order):
        position = (i + ell - 1) % h
        ch = matching[x][-1]
        if word[position] is not None and word[position] != ch:
            raise Refuted("inconsistent spelling")
        word[position] = ch
    word = "".join(word)
    if spectrum_set(word, ell) != matching_spectrum(matching):
        raise Refuted("spelling does not reproduce the matching spectrum")
    return word


def spell_word(matching):
    return spell_circular(matching, L)


def family(c):
    return "".join(V_BLOCK + CONNECTOR[i] for i in range(c))


def threshold_components(word):
    """Connected components of the tau-threshold graph on the L-windows."""
    h = len(word)
    packed = [pack((word + word)[i:i + L]) for i in range(h)]
    adjacency = [[] for _ in range(h)]
    dmin = L + 1
    edge_hist = Counter()
    for i in range(h):
        pi = packed[i]
        for j in range(i + 1, h):
            d = distance(pi, packed[j])
            if d < dmin:
                dmin = d
            if d < TAU:
                adjacency[i].append(j)
                adjacency[j].append(i)
                edge_hist[d] += 1
    seen = [False] * h
    groups = []
    for start in range(h):
        if seen[start]:
            continue
        seen[start] = True
        stack = [start]
        group = []
        while stack:
            x = stack.pop()
            group.append(x)
            for y in adjacency[x]:
                if not seen[y]:
                    seen[y] = True
                    stack.append(y)
        groups.append(sorted(group))
    return dmin, sorted(groups), edge_hist


def endpoint_matrix(spectrum_a, spectrum_b):
    """The exact signed endpoint matrix R of q_A - q_B = (1/h) R (x) P_v."""
    difference = spectrum_a ^ spectrum_b
    matrix = {}
    for window in difference:
        sign = 1 if window in spectrum_a else -1
        head, tail = window[0], window[-1]
        for x in LETTERS:
            kx = Fraction(19, 20) if x == head else Fraction(1, 60)
            for y in LETTERS:
                ky = Fraction(19, 20) if y == tail else Fraction(1, 60)
                key = (x, y)
                matrix[key] = matrix.get(key, Fraction(0)) + sign * kx * ky
    return difference, {k: v for k, v in matrix.items() if v != 0}


def variation(matching_a, matching_b):
    """(differing windows, ||R||_1, TV) for two uniform spectra of one h."""
    spectrum_a, spectrum_b = matching_spectrum(matching_a), matching_spectrum(matching_b)
    difference, matrix = endpoint_matrix(spectrum_a, spectrum_b)
    norm = sum(abs(v) for v in matrix.values())
    return len(difference), norm, norm / (2 * len(spectrum_a))


def ln_bracket(x, terms=90):
    """Certified rational bracket for ln(x), 0 < x <= 2, atanh series."""
    x = Fraction(x)
    if not (0 < x <= 2):
        raise Refuted("ln bracket domain")
    t = (x - 1) / (x + 1)
    if not abs(t) < 1:
        raise Refuted("ln bracket |t| >= 1")
    total = Fraction(0)
    for j in range(terms):
        total += t ** (2 * j + 1) / (2 * j + 1)
    total *= 2
    tail = 2 * abs(t) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return total - tail, total + tail


def lambda_bracket(u):
    """Certified bracket for Lambda_u = -ln(2 sqrt(2^-u (1 - 2^-u)))."""
    eps = Fraction(1, 2 ** u)
    r = 4 * eps * (1 - eps)  # Lambda_u = -ln(r)/2
    lo, hi = ln_bracket(r)
    return -hi / 2, -lo / 2


def frontier(tv, u):
    """(k, certified upper bracket, U bracket) with k U < Lambda_u < (k+1) U."""
    ulo, uhi = ln_bracket(1 / (1 - tv))
    llo, lhi = lambda_bracket(u)
    k = 0
    while (k + 1) * uhi < llo:
        k += 1
    upper = lhi < (k + 1) * ulo
    return k, upper, (ulo, uhi)


# ---------------------------------------------------------------------------
# AUD-A: the pair at L = 400
# ---------------------------------------------------------------------------


def audited_v_block():
    """The 398-mer carried by the audited r2-mass verifier, parsed from it."""
    import re
    from pathlib import Path
    source = (Path(__file__).resolve().parent / "verify_506_r2_mass.py").read_text()
    match = re.search(r"V_BLOCK\s*=\s*\((.*?)\)\n", source, re.S)
    if not match:
        raise Refuted("V_BLOCK not found in the audited verifier")
    return "".join(re.findall(r'"([ACGT]+)"', match.group(1)))


def block_pair():
    want(V_BLOCK == audited_v_block(), "A: v is the audited r2-mass datum")
    s_word = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    t_word = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
    h = len(s_word)
    want(h == 1200 and h == 3 * L, "A: h = 3L")
    want(len(V_BLOCK) == L - 2, "A: |v| = L-2")
    ps, pt = cyclic_counts(s_word, L - 1), cyclic_counts(t_word, L - 1)
    want(ps == pt, "A: (L-1) profiles equal")
    want(len(ps) == h, "A: (L-1) support size h")
    want(all(c == 1 for c in ps.values()), "A: every (L-1)-mer once")
    ms, mt = cyclic_counts(s_word, L), cyclic_counts(t_word, L)
    want(len(ms) == h and len(mt) == h, "A: h distinct L-windows each")
    want(all(c == 1 for c in ms.values()), "A: S windows uniform")
    want(all(c == 1 for c in mt.values()), "A: T windows uniform")
    for k in range(1, L):
        want(cyclic_counts(s_word, k) == cyclic_counts(t_word, k),
             "A: k-mer profiles equal k=%d" % k)
    difference = set(ms) ^ set(mt)
    want(len(difference) == 6, "A: six differing windows")
    s_only = [w for w in difference if w in ms]
    t_only = [w for w in difference if w in mt]
    want(len(s_only) == 3 and len(t_only) == 3, "A: three plus and three minus")
    want(all(w[1:L - 1] == V_BLOCK for w in difference), "A: differing windows have middle v")
    want(sorted(w[0] + w[-1] for w in s_only) == ["AA", "CG", "TC"], "A: S-only endpoints")
    want(sorted(w[0] + w[-1] for w in t_only) == ["AG", "CC", "TA"], "A: T-only endpoints")
    _, matrix = endpoint_matrix(frozenset(ms), frozenset(mt))
    want(len(matrix) == 6, "A: six nonzero R entries")
    want(all(abs(v) == Fraction(196, 225) for v in matrix.values()), "A: R entries +-196/225")
    norm = sum(abs(v) for v in matrix.values())
    want(norm == Fraction(392, 75), "A: ||R||_1 = 392/75")
    want(norm / (2 * h) == Fraction(49, 22500), "A: TV = 49/22500")
    want(Fraction(49, 22500) == Fraction(196, 225 * L), "A: TV = 196/(225L)")
    dmin_s, groups_s, hist_s = threshold_components(s_word)
    dmin_t, groups_t, hist_t = threshold_components(t_word)
    want(TAU == 127, "A: tau = 127")
    want(dmin_s == 2 and dmin_t == 2, "A: dmin = 2 for S and T")
    aligned = [sorted([i + j * L for j in range(3)]) for i in range(L)]
    want(groups_s == aligned and groups_t == aligned, "A: 400 aligned triangles")
    want(all(len(g) == 3 for g in groups_s + groups_t), "A: every component a triangle")
    want(set(hist_s) == {2} and set(hist_t) == {2}, "A: all intra-triangle edges at distance 2")
    want(sum(hist_s.values()) == 1200 and sum(hist_t.values()) == 1200,
         "A: three edges per triangle")
    want(6 * L <= 5 * h, "A: h >= 6L/5")
    want(is_primitive(s_word) and is_primitive(t_word), "A: S, T primitive")


# ---------------------------------------------------------------------------
# AUD-B: the ladder V_c and its membership
# ---------------------------------------------------------------------------


def block_ladder():
    k_value = (L * 3307 ** 200 + 3136 ** 200 - 1) // 3136 ** 200
    want(k_value == 16356417, "B: K(400) = 16356417")
    for c in (2, 3, 4):
        word = family(c)
        h = len(word)
        want(h == L * c, "B: h = 400c at c=%d" % c)
        want(6 * L <= 5 * h, "B: h >= 6L/5 at c=%d" % c)
        want(h * h * 3136 ** L < L * L * 3307 ** L, "B: h < K at c=%d" % c)
        want(h < k_value, "B: h < K exact at c=%d" % c)
        want(is_primitive(word), "B: primitive at c=%d" % c)
        profile1 = cyclic_counts(word, L - 1)
        want(all(x == 1 for x in profile1.values()), "B: (L-1)-mers once at c=%d" % c)
        want(len(profile1) == h, "B: (L-1) support h at c=%d" % c)
        want(len(cyclic_counts(word, L)) == h, "B: h distinct L-windows at c=%d" % c)
        profile2 = cyclic_counts(word, L - 2)
        repeated = sorted(x for x in profile2.values() if x > 1)
        want(repeated == [c], "B: one repeated (L-2)-mer of multiplicity c at c=%d" % c)
        want([z for z, x in profile2.items() if x > 1] == [V_BLOCK],
             "B: the repeated mer is v at c=%d" % c)
        dmin, groups, hist = threshold_components(word)
        want(dmin == 2, "B: dmin = 2 at c=%d" % c)
        want(len(groups) == L, "B: 400 components at c=%d" % c)
        want(all(len(g) == c for g in groups), "B: component size c at c=%d" % c)
        want(groups == [sorted([i + j * L for j in range(c)]) for i in range(L)],
             "B: aligned c-tuples at c=%d" % c)
        want(set(hist) == {2} and sum(hist.values()) == L * c * (c - 1) // 2,
             "B: all intra-component edges at distance 2 at c=%d" % c)
        # the de Bruijn graph of the truth is a single 1-in-1-out cycle:
        # this is the singleton-fibre hypothesis (connected, unique circuit)
        successor = {}
        doubled = word + word
        for start in range(h):
            successor[doubled[start:start + L - 1]] = doubled[start + 1:start + L]
        want(cycle_lengths(successor) == [h], "B: de Bruijn graph one cycle at c=%d" % c)


# ---------------------------------------------------------------------------
# AUD-C: the Eulerian structure at the pair
# ---------------------------------------------------------------------------


def block_pair_euler():
    s_word = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    t_word = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
    blocks = blocks_of(s_word)
    special = {z: (left, right) for z, (left, right) in blocks.items() if len(left) > 1}
    want(list(special) == [V_BLOCK], "C: one special block at v")
    want(len(special[V_BLOCK][0]) == 3 and len(special[V_BLOCK][1]) == 3,
         "C: three left and three right at v")
    matchings = enumerate_circulations(s_word)
    want(len(matchings) == 6, "C: 6 matchings")
    species = Counter(tuple(cycle_lengths(m)) for m in matchings)
    want(species == Counter({(400, 400, 400): 1, (800, 400): 3, (1200,): 2}),
         "C: species [400,400,400]^1 [400,800]^3 [1200]^2")
    spectra = [matching_spectrum(m) for m in matchings]
    want(len(set(spectra)) == 6, "C: six distinct spectra")
    want(all(len(s) == 1200 for s in spectra), "C: 1200 windows each")
    symmetry = Counter(len(spectra[i] ^ spectra[j]) for i in range(6) for j in range(i + 1, 6))
    want(symmetry == Counter({4: 9, 6: 6}), "C: pairwise symmetric difference 4 x9, 6 x6")
    words = [w for w in (spell_word(m) for m in matchings) if w is not None]
    want(len(words) == 2, "C: exactly two single-cycle words")
    want({spectrum_set(w, L) for w in words} == {spectrum_set(s_word, L), spectrum_set(t_word, L)},
         "C: the two word spectra are S and T")
    rotation_classes = {tuple(sorted({w[i:] + w[:i] for i in range(len(w))})) for w in words}
    want(len(rotation_classes) == 2, "C: two rotation classes")
    word_spectra = {spectrum_set(w, L) for w in words}
    nonword_cycles = sorted(tuple(cycle_lengths(m)) for m, s in zip(matchings, spectra)
                            if s not in word_spectra)
    want(sorted(len(x) for x in nonword_cycles) == [2, 2, 2, 3],
         "C: non-word candidates have 2/2/2/3 components")
    truth1 = cyclic_counts(s_word, L - 1)
    for s in spectra:
        margin = Counter()
        for window in s:
            margin[window[:-1]] += 1
            margin[window[1:]] += 1
        want(set(margin) == set(truth1), "C: candidate margin support")
        want(all(x == 2 for x in margin.values()), "C: candidate margin counts all 2")
        want(len(margin) == 1200, "C: candidate margin size 1200")
    for k in (1, 2, 3, L // 2, L - 2, L - 1):
        truth = cyclic_counts(s_word, k)
        want(cyclic_counts(t_word, k) == truth, "C: N_k(S) = N_k(T) at k=%d" % k)
        factor = L - k + 1
        for s in spectra:
            tower = Counter()
            for window in s:
                for start in range(factor):
                    tower[window[start:start + k]] += 1
            want(all(x % factor == 0 for x in tower.values()),
                 "C: tower divisibility at k=%d" % k)
            quotient = {z: x // factor for z, x in tower.items()}
            want(quotient == truth, "C: tower at k=%d" % k)


# ---------------------------------------------------------------------------
# AUD-D: the ladder's Eulerian counts
# ---------------------------------------------------------------------------


def block_ladder_euler():
    s_word = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    t_word = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
    expected = {2: (2, 1), 3: (6, 2), 4: (24, 6)}
    for c, (n_match, n_word) in expected.items():
        word = family(c)
        matchings = enumerate_circulations(word)
        want(len(matchings) == n_match, "D: c! matchings at c=%d" % c)
        want(len({matching_spectrum(m) for m in matchings}) == n_match,
             "D: distinct spectra at c=%d" % c)
        words = [w for w in (spell_word(m) for m in matchings) if w is not None]
        want(len(words) == n_word, "D: (c-1)! words at c=%d" % c)
        classes = {tuple(sorted({w[i:] + w[:i] for i in range(len(w))})) for w in words}
        want(len(classes) == n_word, "D: distinct rotation classes at c=%d" % c)
        if c == 2:
            want(any(spectrum_set(w, L) == spectrum_set(word, L) for w in words),
                 "D: V_2 is its own word")
        if c == 3:
            want({spectrum_set(w, L) for w in words} == {spectrum_set(s_word, L), spectrum_set(t_word, L)},
                 "D: V_3 words are S and T")
        if c == 4:
            want(len({spectrum_set(w, L) for w in words}) == 6, "D: six V_4 word spectra")


# ---------------------------------------------------------------------------
# AUD-E: weight incompatibility
# ---------------------------------------------------------------------------


def block_weights():
    tolerance = Fraction(1, 8 * 1200 * 1200)
    want(Fraction(1, 1200) > 2 * tolerance, "E: pair gap above twice the tolerance at Bcap=h")
    want(Fraction(1, 1200) == 4800 * 2 * tolerance, "E: exact factor 4800")
    want(2 * tolerance == Fraction(1, 5760000), "E: 2 tol = 1/5760000")
    for bcap in (1200, 10 ** 6, 10 ** 15):
        want(Fraction(1, 1200) > 2 * Fraction(1, 8 * 1200 * bcap),
             "E: gap above twice the tolerance at Bcap=%d" % bcap)
    for word, h in ((V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA", 1200),
                    (family(4), 1600)):
        spectra = [matching_spectrum(m) for m in enumerate_circulations(word)]
        for a, b in itertools.combinations(spectra, 2):
            want(a != b, "E: distinct supports")
            want(Fraction(1, h) > 2 * Fraction(1, 8 * h * h),
                 "E: h-gap above twice the tolerance at Bcap=h")


# ---------------------------------------------------------------------------
# AUD-F: the TV values of the V_4 truths and the V_3 pair
# ---------------------------------------------------------------------------


def block_tv_ladder():
    pair_word = family(3)
    pair_matchings = [m for m in enumerate_circulations(pair_word)
                      if len(cycle_lengths(m)) == 1]
    want(len(pair_matchings) == 2, "F: two words at V_3")
    n_diff, norm, tv = variation(pair_matchings[0], pair_matchings[1])
    want((n_diff, norm, tv) == (6, Fraction(392, 75), Fraction(49, 22500)),
         "F: V_3 pair TV = 49/22500")

    v4_matchings = [m for m in enumerate_circulations(family(4))
                    if len(cycle_lengths(m)) == 1]
    want(len(v4_matchings) == 6, "F: six words at V_4")
    values = Counter()
    norms = Counter()
    for a, b in itertools.combinations(v4_matchings, 2):
        n_diff, norm, tv = variation(a, b)
        values[tv] += 1
        norms[norm] += 1
    want(values == Counter({Fraction(49, 30000): 12, Fraction(49, 22500): 3}),
         "F: V_4 TV multiset {49/30000 x12, 49/22500 x3}")
    want(norms == Counter({Fraction(392, 75): 12, Fraction(1568, 225): 3}),
         "F: ||R||_1 multiset {392/75 x12, 1568/225 x3}")
    want(min(values) == Fraction(49, 30000), "F: min TV = 49/30000")
    want(Fraction(49, 30000) == Fraction(196, 300 * L), "F: min TV = 196/(300L)")


# ---------------------------------------------------------------------------
# AUD-G: brute-force validation of the TV identity at a small instance
# ---------------------------------------------------------------------------


def q_law(word, read):
    h = len(word)
    total = Fraction(0)
    for start in range(h):
        term = Fraction(1)
        for j, ch in enumerate(read):
            term *= Fraction(19, 20) if word[(start + j) % h] == ch else Fraction(1, 60)
        total += term
    return total / h


def block_brute_force():
    ell = 5
    v = "AAA"
    connectors = ("CC", "GG", "TT")
    word = "".join(v + c for c in connectors)
    letters = "ACGT"
    reads = ["".join(t) for t in itertools.product(letters, repeat=ell)]

    def small_counts(w, k):
        return Counter((w + w)[i:i + k] for i in range(len(w)))

    profile = small_counts(word, ell - 1)
    want(all(x == 1 for x in profile.values()), "G: small instance (L-1)-mers once")
    repeated = sorted(z for z, x in small_counts(word, ell - 2).items() if x > 1)
    want(repeated == [v], "G: small instance one repeated (L-2)-mer")
    blocks = {}
    for x in profile:
        blocks.setdefault(x[1:], [[], []])[0].append(x)
    for y in profile:
        blocks.setdefault(y[:-1], [[], []])[1].append(y)
    special = sorted(z for z, (left, _) in blocks.items() if len(left) > 1)
    want(special == [v], "G: one special block")
    fixed = {}
    for z, (left, right) in blocks.items():
        if len(left) == 1:
            forced = right[0]
            fixed[left[0]] = forced
    words = []
    for order in itertools.permutations(blocks[v][1]):
        matching = dict(fixed)
        for x, y in zip(blocks[v][0], order):
            matching[x] = y
        spelled = spell_circular(matching, ell)
        if spelled is not None:
            words.append(spelled)
    want(len(words) == 2, "G: small instance two words")
    a, b = words
    h = len(a)
    want(len(a) == len(b) == len(word), "G: small words same length")
    brute = sum(abs(q_law(a, r) - q_law(b, r)) for r in reads) / 2
    _, matrix = endpoint_matrix(frozenset(small_counts(a, ell)), frozenset(small_counts(b, ell)))
    structural = sum(abs(x) for x in matrix.values()) / (2 * h)
    want(brute == structural, "G: brute-force TV equals ||R||_1/(2h)")
    want(brute == Fraction(196, 1125), "G: brute-force TV = 196/1125")
    p_v = {}
    for middle in {"".join(t) for t in itertools.product(letters, repeat=ell - 2)}:
        term = Fraction(1)
        for j, ch in enumerate(middle):
            term *= Fraction(19, 20) if ch == v[j] else Fraction(1, 60)
        p_v[middle] = term
    want(sum(p_v.values()) == 1, "G: P_v is a probability law")
    for r in reads:
        rhs = matrix.get((r[0], r[-1]), Fraction(0)) * p_v[r[1:ell - 1]] / h
        want(q_law(a, r) - q_law(b, r) == rhs, "G: pointwise mixture identity")


# ---------------------------------------------------------------------------
# AUD-H: the exact frontier brackets
# ---------------------------------------------------------------------------


def block_frontier():
    lam = {u: lambda_bracket(u) for u in (3, 4, 5)}
    # decimal sanity pins, one-sided and exact
    want(Fraction(413339, 10 ** 6) < lam[3][0] and lam[3][1] < Fraction(413340, 10 ** 6),
         "H: 0.413339 < Lambda_3 < 0.413340")
    want(Fraction(725416, 10 ** 6) < lam[4][0] and lam[4][1] < Fraction(725417, 10 ** 6),
         "H: 0.725416 < Lambda_4 < 0.725417")
    want(Fraction(1055595, 10 ** 6) < lam[5][0] and lam[5][1] < Fraction(1055596, 10 ** 6),
         "H: 1.055595 < Lambda_5 < 1.055596")
    # an independent decomposition of the same constants must overlap
    ln2 = ln_bracket(2)
    ln87 = ln_bracket(Fraction(8, 7))
    ln43 = ln_bracket(Fraction(4, 3))
    ln54 = ln_bracket(Fraction(5, 4))
    ln3231 = ln_bracket(Fraction(32, 31))
    alt3 = ((ln2[0] + ln87[0]) / 2, (ln2[1] + ln87[1]) / 2)
    alt4 = (3 * ln2[0] - ((2 * ln2[1] - ln43[0]) + (2 * ln2[1] + ln54[1])) / 2,
            3 * ln2[1] - ((2 * ln2[0] - ln43[1]) + (2 * ln2[0] + ln54[0])) / 2)
    alt5 = (4 * ln2[0] - (5 * ln2[1] - ln3231[0]) / 2,
            4 * ln2[1] - (5 * ln2[0] - ln3231[1]) / 2)
    for u, alt in ((3, alt3), (4, alt4), (5, alt5)):
        want(alt[0] <= lam[u][1] and lam[u][0] <= alt[1],
             "H: independent decomposition overlaps u=%d" % u)
    for u in (3, 4, 5):
        want(lam[u][0] <= lam[u][1], "H: Lambda bracket ordered u=%d" % u)
    for tv, expected in ((Fraction(49, 22500), {3: 190, 4: 333, 5: 485}),
                         (Fraction(49, 30000), {3: 253, 4: 444, 5: 646})):
        want(tv * tv / 2 <= ln_bracket(1 / (1 - tv))[0], "H: TV^2/2 <= U at TV=%s" % tv)
        for u in (3, 4, 5):
            k, upper, _ = frontier(tv, u)
            want(k == expected[u] - 1, "H: k = frontier-1 at TV=%s u=%d" % (tv, u))
            want(upper, "H: (k+1)U > Lambda at TV=%s u=%d" % (tv, u))
    want(253 > 190 and 444 > 333 and 646 > 485, "H: V_4 frontier strictly larger")


# ---------------------------------------------------------------------------
# AUD-I: the note's displayed numerical pins
# ---------------------------------------------------------------------------


def block_note_pins():
    from pathlib import Path
    note = (Path(__file__).resolve().parent / "x10-o2-sup-506.md").read_text()
    for pin in ("16356417", "49/22500", "392/75", "196/225", "1/5760000", "4800",
                "49/30000", "253", "444", "646", "190/333/485", "7.30", "7.31",
                "1.13 x 10^11", "8528"):
        want(pin in note, "I: note contains " + pin)


# ---------------------------------------------------------------------------
# AUD-S (--slow): exhaustive Eulerian block theorem on small words
# ---------------------------------------------------------------------------


def block_exhaustive():
    cases = 0
    for alphabet, max_h in (("AC", 10), ("ACG", 7), ("ACGT", 6)):
        for h in range(4, max_h + 1):
            for letters in itertools.product(alphabet, repeat=h):
                word = "".join(letters)
                if not is_primitive(word):
                    continue
                for ell in (3, 4, 5):
                    if ell > h:
                        continue
                    profile = cyclic_counts(word, ell - 1)
                    if not all(x == 1 for x in profile.values()):
                        continue
                    cases += 1
                    blocks = blocks_of(word, ell)
                    product = 1
                    for z, (left, right) in blocks.items():
                        want(len(left) == len(right), "S: balanced block")
                        for j in range(2, len(left) + 1):
                            product *= j
                    matchings = enumerate_circulations(word, ell)
                    want(len(matchings) == product, "S: prod c_z! matchings")
                    spectra = [matching_spectrum(m) for m in matchings]
                    want(len(set(spectra)) == product, "S: spectra distinct")
                    want(all(len(s) == h for s in spectra), "S: h windows")
                    words = [w for w in (spell_circular(m, ell) for m in matchings)
                             if w is not None]
                    repeated = sorted(x for x in cyclic_counts(word, ell - 2).values() if x > 1)
                    if len(repeated) == 1:
                        c = repeated[0]
                        factorial = 1
                        for j in range(2, c):
                            factorial *= j
                        want(len(words) == factorial, "S: (c-1)! words")
                    want(len({tuple(sorted({w[i:] + w[:i] for i in range(len(w))}))
                              for w in words}) == len(set(words)), "S: rotation classes")
    want(cases > 100, "S: enough exhaustive cases")


# ---------------------------------------------------------------------------
# AUD-J: real semantic mutations
# ---------------------------------------------------------------------------


def block_mutations():
    s_word = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    t_word = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"

    def mutate(word, position):
        replacement = "A" if word[position] != "A" else "C"
        return word[:position] + replacement + word[position + 1:]

    def bad_connector():
        want(cyclic_counts(s_word, L - 1) == cyclic_counts(t_word[:-2] + "CC", L - 1),
             "J: changed connector keeps the profile")

    def v_in_one():
        want(cyclic_counts(s_word, L - 1) == cyclic_counts(mutate(t_word, 100), L - 1),
             "J: changed v in one word keeps the profile")

    def common_v():
        mutated = mutate(V_BLOCK, 50)
        a = mutated + "AC" + mutated + "GT" + mutated + "CA"
        b = mutated + "GT" + mutated + "AC" + mutated + "CA"
        want(cyclic_counts(a, L - 1) == cyclic_counts(b, L - 1),
             "J: common change of v breaks the profile")

    def wrong_tv():
        pair_word = family(3)
        pair = [m for m in enumerate_circulations(pair_word) if len(cycle_lengths(m)) == 1]
        _, norm, _ = variation(pair[0], pair[1])
        want(norm == Fraction(392, 76), "J: wrong ||R||_1 accepted")

    def wrong_multiset():
        v4 = [m for m in enumerate_circulations(family(4)) if len(cycle_lengths(m)) == 1]
        values = Counter(variation(a, b)[2] for a, b in itertools.combinations(v4, 2))
        want(values == Counter({Fraction(49, 30000): 11, Fraction(49, 22500): 4}),
             "J: wrong TV multiset accepted")

    def wrong_frontier():
        k, _, _ = frontier(Fraction(49, 30000), 3)
        want(k == 253, "J: off-by-one frontier accepted")

    def wrong_threshold():
        _, groups, _ = threshold_components(s_word)
        want(len(groups) == 401, "J: wrong component count accepted")

    expect_refuted(bad_connector, "one connector letter changed")
    expect_refuted(v_in_one, "v changed in one word")
    common_v()  # control: a common change must keep the equality
    expect_refuted(wrong_tv, "wrong ||R||_1")
    expect_refuted(wrong_multiset, "wrong TV multiset")
    expect_refuted(wrong_frontier, "wrong frontier")
    expect_refuted(wrong_threshold, "wrong component count")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------


def main():
    blocks = [block_pair, block_ladder, block_pair_euler, block_ladder_euler,
              block_weights, block_tv_ladder, block_brute_force, block_frontier,
              block_note_pins, block_mutations]
    if "--slow" in sys.argv[1:]:
        blocks.append(block_exhaustive)
    try:
        for block in blocks:
            block()
    except Refuted as failure:
        print("FAIL: %s" % failure)
        return 1
    print("OK: %d exact audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
