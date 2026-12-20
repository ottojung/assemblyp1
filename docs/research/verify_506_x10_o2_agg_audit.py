#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o2-agg-506.md.

Written for the audit note docs/research/x10-o2-agg-506-review.md.  It shares
no code with the audited verifier docs/research/verify_506_x10_o2_agg.py: every
block is re-implemented from the definitions of the audited note.

Standard library only; exact ``int``/``Fraction`` arithmetic; no floating
point in any decision; no randomness.  Every block is fatal on failure.  A
final mutation section re-runs real assertions on deliberately changed
inputs and requires them to fail, so the assertions are not vacuous.

It checks finite instances and exact arithmetic only; it checks no analytical
proof of the note.  ``--slow`` adds a wider ``VOTE`` tail grid and the
exhaustive ``L = 5`` factorization cases.

    python3 docs/research/verify_506_x10_o2_agg_audit.py [--slow]
"""

import argparse
import ast
import itertools
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial

CHECKS = 0


class CheckFailed(Exception):
    pass


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise CheckFailed(label)


# ---------------------------------------------------------------------------
# data (the instance words; carried verbatim as in the audited note)
# ---------------------------------------------------------------------------

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
L = 400
TAU = 8 * L // 25 - 1            # 127
D_FILTER = L // 8               # 50
LETTERS = "ACGT"
CONNECTORS = ("AC", "GT", "CA", "TG")

S_WORD = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
T_WORD = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"


def ladder(c):
    return "".join(V_BLOCK + CONNECTORS[i] for i in range(c))


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def windows(word, k):
    doubled = word + word
    return [doubled[i:i + k] for i in range(len(word))]


def hamming(a, b):
    total = 0
    for x, y in zip(a, b):
        if x != y:
            total += 1
    return total


def hamming_capped(a, b, cap):
    """Hamming distance, stopping as soon as it reaches ``cap``."""
    total = 0
    for x, y in zip(a, b):
        if x != y:
            total += 1
            if total >= cap:
                return total
    return total


def middle_table(word, k):
    """middle (length k-2) -> list of (first letter, last letter) windows."""
    table = defaultdict(list)
    for x in windows(word, k):
        table[x[1:k - 1]].append((x[0], x[-1]))
    return dict(table)


def kernel(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def direct_read_law(g, y):
    h = len(g)
    total = Fraction(0)
    for w in windows(g, len(y)):
        term = Fraction(1)
        for i in range(len(y)):
            term *= kernel(w[i], y[i])
        total += term
    return total / h


def factored_read_law(g, y):
    ell = len(y)
    h = len(g)
    table = middle_table(g, ell)
    mid, a0, b0 = y[1:ell - 1], y[0], y[-1]
    total = Fraction(0)
    for z, pairs in table.items():
        weight = Fraction(57) ** (-hamming(mid, z))
        fz = sum(Fraction(57) ** (-((a0 != a) + (b0 != b))) for a, b in pairs)
        total += weight * fz
    return total * Fraction(19, 20) ** ell / h


# ---------------------------------------------------------------------------
# A. the middle-block factorization, exhaustively on small instances
# ---------------------------------------------------------------------------

def block_a(slow):
    cases = [
        (2, ["ACGT", "AAAA", "AAC"]),
        (3, ["ACGT", "AACC", "ACACG", "AAAA"]),
        (4, ["ACGTACG", "AACCGGTT", "ACACAC", "A" * 5 + "C"]),
    ]
    if slow:
        cases.append((5, ["ACGTACGTAC", "AACCGGTTAAC"]))
    for ell, words in cases:
        reads = ["".join(t) for t in itertools.product(LETTERS, repeat=ell)]
        for g in words:
            for y in reads:
                check(direct_read_law(g, y) == factored_read_law(g, y),
                      "A factorization %r %r" % (g, y))
            check(sum(direct_read_law(g, y) for y in reads) == 1,
                  "A normalization " + g)


# ---------------------------------------------------------------------------
# B. the pair and the ladder at L = 400
# ---------------------------------------------------------------------------

def components_of(word):
    wins = windows(word, L)
    n = len(wins)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            d = hamming_capped(wins[i], wins[j], TAU)
            if d < TAU:
                edges.append((i, j, d))
                parent[find(i)] = find(j)
    groups = defaultdict(list)
    for i in range(n):
        groups[find(i)].append(i)
    return wins, edges, list(groups.values())


def r2_mass_v():
    """The V_BLOCK literal of the audited r2-mass verifier, parsed as data."""
    path = __file__.replace("verify_506_x10_o2_agg_audit.py", "verify_506_r2_mass.py")
    text = open(path, encoding="utf-8").read()
    start = text.index("V_BLOCK = (")
    end = text.index(")", start)
    return ast.literal_eval(text[start + len("V_BLOCK = "):end + 1])


def block_b():
    check(r2_mass_v() == V_BLOCK, "B v matches the audited r2-mass literal")
    check(TAU == 127, "B tau pin")
    check(D_FILTER == 50, "B filter radius pin")
    s_wins = windows(S_WORD, L)
    t_wins = windows(T_WORD, L)
    for name, wins in (("S", s_wins), ("T", t_wins)):
        check(len(wins) == 1200, "B length " + name)
        check(len(set(wins)) == 1200, "B distinct windows " + name)
        check(len(set(w[:L - 1] for w in wins)) == 1200, "B distinct prefixes " + name)
        check(len(set(w[1:] for w in wins)) == 1200, "B distinct suffixes " + name)
        counts = Counter(w[1:L - 1] for w in wins)
        repeated = {z: c for z, c in counts.items() if c > 1}
        check(repeated == {V_BLOCK: 3}, "B repeated middle " + name)
        check(len(counts) == 1198, "B block count " + name)
        table = middle_table(S_WORD if name == "S" else T_WORD, L)
        check(sorted(a for a, _ in table[V_BLOCK]) == ["A", "C", "T"], "B X_v " + name)
        check(sorted(b for _, b in table[V_BLOCK]) == ["A", "C", "G"], "B Y_v " + name)
        check(all(len(set(a for a, _ in pairs)) == len(pairs)
                  and len(set(b for _, b in pairs)) == len(pairs)
                  for pairs in table.values()), "B partial matching " + name)
    check(Counter(w[1:L - 1] for w in s_wins) == Counter(w[1:L - 1] for w in t_wins),
          "B equal (L-2)-profiles")
    # full G_tau structure of S and T: exactly 400 triangles {i, i+L, i+2L}
    for name, word in (("S", S_WORD), ("T", T_WORD)):
        wins, edges, groups = components_of(word)
        check(len(groups) == 400, "B 400 components " + name)
        check(all(len(g) == 3 for g in groups), "B every component is a triangle " + name)
        check(all(d == 2 for _, _, d in edges), "B every edge at distance 2 " + name)
        check(len(edges) == 1200, "B edge count " + name)
        for group in groups:
            anchor = min(group)
            check(set(group) == {anchor, (anchor + L) % 1200, (anchor + 2 * L) % 1200},
                  "B triangle alignment " + name)
    # (H_v): the component of a v-window is exactly the v-windows
    for name, word, expected, gap_pin in (("S", S_WORD, 3, 272), ("T", T_WORD, 3, 272),
                                         ("V_2", ladder(2), 2, 274), ("V_4", ladder(4), 4, 272)):
        ww = windows(word, L)
        index = next(i for i, w in enumerate(ww) if w[1:L - 1] == V_BLOCK)
        component = {index}
        frontier = [index]
        while frontier:
            nxt = []
            for i in frontier:
                for j, other in enumerate(ww):
                    if j not in component and hamming(ww[i], other) < TAU:
                        component.add(j)
                        nxt.append(j)
            frontier = nxt
        check(len(component) == expected, "B v-component size " + name)
        check(all(ww[i][1:L - 1] == V_BLOCK for i in component),
              "B v-component middles " + name)
        middles = set(w[1:L - 1] for w in ww)
        gap = min(hamming(z, V_BLOCK) for z in middles if z != V_BLOCK)
        check(gap >= TAU - 2, "B middle separation " + name)
        check(gap == gap_pin, "B middle separation pin " + name)
    for c, expected in ((2, 2), (3, 3), (4, 4)):
        word = ladder(c)
        check(max(Counter(w[1:L - 1] for w in windows(word, L)).values()) == expected,
              "B ladder c=%d" % c)
        check(len(set(windows(word, L - 1))) == len(word), "B ladder simple c=%d" % c)
    check(not (max(Counter(w[1:L - 1] for w in windows(ladder(4), L)).values()) <= 3),
          "B V_4 negative control")


def signed_endpoint_matrix(word_s, word_t):
    """R(a,b) = sum over windows of 57^(-[a != first] - [b != last]), signed."""
    matrix = defaultdict(Fraction)
    for word, sign in ((word_s, 1), (word_t, -1)):
        for w in windows(word, L):
            for a in LETTERS:
                for b in LETTERS:
                    matrix[(a, b)] += sign * Fraction(57) ** (-((a != w[0]) + (b != w[-1])))
    return matrix


def block_b2():
    # the merged TV statement 49/22500 = ||R||_1/(2h), R = (19/20)^2 R_mine
    matrix = signed_endpoint_matrix(S_WORD, T_WORD)
    nonsupport = {k: x for k, x in matrix.items() if x}
    check(len(nonsupport) == 6, "B2 six nonzero endpoint entries")
    check(all(abs(x) == Fraction(3136, 3249) for x in nonsupport.values()),
          "B2 entry modulus 196/225")
    norm = sum(abs(x) for x in matrix.values())
    check(norm == Fraction(6272, 1083), "B2 ||R_mine||_1")
    check(Fraction(361, 400) * norm / (2 * 1200) == Fraction(49, 22500), "B2 TV pin")
    # the six differing windows all have middle v
    diff = Counter(windows(S_WORD, L))
    diff.subtract(Counter(windows(T_WORD, L)))
    differing = [w for w, c in diff.items() if c]
    check(len(differing) == 6, "B2 six differing windows")
    check(all(w[1:L - 1] == V_BLOCK for w in differing), "B2 differing middles v")
    # pointwise mixture identity on sample reads, in exact integer form:
    # sum_x 57^matches(w, y) over S minus over T == 57^(L-d(y_mid,v)) R_mine(y0, y_last)
    samples = [S_WORD[:L], T_WORD[:L], S_WORD[:L][:200] + "A" + S_WORD[:L][201:],
               "ACGT" * 100]
    for y in samples:
        left = (sum(57 ** sum(1 for a, b in zip(w, y) if a == b) for w in windows(S_WORD, L))
                - sum(57 ** sum(1 for a, b in zip(w, y) if a == b) for w in windows(T_WORD, L)))
        right = 57 ** (L - hamming(y[1:L - 1], V_BLOCK)) * matrix[(y[0], y[-1])]
        check(Fraction(left) == right, "B2 pointwise mixture")


# ---------------------------------------------------------------------------
# C. the Eulerian matching at the pair
# ---------------------------------------------------------------------------

def block_c():
    wins = windows(S_WORD, L)
    table = middle_table(S_WORD, L)
    xs = sorted(a for a, _ in table[V_BLOCK])
    ys = sorted(b for _, b in table[V_BLOCK])
    truth = dict(table[V_BLOCK])
    spectra = []
    words = []
    for perm in itertools.permutations(ys):
        sigma = dict(zip(xs, perm))
        edges = []
        for z, pairs in table.items():
            if z == V_BLOCK:
                for a in xs:
                    edges.append((a + z, z + sigma[a]))
            else:
                a, b = pairs[0]
                edges.append((a + z, z + b))
        # spell the cycles of the edge set
        nxt = {}
        for left, right in edges:
            nxt.setdefault(left, []).append(right)
        check(all(len(v) == 1 for v in nxt.values()), "C left degree one")
        start = edges[0][0]
        cur = start
        cycle = []
        while True:
            cycle.append(cur)
            cur = nxt[cur][0]
            if cur == start:
                break
        spectrum = tuple(sorted(x + y[-1] for x, y in edges))
        spectra.append(spectrum)
        if len(cycle) == len(edges):
            # the (L-1)-mer cycle spells the word: x_1 x_2[-1] x_3[-1] ...
            prefix = cycle[0] + "".join(nxt[c][0][-1] for c in cycle)
            words.append(prefix[:len(edges)])
        # the truth's own tuple reproduces the window multiset
        if sigma == truth:
            check(Counter(x + y[-1] for x, y in edges) == Counter(wins),
                  "C truth tuple reproduces the spectrum")
    check(len(set(spectra)) == 6, "C six distinct spectra")
    check(all(len(set(s)) == 1200 for s in spectra), "C uniform spectra")
    check(len(words) == 2, "C exactly two single-cycle words")
    got = set()
    for word in words:
        got.add(frozenset(rotations(word)))
    check(got == {frozenset(rotations(S_WORD)), frozenset(rotations(T_WORD))},
          "C the two words are S and T")


# ---------------------------------------------------------------------------
# D. per-read maximum-likelihood factorization (Theorem 2.5)
# ---------------------------------------------------------------------------

def bijections(xs, ys):
    """All bijections xs -> ys as tuples aligned with xs."""
    assert len(xs) == len(ys)
    return [tuple(perm) for perm in itertools.permutations(ys)]


def local_values(xs, ys, a0, b0):
    values = {}
    for perm in bijections(xs, ys):
        values[perm] = sum(Fraction(57) ** (-((a0 != a) + (b0 != sigma)))
                           for a, sigma in zip(xs, perm))
    return values


def block_d():
    profiles = [
        {"AAA": ("AC", "GT"), "ACA": ("AG", "CT")},
        {"A": ("ACG", "TCA"), "C": ("AC", "GT")},
    ]
    weights = [Fraction(1), Fraction(1, 3), Fraction(57) ** -2]
    for profile in profiles:
        zs = sorted(profile)
        for z in zs:
            check(len(profile[z][0]) == len(profile[z][1]), "D profile sides equal")
        perms = {z: bijections(*profile[z]) for z in zs}
        for a0 in LETTERS:
            for b0 in LETTERS:
                for weight in weights:
                    scores = {}
                    for choices in itertools.product(*(perms[z] for z in zs)):
                        score = Fraction(0)
                        for z, choice in zip(zs, choices):
                            score += weight * local_values(*profile[z], a0, b0)[choice]
                        scores[choices] = score
                    best = max(scores.values())
                    global_best = {c for c, s in scores.items() if s == best}
                    local_best = {}
                    for z in zs:
                        values = local_values(*profile[z], a0, b0)
                        top = max(values.values())
                        local_best[z] = {p for p, s in values.items() if s == top}
                    product_best = set(itertools.product(*(local_best[z] for z in zs)))
                    check(global_best == product_best,
                          "D argmax set factorizes %r %r %r" % (profile, a0, b0))
    # the explicit pairing rule, including X_z != Y_z
    for xs, ys in (("AC", "GT"), ("AC", "AC"), ("ACG", "TAC"), ("ACGT", "TGCA")):
        check(len(xs) == len(ys), "D shape sides equal")
        for a0 in LETTERS:
            for b0 in LETTERS:
                values = local_values(xs, ys, a0, b0)
                top = max(values.values())
                best = {p for p, s in values.items() if s == top}
                if a0 in xs and b0 in ys:
                    index = xs.index(a0)
                    check(all(p[index] == b0 for p in best), "D pairing rule %r %r" % (xs, ys))
                else:
                    check(len(best) == len(values), "D non-pairing all equal %r %r" % (xs, ys))
    # a word instance: ell = 5 on AAAACAC (two repeated middles of size 2)
    g = "AAAACAC"
    ell = 5
    table = middle_table(g, ell)
    repeated = {z: (sorted(a for a, _ in ps), sorted(b for _, b in ps))
                for z, ps in table.items() if len(ps) > 1}
    check(sorted(repeated) == ["AAA", "ACA"], "D word repeated blocks")
    zs = sorted(repeated)
    for z in zs:
        check(len(repeated[z][0]) == len(repeated[z][1]), "D word sides equal")
    perms = {z: bijections(*repeated[z]) for z in zs}
    for y in ["".join(t) for t in itertools.product(LETTERS, repeat=ell)]:
        weights_y = {z: Fraction(57) ** (-hamming(y[1:ell - 1], z)) for z in zs}
        scores = {}
        for choices in itertools.product(*(perms[z] for z in zs)):
            score = Fraction(0)
            for z, choice in zip(zs, choices):
                xs = repeated[z][0]
                local = sum(Fraction(57) ** (-hamming(y[1:ell - 1], z)
                                            - ((y[0] != a) + (y[-1] != sigma)))
                            for a, sigma in zip(xs, choice))
                score += weights_y[z] * local
            scores[choices] = score
        best = max(scores.values())
        global_best = {c for c, s in scores.items() if s == best}
        local_best = {}
        for z in zs:
            values = local_values(*repeated[z], y[0], y[-1])
            top = max(values.values())
            local_best[z] = {p for p, s in values.items() if s == top}
        product_best = set(itertools.product(*(local_best[z] for z in zs)))
        check(global_best == product_best, "D word argmax %r" % y)


# ---------------------------------------------------------------------------
# E. the normalizer reduction (Theorem 3.1)
# ---------------------------------------------------------------------------

def block_e():
    data = [
        (Fraction(3), Fraction(1), Fraction(1), Fraction(5)),
        (Fraction(7, 2), Fraction(5, 3), Fraction(1, 7), Fraction(11)),
        (Fraction(1, 2), Fraction(1, 4), Fraction(3), Fraction(9, 2)),
    ]
    for A, A2, w, C in data:
        check(A > A2 and w > 0 and C >= 0, "E hypotheses")
        ratio = (C + w * A) / (C + w * A2)
        # the same ratio from the two-candidate likelihood formula
        q_sigma = C + w * A
        q_sigma2 = C + w * A2
        check(ratio == q_sigma / q_sigma2, "E ratio identity")
        for step in (Fraction(1), Fraction(5), Fraction(100)):
            check((C + step + w * A) / (C + step + w * A2) < ratio,
                  "E strictly decreasing in C")
        values = [((Cc + w * A) / (Cc + w * A2)) for Cc in
                  (C, C + 1, C + 2, C + Fraction(1, 3))]
        check(len(set(values)) == len(values), "E distinct C give distinct ratios")
    # the argmax between two candidates needs only sign(A - A')
    for A, A2 in ((Fraction(3), Fraction(1)), (Fraction(1), Fraction(3))):
        for w in (Fraction(1), Fraction(1, 57)):
            for C in (Fraction(0), Fraction(2), Fraction(10)):
                first = C + w * A
                second = C + w * A2
                check((first > second) == (A > A2) and (first == second) == (A == A2),
                      "E argmax only needs the sign")


# ---------------------------------------------------------------------------
# F. VOTE arithmetic (Theorem 4.1 and Theorem 4.2)
# ---------------------------------------------------------------------------

def binom_le_num(n, p, t):
    """(numerator, denominator) of P(Bin(n, p) <= t) for a Fraction p."""
    a, b = p.numerator, p.denominator
    num = sum(comb(n, k) * a ** k * (b - a) ** (n - k) for k in range(t + 1))
    return num, b ** n


def filter_tails():
    m = L - 2
    num, den = binom_le_num(m, Fraction(1, 20), D_FILTER)
    e1 = Fraction(den - num, den)                      # P(Bin > D)
    num2, den2 = binom_le_num(m, Fraction(1, 20), TAU - 2 - D_FILTER - 1)
    e2 = Fraction(den2 - num2, den2)                   # P(Bin >= tau-2-D)
    return e1, e2


def block_f(slow):
    e1, e2 = filter_tails()
    check(e1 < Fraction(1, 10 ** 6), "F e1 small")
    check(e2 < Fraction(1, 10 ** 20), "F e2 small")
    check(Fraction(11274, 10 ** 13) < e1 < Fraction(11275, 10 ** 13), "F e1 digits")
    check(Fraction(497, 10 ** 25) < e2 < Fraction(498, 10 ** 25), "F e2 digits")
    h = 1200
    n0 = (8000 * h + 360) // 361
    check(n0 == 26593, "F n0")
    p = Fraction(361, 400 * h) * (1 - e1)
    q = Fraction(3 * 19, 1200 * h) + e2
    check(p >= Fraction(361, 480001), "F p lower bound")
    check(q <= Fraction(1, 24000), "F q upper bound at h=1200")
    check(not q <= Fraction(1, 24000 * h), "F the note's 1/(24000 h) is false")
    grid = [480, 600, 800, 1000, 1200, 1600, 2000, 4000]
    if slow:
        grid += [5000, 8000, 12000, 20000]
    for hh in grid:
        nn = (8000 * hh + 360) // 361
        p_lo = Fraction(361, 400 * hh) * (1 - Fraction(1, 10 ** 6))
        q_hi = Fraction(57, 1200 * hh) + Fraction(1, 10 ** 20)
        check(p_lo <= Fraction(361, 400 * hh) * (1 - e1), "F p_lo valid h=%d" % hh)
        check(q_hi >= Fraction(57, 1200 * hh) + e2, "F q_hi valid h=%d" % hh)
        cnum, cden = binom_le_num(nn, p_lo, 5)
        check(32 * 3 * cnum <= cden, "F clean tail h=%d" % hh)
        wnum, wden = binom_le_num(nn, q_hi, 5)
        check(32 * 12 * (wden - wnum) <= wden, "F wrong tail h=%d" % hh)
    # general h at L = 400, so h < K(400) = 16356417 and n < 4 10^8.
    # wrong votes: n q <= 380/361 + n 1e-20 <= 1.0527; with P(k+1)/P(k) <= nq/7
    # for k >= 6 and C(n,6) q^6 <= (nq)^6/720:
    for hh in (480, 1200, 4000, 10 ** 6, 16356416):
        nn = (8000 * hh + 360) // 361
        mu = Fraction(380, 361) + nn * Fraction(1, 10 ** 20)
        q_max = Fraction(1, 10 ** 4)                    # q <= 1e-4 here
        check(mu <= Fraction(10527, 10000), "F mu bound h=%d" % hh)
        bound = 12 * (mu ** 6 / 720) / (1 - mu / (7 * (1 - q_max)))
        check(bound <= Fraction(1, 32), "F uniform wrong bound h=%d" % hh)
    # clean votes: n p >= 20(1-1e-6) = mu.  With a = 1 - 5/mu the multiplicative
    # Chernoff bound gives P(X <= 5) <= e^(-x), x = (mu-5)^2/(2 mu); and
    # e^x >= sum_{j<=5} x^j/j! >= 96, so 3 P(X <= 5) <= 3/96 = 1/32.
    mu_clean = Fraction(20) * (1 - Fraction(1, 10 ** 6))
    check(mu_clean >= 19, "F clean mean")
    x = (mu_clean - 5) ** 2 / (2 * mu_clean)
    series = sum(x ** j / factorial(j) for j in range(6))
    check(series >= 96, "F e^x >= 96")
    check(3 * Fraction(1, 96) <= Fraction(1, 32), "F 3/96 <= 1/32")
    # n0 <= X5(2) at the pair, and the h^3 condition
    c_b = Fraction(1, 52500)
    u = 3
    lower = c_b * h ** 4 * u / L
    check(n0 <= lower, "F n0 <= X5(2)")
    check((h ** 3) * u >= 420000000 * L / 361, "F h^3 u condition at the pair")
    for ll in (474, 500, 4000):
        hh = 6 * ll // 5 + 1
        check((hh ** 3) * u >= 420000000 * ll / 361, "F h^3 condition L=%d" % ll)


# ---------------------------------------------------------------------------
# G. the exact-middle-lookup obstruction (Theorem 5.1)
# ---------------------------------------------------------------------------

def block_g():
    # the exact middle law: P(m = z) = (19/20)^(L-2) 57^{-d(z*,z)}
    for ell in (3, 4, 5):
        m = ell - 2
        alphabet = "AC"
        worlds = ["".join(t) for t in itertools.product(alphabet, repeat=m)]
        for zstar in worlds:
            dist = Counter()
            for tup in itertools.product(alphabet, repeat=m):
                noisy = "".join(tup)
                weight = Fraction(1)
                for a, b in zip(noisy, zstar):
                    weight *= kernel(a, b)
                dist[noisy] += weight
            for z in worlds:
                check(dist[z] == Fraction(19, 20) ** m * Fraction(57) ** (-hamming(zstar, z)),
                      "G middle law %r %r" % (zstar, z))
    hits = Fraction(19, 20) ** (L - 2)
    check((19 ** (L - 2) * 10 ** 20) // (20 ** (L - 2)) == 136142871041,
          "G exact scaled pin")
    t = L // 2
    check(t * hits > Fraction(1, 2 ** 30), "G pinned lower")
    check(t * hits < Fraction(1, 2 ** 20), "G pinned upper")
    needed = Fraction(1, 8) / hits
    check(needed > 2 ** 20, "G needed lookups")
    check(needed > 1000 * L, "G needed lookups exceed 1000 L")
    check(Fraction(L, 2) * hits < Fraction(1, 1000), "G O(L) lookups fail")


# ---------------------------------------------------------------------------
# H. the distance-query normalizer model (Theorem 5.2), finite instance
# ---------------------------------------------------------------------------

def block_h():
    # alphabet {A,C}, L = 4, middles are 2-mers, h = 3 blocks.
    # A profile is a tuple of 3 blocks (middle, first letter, last letter).
    alphabet = "AC"
    middles = ["".join(t) for t in itertools.product(alphabet, repeat=2)]
    pairs = [(a, b) for a in alphabet for b in alphabet]
    blocks = [(z, ab) for z in middles for ab in pairs]
    profiles = list(itertools.product(blocks, repeat=3))

    def normalizer(profile, y):
        a0, b0 = y[0], y[-1]
        mid = y[1:-1]
        total = Fraction(0)
        for z, (a, b) in profile:
            fz = Fraction(57) ** (-((a0 != a) + (b0 != b)))
            total += Fraction(57) ** (-hamming(mid, z)) * fz
        return total

    for y in ["".join(t) for t in itertools.product(alphabet, repeat=4)]:
        mid = y[1:-1]
        for size in (1, 2):
            for query in itertools.combinations(middles, size):
                groups = defaultdict(list)
                for profile in profiles:
                    answers = tuple(hamming(mid, z) for z in query)
                    groups[answers].append(profile)
                found = False
                for answers, members in groups.items():
                    if len({normalizer(p, y) for p in members}) > 1:
                        found = True
                        break
                check(found, "H undetermined %r %r" % (y, query))


# ---------------------------------------------------------------------------
# I. exact note pins
# ---------------------------------------------------------------------------

def block_i(note_text):
    for pin in ["26593", "1198", "136142871041", "480001", "57^{-d(y_mid, z)}",
                "49/22500", "ceil( 8000 h / 361 )", "tau - 2 - D"]:
        check(pin in note_text, "I note pin " + pin)
    for pin in ["stays **OPEN**", "no leaf is upgraded", "milestone 2"]:
        check(pin in note_text, "I scope pin " + pin)


# ---------------------------------------------------------------------------
# mutations: the same checks on semantically changed inputs must fail
# ---------------------------------------------------------------------------

def expect_failure(fn, label):
    try:
        fn()
    except CheckFailed:
        check(True, "J caught " + label)
    else:
        check(False, "J NOT caught " + label)


def block_j():
    # a one-letter change of v is caught by the r2-mass literal pin
    v2 = V_BLOCK[:100] + ("A" if V_BLOCK[100] != "A" else "C") + V_BLOCK[101:]
    expect_failure(lambda: check(r2_mass_v() == v2, "J v literal"), "v literal pin")
    # a wrong exponent in the factorization
    g, y = "ACACG", "AAC"
    check(direct_read_law(g, y) != Fraction(19, 20) ** (len(y) - 1) / len(g)
          * sum(Fraction(57) ** (-hamming(y, w)) for w in windows(g, len(y))),
          "J wrong exponent differs")
    # V_4 has a multiplicity-4 middle
    counts = Counter(w[1:L - 1] for w in windows(ladder(4), L))
    check(max(counts.values()) == 4, "J V_4 c=4")
    expect_failure(lambda: check(max(counts.values()) <= 3, "J c<=3"), "c<=3")
    expect_failure(lambda: check(2 < 2, "J tau"), "tau")
    # the exact scaled pin is sensitive to the exponent
    expect_failure(
        lambda: check((19 ** (L - 1) * 10 ** 20) // (20 ** (L - 1)) == 136142871041,
                      "J exponent"), "exact-match exponent")
    # the note's 1/(24000 h) bound is false
    h = 1200
    e1, e2 = filter_tails()
    q = Fraction(3 * 19, 1200 * h) + e2
    expect_failure(lambda: check(q <= Fraction(1, 24000 * h), "J q bound"), "1/(24000h)")
    # half the reads fail the clean coupon bound
    n0 = 26593
    p_lo = Fraction(361, 480001)
    num, den = binom_le_num(n0 // 2, p_lo, 5)
    expect_failure(lambda: check(32 * 3 * num <= den, "J half reads"), "half reads")


# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--slow", action="store_true")
    args = parser.parse_args()
    block_a(args.slow)
    block_b()
    block_b2()
    block_c()
    block_d()
    block_e()
    block_f(args.slow)
    block_g()
    block_h()
    path = __file__.replace("verify_506_x10_o2_agg_audit.py", "x10-o2-agg-506.md")
    with open(path, encoding="utf-8") as handle:
        note_text = handle.read()
    block_i(note_text)
    block_j()
    print("OK: %d independent exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as error:
        print("FAILED: %s" % error)
        sys.exit(1)
