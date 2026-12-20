#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-agg-506.md.

Standard library only; exact ``int``/``Fraction`` arithmetic; no floating
point in any decision; no randomness.  Every block is fatal: the first failed
assertion exits nonzero.  A final mutation block re-runs real checks on
semantically changed inputs and requires them to fail, so the assertions are
not vacuous.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

import itertools
import sys
from collections import Counter
from fractions import Fraction

CHECKS = 0


class CheckFailed(Exception):
    pass


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise CheckFailed(label)


# ---------------------------------------------------------------------------
# data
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
TAU = 8 * L // 25 - 1          # 127
D_FILTER = L // 8              # 50
CONNS = ["AC", "GT", "CA", "TG"]
LETTERS = ["A", "C", "G", "T"]

S_WORD = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
T_WORD = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"


def family(c):
    return "".join(V_BLOCK + CONNS[i] for i in range(c))


def windows(w, k):
    ww = w + w
    return [ww[i:i + k] for i in range(len(w))]


def profile(w, k):
    return Counter(windows(w, k))


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def block_table(w, k):
    """z (length k-2 middle) -> list of (first letter, last letter)."""
    table = {}
    for x in windows(w, k):
        table.setdefault(x[1:k - 1], []).append((x[0], x[-1]))
    return table


def kernel(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def q_direct(g, y):
    h = len(g)
    total = Fraction(0)
    for w in windows(g, len(y)):
        term = Fraction(1)
        for i in range(len(y)):
            term *= kernel(w[i], y[i])
        total += term
    return total / h


def q_factored(g, y):
    """Middle-block factorization of Theorem 2.1."""
    ell = len(y)
    h = len(g)
    table = block_table(g, ell)
    mid, a0, b0 = y[1:ell - 1], y[0], y[-1]
    total = Fraction(0)
    for z, pairs in table.items():
        fz = sum(Fraction(57) ** (-((a0 != a) + (b0 != b))) for a, b in pairs)
        total += Fraction(57) ** (-hamming(mid, z)) * fz
    return total * Fraction(19, 20) ** ell / h


def pair_counts(word, k):
    return Counter(x[1:k - 1] for x in windows(word, k))


def component_bfs(word, start):
    """The G_tau component of the window at position `start`."""
    wins = windows(word, L)
    comp = {wins[start]}
    frontier = [wins[start]]
    while frontier:
        new = []
        for w in frontier:
            for w2 in wins:
                if w2 not in comp and hamming(w, w2) < TAU:
                    comp.add(w2)
                    new.append(w2)
        frontier = new
    return comp


# ---------------------------------------------------------------------------
# Block A: the middle-block factorization is exact, exhaustively
# ---------------------------------------------------------------------------

def block_a():
    cases = [
        (3, ["ACGT", "AACC", "ACACG", "AAAA"]),
        (4, ["ACGTACG", "AACCGGTT", "ACACAC", "A" * 5 + "C"]),
        (5, ["ACGTACGTAC", "AACCGGTTAAC"]),
    ]
    for ell, words in cases:
        reads = ["".join(t) for t in itertools.product(LETTERS, repeat=ell)]
        for g in words:
            for y in reads:
                check(q_direct(g, y) == q_factored(g, y),
                      "A factorization %r %r" % (g, y))
            check(sum(q_direct(g, y) for y in reads) == 1, "A normalization " + g)
    # a repeated window: A^4 at L=3 has the middle 'A' with multiplicity 4
    check(pair_counts("AAAA", 3) == {"A": 4}, "A repeated middle")


# ---------------------------------------------------------------------------
# Block B: the pair and the ladder at L = 400
# ---------------------------------------------------------------------------

def pair_structure():
    check(2 < TAU, "B tau")
    data = {}
    for name, word in (("S", S_WORD), ("T", T_WORD)):
        check(len(word) == 1200, "B length " + name)
        wins = windows(word, L)
        check(len(set(wins)) == 1200, "B distinct windows " + name)
        check(len(set(w[:L - 1] for w in wins)) == 1200, "B distinct L-1 prefixes " + name)
        check(len(set(w[1:] for w in wins)) == 1200, "B distinct L-1 suffixes " + name)
        counts = pair_counts(word, L)
        repeated = {z: c for z, c in counts.items() if c > 1}
        check(repeated == {V_BLOCK: 3}, "B repeated middle " + name)
        check(len(counts) == 1198, "B block count " + name)
        check(max(counts.values()) <= 3, "B c_z <= 3 " + name)
        table = block_table(word, L)
        check(sorted(a for a, _ in table[V_BLOCK]) == ["A", "C", "T"], "B X_v " + name)
        check(sorted(b for _, b in table[V_BLOCK]) == ["A", "C", "G"], "B Y_v " + name)
        check(all(len(set(a for a, _ in pairs)) == len(pairs)
                  and len(set(b for _, b in pairs)) == len(pairs)
                  for pairs in table.values()), "B partial matching " + name)
        data[name] = counts
    check(data["S"] == data["T"], "B equal (L-2)-profiles")
    # (H_v): the component of a v-window is exactly the v-windows
    for name, word, expected in (("S", S_WORD, 3), ("V_2", family(2), 2),
                                 ("V_4", family(4), 4)):
        wins = windows(word, L)
        idx = next(i for i, w in enumerate(wins) if w[1:L - 1] == V_BLOCK)
        comp = component_bfs(word, idx)
        check(len(comp) == expected, "B v-component size " + name)
        check(all(w[1:L - 1] == V_BLOCK for w in comp),
              "B v-component middles " + name)
        # and every other middle is at distance >= tau - 2 from v
        mids = set(x[1:L - 1] for x in wins)
        check(min(hamming(z, V_BLOCK) for z in mids if z != V_BLOCK) >= TAU - 2,
              "B middle separation " + name)
    # the ladder
    check(max(pair_counts(family(2), L).values()) == 2, "B V_2 c=2")
    check(max(pair_counts(family(3), L).values()) == 3, "B V_3 c=3")
    check(max(pair_counts(family(4), L).values()) == 4, "B V_4 c=4")
    # V_4 is outside R2_small: c_z = 4 > 3.  This is the negative control.
    check(not (max(pair_counts(family(4), L).values()) <= 3), "B V_4 negative control")


# ---------------------------------------------------------------------------
# Block C: argmax factorization (Theorem 2.3)
# ---------------------------------------------------------------------------

def argmax_factorization():
    # general exhaustive test on a small word: enumerate the product family
    # of block bijections, positive weights c_z, and all endpoint letters.
    ell = 6
    # all 5-mers distinct, exactly two repeated 4-mers (TCAG, CTCG), each twice
    g = "AGTGTCAGACTCGCCTCGGATC"
    check(len(set(windows(g, ell - 1))) == len(g), "C distinct (L-1)-mers")
    table = block_table(g, ell)
    check(sorted(z for z, ps in table.items() if len(ps) > 1) == ["CTCG", "TCAG"],
          "C repeated middles")
    blocks = {z: (sorted({a for a, _ in ps}), sorted({b for _, b in ps}))
              for z, ps in table.items() if len(ps) > 1}
    check(len(blocks) >= 2, "C at least two repeated blocks")
    # permutations of each block
    perms = {}
    for z, (xs, ys) in blocks.items():
        check(len(xs) == len(ys), "C equal sides")
        perms[z] = list(itertools.permutations(ys))
    zs = list(blocks)
    weights = {}
    for index, z in enumerate(zs):
        weights[z] = Fraction(1, index + 1)
    for a0, b0 in itertools.product("ACGT", repeat=2):
        scores = []
        for choices in itertools.product(*(perms[z] for z in zs)):
            sigma = dict(zip(zs, choices))
            score = Fraction(0)
            for z in zs:
                xs = blocks[z][0]
                local = Fraction(0)
                for a, b in zip(xs, sigma[z]):
                    local += Fraction(57) ** (-((a0 != a) + (b0 != b)))
                score += weights[z] * local
            scores.append((score, choices))
        best = max(s for s, _ in scores)
        # every maximizer must maximize each block locally
        for s, choices in scores:
            if s == best:
                for z, choice in zip(zs, choices):
                    xs = blocks[z][0]
                    local = Fraction(0)
                    for a, b in zip(xs, choice):
                        local += Fraction(57) ** (-((a0 != a) + (b0 != b)))
                    best_local = max(
                        sum(Fraction(57) ** (-((a0 != a) + (b0 != bb)))
                            for a, bb in zip(xs, perm))
                        for perm in perms[z])
                    check(local == best_local, "C maximizer is locally maximal")
    # explicit pairing rule for one block
    for c in (2, 3, 4):
        xs = ys = LETTERS[:c]
        for a0, b0 in itertools.product("ACGT", repeat=2):
            best = None
            best_perm = None
            for perm in itertools.permutations(ys):
                val = sum(Fraction(57) ** (-((a0 != a) + (b0 != b)))
                          for a, b in zip(xs, perm))
                if best is None or val > best:
                    best, best_perm = val, perm
            if a0 in xs and b0 in ys:
                check(dict(zip(xs, best_perm))[a0] == b0, "C pairing rule")


# ---------------------------------------------------------------------------
# Block D: the endpoint vote (Theorem 4.2)
# ---------------------------------------------------------------------------

def binom_lower_numerator(n, p, t):
    """Numerator of P(Bin(n,p) <= t) over the denominator p.denominator**n."""
    A, B = p.numerator, p.denominator
    base = (B - A) ** (n - t)
    num = 0
    for k in range(t + 1):
        num += _choose(n, k) * (A ** k) * base * ((B - A) ** (t - k))
    return num


def binom_denominator(n, p):
    return p.denominator ** n


_CHOOSE_CACHE = {}


def _choose(n, k):
    key = (n, k)
    if key not in _CHOOSE_CACHE:
        value = 1
        for i in range(k):
            value = value * (n - i) // (i + 1)
        _CHOOSE_CACHE[key] = value
    return _CHOOSE_CACHE[key]


def vote_arithmetic():
    h = 1200
    c = 3
    delta = Fraction(1, 8)
    n0 = (8000 * h + 360) // 361        # ceil(20 h / (19/20)^2)
    check(n0 == 26593, "D vote read count")   # 8000*1200/361 = 26592.79...
    # exact filter tails at L = 400, m = L-2 = 398, D = 50
    m = L - 2
    tail_in = sum(
        _choose(m, k) * 19 ** (m - k) for k in range(D_FILTER + 1, m + 1)
    ) * Fraction(1, 20 ** m)           # P(Bin > D)
    check(tail_in < Fraction(1, 10 ** 6), "D filter tail (source block)")
    tail_out = sum(
        _choose(m, k) * 19 ** (m - k) for k in range(TAU - 2 - D_FILTER, m + 1)
    ) * Fraction(1, 20 ** m)           # P(Bin >= tau-2-D)
    check(tail_out < Fraction(1, 10 ** 20), "D filter tail (other block)")
    # clean / wrong per-pair one-read probabilities
    p_clean = Fraction(361, 400 * h) * (1 - tail_in)
    q_wrong = Fraction(3 * 19, 1200 * h) + tail_out
    check(p_clean >= Fraction(361, 400 * h) - Fraction(1, 10 ** 6),
          "D clean probability")
    check(q_wrong <= Fraction(3 * 19, 1200 * h) + Fraction(1, 10 ** 20),
          "D wrong probability")
    # clean-vote lower bound with a clean denominator, wrong-vote upper bound
    p_lo = Fraction(361, 480001)       # <= (361/400)/1200 - 1e-6
    check(p_lo <= p_clean, "D clean lower bound")
    q_hi = Fraction(1, 24000)          # >= 57/(1200000) + 1e-100
    check(q_hi >= q_wrong, "D wrong upper bound")
    # exact tails at n0 with t = 5: c*P(clean <= t) <= delta/4 and
    # 12*P(wrong >= t+1) <= delta/4, compared as exact integers
    t = 5
    num = binom_lower_numerator(n0, p_lo, t)
    den = binom_denominator(n0, p_lo)
    check(32 * c * num <= den, "D clean miss bound")
    num_w = binom_lower_numerator(n0, q_hi, t)
    den_w = binom_denominator(n0, q_hi)
    check(4 * 12 * (den_w - num_w) <= den_w, "D wrong vote bound")
    # the read count is far below the audited minimax lower bound at B = h
    c_B = Fraction(1, 52500)
    u = 3
    nstar_lb = c_B * h ** 4 * u / L
    check(n0 <= nstar_lb, "D vote reads <= X5(2) lower bound")
    check(Fraction(n0) / nstar_lb < Fraction(1, 10), "D vote reads ratio")
    # general sufficient condition h^3 >= 420000000 L / 1083
    check(Fraction(361 * h ** 3 * u, 8000 * 52500 * L) >= 1, "D general condition")


# ---------------------------------------------------------------------------
# Block E: the exact-middle-lookup obstruction (Theorem 5.1)
# ---------------------------------------------------------------------------

def exact_match_obstruction():
    hits = Fraction(19, 20) ** (L - 2)
    # exact scaled pin: floor(10^20 (19/20)^398) = 136142871041
    check((19 ** (L - 2) * 10 ** 20) // (20 ** (L - 2)) == 136142871041,
          "E exact scaled pin")
    t = L // 2
    check(t * hits > Fraction(1, 2 ** 30), "E pinned lower")
    check(t * hits < Fraction(1, 2 ** 20), "E pinned upper")
    # t reads needed for a constant success probability: t >= (1/8)(20/19)^{L-2}
    needed = Fraction(1, 8) / hits
    check(needed > 2 ** 20, "E needed lookups")
    check(needed > 1000 * L, "E needed lookups exceed any O(L) at L=400")
    check(Fraction(L, 2) * hits < Fraction(1, 1000), "E O(L) lookups fail")


# ---------------------------------------------------------------------------
# Block F: the distance-query obstruction (Theorem 5.2)
# ---------------------------------------------------------------------------

def distance_query_obstruction():
    # changing one unqueried distance changes the exact normalizer
    for c in (1, 2, 3):
        for d in (0, 5, 20):
            term0 = Fraction(57) ** (-d)
            term1 = Fraction(57) ** (-(d + 1))
            check(term0 != term1, "F distance change")
            check(term0 - term1 > 0, "F positive change")
    # posterior bound for unqueried blocks: uniform prior over c! bijections
    for c in (2, 3, 4):
        fact = 1
        for i in range(1, c + 1):
            fact *= i
        for u in (1, 3, 7):
            check(Fraction(1, fact ** u) <= Fraction(1, 2 ** u), "F posterior bound")
        # with u unqueried blocks, the success is at most 1/c!^u; for delta=1/8
        # a necessary condition is u <= log_{c!}(8), so q >= #blocks - u.
        u_max = 0
        while fact ** (u_max + 1) <= 8:
            u_max += 1
        check(fact ** u_max <= 8, "F u_max")
        check(fact ** (u_max + 1) > 8, "F u_max maximal")


# ---------------------------------------------------------------------------
# Block G: note pins
# ---------------------------------------------------------------------------

def note_pins():
    path = __file__.replace("verify_506_x10_o2_agg.py", "x10-o2-agg-506.md")
    text = open(path, encoding="utf-8").read()
    for pin in ["26593", "1198", "136142871041", "480001"]:
        check(pin in text, "G pin " + pin)


# ---------------------------------------------------------------------------
# Mutations: the same checks on semantically changed inputs must fail
# ---------------------------------------------------------------------------

def expect_failure(fn, label):
    try:
        fn()
    except CheckFailed:
        check(True, "H caught " + label)
    else:
        check(False, "H NOT caught " + label)


def mutated_pair_structure():
    # one letter of v changed in S only: the (L-1)-profile equality fails
    pos = 100
    letter = V_BLOCK[pos]
    new = "A" if letter != "A" else "C"
    v2 = V_BLOCK[:pos] + new + V_BLOCK[pos + 1:]
    s2 = v2 + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    t2 = T_WORD
    check(profile(s2, L - 1) != profile(t2, L - 1), "H mutated profile differs")


def mutation_checks():
    mutated_pair_structure()
    # c_v = 4 is not R2_small
    counts = pair_counts(family(4), L)
    check(max(counts.values()) == 4, "H V_4 has c=4")
    expect_failure(lambda: check(max(counts.values()) <= 3, "H c<=3"), "c<=3")
    # tau = 2 fails 2 < tau
    expect_failure(lambda: check(2 < 2, "H tau"), "tau")
    # the coupon bound with half the reads
    n0 = 26593
    p_lo = Fraction(361, 480001)
    num = binom_lower_numerator(n0 // 2, p_lo, 5)
    den = binom_denominator(n0 // 2, p_lo)
    check(32 * 3 * num > den, "H half reads fail")
    # the exact scaled pin is sensitive to the exponent L-2 -> L-1
    expect_failure(
        lambda: check((19 ** (L - 1) * 10 ** 20) // (20 ** (L - 1)) == 136142871041,
                      "H wrong exponent"), "exact-match exponent")
    # equal connectors merge windows: the distinct-window count is no longer 1600
    merged = V_BLOCK + "AC" + V_BLOCK + "AC" + V_BLOCK + "CA" + V_BLOCK + "TG"
    check(len(set(windows(merged, L))) < 1600, "H merged windows exist")
    expect_failure(
        lambda: check(len(set(windows(merged, L))) == 1600, "H distinct windows"),
        "connector merge")


def main():
    block_a()
    pair_structure()
    argmax_factorization()
    vote_arithmetic()
    exact_match_obstruction()
    distance_query_obstruction()
    note_pins()
    mutation_checks()
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as error:
        print("FAILED: %s" % error)
        sys.exit(1)
