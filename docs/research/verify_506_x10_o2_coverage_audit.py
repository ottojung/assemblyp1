#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-coverage-506.md (#506, O2, eps=1/20).

Written for the audit of the coverage-obstruction note; it shares no code with
docs/research/verify_506_x10_o2_coverage.py (the pair construction and the
fixed-seed words are mathematical data and are necessarily the same).  Standard
library only; every decision uses integers or `Fraction`s; there is no floating
point in any assertion and no randomness beyond the fixed-seed words.

What is checked, independently (exact arithmetic throughout):

  A  pair structure at L = 400 and L = 1000: h = 3L, 1197 / 2997 common
     windows, the six differing windows with middle v and endpoint pairs
     CG, TC, AA / TA, CC, AG, (L-1)-profile equality, the endpoint-equality
     counts E(S) = E(T) = 260 / 780, the F_eq six-multisets {0,0,1}, the
     integer connector matrix 3600 R (six entries +-3136), ||R||_1, the TV
     values and rank R = 2; the pointwise decomposition
     W_S(y) - W_T(y) = 3600 R(y_0,y_{L-1}) 57^{#matches of v in y_1..y_{L-2}}
     at several reads of length L (a witness, a null, random reads);
  B  an independent exhaustive small instance L = 5, h = 15, v = TGC (all
     1024 reads): normalisation, reversal and letter-permutation identities,
     M_4 equality / M_5 difference, direct sub-read blindness (every position
     set inside an interval of extent <= L-1 has the same joint letter law
     under both truths), per-candidate law identities of Z_or under
     (S, rev S) and of Z_mix under (S, T), non-vacuity of the endpoint-profile
     and exact-hit statistics, the point-mass / non-point-mass dichotomy,
     the pointwise connector decomposition on every read and
     TV = ||R||_1/(2h) by brute force;
  C  span witnesses: F_eq is not a function of the (L-1)-prefix, F_or reads
     every window position, and Z_eq's window sum is E(C);
  D  the escapes and the boundary: at the small instance the true-LLR score
     separates the pair at one of the two candidate truths; an exact
     two-point counterexample to the target's mean-difference identity
     (q1 uniform, q2 = (1/4,3/4): the laws at C = q1 coincide although
     KL(q1||q2) > 0);
  E  mutations: a one-letter change of v breaks the (L-1)-profile equality,
     swapping S and T negates the connector matrix, rev S and pi S are not
     rotations of S at both lengths, h < K as exact integers, dmin <= 2, the
     (L-1)-profile is simple and the L-spectrum of rev S is the reversal of
     that of S;
  F  the arithmetic of the coverage theorem for u in 3..8.

The total number of checks is pinned at the end.
"""

import random
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

COUNT = 0


def expect(condition, label):
    global COUNT
    COUNT += 1
    if not condition:
        raise AssertionError(label)


# ---------------------------------------------------------------------------
# Data of the audited family (mathematical input, not code).
# ---------------------------------------------------------------------------

V_400 = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)

TV_400 = Fraction(49, 22500)
TV_1000 = Fraction(49, 56250)
E_400, E_1000 = 260, 780


def middle_word(L):
    if L == 400:
        return V_400
    if L == 1000:
        return "".join(random.Random(506).choices("ACGT", k=L - 2))
    raise ValueError(L)


def pair_words(L):
    v = middle_word(L)
    return v, v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


def cyclic(word, k):
    h = len(word)
    return [word[x:x + k] if x + k <= h else word[x:] + word[:x + k - h]
            for x in range(h)]


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def primitive(word):
    h = len(word)
    return all(word != word[:p] * (h // p) for p in range(1, h) if h % p == 0)


def equal_end_count(genome, L):
    h = len(genome)
    return sum(1 for x in range(h) if genome[x] == genome[(x + L - 1) % h])


def read_weight(genome, read):
    """60^L q_genome(read), an exact integer."""
    h = len(genome)
    total = 0
    for x in range(h):
        p = 1
        for i, letter in enumerate(read):
            if genome[(x + i) % h] == letter:
                p *= 57
        total += p
    return total


def connector_int_matrix(S, T, L):
    """3600 R as an integer matrix, from the multiset difference."""
    ws, wt = Counter(cyclic(S, L)), Counter(cyclic(T, L))
    plus, minus = ws - wt, wt - ws
    matrix = {(a, b): 0 for a in "ACGT" for b in "ACGT"}
    for word in plus.elements():
        for a in "ACGT":
            for b in "ACGT":
                matrix[(a, b)] += (57 if word[0] == a else 1) * (57 if word[-1] == b else 1)
    for word in minus.elements():
        for a in "ACGT":
            for b in "ACGT":
                matrix[(a, b)] -= (57 if word[0] == a else 1) * (57 if word[-1] == b else 1)
    return matrix, plus, minus


def law_of(function, weights):
    out = defaultdict(int)
    for read, weight in weights.items():
        if weight:
            out[function(read)] += weight
    return dict(out)


# ---------------------------------------------------------------------------
# Block A: the pair at both lengths and the connector decomposition.
# ---------------------------------------------------------------------------
for L, tv, ecount in ((400, TV_400, E_400), (1000, TV_1000, E_1000)):
    v, S, T = pair_words(L)
    h = 3 * L
    expect(len(v) == L - 2 and len(S) == len(T) == h, f"A{L}: lengths")
    ws, wt = Counter(cyclic(S, L)), Counter(cyclic(T, L))
    plus, minus = ws - wt, wt - ws
    expect(sum((ws & wt).values()) == h - 3, f"A{L}: h-3 common windows")
    expect(sorted((w[0], w[-1]) for w in plus.elements())
           == [("A", "A"), ("C", "G"), ("T", "C")], f"A{L}: plus endpoints")
    expect(sorted((w[0], w[-1]) for w in minus.elements())
           == [("A", "G"), ("C", "C"), ("T", "A")], f"A{L}: minus endpoints")
    expect(all(w[1:-1] == v for w in list(plus) + list(minus)),
           f"A{L}: six windows have middle v")
    expect(Counter(cyclic(S, L - 1)) == Counter(cyclic(T, L - 1)),
           f"A{L}: (L-1)-profile equality")
    expect(ws != wt, f"A{L}: distinct L-spectra, hence distinct rotation classes")
    expect(equal_end_count(S, L) == equal_end_count(T, L) == ecount,
           f"A{L}: E(S) = E(T) pinned")
    expect(sorted(1 if w[0] == w[-1] else 0 for w in plus.elements()) == [0, 0, 1],
           f"A{L}: F_eq plus multiset")
    expect(sorted(1 if w[0] == w[-1] else 0 for w in minus.elements()) == [0, 0, 1],
           f"A{L}: F_eq minus multiset")
    matrix, plus, minus = connector_int_matrix(S, T, L)
    nonzero = {key: val for key, val in matrix.items() if val}
    expect(nonzero == {
        ("A", "A"): 3136, ("A", "G"): -3136,
        ("C", "C"): -3136, ("C", "G"): 3136,
        ("T", "A"): -3136, ("T", "C"): 3136,
    }, f"A{L}: 3600 R has the six entries +-3136")
    l1 = sum(abs(x) for x in matrix.values())
    expect(l1 == 3600 * Fraction(392, 75), f"A{L}: ||R||_1 = 392/75")
    expect(all(sum(matrix[(a, b)] for b in "ACGT") == 0 for a in "ACGT"),
           f"A{L}: row sums zero")
    expect(all(sum(matrix[(a, b)] for a in "ACGT") == 0 for b in "ACGT"),
           f"A{L}: column sums zero")
    expect(matrix[("A", "A")] * matrix[("C", "C")]
           - matrix[("A", "C")] * matrix[("C", "A")] != 0, f"A{L}: rank R = 2")
    expect(Fraction(l1, 3600 * 2 * h) == tv, f"A{L}: TV = ||R||_1/(2h) pinned")
    # Pointwise connector decomposition at explicit reads of length L.
    rng = random.Random(L + 17)
    base = (v + "AC")[:L]
    mut = list(base)
    for _ in range(4):
        mut[rng.randrange(L)] = rng.choice("ACGT")
    reads = ["A" + v + "A",                              # witness endpoint (A, A)
             "T" + v + "C",                              # second nonzero endpoint
             "G" * L,                                    # null endpoint (G, G)
             "".join(rng.choices("ACGT", k=L)),
             "".join(mut)]
    for read in reads:
        m = sum(1 for i in range(L - 2) if read[i + 1] == v[i])
        lhs = read_weight(S, read) - read_weight(T, read)
        rhs = matrix[(read[0], read[-1])] * 57 ** m
        expect(lhs == rhs, f"A{L}: connector decomposition at a read")
    # Non-vacuity: the witness has a nonzero value, the null endpoint is zero.
    witness = "A" + v + "A"
    expect(read_weight(S, witness) - read_weight(T, witness) != 0,
           f"A{L}: witness difference nonzero")
    expect(matrix[("G", "G")] == 0, f"A{L}: null endpoint entry zero")

# ---------------------------------------------------------------------------
# Block B: independent exhaustive small instance L = 5, h = 15, v = TGC.
# ---------------------------------------------------------------------------
L5 = 5
v5 = "TGC"
S5 = v5 + "AC" + v5 + "GT" + v5 + "CA"
T5 = v5 + "GT" + v5 + "AC" + v5 + "CA"
h5 = 3 * L5
READS5 = ["".join(t) for t in product("ACGT", repeat=L5)]


def weight_table(genome):
    return {read: read_weight(genome, read) for read in READS5}


W_S5 = weight_table(S5)
W_T5 = weight_table(T5)
W_R5 = weight_table(S5[::-1])
PI5 = str.maketrans("ACGT", "CAGT")            # involution A <-> C
W_P5 = weight_table(S5.translate(PI5))

expect(len(READS5) == 1024, "B: 1024 reads")
expect(sum(W_S5.values()) == h5 * 60 ** L5, "B: q_S normalised")
expect(sum(W_T5.values()) == h5 * 60 ** L5, "B: q_T normalised")
expect(all(W_S5[y[::-1]] == W_R5[y] for y in READS5), "B: reversal identity")
expect(all(W_P5[y.translate(PI5)] == W_S5[y] for y in READS5),
       "B: letter-permutation identity")
expect(W_S5 != W_T5, "B: q_S != q_T")
expect(W_S5 != W_R5, "B: q_S != q_revS")
expect(Counter(cyclic(S5, L5 - 1)) == Counter(cyclic(T5, L5 - 1)), "B: M_4 equality")
expect(Counter(cyclic(S5, L5)) != Counter(cyclic(T5, L5)), "B: M_5 difference")

# Direct sub-read blindness: every position set inside an interval of extent
# <= L-1 has the same joint letter law under S and T.
for start in range(L5):
    for extent in range(1, L5):
        if start + extent > L5:
            continue
        inner = list(range(start, start + extent))
        for size in range(1, extent + 1):
            for subset in combinations(inner, size):
                law_s, law_t = defaultdict(int), defaultdict(int)
                for read in READS5:
                    key = tuple(read[i] for i in subset)
                    law_s[key] += W_S5[read]
                    law_t[key] += W_T5[read]
                expect(dict(law_s) == dict(law_t), "B: sub-read blindness")


def z_or(C, read):
    hh = len(C)
    total = 0
    for x in range(hh):
        forward = backward = 1
        for i in range(L5):
            letter = C[(x + i) % hh]
            if letter == read[i]:
                forward *= 57
            if letter == read[L5 - 1 - i]:
                backward *= 57
        total += forward + backward
    return total


def z_eq(C):
    hh = len(C)
    return sum(1 for x in range(hh) if C[x] == C[(x + L5 - 1) % hh])


def z_mix(C, read):
    phi = sum("ACGT".index(c) * (i + 1) for i, c in enumerate(read[1:L5]))
    return z_eq(C) + len(C) * phi


def z_end(C, read):
    hh = len(C)
    return sum((57 if C[x] == read[0] else 1) * (57 if C[(x + L5 - 1) % hh] == read[-1] else 1)
               for x in range(hh))


def z_hit(C, read):
    return Counter(cyclic(C, L5))[read]


candidates5 = [S5, T5, S5[::-1], "A" * h5, "ACGT" * 3 + "ACG", T5[::-1]]
for C in candidates5:
    expect(law_of(lambda y: z_or(C, y), W_S5) == law_of(lambda y: z_or(C, y), W_R5),
           "B: Z_or per-candidate law equal under (S, rev S)")
    expect(law_of(lambda y: z_mix(C, y), W_S5) == law_of(lambda y: z_mix(C, y), W_T5),
           "B: Z_mix per-candidate law equal under (S, T)")
expect(law_of(lambda y: z_end(S5, y), W_S5) != law_of(lambda y: z_end(S5, y), W_R5),
       "B: non-vacuity, endpoint profile separates (S, rev S)")
expect(law_of(lambda y: z_hit(S5, y), W_S5) != law_of(lambda y: z_hit(S5, y), W_R5),
       "B: non-vacuity, exact-hit separates (S, rev S)")
expect(len(law_of(lambda y: z_eq(S5), W_S5)) == 1, "B: Z_eq law is a point mass")
expect(len(law_of(lambda y: z_or(S5, y), W_S5)) > 1, "B: Z_or law is not a point mass")
expect(law_of(lambda y: z_eq(S5), W_S5) == law_of(lambda y: z_eq(S5), W_T5),
       "B: Z_eq law equal under (S, T)")
expect(all(z_mix(S5, y) == z_mix(T5, y) for y in READS5), "B: Z_mix pointwise equal")
mat5, _, _ = connector_int_matrix(S5, T5, L5)
for read in READS5:
    m = sum(1 for i in range(L5 - 2) if read[i + 1] == v5[i])
    expect(read_weight(S5, read) - read_weight(T5, read)
           == mat5[(read[0], read[-1])] * 57 ** m, "B: connector decomposition")
l15 = sum(abs(x) for x in mat5.values())
brute_tv = sum(abs(Fraction(W_S5[y] - W_T5[y], h5 * 60 ** L5)) for y in READS5) / 2
expect(brute_tv == Fraction(l15, 3600 * 2 * h5), "B: TV = ||R||_1/(2h) by brute force")

# ---------------------------------------------------------------------------
# Block C: span witnesses.
# ---------------------------------------------------------------------------
L = 400
v, S, T = pair_words(L)
h = 3 * L
w1 = "A" + "ACGT" * 99 + "AC" + "C"
w2 = "A" + "ACGT" * 99 + "AC" + "A"
expect(len(w1) == len(w2) == L and w1[:-1] == w2[:-1], "C: witness windows")
expect((1 if w1[0] == w1[-1] else 0) != (1 if w2[0] == w2[-1] else 0),
       "C: F_eq is not a function of the (L-1)-prefix")
expect(equal_end_count(S, L)
       == sum(1 if w[0] == w[-1] else 0 for w in cyclic(S, L)),
       "C: Z_eq's window sum equals E(S)")
expect(equal_end_count(T, L)
       == sum(1 if w[0] == w[-1] else 0 for w in cyclic(T, L)),
       "C: Z_eq's window sum equals E(T)")


def f_or(window, read):
    hh = len(window)
    a = b = 1
    for i in range(hh):
        if window[i] == read[i]:
            a *= 57
        if window[i] == read[hh - 1 - i]:
            b *= 57
    return a + b


for j in range(L):
    base = "A" * L
    changed = "A" * j + "C" + "A" * (L - j - 1)
    read = "A" * L
    expect(f_or(base, read) != f_or(changed, read),
           "C: F_or reads every position of the window")

# ---------------------------------------------------------------------------
# Block D: the escapes and the boundary.
# ---------------------------------------------------------------------------
# True-LLR score at the small instance: the integer read weight is a strictly
# increasing function of the log-likelihood, so comparing these laws is exact.
# At least one of C = S, C = T separates.
llr_S_S = law_of(lambda y: W_S5[y], W_S5)
llr_S_T = law_of(lambda y: W_S5[y], W_T5)
llr_T_S = law_of(lambda y: W_T5[y], W_S5)
llr_T_T = law_of(lambda y: W_T5[y], W_T5)
expect(llr_S_S != llr_S_T or llr_T_S != llr_T_T,
       "D: true LLR separates the pair at one of the two candidate truths")

# Exact counterexample to the target's mean-difference identity: the means of
# log q_{g1} under q_{g1} and q_{g2} are equal although KL(q1||q2) > 0.
q1 = {0: Fraction(1, 2), 1: Fraction(1, 2)}
q2 = {0: Fraction(1, 4), 1: Fraction(3, 4)}
expect(q1 != q2, "D: the two-point laws differ")
expect(set(q1.values()) == {Fraction(1, 2)},
       "D: q1 is uniform, so log q1 is constant and its two laws coincide")
# exp(2 E_q1 log q2) = prod q2^(2 q1) = q2[0] q2[1] since 2 q1 = (1, 1);
# exp(2 E_q2 log q1) = (1/2)^2 since q1 is constantly 1/2 and 2 q2 sums to 2.
cross_12_sq = q2[0] * q2[1]
cross_21_sq = Fraction(1, 2) ** 2
expect(cross_12_sq == Fraction(3, 16), "D: exp(2 E_q1 log q2) = 3/16")
expect(cross_21_sq == Fraction(1, 4), "D: exp(2 E_q2 log q1) = 1/4")
expect(cross_12_sq != cross_21_sq,
       "D: hence E_q1 log q2 != E_q2 log q1 although the means of log q1 agree")
expect(sum(q1[x] * (q1[x] / q2[x]) for x in q1) == Fraction(4, 3) and Fraction(4, 3) > 1,
       "D: KL(q1||q2) = (1/2) log(4/3) > 0")

# ---------------------------------------------------------------------------
# Block E: mutations and supporting membership facts.
# ---------------------------------------------------------------------------
L = 400
v, S, T = pair_words(L)
h = 3 * L
mut = ("C" if v[0] != "C" else "A") + v[1:]
Sm = mut + "AC" + mut + "GT" + mut + "CA"
Tm = v + "GT" + v + "AC" + v + "CA"
expect(Counter(cyclic(Sm, L - 1)) != Counter(cyclic(Tm, L - 1)),
       "E: v mutation breaks the (L-1)-profile equality")
mat_st, _, _ = connector_int_matrix(S, T, L)
mat_ts, _, _ = connector_int_matrix(T, S, L)
expect(all(mat_ts[key] == -mat_st[key] for key in mat_st), "E: R(T,S) = -R(S,T)")
PI = str.maketrans("ACGT", "CAGT")
for L2 in (400, 1000):
    _, S2, _ = pair_words(L2)
    h2 = 3 * L2
    expect(not any(S2[::-1] == S2[r:] + S2[:r] for r in range(h2)),
           f"E{L2}: rev S is not a rotation of S")
    expect(not any(S2.translate(PI) == S2[r:] + S2[:r] for r in range(h2)),
           f"E{L2}: pi S is not a rotation of S")
    expect(primitive(S2) and primitive(S2[::-1]), f"E{L2}: S and rev S primitive")
    expect(Counter(cyclic(S2[::-1], L2))
           == Counter(w[::-1] for w in cyclic(S2, L2)),
           f"E{L2}: L-spectrum of rev S is the reversal of that of S")
    expect(len(set(cyclic(S2, L2 - 1))) == h2, f"E{L2}: (L-1)-profile is simple")
    expect(h2 ** 2 * 3136 ** L2 < L2 ** 2 * 3307 ** L2, f"E{L2}: h < K exactly")
    expect(5 * h2 >= 6 * L2, f"E{L2}: h >= 6L/5")
    expect(all(hamming(cyclic(S2, L2)[x], cyclic(S2, L2)[x + L2]) == 2
               for x in range(L2 - 1)), f"E{L2}: dmin <= 2 by the connector pairs")

# ---------------------------------------------------------------------------
# Block F: the arithmetic of the coverage theorem.
# ---------------------------------------------------------------------------
for u in range(3, 9):
    expect(2 ** (1 - u) < 1, f"F: 2^(1-u) < 1 at u={u}")
    expect(2 * (1 - Fraction(1, 2 ** u)) > 1, f"F: 2(1-2^-u) > 1 at u={u}")

PINNED = 1607
print(f"TOTAL CHECKS: {COUNT}")
assert COUNT == PINNED, f"check count changed: {COUNT} != {PINNED}"
print("ALL AUDIT CHECKS PASSED")
