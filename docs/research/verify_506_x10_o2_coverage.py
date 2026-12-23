#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-coverage-506.md (#506, O2, eps=1/20).

Standard library only.  Every decision uses integers or `Fraction`s; there is
no floating point in any assertion.  The only randomness is fixed-seed words
and factor tables (`random.Random(506)`, `(7)`, `(11)`, `(1)`).

The script checks the finite content of the note:

  Block A  the pair at L = 400 and L = 1000: the six differing windows, the
           (L-1)-profile equality, the endpoint-equality counts E(S) = E(T),
           the F_eq value multisets, the connector matrix R, ||R||_1, TV;
  Block B  read-independence of the equality-count member Z_eq, and that
           F_eq has span L;
  Block C  the exhaustive small instance L = 6, h = 18, v = AGTC (all 4096
           reads): q_S sums to one; the reversal and letter-permutation
           identities; M_5 equality / M_6 difference; brute-force TV =
           ||R||_1/(2h); per-candidate law identity for Z_or under
           (S, rev S) and for Z_mix under (S, T); non-vacuity of the
           escapes (endpoint-profile and exact-hit laws differ);
  Block D  the pair normal form at L = 400 for fixed factor tables and
           several aggregators, and the sufficient six-multiset condition;
  Block E  semantic mutations: a one-letter mutation of v breaks the
           (L-1)-profile equality; swapping S and T flips R; an injective
           factor table makes a symmetric score differ; rev S is not a
           rotation of S;
  Block F  the two-point arithmetic 2^(1-u) < 1 and 2(1-2^-u) > 1 for u >= 3.

The total number of checks is pinned at the end: a change in the computed
content changes the count and fails the pin.
"""

import random
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

CHECKS = 0
BLOCK = [0]
BLOCK_COUNTS = {}
CURRENT = [None]


def check(cond, label):
    global CHECKS
    CHECKS += 1
    BLOCK[0] += 1
    if not cond:
        raise AssertionError(label)


def start_block(name):
    if CURRENT[0] is not None:
        BLOCK_COUNTS[CURRENT[0]] = BLOCK[0]
    CURRENT[0] = name
    BLOCK[0] = 0
    print(f"[{name}] {name}")


# ---------------------------------------------------------------------------
# Exact kernel and words.  K(a,a) = 19/20 = 57/60, K(a,b) = 1/60.
# ---------------------------------------------------------------------------


def k_frac(a, b):
    return Fraction(57, 60) if a == b else Fraction(1, 60)


K_FRAC = {(a, b): k_frac(a, b) for a in "ACGT" for b in "ACGT"}

# The 398-mer V_BLOCK of r2-mass-506.md Theorem 4.2 (carried verbatim).
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)


def v_word(L):
    if L == 400:
        return V_BLOCK
    if L == 1000:
        return "".join(random.Random(506).choices("ACGT", k=L - 2))
    raise ValueError(L)


def pair(L):
    v = v_word(L)
    return v, v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


def windows(g, k):
    h = len(g)
    return [g[x:x + k] if x + k <= h else g[x:] + g[:x + k - h] for x in range(h)]


def is_primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) + w[:h % p] for p in range(1, h) if h % p == 0)


def rot(word, r):
    return word[r:] + word[:r]


def eq_count(g, L):
    h = len(g)
    return sum(1 for x in range(h) if g[x] == g[(x + L - 1) % h])


def connector_matrix(S, T, L):
    WS, WT = Counter(windows(S, L)), Counter(windows(T, L))
    plus, minus = WS - WT, WT - WS
    R = {(a, b): Fraction(0) for a in "ACGT" for b in "ACGT"}
    for w in plus.elements():
        for a in "ACGT":
            for b in "ACGT":
                R[(a, b)] += K_FRAC[(w[0], a)] * K_FRAC[(w[-1], b)]
    for w in minus.elements():
        for a in "ACGT":
            for b in "ACGT":
                R[(a, b)] -= K_FRAC[(w[0], a)] * K_FRAC[(w[-1], b)]
    return R, plus, minus


TV_PINNED = {400: Fraction(49, 22500), 1000: Fraction(49, 56250)}
E_PINNED = {400: 260, 1000: 780}

# ---------------------------------------------------------------------------
# Block A: pair structure and pinned constants at both lengths.
# ---------------------------------------------------------------------------
start_block("A")
for L in (400, 1000):
    v, S, T = pair(L)
    h = 3 * L
    check(len(v) == L - 2 and len(S) == h and len(T) == h, f"A{L}: lengths")
    WS, WT = Counter(windows(S, L)), Counter(windows(T, L))
    common = WS & WT
    check(sum(common.values()) == h - 3, f"A{L}: h-3 common windows")
    plus, minus = WS - WT, WT - WS
    check(sorted(plus.elements()) != sorted(minus.elements()),
          f"A{L}: spectra differ")
    check(sorted((w[0], w[-1]) for w in plus.elements())
          == [("A", "A"), ("C", "G"), ("T", "C")], f"A{L}: plus endpoints")
    check(sorted((w[0], w[-1]) for w in minus.elements())
          == [("A", "G"), ("C", "C"), ("T", "A")], f"A{L}: minus endpoints")
    check(all(w[1:-1] == v for w in list(plus) + list(minus)),
          f"A{L}: six windows have middle v")
    check(Counter(windows(S, L - 1)) == Counter(windows(T, L - 1)),
          f"A{L}: (L-1)-profile equality")
    check(eq_count(S, L) == eq_count(T, L) == E_PINNED[L],
          f"A{L}: E(S) = E(T) pinned")
    check(sorted(1 if w[0] == w[-1] else 0 for w in plus.elements()) == [0, 0, 1],
          f"A{L}: F_eq plus multiset")
    check(sorted(1 if w[0] == w[-1] else 0 for w in minus.elements()) == [0, 0, 1],
          f"A{L}: F_eq minus multiset")
    R, plus, minus = connector_matrix(S, T, L)
    nonzero = {key: val for key, val in R.items() if val != 0}
    check(nonzero == {
        ("A", "A"): Fraction(196, 225),
        ("A", "G"): Fraction(-196, 225),
        ("C", "C"): Fraction(-196, 225),
        ("C", "G"): Fraction(196, 225),
        ("T", "A"): Fraction(-196, 225),
        ("T", "C"): Fraction(196, 225),
    }, f"A{L}: connector matrix R")
    l1 = sum(abs(x) for x in R.values())
    check(l1 == Fraction(392, 75), f"A{L}: ||R||_1")
    check(all(sum(R[(a, b)] for b in "ACGT") == 0 for a in "ACGT"),
          f"A{L}: row sums zero")
    check(all(sum(R[(a, b)] for a in "ACGT") == 0 for b in "ACGT"),
          f"A{L}: column sums zero")
    minor = R[("A", "A")] * R[("C", "C")] - R[("A", "C")] * R[("C", "A")]
    check(minor != 0, f"A{L}: rank R = 2 (nonzero minor)")
    check(l1 / (2 * h) == TV_PINNED[L], f"A{L}: TV = ||R||_1/(2h) pinned")

# ---------------------------------------------------------------------------
# Block B: Z_eq read-independence and span L.
# ---------------------------------------------------------------------------
start_block("B")
L = 400
v, S, T = pair(L)
h = 3 * L
rng = random.Random(7)
candidates = [S, T, rot(S, 1), "".join(rng.choices("ACGT", k=h)),
              "A" * h]
reads = [v + "AC" + v + "GT" + v + "CA", "".join(rng.choices("ACGT", k=L)),
         "A" * L, "C" * L]


def agg(values, kind):
    if kind == "sum":
        return sum(values)
    if kind == "max":
        return max(values)
    if kind == "min":
        return min(values)
    if kind == "sorted":
        return tuple(sorted(values))
    raise ValueError(kind)


def z_eq(C, read, kind):
    hh = len(C)
    return agg([1 if C[x] == C[(x + L - 1) % hh] else 0 for x in range(hh)], kind)


for C in candidates:
    for kind in ("sum", "max", "min", "sorted"):
        base = z_eq(C, reads[0], kind)
        check(all(z_eq(C, y, kind) == base for y in reads),
              "B: Z_eq read-independent")
check(z_eq(S, reads[0], "sum") == z_eq(T, reads[0], "sum") == E_PINNED[400],
      "B: Z_eq(S) = Z_eq(T) = E")
# span-L witness: equal (L-1)-prefix, different value of F_eq.
w1 = "A" + "ACGT" * 99 + "AC" + "C"
w2 = "A" + "ACGT" * 99 + "AC" + "A"
check(len(w1) == len(w2) == L and w1[:-1] == w2[:-1], "B: witness windows")
check((1 if w1[0] == w1[-1] else 0) != (1 if w2[0] == w2[-1] else 0),
      "B: F_eq not a function of the (L-1)-prefix")

# ---------------------------------------------------------------------------
# Block C: exhaustive small instance L = 6, h = 18, v = AGTC.
# ---------------------------------------------------------------------------
start_block("C")
Ls = 6
vs = "AGTC"
Ss = vs + "AC" + vs + "GT" + vs + "CA"
Ts = vs + "GT" + vs + "AC" + vs + "CA"
hs = 18
READS = ["".join(t) for t in product("ACGT", repeat=Ls)]
check(len(READS) == 4096, "C: 4096 reads")
check(len(Ss) == len(Ts) == hs, "C: h = 18")


def read_weights(g):
    """q_g(y) = W[y] / (h * 60^L) with W an exact integer."""
    hh = len(g)
    out = {}
    for y in READS:
        tot = 0
        for x in range(hh):
            p = 1
            for i in range(Ls):
                if g[(x + i) % hh] == y[i]:
                    p *= 57
            tot += p
        out[y] = tot
    return out


W_S = read_weights(Ss)
W_T = read_weights(Ts)
W_R = read_weights(Ss[::-1])
pi = str.maketrans("ACGT", "CAGT")  # transposition A <-> C, G, T fixed
W_PI = read_weights(Ss.translate(pi))


def law_int(f, W):
    out = defaultdict(int)
    for y, w in W.items():
        if w:
            out[f(y)] += w
    return dict(out)


check(sum(W_S.values()) == 18 * 60 ** 6, "C: q_S normalised")
check(sum(W_T.values()) == 18 * 60 ** 6, "C: q_T normalised")
check(all(W_S[y[::-1]] == W_R[y] for y in READS), "C: reversal identity")
check(all(W_PI[y.translate(pi)] == W_S[y] for y in READS),
      "C: letter-permutation identity")
check(W_S != W_T, "C: q_S != q_T (non-vacuity)")
check(Counter(windows(Ss, Ls - 1)) == Counter(windows(Ts, Ls - 1)),
      "C: M_5 equality")
check(Counter(windows(Ss, Ls)) != Counter(windows(Ts, Ls)),
      "C: M_6 difference")
Ws, Wt = Counter(windows(Ss, Ls)), Counter(windows(Ts, Ls))
Rs = {(a, b): Fraction(0) for a in "ACGT" for b in "ACGT"}
for w in (Ws - Wt).elements():
    for a in "ACGT":
        for b in "ACGT":
            Rs[(a, b)] += K_FRAC[(w[0], a)] * K_FRAC[(w[-1], b)]
for w in (Wt - Ws).elements():
    for a in "ACGT":
        for b in "ACGT":
            Rs[(a, b)] -= K_FRAC[(w[0], a)] * K_FRAC[(w[-1], b)]
tv_brute = sum(abs(Fraction(W_S[y] - W_T[y], 18 * 60 ** 6)) for y in READS) / 2
check(tv_brute == Fraction(98, 675), "C: brute-force TV = 98/675")
check(tv_brute == sum(abs(x) for x in Rs.values()) / (2 * hs),
      "C: TV = ||R||_1/(2h)")


def z_or_int(C, y):
    hh = len(C)
    tot = 0
    for x in range(hh):
        p = 1
        pr = 1
        for i in range(Ls):
            c = C[(x + i) % hh]
            p *= 57 if c == y[i] else 1
            pr *= 57 if c == y[Ls - 1 - i] else 1
        tot += p + pr
    return tot


def z_end_int(C, y):
    hh = len(C)
    return sum((57 if C[x] == y[0] else 1) * (57 if C[(x + Ls - 1) % hh] == y[-1] else 1)
               for x in range(hh))


def z_hit(C, y):
    return Counter(windows(C, Ls))[y]


def z_mix(C, y):
    phi = sum("ACGT".index(c) * (i + 1) for i, c in enumerate(y[1:Ls]))
    return eq_count(C, Ls) + len(C) * phi


small_cands = [Ss, Ts, Ss[::-1], "A" * hs, "ACGT" * 4 + "AC",
               "".join(random.Random(1).choices("ACGT", k=hs))]
for C in small_cands:
    check(law_int(lambda y: z_or_int(C, y), W_S)
          == law_int(lambda y: z_or_int(C, y), W_R),
          "C: Z_or law equal under (S, rev S)")
    check(law_int(lambda y: z_mix(C, y), W_S)
          == law_int(lambda y: z_mix(C, y), W_T),
          "C: Z_mix law equal under (S, T)")
check(law_int(lambda y: z_end_int(Ss, y), W_S)
      != law_int(lambda y: z_end_int(Ss, y), W_R),
      "C: non-vacuity, endpoint profile separates (S, rev S)")
check(law_int(lambda y: z_hit(Ss, y), W_S)
      != law_int(lambda y: z_hit(Ss, y), W_R),
      "C: non-vacuity, exact-hit separates (S, rev S)")
check(law_int(lambda y: eq_count(Ss, Ls), W_S)
      == law_int(lambda y: eq_count(Ss, Ls), W_T),
      "C: Z_eq law equal under (S, T)")
check(len(law_int(lambda y: z_or_int(Ss, y), W_S)) > 1,
      "C: Z_or law is not a point mass")
check(len(law_int(lambda y: eq_count(Ss, Ls), W_S)) == 1,
      "C: Z_eq law is a point mass")
check(eq_count(Ss, Ls) == eq_count(Ts, Ls) == 3, "C: E(S) = E(T) = 3 pinned")

# ---------------------------------------------------------------------------
# Block D: pair normal form at L = 400 and the six-multiset condition.
# ---------------------------------------------------------------------------
start_block("D")
L = 400
v, S, T = pair(L)
h = 3 * L
WS, WT = Counter(windows(S, L)), Counter(windows(T, L))
plus, minus = WS - WT, WT - WS
COMMON = list((WS & WT).elements())
P_LIST = list(plus.elements())
Q_LIST = list(minus.elements())
rng = random.Random(11)


def factor_tables(seed):
    r = random.Random(seed)
    stamp = {w: r.randrange(97) for w in set(windows(S, L)) | set(windows(T, L))}
    return {
        "eq": lambda w, y: 1 if w[0] == w[-1] else 0,
        "ends": lambda w, y: "ACGT".index(w[0]) * 4 + "ACGT".index(w[-1]),
        "stamp": lambda w, y: stamp[w],
        "readmix": lambda w, y: stamp[w] + (1 if w[0] == y[0] else 0),
    }


sample_reads = [v + "AC" + v + "GT" + v + "CA",
                "".join(rng.choices("ACGT", k=L)), v + "GT" + v + "AC" + v + "CA"]
for seed in (1, 2):
    table = factor_tables(seed)
    for name, F in table.items():
        for Y in sample_reads:
            all_S = [F(w, Y) for w in windows(S, L)]
            all_T = [F(w, Y) for w in windows(T, L)]
            C_vals = [F(w, Y) for w in COMMON]
            A_vals = [F(w, Y) for w in P_LIST]
            B_vals = [F(w, Y) for w in Q_LIST]
            check(Counter(all_S) == Counter(C_vals + A_vals),
                  f"D:{name}: multiset normal form at S")
            six_equal = sorted(A_vals) == sorted(B_vals)
            if name == "eq":
                check(six_equal, "D: eq table has equal six-multisets")
            if name == "stamp":
                check(not six_equal, "D: stamp table separates the six-multisets")
            for kind in ("sum", "max", "min", "sorted"):
                zS = agg(all_S, kind)
                zT = agg(all_T, kind)
                if six_equal:
                    check(zS == zT, f"D:{name}:{kind}: six-multiset => blind")
                elif kind == "sorted":
                    check(zS != zT, f"D:{name}:sorted: unequal six-multiset => separates")

# ---------------------------------------------------------------------------
# Block E: semantic mutations.
# ---------------------------------------------------------------------------
start_block("E")
L = 400
v, S, T = pair(L)
h = 3 * L
# (1) one-letter mutation of v in one truth breaks the (L-1)-profile equality.
mut = ("C" if v[0] != "C" else "A") + v[1:]
Sm = mut + "AC" + mut + "GT" + mut + "CA"
Tm = v + "GT" + v + "AC" + v + "CA"
check(Counter(windows(Sm, L - 1)) != Counter(windows(Tm, L - 1)),
      "E: v mutation breaks (L-1)-profile equality")
check(Counter(windows(S, L - 1)) == Counter(windows(T, L - 1)),
      "E: unmutated pair still equal")
# (2) swapping S and T flips the connector matrix.
R_ST, _, _ = connector_matrix(S, T, L)
R_TS, _, _ = connector_matrix(T, S, L)
check(all(R_TS[key] == -R_ST[key] for key in R_ST), "E: R(T,S) = -R(S,T)")
# (3) an injective factor table makes a symmetric score differ at some read.
Y = v + "AC" + v + "GT" + v + "CA"
F_ends = lambda w, y: (w[0], w[-1])
A_vals = sorted(F_ends(w, Y) for w in P_LIST)
B_vals = sorted(F_ends(w, Y) for w in Q_LIST)
check(A_vals != B_vals, "E: ends table has unequal six-multisets")
check(agg([F_ends(w, Y) for w in windows(S, L)], "sorted")
      != agg([F_ends(w, Y) for w in windows(T, L)], "sorted"),
      "E: ends table makes the sorted score differ")
# (4) reversal and letter permutation are not rotations at both lengths.
for L2 in (400, 1000):
    _, S2, _ = pair(L2)
    check(not any(S2[::-1] == rot(S2, r) for r in range(len(S2))),
          f"E{L2}: rev S not a rotation of S")
    check(not any(S2.translate(pi) == rot(S2, r) for r in range(len(S2))),
          f"E{L2}: pi S not a rotation of S")
    check(is_primitive(S2) and is_primitive(S2[::-1]),
          f"E{L2}: S and rev S primitive")
    check(Counter(windows(S2[::-1], L2))
          == Counter(w[::-1] for w in windows(S2, L2)),
          f"E{L2}: L-spectrum of rev S is the reversal of that of S")

# ---------------------------------------------------------------------------
# Block F: two-point arithmetic.
# ---------------------------------------------------------------------------
start_block("F")
for u in range(3, 9):
    check(2 ** (1 - u) < 1, f"F: 2^(1-u) < 1 at u={u}")
    check(2 * (1 - Fraction(1, 2 ** u)) > 1, f"F: 2(1-2^-u) > 1 at u={u}")

BLOCK_COUNTS["F"] = BLOCK[0]
print("BLOCK COUNTS: " + ", ".join(f"{k}={v}" for k, v in BLOCK_COUNTS.items()))

# Pinned total: the count is part of the check.
PINNED = 187
print(f"TOTAL CHECKS: {CHECKS}")
assert CHECKS == PINNED, f"check count changed: {CHECKS} != {PINNED}"
print("ALL CHECKS PASSED")
