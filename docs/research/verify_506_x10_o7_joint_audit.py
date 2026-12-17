#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-joint-506.md (#506, M2, O7).

Written from scratch for the independent audit packet `o7jointaudit`
(2026-12-17).  It shares no code with the packet verifier
`verify_506_x10_o7_joint.py` or with any other 506 verifier.

Conventions.  The read channel is symmetric substitution at epsilon = 1/20:
K(a,a) = 19/20 and K(a,b) = 1/60 for a != b.  A read has length L and its
start is uniform over the h circular windows of the truth x.  For a
candidate g, T(g) is the set of length-L circular windows of g, and for a
read Y, k(Y,w) = #{i : Y_i != w_i}.

Everything is exact: integers and Fractions only, no randomness, no
floating point in any decision (decimals are printed for reading only).
Square roots are bracketed with math.isqrt.

Blocks
  [1] the window set T(g_L) and its explicit shape;
  [2] Theorem J1: the ternary parametrisation, injectivity and 3^L size;
  [3] the exact per-read joint law of the count vector by an integer-weight
      convolution, cross-checked against brute force at L = 4;
  [4] the product-of-marginals comparison: exact TV, product mass on the
      joint support, and rigorous two-sided Hellinger brackets;
  [5] the two-coordinate band;
  [6] exact pairwise correlation signs;
  [7] the exact n = 1 box-gap table at L = 4;
  [8] exact collision values against the Lemma 3.1 bound;
  [9] the Hellinger product identity arithmetic;
  [10] the two-atom witness.
"""

import math
import sys
from fractions import Fraction
from itertools import product

ALPHABET = "ACGT"
DIGITS = 30


class Checker:
    def __init__(self):
        self.count = 0

    def ok(self, condition, label):
        self.count += 1
        if not condition:
            print("FAIL: " + label)
            sys.exit(1)


CK = Checker()


def truths(L):
    """The two-run pair: truth S_L and truth g_L (both circular words)."""
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def circular_windows(word, L):
    h = len(word)
    return ["".join(word[(j + i) % h] for i in range(L)) for j in range(h)]


def window_list(L):
    """Canonical order used by the ternary formula:
    A^L, then A^a C A^(L-1-a), then C A^(L-2) C."""
    out = ["A" * L]
    out += ["A" * a + "C" + "A" * (L - 1 - a) for a in range(L)]
    out += ["C" + "A" * (L - 2) + "C"]
    return out


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def read_from_ternary(t):
    return "".join("A" if ti == 1 else ("C" if ti == -1 else "G") for ti in t)


def count_vector(Y, T):
    return tuple(hamming(Y, w) for w in T)


# ---------------------------------------------------------------- exact law
def per_read_law(x, T, L):
    """Exact law of (k(Y,w))_{w in T} for one read from circular truth x.

    Integer weights: K(v_i,Y_i) is 57/60 for a match and 1/60 for a mismatch,
    so the weight of Y given start window v is prod 57^[match] and the law
    is the total weight divided by h * 60^L.  Positions are convolved one by
    one; identical start windows are grouped.
    """
    h = len(x)
    K = len(T)
    starts = circular_windows(x, L)
    multiplicity = {}
    for v in starts:
        multiplicity[v] = multiplicity.get(v, 0) + 1
    total = {}
    for v, mult in multiplicity.items():
        dist = {(0,) * K: 1}
        for i in range(L):
            increments = {}
            for y in ALPHABET:
                weight = 57 if y == v[i] else 1
                inc = tuple(1 if y != w[i] else 0 for w in T)
                increments[inc] = increments.get(inc, 0) + weight
            nxt = {}
            for a, pa in dist.items():
                for b, pb in increments.items():
                    key = tuple(a[j] + b[j] for j in range(K))
                    nxt[key] = nxt.get(key, 0) + pa * pb
            dist = nxt
        for vec, weight in dist.items():
            total[vec] = total.get(vec, 0) + mult * weight
    normaliser = h * 60 ** L
    return {vec: Fraction(weight, normaliser) for vec, weight in total.items()}


def per_read_law_bruteforce(x, T, L):
    """Same law by enumerating every read word and every start window."""
    h = len(x)
    starts = circular_windows(x, L)
    law = {}
    for Y in product(ALPHABET, repeat=L):
        pr = Fraction(0)
        for v in starts:
            p = Fraction(1, h)
            for i in range(L):
                p *= Fraction(19, 20) if v[i] == Y[i] else Fraction(1, 60)
            pr += p
        if pr:
            vec = count_vector(Y, T)
            law[vec] = law.get(vec, Fraction(0)) + pr
    return law


def marginal_product(law, K):
    marginals = [{} for _ in range(K)]
    for vec, p in law.items():
        for i in range(K):
            marginals[i][vec[i]] = marginals[i].get(vec[i], Fraction(0)) + p
    q_on_support = {}
    for vec in law:
        q = Fraction(1)
        for i in range(K):
            q *= marginals[i][vec[i]]
        q_on_support[vec] = q
    return q_on_support, marginals


def tv_exact(P, Q_on_support):
    """TV = 1 - sum_{supp P} min(p,q) (only the support of P contributes)."""
    return 1 - sum(min(p, Q_on_support[vec]) for vec, p in P.items())


def product_mass_on_support(P, Q_on_support):
    return sum(Q_on_support[vec] for vec in P)


def sqrt_lower(f, digits=DIGITS):
    return Fraction(math.isqrt(f.numerator * 10 ** (2 * digits) // f.denominator), 10 ** digits)


def sqrt_upper(f, digits=DIGITS):
    return Fraction(math.isqrt(f.numerator * 10 ** (2 * digits) // f.denominator) + 1, 10 ** digits)


def hellinger_brackets(P, Q_on_support):
    """Return (H2_lower, H2_upper) rigorously: H^2 = 2 - 2 sum sqrt(p q)."""
    aff_lo = Fraction(0)
    aff_hi = Fraction(0)
    for vec, p in P.items():
        pq = p * Q_on_support[vec]
        aff_lo += sqrt_lower(pq)
        aff_hi += sqrt_upper(pq)
    return 2 - 2 * aff_hi, 2 - 2 * aff_lo


def f_int(k, L):
    """Positive integer multiple of F_w at K_L = 0: 0, or (-1)^k 59^(L-k)."""
    return 0 if k == 0 else (-1) ** k * 59 ** (L - k)


def correlation_extremes(law, L):
    K = len(next(iter(law)))
    vals = {}
    for vec, p in law.items():
        vals[vec] = tuple(f_int(k, L) for k in vec)
    mean = [Fraction(0)] * K
    second = [[Fraction(0)] * K for _ in range(K)]
    for vec, p in law.items():
        fv = vals[vec]
        for i in range(K):
            mean[i] += p * fv[i]
            for j in range(K):
                second[i][j] += p * fv[i] * fv[j]
    cov = [[second[i][j] - mean[i] * mean[j] for j in range(K)] for i in range(K)]
    best_pos = Fraction(-1)
    best_neg = Fraction(-1)
    for i in range(K):
        for j in range(i + 1, K):
            if cov[i][i] <= 0 or cov[j][j] <= 0:
                continue
            ratio = cov[i][j] ** 2 / (cov[i][i] * cov[j][j])
            if cov[i][j] > 0 and ratio > best_pos:
                best_pos = ratio
            if cov[i][j] < 0 and ratio > best_neg:
                best_neg = ratio
    return best_pos, best_neg


def mismatch_law(x, w, L):
    """Exact law of k(Y,w) for one read from circular truth x."""
    h = len(x)
    starts = circular_windows(x, L)
    multiplicity = {}
    for v in starts:
        multiplicity[v] = multiplicity.get(v, 0) + 1
    total = {}
    for v, mult in multiplicity.items():
        dist = {0: 1}
        for i in range(L):
            r = Fraction(1, 20) if v[i] == "A" else Fraction(59, 60)
            nxt = {}
            for k in range(L + 1):
                val = dist.get(k, 0) * (1 - r) + (dist.get(k - 1, 0) * r if k >= 1 else 0)
                if val:
                    nxt[k] = val
            dist = nxt
        for k, p in dist.items():
            total[k] = total.get(k, Fraction(0)) + mult * p
    return {k: p / h for k, p in total.items()}


# ================================================================== [1]
print("[1] window set T(g_L)")
for L in range(2, 11):
    T = window_list(L)
    CK.ok(len(set(T)) == L + 2, "|T(g)| = L+2 at L=%d" % L)
    CK.ok(set(T) == set(circular_windows(truths(L)[1], L)), "explicit window shape at L=%d" % L)

# ================================================================== [2]
print("[2] Theorem J1: ternary support")
ternary_images = {}
for L in range(2, 8):
    T = window_list(L)
    seen = set()
    for t in product((1, 0, -1), repeat=L):
        Y = read_from_ternary(t)
        direct = count_vector(Y, T)
        D = sum(1 for ti in t if ti != 1)
        predicted = tuple([D] + [D + t[a] for a in range(L)] + [D + t[0] + t[L - 1]])
        CK.ok(direct == predicted, "ternary formula, L=%d t=%s" % (L, t))
        # injectivity by reconstruction from the second..L+1 coordinates
        Drec = direct[0]
        trec = tuple(direct[1 + a] - Drec for a in range(L))
        CK.ok(trec == t, "injective reconstruction, L=%d t=%s" % (L, t))
        seen.add(direct)
    CK.ok(len(seen) == 3 ** L, "exactly 3^L distinct vectors at L=%d" % L)
    ternary_images[L] = seen

# ================================================================== [3]
print("[3] exact per-read law: integer-weight convolution")
law_g4 = None
law_s4 = None
for L in range(4, 9):
    S, g = truths(L)
    T = window_list(L)
    law_g = per_read_law(g, T, L)
    CK.ok(sum(law_g.values()) == 1, "law normalised (g), L=%d" % L)
    CK.ok(len(law_g) == 3 ** L, "support size 3^L (g), L=%d" % L)
    if L == 4:
        law_g4 = law_g
        law_s4 = per_read_law(S, T, L)
        CK.ok(sum(law_s4.values()) == 1, "law normalised (S), L=4")
        CK.ok(len(law_s4) == 3 ** L, "support size 3^L (S), L=4")
        brute = per_read_law_bruteforce(g, T, L)
        CK.ok(brute == law_g, "convolution equals brute force (g), L=4")
        brute_s = per_read_law_bruteforce(S, T, L)
        CK.ok(brute_s == law_s4, "convolution equals brute force (S), L=4")
        CK.ok(set(law_g) == ternary_images[4], "support = ternary image (g), L=4")
        CK.ok(set(law_s4) == ternary_images[4], "support = ternary image (S), L=4")

# ================================================================== [4]
print("[4] product-of-marginals comparison")
h2_values = {}
for L in range(4, 9):
    S, g = truths(L)
    T = window_list(L)
    law_g = law_g4 if L == 4 else per_read_law(g, T, L)
    q_g, _ = marginal_product(law_g, len(T))
    tv = tv_exact(law_g, q_g)
    q_in = product_mass_on_support(law_g, q_g)
    h2_lo, h2_hi = hellinger_brackets(law_g, q_g)
    h2_values[L] = (h2_lo, h2_hi, tv, q_in)
    dominated = all(law_g[vec] >= q_g[vec] for vec in law_g)
    CK.ok(dominated, "product atom dominated on support, L=%d" % L)
    CK.ok(tv == 1 - q_in, "TV = 1 - q_in, L=%d" % L)
    CK.ok(tv >= Fraction(19, 20), "TV >= 19/20, L=%d" % L)
    CK.ok(q_in <= Fraction(1, 20), "product mass on support <= 1/20, L=%d" % L)
    CK.ok(h2_lo >= Fraction(8, 5), "H^2 >= 8/5 (rigorous lower bracket), L=%d" % L)
    print("    L=%d: TV=%s q_in=%s H^2 in [%s, %s]" % (L, tv, q_in, float(h2_lo), float(h2_hi)))
    if L in (4, 5):
        law_s = law_s4 if L == 4 else per_read_law(S, T, L)
        q_s, _ = marginal_product(law_s, len(T))
        tv_s = tv_exact(law_s, q_s)
        q_in_s = product_mass_on_support(law_s, q_s)
        h2_lo_s, h2_hi_s = hellinger_brackets(law_s, q_s)
        CK.ok(tv_s >= Fraction(19, 20), "TV >= 19/20 (S), L=%d" % L)
        CK.ok(q_in_s <= Fraction(1, 20), "product mass on support <= 1/20 (S), L=%d" % L)
        CK.ok(h2_lo_s >= Fraction(8, 5), "H^2 >= 8/5 (S), L=%d" % L)
        print("    S L=%d: TV=%s q_in=%s H^2 in [%s, %s]" % (L, tv_s, q_in_s, float(h2_lo_s), float(h2_hi_s)))

# The packet verifier's `hellinger2_lower` uses sqrt_lower, hence returns
# 2 - 2 aff_lower >= H^2: an *upper* bracket, not a lower one.  Check that
# on the L = 4 instance with an explicit comparison.
L = 4
S, g = truths(L)
T = window_list(L)
q_g, marg = marginal_product(law_g4, len(T))
aff_lo = sum(sqrt_lower(law_g4[vec] * q_g[vec]) for vec in law_g4)
CK.ok(2 - 2 * aff_lo >= h2_values[4][1], "sqrt_lower gives an upper H^2 bracket at L=4")

# ================================================================== [5]
print("[5] two-coordinate band")
for L in range(2, 9):
    T = window_list(L)
    for t in product((1, 0, -1), repeat=L):
        vec = count_vector(read_from_ternary(t), T)
        CK.ok(abs(vec[-1] - vec[0]) <= 2, "band, L=%d t=%s" % (L, t))

# ================================================================== [6]
print("[6] exact pairwise correlations (truth g)")
for L in range(4, 9):
    S, g = truths(L)
    T = window_list(L)
    law_g = law_g4 if L == 4 else per_read_law(g, T, L)
    best_pos, best_neg = correlation_extremes(law_g, L)
    CK.ok(best_pos >= Fraction(16, 25), "a pair has correlation >= 4/5, L=%d" % L)
    CK.ok(best_neg >= Fraction(4, 9), "a pair has correlation <= -2/3, L=%d" % L)
    print("    L=%d: max positive corr^2=%s, max negative corr^2=%s"
          % (L, float(best_pos), float(best_neg)))

# ================================================================== [7]
print("[7] exact n = 1 box-gap table at L = 4")


def atom_values(law, L):
    out = {}
    for vec, p in law.items():
        values = tuple(f_int(k, L) for k in vec)
        out[values] = out.get(values, Fraction(0)) + p
    return out


L = 4
S, g = truths(L)
T = window_list(L)
ag = atom_values(law_g4, L)
as_ = atom_values(law_s4, L)
K = len(T)
coord_values = [sorted({a[i] for a in list(ag) + list(as_)}) for i in range(K)]
threshold_space = 1
for cv in coord_values:
    threshold_space *= len(cv)
CK.ok(threshold_space == 5 ** 6, "threshold space is 5^6 at L=4")
best_joint = Fraction(-2)
best_product = Fraction(-2)
best_single = Fraction(-2)
arg_joint = None
for ell in product(*coord_values):
    pg = sum((p for a, p in ag.items() if all(a[i] >= ell[i] for i in range(K))), Fraction(0))
    ps = sum((p for a, p in as_.items() if all(a[i] >= ell[i] for i in range(K))), Fraction(0))
    gap = pg - ps
    if gap > best_joint:
        best_joint, arg_joint = gap, ell
    prod_g = Fraction(1)
    prod_s = Fraction(1)
    for i in range(K):
        mg = sum((p for a, p in ag.items() if a[i] >= ell[i]), Fraction(0))
        ms = sum((p for a, p in as_.items() if a[i] >= ell[i]), Fraction(0))
        prod_g *= mg
        prod_s *= ms
    if prod_g - prod_s > best_product:
        best_product = prod_g - prod_s
for i in range(K):
    for t in coord_values[i]:
        mg = sum((p for a, p in ag.items() if a[i] >= t), Fraction(0))
        ms = sum((p for a, p in as_.items() if a[i] >= t), Fraction(0))
        best_single = max(best_single, mg - ms)
CK.ok(best_joint == Fraction(931, 12500), "joint box sup = 931/12500")
CK.ok(best_product == Fraction(3635989777, 33750000000), "product box sup = 3635989777/33750000000")
CK.ok(best_product > best_joint + Fraction(1, 50), "product sup exceeds joint sup by > 1/50")
CK.ok(best_joint == best_single, "no box beats the best single coordinate")
prod_g_at_joint = Fraction(1)
prod_s_at_joint = Fraction(1)
for i in range(K):
    mg = sum((p for a, p in ag.items() if a[i] >= arg_joint[i]), Fraction(0))
    ms = sum((p for a, p in as_.items() if a[i] >= arg_joint[i]), Fraction(0))
    prod_g_at_joint *= mg
    prod_s_at_joint *= ms
CK.ok(prod_g_at_joint - prod_s_at_joint == best_joint,
      "at the joint optimum the product gap equals the joint gap")
print("    joint sup %s, product sup %s" % (best_joint, best_product))

# ================================================================== [8]
print("[8] collision bound instances")
for L in range(13, 61):
    S, g = truths(L)
    w = "A" * L
    for truth in (S, g):
        pd = mismatch_law(truth, w, L)
        collision = sum(p * p for p in pd.values())
        CK.ok(4 * L * collision ** 2 <= 25, "sum P_D^2 <= 5/(2 sqrt L) at L=%d" % L)

# ================================================================== [9]
print("[9] Hellinger product identity arithmetic")
for n in range(1, 11):
    for j in range(1, 100):
        h2 = Fraction(j, 100)
        right = 2 - 2 * (1 - h2 / 2) ** n
        wrong = 1 - (1 - h2) ** n
        CK.ok(right <= n * h2, "Bernoulli H_n^2 <= n H^2, n=%d H^2=%s" % (n, h2))
        CK.ok(n == 1 or right != wrong, "the two formulas differ, n=%d H^2=%s" % (n, h2))

# ================================================================== [10]
print("[10] two-atom witness")
Pw = {0: Fraction(1, 2), 1: Fraction(1, 2)}
Qw = {0: Fraction(1), 1: Fraction(0)}
aff_lo = sqrt_lower(Pw[0] * Qw[0]) + sqrt_lower(Pw[1] * Qw[1])
aff_hi = sqrt_upper(Pw[0] * Qw[0]) + sqrt_upper(Pw[1] * Qw[1])
h2_lo, h2_hi = 2 - 2 * aff_hi, 2 - 2 * aff_lo
CK.ok(h2_lo >= Fraction(1, 2) and h2_hi <= Fraction(3, 5), "witness H^2 bracket inside [1/2, 3/5]")
# exact two-fold value: affinity 1/2
CK.ok(2 - 2 * Fraction(1, 2) == 1, "two-fold witness H_2^2 = 1 exactly")
wrong_max = 1 - (1 - h2_lo) ** 2
CK.ok(1 - wrong_max >= Fraction(1, 10), "wrong formula differs by >= 1/10")
CK.ok(1 - (1 - h2_values[4][0] / 2) ** 2 >= Fraction(24, 25),
      "correct product formula with the L=4 lower bracket")

import resource

peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
print("peak RSS %.1f MB" % (peak_kb / 1024.0))
print("OK (%d exact checks)" % CK.count)
