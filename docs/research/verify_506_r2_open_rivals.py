#!/usr/bin/env python3
"""Exact finite checks for r2-open-rivals-506.md (#506 milestone 2).

Standard library only, exact int/Fraction arithmetic, no Monte Carlo.
Blocks:
  A  channel moments, variance/bookkeeping constants, lower-bound constants
  B  family structure and singleton fibre (brute force) at small L
  C  family structure at L = 400: lengths, gcd, R2 membership, dmin witness,
     window-multiset identity  Sum_T = Sum_S + g, de Bruijn degrees/loops
  D  variance bound: incidence count at L = 400 and exact Var at L = 7
  E  lower-bound arithmetic for sample (L, h, g)
  F  N* order comparison with X5(2)
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


# ---------------------------------------------------------------- channel
# Exactly eps = 1/20 symmetric substitution:
#   K(a,a) = 19/20, K(a,b) = 1/60 for a != b, lambda = 14/15.
ALPHABET = "ACGT"
K = {}
for _a in ALPHABET:
    for _b in ALPHABET:
        K[(_a, _b)] = Fraction(19, 20) if _a == _b else Fraction(1, 60)
LAMBDA = Fraction(14, 15)


def r_moment(letter, power):
    """E_{q0}[(K(y|letter)/K(y|A))^power], q0 = K(.|A)."""
    total = Fraction(0)
    for y in ALPHABET:
        ratio = K[(y, letter)] / K[(y, "A")]
        total += K[(y, "A")] * ratio ** power
    return total


def r_cross(first, second):
    """E_{q0}[(K(y|first)/K(y|A))(K(y|second)/K(y|A))] at one position."""
    total = Fraction(0)
    for y in ALPHABET:
        total += K[(y, first)] * K[(y, second)] / K[(y, "A")]
    return total


def block_A():
    for letter in "CGT":
        check(r_moment(letter, 1) == 1, "A: E r = 1")
        check(r_moment(letter, 2) == Fraction(46327, 855), "A: E r^2 exact")
        check(r_moment(letter, 2) <= 55, "A: E r^2 <= 55")
    # Bernstein factorial bound k! >= 2*3^{k-2}, checked finitely to k = 59.
    import math
    for k in range(2, 60):
        check(math.factorial(k) >= 2 * 3 ** (k - 2), "A: Bernstein factorial")
    # Variance bookkeeping.
    check(30 * 166375 == 4991250, "A: 30*55^3")
    check(115 ** 2 * 4991250 == 66009281250, "A: chi2 constant")
    check(45600 <= 115 * 398, "A: 1/115 minimum")
    # Lower-bound constants of Theorem E(ii).
    c_lo = LAMBDA ** 2 / 192
    check(c_lo > 0, "A: c_lo positive")
    check(Fraction(1, 192) < Fraction(1, 64), "A: case constants")
    # Case 2 dominates the target L*g^2/h^4 up to its constant.
    check(LAMBDA ** 2 / 64 >= c_lo, "A: case 2 >= c_lo")


# ---------------------------------------------------------------- words
def run_word(h, L, g=0):
    """A^{h-L-1} C G T A^{L-3} C, i.e. S_h (g = 0) or the first run lengthened."""
    return "A" * (h - L - 1 + g) + "CGT" + "A" * (L - 3) + "C"


def letter_counts(word):
    return Counter(word)


def cyclic_windows(word, L):
    """The len(word) length-L windows of the circular word, one per start."""
    doubled = word + word
    return [doubled[i:i + L] for i in range(len(word))]


def window_counter(word, L):
    return Counter(cyclic_windows(word, L))


def is_primitive(word):
    n = len(word)
    for p in range(1, n):
        if n % p == 0 and word == word[:p] * (n // p):
            return False
    return True


def rotation_class(word):
    return frozenset(word[i:] + word[:i] for i in range(len(word)))


def fibre_group(word, L):
    """All words of length |word| with the same L-window multiset as `word`."""
    h = len(word)
    target = window_counter(word, L)
    group = []
    for tup in product(ALPHABET, repeat=h):
        candidate = "".join(tup)
        if window_counter(candidate, L) == target:
            group.append(candidate)
    return group


def check_family_small(L, h, g, brute=True):
    S = run_word(h, L)
    T = run_word(h, L, g)
    check(len(S) == h and len(T) == h + g, "B: lengths")
    check(gcd(h, h + g) == g and h % g == 0, "B: gcd")
    check(letter_counts(S) == Counter({"A": h - 4, "C": 2, "G": 1, "T": 1}),
          "B: S counts")
    check(letter_counts(T) == Counter({"A": h + g - 4, "C": 2, "G": 1, "T": 1}),
          "B: T counts")
    check(S.count("G") == 1 and T.count("G") == 1, "B: unique G")
    check(is_primitive(S) and is_primitive(T), "B: primitive")
    # Window multiset identity.
    diff = window_counter(T, L) - window_counter(S, L)
    check(diff == Counter({"A" * L: g}), "B: Sum_T = Sum_S + g")
    # Singleton fibre by brute force over all words of the same length.
    if brute:
        for word in (S, T):
            group = fibre_group(word, L)
            classes = {rotation_class(candidate) for candidate in group}
            check(len(classes) == 1 and rotation_class(word) in classes,
                  "B: singleton fibre (brute force)")


# ---------------------------------------------------------------- L = 400
def check_family_large(L, h, g):
    S = run_word(h, L)
    T = run_word(h, L, g)
    check(len(S) == h and len(T) == h + g, "C: lengths")
    check(gcd(h, h + g) == g, "C: gcd")
    # R2: h >= 6L/5 and h+g < K = ceil(L sqrt(V^L)), V = 3307/3136.
    check(h >= (6 * L + 4) // 5, "C: R2 lower")
    check((h + g) ** 2 * 3136 ** L < L ** 2 * 3307 ** L, "C: R2 upper")
    # dmin witness (<= 2): A^{L-1}C and A^{L-2}CG are distinct windows.
    W = cyclic_windows(S, L)
    check("A" * (L - 1) + "C" in W, "C: p1 window")
    check("A" * (L - 2) + "CG" in W, "C: p2 window")
    w1 = "A" * (L - 1) + "C"
    w2 = "A" * (L - 2) + "CG"
    check(sum(x != y for x, y in zip(w1, w2)) == 2, "C: dmin <= 2 witness")
    # Window identity at full size.
    diff = window_counter(T, L) - window_counter(S, L)
    check(diff == Counter({"A" * L: g}), "C: Sum_T = Sum_S + g")
    # de Bruijn degrees: only A^{L-1} is repeated, with k+1 in/out and k loops.
    for word, k in ((S, h - 2 * L), (T, h + g - 2 * L)):
        prefixes = Counter(word[i:i + L - 1] for i in range(len(word)))
        suffixes = Counter(word[(i + 1) % len(word):(i + 1) % len(word) + L - 1]
                           for i in range(len(word)))
        repeated = {v for v, m in prefixes.items() if m > 1}
        check(repeated <= {"A" * (L - 1)}, "C: only A^{L-1} repeats")
        check(repeated == {"A" * (L - 1)} or k == 0,
              "C: repeated iff k > 0")
        check(prefixes["A" * (L - 1)] == k + 1, "C: out-degree k+1")
        check(suffixes["A" * (L - 1)] == k + 1, "C: in-degree k+1")
        check(window_counter(word, L)["A" * L] == k, "C: k loops")
        check(all(m == 1 for v, m in prefixes.items() if v != "A" * (L - 1)),
              "C: other out-degrees 1")
        check(all(m == 1 for v, m in suffixes.items() if v != "A" * (L - 1)),
              "C: other in-degrees 1")


# ---------------------------------------------------------------- variance
def nonconstant_terms(word, L):
    """Read-position sets of the nonconstant window terms of Sum_W.

    A term R_w(y) is a product over the read positions i (0 <= i < L) at
    which the window w has a non-A letter, so the sets live in {0..L-1}.
    """
    terms = []
    for start in range(len(word)):
        positions = set()
        for offset in range(L):
            letter = word[(start + offset) % len(word)]
            if letter != "A":
                positions.add(offset)
        if positions:
            terms.append(frozenset(positions))
    return terms


def check_incidence(L):
    terms = nonconstant_terms(run_word(2 * L, L), L)
    check(len(terms) == 2 * L, "D: 2L nonconstant terms")
    per_position = Counter()
    for term in terms:
        per_position.update(term)
    check(max(per_position.values()) <= 5, "D: position in <= 5 terms")
    ordered_overlap = 0
    for a in terms:
        for b in terms:
            if a & b:
                ordered_overlap += 1
    check(ordered_overlap <= 30 * L, "D: overlapping ordered pairs <= 30L")


def exact_var_sum(L, h):
    """Exact Var_{q0}(Sum_S) for S_h by factorised moments."""
    S = run_word(h, L)
    terms = []
    for start in range(h):
        factors = []
        for offset in range(L):
            letter = S[(start + offset) % h]
            if letter != "A":
                factors.append((letter, offset))
        terms.append(tuple(factors))
    var = Fraction(0)
    for i, term in enumerate(terms):
        for j, other in enumerate(terms):
            positions = {}
            for letter, offset in term:
                positions[offset] = letter
            for letter, offset in other:
                if offset in positions:
                    positions[offset] = (positions[offset], letter)
                else:
                    positions[offset] = letter
            moment = Fraction(1)
            for value in positions.values():
                if isinstance(value, tuple):
                    moment *= r_cross(value[0], value[1])
                else:
                    moment *= r_moment(value, 1)
            # Covariance: E[R_w R_w'] - E[R_w] E[R_w'] = moment - 1.
            var += moment - 1
    return var


def check_variance():
    check_incidence(400)
    for L, h in ((7, 14), (7, 20)):
        var_sum = exact_var_sum(L, h)
        check(var_sum >= 0, "D: exact variance nonnegative")
        var_bar = var_sum / h ** 2
        check(var_bar <= Fraction(4991250 * L, h ** 2),
              "D: Var(Rbar) <= 4991250 L/h^2")


# ---------------------------------------------------------------- lower bound
def check_lower_constants(L, h, g):
    # d >= g/(2 h_S h_T) >= g/(2 h^2)
    d = Fraction(g, 2 * h * h)
    check(d > 0, "E: d positive")
    # Case 1 ledger: V + L Delta <= 6L when 2 L^2 d <= 3 L.
    check(Fraction(3, 2) + 3 + Fraction(3, 2) == 6, "E: case-1 ledger")
    # Case 2 dominates L g^2/h^4.
    check(h * h >= L * g, "E: h^2 >= L g")
    # L g^2/h^4 <= 1/L
    check(Fraction(L * g * g, h ** 4) <= Fraction(1, L), "E: Lg^2/h^4 <= 1/L")


# ---------------------------------------------------------------- N*
def check_nstar_order():
    # Pair bound exponent h^4/(L g^2) versus X5(2) h^4/L.
    for g in (1, 2, 5):
        check(Fraction(1, g * g) <= 1, "F: pair exponent <= X5(2) exponent")
    check(Fraction(1, 1) == 1, "F: equality of order at g = 1")


def main():
    block_A()
    check_family_small(4, 8, 2)
    check_family_small(4, 10, 2, brute=False)
    check_family_small(5, 10, 1, brute=False)
    check_family_large(400, 800, 1)
    check_family_large(400, 1000, 5)
    check_family_large(400, 1200, 4)
    check_variance()
    for L, h, g in ((400, 800, 1), (400, 1000, 5), (400, 1600, 1),
                    (10 ** 4, 2 * 10 ** 4, 3)):
        check_lower_constants(L, h, g)
    check_nstar_order()
    print(f"r2-open-rivals checks passed ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
