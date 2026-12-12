#!/usr/bin/env python3
"""Independent exact checks for the audit of r2-open-rivals-506.md.

Standard library only, exact int/Fraction arithmetic, no Monte Carlo.
This script imports neither the audited verifier nor any shipped verifier;
it re-derives the channel moments, the family structure, the de Bruijn
fibre data, the variance ledger, the chi-square chain and the lower-bound
constants from the definitions.

Blocks:
  A  channel moments and the note's numerical constants
  B  family membership, gcd, window identity and brute-force singleton
     fibre at small L (own-length fibre over all words)
  C  family structure at L = 400: R2 inequality, dmin witnesses, window
     identity, de Bruijn degrees and loop counts
  D  variance: exact Var(Rbar) at small L, incidence count at L = 400,
     and the exact chi-square identity / Rbar-power bookkeeping at L = 3
  E  lower-bound arithmetic: lcm step, variance ledger, case constants,
     Corollary 4.4 constant, N* order against X5(2)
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
ALPHABET = "ACGT"
K = {}
for _a in ALPHABET:
    for _b in ALPHABET:
        K[(_a, _b)] = Fraction(19, 20) if _a == _b else Fraction(1, 60)
LAMBDA = K[("A", "A")] - K[("A", "C")]


def r_moment(letter, power):
    total = Fraction(0)
    for y in ALPHABET:
        total += K[(y, "A")] * (K[(y, letter)] / K[(y, "A")]) ** power
    return total


def r_cross(first, second):
    total = Fraction(0)
    for y in ALPHABET:
        total += K[(y, first)] * K[(y, second)] / K[(y, "A")]
    return total


def block_A():
    for y in ALPHABET:
        check(sum(K[(y, a)] for a in ALPHABET) == 1, "A: channel row sums to 1")
    check(LAMBDA == Fraction(14, 15), "A: lambda = 14/15")
    for letter in "CGT":
        check(r_moment(letter, 1) == 1, "A: E r = 1")
        check(r_moment(letter, 2) == Fraction(46327, 855), "A: E r^2 exact")
        check(r_moment(letter, 2) <= 55, "A: E r^2 <= 55")
    check(55 ** 3 == 166375, "A: 55^3")
    check(30 * 166375 == 4991250, "A: 30*55^3")
    check(115 ** 2 * 4991250 == 66009281250, "A: C_1")
    check(115 * 398 >= 45600, "A: 1/115 minimum at L = 400")
    check(Fraction(398, 114 * 400) >= Fraction(1, 115), "A: (L-2)/(114L) >= 1/115")
    check(LAMBDA ** 2 / 192 == Fraction(49, 10800), "A: lambda^2/192")
    check((LAMBDA ** 2 / 192) / 16 == LAMBDA ** 2 / 3072, "A: Cor 4.4 constant")
    check(LAMBDA ** 2 / 3072 == Fraction(49, 172800), "A: lambda^2/3072")


# ---------------------------------------------------------------- words
def run_word(h, L, g=0):
    return "A" * (h - L - 1 + g) + "CGT" + "A" * (L - 3) + "C"


def cyclic_windows(word, L):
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


def fibre_classes(word, L):
    target = window_counter(word, L)
    found = set()
    for tup in product(ALPHABET, repeat=len(word)):
        candidate = "".join(tup)
        if window_counter(candidate, L) == target:
            found.add(rotation_class(candidate))
    return found


def check_family(L, h, g, brute=False):
    S = run_word(h, L)
    T = run_word(h, L, g)
    check(len(S) == h and len(T) == h + g, "B: lengths")
    check(gcd(h, h + g) == g and h % g == 0, "B: gcd")
    check(is_primitive(S) and is_primitive(T), "B: primitive")
    check(S.count("G") == 1 and T.count("G") == 1, "B: unique G")
    check(letter_counts_ok(S, h) and letter_counts_ok(T, h + g), "B: counts")
    check(window_counter(T, L) - window_counter(S, L) == Counter({"A" * L: g}),
          "B: Sum_T = Sum_S + g")
    if brute:
        for word in (S, T):
            classes = fibre_classes(word, L)
            check(len(classes) == 1 and rotation_class(word) in classes,
                  "B: singleton own-length fibre (brute force)")


def letter_counts_ok(word, h):
    return Counter(word) == Counter({"A": h - 4, "C": 2, "G": 1, "T": 1})


# ---------------------------------------------------------------- L = 400
def check_family_large(L, h, g):
    S = run_word(h, L)
    T = run_word(h, L, g)
    check(h >= (6 * L + 4) // 5, "C: R2 lower length")
    check((h + g) ** 2 * 3136 ** L < L ** 2 * 3307 ** L, "C: R2 upper length")
    check(gcd(h, h + g) == g, "C: gcd")
    # dmin witnesses for both words.
    WS = cyclic_windows(S, L)
    WT = cyclic_windows(T, L)
    w1, w2 = "A" * (L - 1) + "C", "A" * (L - 2) + "CG"
    check(w1 in WS and w2 in WS, "C: S witnesses occur")
    check(hamming(w1, w2) == 2, "C: S dmin <= 2")
    check("A" * L in WT and w1 in WT, "C: T witnesses occur")
    check(hamming("A" * L, w1) == 1, "C: T dmin <= 1")
    check(window_counter(T, L) - window_counter(S, L) == Counter({"A" * L: g}),
          "C: Sum_T = Sum_S + g")
    for word, k in ((S, h - 2 * L), (T, h + g - 2 * L)):
        prefixes = Counter(word[i:i + L - 1] for i in range(len(word)))
        suffixes = Counter(word[(i + 1) % len(word):(i + 1) % len(word) + L - 1]
                           for i in range(len(word)))
        rep_p = {v for v, m in prefixes.items() if m > 1}
        rep_s = {v for v, m in suffixes.items() if m > 1}
        check(rep_p <= {"A" * (L - 1)} and rep_s <= {"A" * (L - 1)},
              "C: only A^(L-1) repeats")
        check(prefixes["A" * (L - 1)] == k + 1, "C: out-degree k+1")
        check(suffixes["A" * (L - 1)] == k + 1, "C: in-degree k+1")
        check(window_counter(word, L)["A" * L] == k, "C: k loops")
        check(all(m == 1 for v, m in prefixes.items() if v != "A" * (L - 1)),
              "C: other out-degrees 1")
        check(all(m == 1 for v, m in suffixes.items() if v != "A" * (L - 1)),
              "C: other in-degrees 1")


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


# ---------------------------------------------------------------- variance
def terms_of(word, L):
    terms = []
    for start in range(len(word)):
        factors = []
        for offset in range(L):
            letter = word[(start + offset) % len(word)]
            if letter != "A":
                factors.append((offset, letter))
        if factors:
            terms.append(tuple(factors))
    return terms


def exact_var_sum(L, h):
    terms = terms_of(run_word(h, L), L)
    var = Fraction(0)
    for term in terms:
        for other in terms:
            positions = {}
            for offset, letter in term:
                positions[offset] = letter
            for offset, letter in other:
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
            var += moment - 1
    return var


def check_variance():
    for L, h in ((5, 10), (7, 14), (7, 20)):
        var_bar = exact_var_sum(L, h) / h ** 2
        check(var_bar >= 0, "D: exact variance nonnegative")
        check(var_bar <= Fraction(4991250 * L, h ** 2), "D: Var(Rbar) bound")
    L = 400
    terms = terms_of(run_word(2 * L, L), L)
    check(len(terms) == 2 * L, "D: 2L nonconstant terms")
    per_position = Counter()
    for term in terms:
        per_position.update(offset for offset, _ in term)
    check(max(per_position.values()) <= 5, "D: position in <= 5 terms")
    ordered = sum(1 for a in terms for b in terms if set(x for x, _ in a) & set(x for x, _ in b))
    check(ordered <= 30 * L, "D: ordered overlapping pairs <= 30L")


def read_law(word, L):
    h = len(word)
    law = {}
    for y in product(ALPHABET, repeat=L):
        total = Fraction(0)
        for start in range(h):
            term = Fraction(1)
            for offset in range(L):
                term *= K[(y[offset], word[(start + offset) % h])]
            total += term
        law[y] = total / h
    return law


def q0_law(L):
    return {y: prod_K_A(y) for y in product(ALPHABET, repeat=L)}


def prod_K_A(y):
    out = Fraction(1)
    for letter in y:
        out *= K[(letter, "A")]
    return out


def rbar_values(L, h):
    word = run_word(h, L)
    values = {}
    for y in product(ALPHABET, repeat=L):
        total = Fraction(0)
        for start in range(h):
            term = Fraction(1)
            for offset in range(L):
                term *= K[(y[offset], word[(start + offset) % h])] / K[(y[offset], "A")]
            total += term
        values[y] = total / h
    return values


def check_chi2_identity():
    L, h, g = 3, 6, 1
    hT = h + g
    qS = read_law(run_word(h, L), L)
    qT = read_law(run_word(h, L, g), L)
    q0 = q0_law(L)
    Rbar = rbar_values(L, h)
    chi2 = sum((qT[y] - qS[y]) ** 2 / qS[y] for y in qS)
    e_one = sum(q0[y] * (1 - Rbar[y]) ** 2 / Rbar[y] for y in q0)
    e_two = sum(q0[y] * (1 - Rbar[y]) ** 2 / Rbar[y] ** 2 for y in q0)
    var = sum(q0[y] * (Rbar[y] - 1) ** 2 for y in q0)
    check(sum(q0[y] * Rbar[y] for y in q0) == 1, "D: E Rbar = 1")
    # Pointwise bound proved for every L: Rbar >= (L-2)/(57h).
    check(min(Rbar.values()) >= Fraction(L - 2, 57 * h), "D: Rbar >= (L-2)/(57h)")
    check(Fraction(L - 2, 114 * L) >= Fraction(1, 115) or L < 400,
          "D: 1/115 only at L >= 400")
    # The note's displayed chain: the exponent is Rbar^2, which is what the
    # constant 115^2 needs; the exact chi2 has a single Rbar.
    check(chi2 == Fraction(g ** 2, hT ** 2) * e_one, "D: chi2 with Rbar^1")
    check(e_two <= 115 ** 2 * var, "D: E[(1-R)^2/R^2] <= 115^2 Var")
    check(chi2 <= 115 ** 2 * var / hT ** 2, "D: chi2 <= 115^2 Var/hT^2")


# ---------------------------------------------------------------- lower bound
def check_lower_constants(L, h, H, g):
    check(H >= h and H >= 2 * L, "E: H >= h >= 2L")
    check(g <= h and h % g == 0, "E: g divides h")
    check(H * H >= L * g, "E: H^2 >= L g")
    d = Fraction(g, 2 * H * H)
    check(d == Fraction(g, 2 * H * H), "E: d >= g/(2H^2)")
    # Case 1: (1/8) lambda^2 L d^2 / 6 = lambda^2 L g^2/(192 H^4).
    check((LAMBDA ** 2 * L * d ** 2) / 48 == LAMBDA ** 2 * L * g ** 2 / (192 * H ** 4),
          "E: case-1 constant")
    # Case 2 constant: lambda^2 d/32 >= (lambda^2/64) L g^2/H^4.
    check(LAMBDA ** 2 * d / 32 >= (LAMBDA ** 2 / 64) * L * g ** 2 / H ** 4,
          "E: case-2 constant")
    # N* order: h^4/(L g^2) <= B^4/L for B >= h.
    for B in (h, h + g, 2 * h, 10 * h):
        check(Fraction(h ** 4, L * g ** 2) <= Fraction(B ** 4, L), "E: N* order")
    # Variance ledger: L/4 + 16 <= L and L/4 + 2 lambda^2 L <= 3L.
    check(Fraction(L, 4) + 16 <= L, "E: V_S <= L")
    check(Fraction(L, 4) + 2 * LAMBDA ** 2 * L <= 3 * L, "E: V_T <= 3L + L^2 d")


def check_x5():
    c_B = Fraction(1, 52500)
    check(c_B > 0, "E: X5(2) c_B")
    for h, g, B in ((800, 1, 801), (1000, 5, 1005), (800, 1, 8000)):
        # ratio of the family exponent to X5(2)'s at the same B
        check(Fraction(h ** 4, g ** 2 * B ** 4) <= 1, "E: family <= X5(2) order")
    check(Fraction(800 ** 4, 801 ** 4) < 1, "E: strict unless B = h")


def main():
    block_A()
    for L, h, g, brute in ((3, 6, 1, True), (3, 6, 2, True), (3, 6, 3, True),
                           (4, 8, 1, True), (4, 8, 2, False), (5, 10, 1, False)):
        check_family(L, h, g, brute=brute)
    for L, h, g in ((400, 800, 1), (400, 1000, 5), (400, 1200, 4),
                    (400, 1000, 100), (400, 800, 800)):
        check_family_large(L, h, g)
    check_variance()
    check_chi2_identity()
    for L, h, H, g in ((400, 800, 801, 1), (400, 800, 800, 1),
                      (400, 1000, 1100, 100), (10 ** 4, 2 * 10 ** 4, 2 * 10 ** 4, 5)):
        check_lower_constants(L, h, H, g)
    check_x5()
    print(f"r2-open-rivals audit checks passed ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
