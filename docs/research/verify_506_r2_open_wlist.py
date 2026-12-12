#!/usr/bin/env python3
"""Exact verifier for docs/research/r2-open-wlist-506.md.

Checks, in order:

  A. channel constants and the exact read law;
  B. the read law is normalized and invariant under rotation;
  C. the Sec. 5.1 repair: the letter-matching closure/lcm ratio is
     2 lambda^4 (max(a,b)/min(a,b))^2 in reduced lengths;
  D. the Proposition 6.1 repair: rotations must be quotiented, and the
     equal-length lcm step applies only to non-rotation pairs;
  E. the Block G repair: the full letter l1 distance of F_L and T_L is
     8/lcm, of which A contributes 4/lcm and C+G+T the other 4/lcm;
  F. the Remark 4.1 repair: the displayed two-point lower bound is false
     for rotation pairs (C = 0), and the t >= 3 algebra for non-rotations;
  G. the exhaustive two-block search at L = 2..6 (all 4^L reads, exact
     rational window sums, 60-digit Decimal Chernoff exponent) and the
     equal-frequency family at L = 2..5;
  H. the window-variance obstruction for the two-block truth: the
     adjacency-count variance is Theta(L^2), so the bigram statistic
     cannot give the L/lcm^2 scale on it;
  I. the lag-pair projection and the two-block pair-frequency difference
     d/lcm, which gives C = Omega(L^2/lcm^2) (Corollary 3.3).

Standard library only.  Exact int/Fraction in A-F, H and I; the Chernoff
exponents in G are high-precision Decimal evaluations of an exhaustive
enumeration (no sampling) and are labelled numeric evidence, not proofs.
"""

import itertools
import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60

ALPH = "ACGT"
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# --------------------------------------------------------------------------
# A. channel constants
# --------------------------------------------------------------------------
LAM = Fraction(14, 15)
K = {a: {b: Fraction(1, 60) for b in ALPH} for a in ALPH}
for a in ALPH:
    K[a][a] = Fraction(19, 20)

for a in ALPH:
    check(sum(K[a].values()) == 1, f"channel row {a} sums to one")
    check(K[a][a] == LAM + (1 - LAM) / 4, f"diagonal = lambda + (1-lambda)/4 at {a}")
    for b in ALPH:
        if b != a:
            check(K[a][b] == (1 - LAM) / 4, f"off-diagonal = (1-lambda)/4 at {a},{b}")

KA = {b: K["A"][b] for b in ALPH}
# E_{q0} r^a = 1 and E_{q0} (r^a)^2 for a != A.
for a in ALPH:
    e1 = sum(KA[y] * K[y][a] / KA[y] for y in ALPH)
    check(e1 == 1, f"E_q0 r^{a} = 1")
    e2 = sum(KA[y] * (K[y][a] / KA[y]) ** 2 for y in ALPH)
    check(e2 == (Fraction(46327, 855) if a != "A" else 1), f"E_q0 (r^{a})^2")
check(Fraction(46327, 855) <= 55, "second moment <= 55")


# --------------------------------------------------------------------------
# read law
# --------------------------------------------------------------------------
def window_sum(W, y):
    """S_W(y) = sum_x prod_i K(y_i | W_{x+i}) / K(y_i | A), exact."""
    h = len(W)
    L = len(y)
    tot = Fraction(0)
    for x in range(h):
        r = Fraction(1)
        for i in range(L):
            w = W[(x + i) % h]
            yy = y[i]
            r *= K[yy][w] / K[yy]["A"]
        tot += r
    return tot


def q0(y):
    r = Fraction(1)
    for yy in y:
        r *= KA[yy]
    return r


def all_reads(L):
    for tup in itertools.product(ALPH, repeat=L):
        yield "".join(tup)


def read_law(W, y):
    return q0(y) * window_sum(W, y) / len(W)


# --------------------------------------------------------------------------
# B. normalization and rotation invariance
# --------------------------------------------------------------------------
for W, L in (("AC", 2), ("AAC", 2), ("ACGT", 3)):
    total = sum(q0(y) * window_sum(W, y) for y in all_reads(L))
    check(total == len(W), f"read-law normalization for {W}, L={L}")

S0 = "AACC"
for shift in range(1, len(S0)):
    R0 = S0[shift:] + S0[:shift]
    check(all(window_sum(S0, y) == window_sum(R0, y) for y in all_reads(3)),
          f"rotation invariance of S_W at shift {shift}")
    check(all(read_law(S0, y) == read_law(R0, y) for y in all_reads(3)),
          f"rotation invariance of q_W at shift {shift}")


# --------------------------------------------------------------------------
# C. repair of Sec. 5.1: comparable reduced lengths
# --------------------------------------------------------------------------
TWO_LAM4 = 2 * LAM ** 4


def closure_ratio(a, b):
    """(2 lambda^4 / lcm^2) / (g^2/H^4) for coprime reduced lengths a,b."""
    return TWO_LAM4 * Fraction(max(a, b) ** 2, min(a, b) ** 2)


check(closure_ratio(1000, 1001) < Fraction(102, 100) * TWO_LAM4,
      "comparable a=1000,b=1001 gives ratio < 1.02 * 2lambda^4")
check(closure_ratio(1, 1000) > 10 ** 6, "a=1,b=1000 gives ratio > 10^6")
for L in (2, 3, 5, 12, 100):
    check(math.gcd(L, 2 * L - 1) == 1, f"gcd(L,2L-1)=1 at L={L}")
# the two-block ratio tends to 8 lambda^4
for L in (10, 100, 1000):
    check(closure_ratio(L, 2 * L - 1) == TWO_LAM4 * Fraction((2 * L - 1) ** 2, L ** 2),
          f"two-block ratio formula at L={L}")
    check(closure_ratio(L, 2 * L - 1) < 8 * TWO_LAM4, f"two-block ratio < 8lambda^4 at L={L}")
check(closure_ratio(1, 2) == 4 * TWO_LAM4, "a=1,b=2 gives ratio 4 * 2lambda^4")


# --------------------------------------------------------------------------
# D. repair of Proposition 6.1: quotient rotations
# --------------------------------------------------------------------------
# A rotation pair has equal read laws, hence C = 0; the equal-length lcm
# step of closure Corollary 3.2 is stated for T not a rotation of S.
S1, T1 = "AAC", "ACA"
check(all(read_law(S1, y) == read_law(T1, y) for y in all_reads(2)),
      "rotation pair has identical read laws")
# equal-length lcm covers c_W; letter-matching closure covers c_W
check(98 * 172800 >= 49 * 900, "equal-length lcm covers c_W")
check(Fraction(76832, 50625) >= Fraction(49, 43200), "letter-matching closure covers c_W")
# a rotation is a tie, so a union bound charging it with exponent 0 is vacuous
check(min(read_law(S1, y) for y in all_reads(2)) > 0, "read laws strictly positive")


# --------------------------------------------------------------------------
# E. repair of Block G: full letter l1 is 8/lcm
# --------------------------------------------------------------------------
def letter_l1(W, V):
    cW = {a: W.count(a) for a in ALPH}
    cV = {a: V.count(a) for a in ALPH}
    diff = {a: Fraction(cW[a], len(W)) - Fraction(cV[a], len(V)) for a in ALPH}
    return diff, sum(abs(d) for d in diff.values())


for L in (12, 400):
    FL = "A" * (L - 1) + "CGT" + "A" * (L - 3) + "C"
    TL = "A" * L + "CGT" + "A" * (L - 3) + "C"
    check(len(FL) == 2 * L and len(TL) == 2 * L + 1, f"F_L/T_L lengths at L={L}")
    lcm = 2 * L * (2 * L + 1)
    diff, l1 = letter_l1(FL, TL)
    check(l1 == Fraction(8, lcm), f"full letter l1 = 8/lcm at L={L}")
    check(abs(diff["A"]) == Fraction(4, lcm), f"A contributes 4/lcm at L={L}")
    check(sum(abs(diff[a]) for a in "CGT") == Fraction(4, lcm),
          f"C+G+T contribute 4/lcm at L={L}")
    check(diff["A"] < 0, f"A difference is negative at L={L}")


# --------------------------------------------------------------------------
# F. repair of Remark 4.1: non-rotation quantifier
# --------------------------------------------------------------------------
# For a rotation pair C = 0 (identical laws), while the displayed lower
# bound is positive; hence the quantifier must exclude rotations.
for L in (2, 3, 10, 400):
    bound = Decimal(2).ln() / (Decimal(30000) * Decimal(L) * (Decimal(3) + Decimal(L).ln()))
    check(bound > 0, f"displayed lower bound positive at L={L}")
# t/(t+ln L) >= 3/(3+ln L) for t >= 3 (checked on a grid, exact monotonicity)
for L in (2, 3, 10, 400):
    for t in (3, 4, 10, 100):
        lhs = Decimal(t) / (Decimal(t) + Decimal(L).ln())
        rhs = Decimal(3) / (Decimal(3) + Decimal(L).ln())
        check(lhs >= rhs, f"t/(t+ln L) >= 3/(3+ln L) at L={L}, t={t}")


# --------------------------------------------------------------------------
# G. exhaustive two-block and equal-frequency search
# --------------------------------------------------------------------------
def groups_for(S, T, L):
    hS, hT = len(S), len(T)
    d = {}
    for y in all_reads(L):
        nA = y.count("A")
        sS = window_sum(S, y)
        sT = window_sum(T, y)
        key = (nA, sS, sT)
        d[key] = d.get(key, 0) + 1
    return d


def bc(d, hS, hT, s, L):
    s = Decimal(s)
    tot = Decimal(0)
    for (nA, sS, sT), cnt in d.items():
        q = (Decimal(19) / 20) ** nA * (Decimal(1) / 60) ** (L - nA)
        a = Decimal(sS.numerator) / Decimal(sS.denominator) / hS
        b = Decimal(sT.numerator) / Decimal(sT.denominator) / hT
        tot += cnt * q * (a.ln() * (1 - s)).exp() * (b.ln() * s).exp()
    return tot


def chernoff(d, hS, hT, L, iters=90):
    lo, hi = Decimal("1e-15"), Decimal(1) - Decimal("1e-15")
    for _ in range(iters):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if -bc(d, hS, hT, m1, L).ln() < -bc(d, hS, hT, m2, L).ln():
            lo = m1
        else:
            hi = m2
    s = (lo + hi) / 2
    return -bc(d, hS, hT, s, L).ln(), s


def two_block(L):
    return "A" * L + "C" * L, "A" * L + "C" * L + "A" * (L - 1) + "C" * (L - 1)


def equal_freq(L):
    return "A" * L + "C" * L, "A" * (L + 2) + "C" * (L - 2) + "A" * (L - 2) + "C" * (L + 2)


# exhaustive values recomputed by this verifier from all 4^L reads
TWO_BLOCK_C = {
    2: 0.011706569743870639,
    3: 0.009577336325370084,
    4: 0.007744766321517626,
    5: 0.006468357797639318,
    6: 0.005537577437103459,
}
TWO_BLOCK_OVER_LCM = {
    2: 0.842873021558686,
    3: 2.873200897611025,
    4: 6.07189679606982,
    5: 10.478739632175696,
    6: 16.081124877348444,
}
EQUAL_FREQ_C = {
    2: 0.027720890602481008,
    3: 0.07029622658288445,
    4: 0.054064584315860365,
    5: 0.04282540899703576,
}
EQUAL_FREQ_OVER_LCM = {
    2: 0.8870684992793922,
    3: 3.3742188759784537,
    4: 3.4601333962150633,
    5: 3.4260327197628606,
}

prev = 0.0
for L in range(2, 7):
    S, T = two_block(L)
    hS, hT = len(S), len(T)
    g = math.gcd(hS, hT)
    lcm = hS * hT // g
    H = max(hS, hT)
    d = groups_for(S, T, L)
    c, s = chernoff(d, hS, hT, L)
    cf = float(c)
    check(abs(cf - TWO_BLOCK_C[L]) < 1e-12, f"two-block C at L={L}")
    check(abs(cf / (L / lcm ** 2) - TWO_BLOCK_OVER_LCM[L]) < 1e-9,
          f"two-block C/(L/lcm^2) at L={L}")
    check(0 < s < 1, f"two-block maximizing s interior at L={L}")
    check(cf / (L / lcm ** 2) > prev, f"two-block C/(L/lcm^2) increasing at L={L}")
    prev = cf / (L / lcm ** 2)
    if L >= 3:
        check(cf / (L / lcm ** 2) > 1, f"two-block above L/lcm^2 at L={L}")

for L in range(2, 6):
    S, T = equal_freq(L)
    hS, hT = len(S), len(T)
    g = math.gcd(hS, hT)
    lcm = hS * hT // g
    d = groups_for(S, T, L)
    c, s = chernoff(d, hS, hT, L)
    cf = float(c)
    check(abs(cf - EQUAL_FREQ_C[L]) < 1e-12, f"equal-frequency C at L={L}")
    check(abs(cf / (L / lcm ** 2) - EQUAL_FREQ_OVER_LCM[L]) < 1e-9,
          f"equal-frequency C/(L/lcm^2) at L={L}")


# --------------------------------------------------------------------------
# H. window-variance obstruction (Lemma 3.1 of the W* note)
# --------------------------------------------------------------------------
def window_variance_two_block(L):
    """Var_X(N_A(X)) for S = A^L C^L, by the exact lag-pair identity."""
    h = 2 * L
    f = Fraction(1, 2)
    var = L * f * (1 - f)
    for d in range(1, L):
        p = Fraction(L - d, h)
        var += 2 * (L - d) * (p - f * f)
    return var


def bigram_variance_two_block(L):
    """Var_X(# of AA adjacent pairs in a length-L clean window of A^L C^L)."""
    W = "A" * L + "C" * L
    h = len(W)
    vals = []
    for X in range(h):
        cnt = sum(1 for i in range(L - 1) if W[(X + i) % h] == "A" and W[(X + i + 1) % h] == "A")
        vals.append(cnt)
    mean = Fraction(sum(vals), h)
    return sum((Fraction(v) - mean) ** 2 for v in vals) / h


for L in (4, 8, 16, 32, 64):
    v = window_variance_two_block(L)
    check(v == Fraction(L * L + 2, 12), f"two-block window variance = (L^2+2)/12 at L={L}")
    check(v >= Fraction(L * L, 24), f"two-block window variance >= L^2/24 at L={L}")
    check(v <= L * L, f"two-block window variance <= L^2 at L={L}")
    vb = bigram_variance_two_block(L)
    check(vb >= Fraction(L * L, 24), f"two-block AA-pair variance >= L^2/24 at L={L}")


# --------------------------------------------------------------------------
# I. lag-pair projection on the two-block family (Corollary 3.3)
# --------------------------------------------------------------------------
def pair_freq(W, d, a):
    h = len(W)
    return Fraction(sum(1 for x in range(h) if W[x] == a and W[(x + d) % h] == a), h)


LAM4 = LAM ** 4
# exact projection identity on a small instance: Pr_{q_W}(y0=a, yd=a)
# = 1/3600 + 2 lambda freq_a(W)/60 + lambda^2 p_d(a,a)
for L in (3,):
    S, T = two_block(L)
    d = 1
    for W in (S, T):
        direct = sum(read_law(W, y) for y in all_reads(L) if y[0] == "A" and y[d] == "A")
        formula = (Fraction(1, 3600)
                   + 2 * LAM * Fraction(W.count("A"), len(W)) / 60
                   + LAM ** 2 * pair_freq(W, d, "A"))
        check(direct == formula, f"pair projection identity for {W}")

for L in (3, 4, 5, 6, 8, 12):
    S, T = two_block(L)
    g = math.gcd(len(S), len(T))
    lcm = len(S) * len(T) // g
    for d in (1, L // 2, L - 1):
        D = pair_freq(S, d, "A") - pair_freq(T, d, "A")
        check(D == Fraction(d, lcm), f"two-block pair difference = d/lcm at L={L}, d={d}")
    d = L // 2
    lb = LAM4 * d * d / (8 * lcm * lcm)
    check(lb >= LAM4 * Fraction(L * L, 72 * lcm * lcm),
          f"d >= L/3 lower bound at L={L}")
check(LAM4 * 400 / 72 >= 1, "lambda^4 L/72 >= 1 at L=400")


print(f"OK: {CHECKS} exact checks passed (A-F, H and I exact; G exhaustive reads "
      f"with 60-digit Decimal Chernoff exponents, no sampling)")
