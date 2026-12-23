#!/usr/bin/env python3
"""Exact finite checks for x10-o2-hacoverage-506.md (#506, O2, exactly epsilon = 1/20).

Standard library only; exact integers and Fractions; no floating point in any
assertion; no randomness beyond fixed literal histograms.  The total number of
checks is pinned at the end, so a change of content fails the pin.

Blocks
  A  the A-line closed form against the definition, and q_h = P (1 + delta/h)
  B  exact moments of delta under P and under q_h
  C  unimodality of the A-line profile (g nondecreasing; the discrete profile
     increases then decreases, certified with rational logarithm intervals)
  D  the constant arithmetic of the uniform-in-h' union bound (C_A = 2^27)
  E  the cap Hcap >= B from the audited X5(2) lower bound
  F  cell statistics of the A-line: sufficiency on (n_A, n_C), {A,C}-support,
     the 1-mer forcing lemma, and the m = 2 second-moment mismatch
  G  the coverage reduction arithmetic: pair separation and TV constants
  H  semantic mutations (each mutated predicate must be rejected)
"""

from fractions import Fraction as F
from itertools import product
from math import comb

CHECKS = []


def check(name, cond):
    ok = bool(cond)
    CHECKS.append((name, ok))
    if not ok:
        raise AssertionError("FAILED: " + name)


# --------------------------------------------------------------------------
# the channel and the read law
# --------------------------------------------------------------------------

def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def q_def(S, Y):
    """q_S(Y) by the definition, S circular."""
    h = len(S)
    L = len(Y)
    total = F(0)
    for x in range(h):
        p = F(1)
        for i in range(L):
            p *= K(S[(x + i) % h], Y[i])
        total += p
    return total / h


def delta(Y):
    return 56 * Y.count("C") - F(56, 57) * Y.count("A")


def P_A(Y):
    p = F(1)
    for c in Y:
        p *= K("A", c)
    return p


def q_A(Y, h):
    """the closed form of Theorem 3.2 of the repaired qeval note."""
    L = len(Y)
    nA = Y.count("A")
    nC = Y.count("C")
    return (F(1, h) * F(19, 20) ** nA * F(1, 60) ** (L - nA)
            * ((h - L) + F(nA, 57) + 57 * nC + (L - nA - nC)))


def words(alpha, n):
    return ["".join(t) for t in product(alpha, repeat=n)]


def circular_words(h):
    """one representative per rotation class of length-h words over ACGT."""
    out = []
    for w in words("ACGT", h):
        if w == min(w[i:] + w[:i] for i in range(h)):
            out.append(w)
    return out


def primitive(S):
    h = len(S)
    return all(S != S[:p] * (h // p) for p in range(1, h) if h % p == 0)


# --------------------------------------------------------------------------
# rational logarithm intervals (for Block C only)
# --------------------------------------------------------------------------

LN2_LO = F(693147, 1000000)
LN2_HI = F(6931472, 10000000)   # ln 2 = 0.6931471805...


def log_interval(x, terms=80):
    """Rigorous [lo, hi] for ln(x), x > 0 rational, via the atanh series."""
    assert x > 0
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    while x < F(1, 2):
        x *= 2
        k -= 1
    z = (x - 1) / (x + 1)       # |z| <= 1/3
    # ln x = 2 sum_{j>=0} z^{2j+1}/(2j+1); remainder <= 2 z^{2N+1}/((2N+1)(1-z^2))
    s = F(0)
    z2 = z * z
    power = z
    for j in range(terms):
        s += power / (2 * j + 1)
        power *= z2
    rem = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z2))
    lnx = 2 * s
    if k >= 0:
        return lnx - rem + k * LN2_LO, lnx + rem + k * LN2_HI
    return lnx - rem + k * LN2_HI, lnx + rem + k * LN2_LO


# --------------------------------------------------------------------------
# Block A: closed form and the delta identity
# --------------------------------------------------------------------------

for L in (2, 3, 4):
    for h in sorted({L + 1, L + 2, 2 * L, 3 * L + 1}):
        S = "A" * (h - 1) + "C"
        for Y in words("ACGT", L):
            check(f"A closed form L={L} h={h} Y={Y}", q_def(S, Y) == q_A(Y, h))
            check(f"A delta identity L={L} h={h} Y={Y}",
                  q_A(Y, h) == P_A(Y) * (h + delta(Y)) / h)

# Block A also checks that the closed form is not the definition by accident:
# a one-letter change of the read breaks it at a witness.
S = "A" * 4 + "C"
check("A mutation witness", q_def(S, "AAAA") != q_def(S, "AAAC"))


# --------------------------------------------------------------------------
# Block B: exact moments
# --------------------------------------------------------------------------

V = F(863968, 16245)
for L in (1, 2, 3, 4):
    EP = F(0)
    EP2 = F(0)
    EP3 = F(0)
    for Y in words("ACGT", L):
        p = P_A(Y)
        d = delta(Y)
        EP += p * d
        EP2 += p * d * d
        EP3 += p * d * d * d
    check(f"B E_P[delta]=0 L={L}", EP == 0)
    check(f"B E_P[delta^2]=vL L={L}", EP2 == V * L)
    for h in (L + 1, 2 * L, 3 * L + 1):
        S = "A" * (h - 1) + "C"
        E1 = F(0)
        E2 = F(0)
        for Y in words("ACGT", L):
            q = q_def(S, Y)
            d = delta(Y)
            E1 += q * d
            E2 += q * d * d
        check(f"B E_h[delta]=vL/h L={L} h={h}", E1 == V * L / h)
        check(f"B E_h[delta^2] L={L} h={h}", E2 == V * L + EP3 / h)
        # the variance is positive and O(L) at this instance
        check(f"B variance positive L={L} h={h}", E2 - E1 * E1 > 0)


# --------------------------------------------------------------------------
# Block C: unimodality of the profile
# --------------------------------------------------------------------------

def profile(hist, h):
    """f(h) = sum_vals count * log(1 + delta/h), exact rational arguments."""
    lo = F(0)
    hi = F(0)
    for d, c in hist:
        assert h + d > 0
        l, r = log_interval(1 + F(d, h))
        lo += c * l
        hi += c * r
    return lo, hi


def gfun(hist, h):
    return sum((c * F(d, 1) / (1 + F(d, h)) for d, c in hist), F(0))


HISTS = [
    [(F(-56, 57), 3), (F(0), 5), (F(56), 2)],
    [(F(-56, 57), 1), (F(56, 57), 4), (F(56), 1)],
    [(F(0), 2), (F(112), 1), (F(-112, 57), 2)],
]
for idx, hist in enumerate(HISTS):
    hs = list(range(2, 40))
    gs = [gfun(hist, h) for h in hs]
    check(f"C g nondecreasing hist {idx}",
          all(gs[j] <= gs[j + 1] for j in range(len(gs) - 1)))
    vals = [profile(hist, h) for h in hs]
    # certified increase: hi(h) < lo(h+1); certified decrease: hi(h+1) < lo(h)
    inc = [vals[j][1] < vals[j + 1][0] for j in range(len(hs) - 1)]
    dec = [vals[j + 1][1] < vals[j][0] for j in range(len(hs) - 1)]
    pattern = [("+" if inc[j] else ("-" if dec[j] else "?")) for j in range(len(hs) - 1)]
    check(f"C no undecided step hist {idx}", "?" not in pattern)
    first_minus = pattern.index("-") if "-" in pattern else len(pattern)
    check(f"C increases then decreases hist {idx}",
          all(p == "+" for p in pattern[:first_minus])
          and all(p == "-" for p in pattern[first_minus:]))
    # the sign change agrees with the root of g
    root = next((h for h in hs if gfun(hist, h) >= 0), None)
    check(f"C root agrees hist {idx}", root is None or abs(root - hs[first_minus]) <= 1)


# --------------------------------------------------------------------------
# Block D: the constant arithmetic of the union bound
# --------------------------------------------------------------------------

CB = F(1, 52500)          # X5(2) constant
CA = 2 ** 27             # the packet's uniform constant
U = 3
L0 = 400
H0 = F(6, 5) * L0         # the worst A-line length


def exp_upper_neg(x, terms=12):
    """Upper bound on e^{-x} for x >= 0, from e^y >= its Taylor partial sum.

    With m = floor(x)+1 and y = x/m < 1, e^{-x} = (e^{-y})^m <=
    (1 / sum_{k<=terms} y^k/k!)^m.
    """
    m = max(1, int(x) + 1)
    y = x / m
    s = F(1)
    term = F(1)
    for k in range(1, terms + 1):
        term *= y / k
        s += term
    return (1 / s) ** m


# chi^2 >= d^2 v L / (a b^2 (a+56L)) with a = max(h,h0), b = min;
# in region |h-h0| <= h0/2: a <= 2h0, b^2 <= h0^2, a+56L <= (146/3) h0.
CHI_DEN = 2 * 1 * F(146, 3)          # a b^2 (a+56L) <= CHI_DEN * h0^4
M_MAX = 280                          # 56L/(h0-L) at h0 >= 6L/5
EXP_DEN = 4 * (2 + M_MAX) * CHI_DEN  # exponent >= n v L d^2 / (EXP_DEN h0^4)
check("D chi denominator", CHI_DEN == F(292, 3))
check("D exponent denominator", EXP_DEN == 4 * 282 * F(292, 3))

# a_I = n v L / (EXP_DEN h0^4) >= CA c_B u v / EXP_DEN
A_I = CA * CB * U * V / EXP_DEN
check("D a_I >= 3.7 at u=3", A_I >= F(37, 10))
check("D a_I exact bracket", F(371, 100) <= A_I <= F(372, 100))
check("D c_A pinned", F(1238, 1000) <= A_I / U <= F(1239, 1000))

# geometric tail: sum_{d>=1} e^{-a d^2} <= e^{-a} sum_{j>=0} e^{-3 a j};
# there are two candidates h = h0 +- d, so the union tail is twice this
EA = exp_upper_neg(A_I)
TAIL = EA / (1 - exp_upper_neg(3 * A_I))
check("D two-sided union tail <= 2^-u at u=3", 2 * TAIL <= F(1, 8))
check("D two-sided union tail pinned", F(48, 1000) <= 2 * TAIL <= F(50, 1000))

# the same chain for a general u >= 3: c_A u with c_A = A_I/u
C_A = A_I / U
for u in (3, 4, 5, 10, 100):
    a = C_A * u
    e = exp_upper_neg(a)
    tail = e / (1 - exp_upper_neg(3 * a))
    check(f"D two-sided union tail u={u}", 2 * tail <= F(1, 2 ** u))

# Far region |h-h0| > h0/2:  chi^2 >= vL/(229 h0^2) and 2+M <= 338, so the
# exponent is >= n vL/(229*4*338 h0^2) = n vL/(309608 h0^2).
check("D far denominator", 229 * 4 * 338 == 309608)
# The promise forces n >= C_A c_B u (6L/5)^4 / L; h0 <= B <= Hcap and
# Hcap^4 = nL/u, so the exponent is >= v u Z^2/309608 with Z = Hcap, which is
# evaluated exactly at the least promise (no square roots: Z is an integer).
N_MIN = CA * CB * U * F(6 * L0, 5) ** 4 / L0
check("D minimal promise n bracket",
      F(5301) * U * L0 ** 3 <= N_MIN <= F(5302) * U * L0 ** 3)
XCAP = N_MIN * L0 / U
Z = 0
while F(Z + 1) ** 4 <= XCAP:
    Z += 1
check("D cap at minimal n", Z == 3413 and Z < 4096)
FAR_EXP = V * U * Z * Z / F(309608)
check("D far exponent at minimal n large", FAR_EXP >= 6000)
check("D far exponent pinned", F(6002) <= FAR_EXP <= F(6003))
check("D far exponent covers the count", FAR_EXP >= 12 + U * F(7, 10))
check("D near plus far total", 2 * TAIL + Z * exp_upper_neg(FAR_EXP) <= F(1, 8))
# z e^{-v u z^2/309608} decreases once z^2 > 309608/(2 v u)
check("D far product decreasing on the promise range",
      F(Z * Z) > F(309608) / (2 * V * U))


# --------------------------------------------------------------------------
# Block E: the cap
# --------------------------------------------------------------------------

# n >= CA N* >= CA c_B B^4 u / L  =>  nL/u >= CA c_B B^4  =>  Hcap >= B
check("E cap constant >= 1", CA * CB >= 1)
check("E cap constant pinned", F(2555) <= CA * CB <= F(2557))


# --------------------------------------------------------------------------
# Block F: cell statistics
# --------------------------------------------------------------------------

for L in (2, 3):
    for h in (L + 1, L + 2):
        S = "A" * (h - 1) + "C"
        for Y in words("ACGT", L):
            for Y2 in words("ACGT", L):
                if (Y.count("A"), Y.count("C")) == (Y2.count("A"), Y2.count("C")):
                    check(f"F sufficiency L={L} h={h} {Y} {Y2}",
                          q_def(S, Y) == q_def(S, Y2))
# the 1-mer forcing lemma at small L, h:  if the (n_A,n_C) laws agree, then
# S is an {A,C} word with |S| = m h and exactly m C's.  Check the m=1 branch
# exhaustively: the only circular word of length h with the same READ LETTER
# MEAN vector as A^{h-1}C is A^{h-1}C itself, up to rotation; at length 2h the
# matching words are exactly the {A,C} words with two C's.
for L in (2, 3):
    for h in (L + 1, L + 2, 2 * L):
        S = "A" * (h - 1) + "C"
        mean = [sum((q_def(S, Y) * Y.count(c) for Y in words("ACGT", L)), F(0))
                for c in "ACGT"]
        for W in circular_words(h):
            meanW = [sum((q_def(W, Y) * Y.count(c) for Y in words("ACGT", L)), F(0))
                     for c in "ACGT"]
            if meanW == mean:
                check(f"F m=1 forcing L={L} h={h} W={W}", W == S)
        if 2 * h <= 6:
            for W in circular_words(2 * h):
                meanW = [sum((q_def(W, Y) * Y.count(c) for Y in words("ACGT", L)), F(0))
                         for c in "ACGT"]
                if meanW == mean:
                    check(f"F m=2 conclusion L={L} h={h} W={W}",
                          set(W) <= {"A", "C"} and W.count("C") == 2)

# m = 2:  S = A^{2h-2} C^2 has the same 1-mer mean as A^{h-1}C, but the
# second moment of n_C differs (exact at a small instance).
L = 2
h = 3
S1 = "A" * (h - 1) + "C"
S2 = "A" * (2 * h - 2) + "C" * 2


def mean_and_second(S, L, c):
    m = F(0)
    m2 = F(0)
    for Y in words("ACGT", L):
        q = q_def(S, Y)
        m += q * Y.count(c)
        m2 += q * Y.count(c) ** 2
    return m, m2


m1, m21 = mean_and_second(S1, L, "C")
m2, m22 = mean_and_second(S2, L, "C")
check("F m=2 same mean", m1 == m2)
check("F m=2 different second moment", m21 != m22)


# --------------------------------------------------------------------------
# Block G: coverage arithmetic
# --------------------------------------------------------------------------

# Two-point LR test: both errors <= H^n, H <= exp(-chi^2/(4(2+M))).
# At n = N* and chi^2 >= ln(1+4(1-2^{1-u})^2)/N* (Lemma 5.3 + Cauchy-Schwarz,
# from (1+c)^{N*} - 1 >= 4 tv^2); the simplification
# chi^2 >= 2(1-2^{1-u})^2/N* needs ln(1+4tv^2) >= 2tv^2, which holds at u = 3
# and fails from u = 4 on.  With it, n chi^2 >= 2(1-2^{1-u})^2; hence at
# n = C N* the exponent is C * 2(1-2^{1-u})^2/(4(2+M)), and
# C = C_pair = 4(2+M) u ln2/(2(1-2^{1-u})^2) makes it u ln2 at u = 3 (both
# errors <= 2^-u).
LN2_HI = F(6931472, 10000000)
for u in (3, 4, 5, 10, 100):
    tv = 1 - F(2, 2 ** u)
    cpair = 4 * 282 * u * LN2_HI / (2 * tv * tv)
    check(f"G C_pair u={u} <= 391 u/tv^2", cpair <= 391 * u / (tv * tv))
    # at that C the exponent is >= u ln 2 (strictly, using the ln2 upper bound)
    exponent = cpair * 2 * tv * tv / (4 * 282)
    check(f"G pair exponent u={u} >= u ln2", exponent >= u * F(693147, 1000000))
check("G C_pair at u=3 pinned", F(2084) <= 4 * 282 * 3 * LN2_HI / (2 * F(9, 16)) <= F(2086))

# TV(q_h, q_h') at the pair of A-line truths: exact formula Theorem 5.2(2)
# TV = |h'-h|/(2hh') E_P|T-L|;  E_P|T-L| >= (56/57) E|57 n_C - n_A|
# with E_P|57 n_C - n_A| computed exactly at L=2.
L = 2
Eabs = F(0)
for Y in words("ACGT", L):
    Eabs += P_A(Y) * abs(57 * Y.count("C") - Y.count("A"))
check("G Eabs57 at L=2", Eabs == F(1121, 300))
h, hp = 3, 4
TV = F(hp - h, 2 * h * hp) * F(56, 57) * Eabs
check("G TV pinned", TV == F(56, 57) * Eabs / 24)


# --------------------------------------------------------------------------
# Block H: semantic mutations
# --------------------------------------------------------------------------

# H1: a wrong coefficient in the closed form is caught at a witness
Y = "AC"
check("H closed-form mutation caught",
      q_A(Y, 5) != F(1, 5) * F(19, 20) ** Y.count("A") * F(1, 60) ** (2 - Y.count("A"))
      * ((5 - 2) + F(Y.count("A"), 57) + 58 * Y.count("C") + (2 - Y.count("A") - Y.count("C"))))

# H2: a wrong v is caught by E_P[delta^2]
EP2 = sum((P_A(Y) * delta(Y) ** 2 for Y in words("ACGT", 2)), F(0))
check("H wrong v caught", EP2 != F(53, 1) * 2 and EP2 == V * 2)

# H3: the tail bound certifies M <= 280 and would fail at M = 560
tail_wrong_M = exp_upper_neg(A_I / 2) / (1 - exp_upper_neg(3 * A_I / 2))
check("H M=280 certified", EA / (1 - exp_upper_neg(3 * A_I)) <= F(1, 8))
check("H M=560 caught", tail_wrong_M > F(1, 8))

# H4: the TV formula is sensitive to the length factor
check("H TV mutation caught", TV != F(hp - h, 2 * h * h) * F(56, 57) * Eabs)


# --------------------------------------------------------------------------
# pin
# --------------------------------------------------------------------------

PINNED = 4048
TOTAL = len(CHECKS)
print(f"TOTAL CHECKS: {TOTAL}")
if PINNED is not None:
    assert TOTAL == PINNED
assert all(ok for _, ok in CHECKS)
print("ALL CHECKS PASSED")
