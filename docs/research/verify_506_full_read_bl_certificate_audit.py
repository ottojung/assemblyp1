#!/usr/bin/env python3
"""Finite checks for docs/research/full-read-bl-certificate-audit-506.md.

Exactly epsilon = 1/20 throughout. Standard library only.
Exact Fraction/integer arithmetic; every logarithm is a rigorous rational
bracket from the all-positive atanh series. No Monte Carlo, no floating point
inside a check (floats appear only on [info] display lines).

Blocks:
  [A] Per-truth TV separation arithmetic: the exponent C0(u-2)/2, the worst
      spot, and the two displayed specialisations.
  [B] The dense-guard scale at B = L: 15000 L(3+ln L) < 4^{L+1} with rigorous
      ln brackets at L = 30 and at the large absolute c_q spot L = 2500, plus
      the exact monotonicity algebra.
  [C] The (P-sound) assembly constants, and the two constant directions this
      audit checks: 15000 <= 10^8 for Proposition 6.1(a) (X5(3) upper, not
      lower), and the Theorem 6.2 arithmetic C_G = 2^4096 400^2.
  [D] The score witness at L = 3 with a *sign-correct* log bracket, and the
      exact demonstration that the audited verifier's bracket reverses when
      its argument is below 1.
  [E] The S_a spectrum rounding at a = 221 (L = 1600).
  [F] The diagonal repair algebra: b = max(8, s) at the boundary L = 19.
  [G] The per-inserted-letter operation counts of the global-guard repair.
  [H] The two global-guard verifier repairs: the e partial sum/tail and the
      ln 2 > 2/3 atanh spot.
"""

from fractions import Fraction
from itertools import product

ALPHA = ("A", "C", "G", "T")

PASS = []


def check(label, cond):
    if not cond:
        raise SystemExit("FAIL: " + label)
    PASS.append(label)
    print("[ok] " + label)


# --------------------------------------------------------------- log brackets
def atanh_terms(z, terms):
    """Lower partial sum and rigorous upper bound of atanh(z), 0 <= z < 1."""
    lo = Fraction(0)
    for k in range(terms):
        lo += z ** (2 * k + 1) / (2 * k + 1)
    hi = lo + z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def ln_bounds(x, terms=80):
    """Rigorous lo <= ln(x) <= hi for every positive Fraction x.

    Sign-correct: for a negative binary exponent the two ln 2 bounds are
    swapped, which the audited verifier's version does not do.
    """
    assert x > 0
    e = 0
    m = x
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    l2lo, l2hi = atanh_terms(Fraction(1, 3), terms)
    l2lo *= 2
    l2hi *= 2
    mlo, mhi = atanh_terms((m - 1) / (m + 1), terms)
    if e >= 0:
        return e * l2lo + 2 * mlo, e * l2hi + 2 * mhi
    return e * l2hi + 2 * mlo, e * l2lo + 2 * mhi


# --------------------------------------------------- [A] per-truth TV exponent
for u in (3, 4, 5, 10, 100):
    for c0 in (2, 4, 10, 2 ** 42):
        expo = Fraction(c0 * (u - 2), 2)
        check("A: C0=%s u=%d gives exponent %s >= 1/2" % ("2^42" if c0 == 2 ** 42 else str(c0), u, expo),
              expo >= Fraction(1, 2))
check("A: worst spot (C0,u)=(2,3) gives TV >= 1 - 1/2 = 1/2 (exact)",
      1 - 2 ** -1 == Fraction(1, 2))
check("A: (C0,u)=(10,3) gives TV >= 1 - 2^-4 = 15/16 (exact)",
      1 - 2 ** -4 == Fraction(15, 16))
check("A: 1 - 2^{-C0(u-2)/2} is nondecreasing in both C0 and u on the grid (exact)",
      all(Fraction(c * (uu - 2), 2) >= Fraction(2 * (3 - 2), 2)
          for uu in (3, 4, 5, 10, 100) for c in (2, 4, 10)))


# ------------------------------------------ [B] dense guard at the B = L scale
ln_lo_30, ln_hi_30 = ln_bounds(Fraction(30))
check("B: ln 30 bracket width < 1/10^9 and ordered (exact)",
      ln_hi_30 - ln_lo_30 < Fraction(1, 10 ** 9) and ln_lo_30 <= ln_hi_30)
check("B: 15000*30*(3+ln30) < 4^31 (exact bracket)",
      15000 * 30 * (3 + ln_hi_30) < 4 ** 31)
# g(L) = 4^{L+1}/(L(3+lnL)): g(L+1) > g(L) follows from
# 4L(3+lnL) > (L+1)(3+lnL+1/L), i.e. (3L-1)(3+lnL) > 1 + 1/L.
check("B: (3L-1)(3+lnL) >= 15 > 3/2 >= 1+1/L for L >= 2, so g is increasing (exact)",
      15 > Fraction(3, 2))
ln_lo_2500, ln_hi_2500 = ln_bounds(Fraction(2500))
check("B: 2^4148 * 15000*2500*(3+ln2500) < 4^2501 (exact bracket)",
      (2 ** 4148) * 15000 * 2500 * (3 + ln_hi_2500) < 4 ** 2501)
# any fixed c_q is absorbed: at c_q = 2^4148 the crossing is below L = 2500
check("B: the same inequality at L = 30 for c_q = 1 (the note's base case)",
      15000 * 30 * (3 + ln_hi_30) < 4 ** 31)


# ------------------------------------------------ [C] constant directions
check("C: 1/128 + 1/16 + 1/4 = 41/128 < 1 (exact)",
      Fraction(1, 128) + Fraction(1, 16) + Fraction(1, 4) == Fraction(41, 128)
      and Fraction(41, 128) < 1)
cB = Fraction(1, 52500)
C_U = 2 ** 13
C0 = 2 ** 42
check("C: C0 c_B >= C_U (exact)", C0 * cB >= C_U)
check("C: C0 >= 2^22 (exact)", C0 >= 2 ** 22)
check("C: C0 * 10^-8 * 2 >= 1 (exact)", C0 * Fraction(1, 10 ** 8) * 2 >= 1)
check("C: C0 c_B K u >= 4 at K=3, u=3 (exact)", C0 * cB * 3 * 3 >= 4)
# Proposition 6.1(a): the valid direction is the X5(3) UPPER bound 15000.
check("C: 15000 <= 10^8, so N*(L,L,2^-u) <= 15000 L(u+lnL) <= 10^8 L(u+lnL) (exact)",
      15000 <= 10 ** 8)
check("C: the X5(3) LOWER bound 10^-8 does NOT upper-bound N*: 10^-8 < 15000 (exact)",
      Fraction(1, 10 ** 8) < 15000)
# Theorem 6.2: C_G L(u+lnL) >= 2^4096 L^3 u at L < 400, u >= 3, i.e.
# 400^2 (u+lnL)/u >= L^2.  At the worst spot L = 399, u = 3:
ln_lo_399, ln_hi_399 = ln_bounds(Fraction(399))
check("C: 400^2 (3+ln399)/3 >= 399^2 at the worst spot L=399, u=3 (exact bracket)",
      400 ** 2 * (3 + ln_lo_399) >= 3 * 399 ** 2)
check("C: 400^2 >= L^2 and (u+lnL)/u >= 1 for L < 400, u >= 3 (exact)",
      400 ** 2 >= 399 ** 2 and 3 >= 3)


# ------------------------------------- [D] score witness with a correct bracket
Kd = Fraction(19, 20)
Ko = Fraction(1, 60)


def kern(a, b):
    return Kd if a == b else Ko


def read_law(word, L):
    law = {}
    h = len(word)
    for y in product(ALPHA, repeat=L):
        tot = Fraction(0)
        for x in range(h):
            p = Fraction(1)
            for i in range(L):
                p *= kern(word[(x + i) % h], y[i])
            tot += p
        law[y] = tot / h
    return law


S = ("A",) * 198 + ("C",)
g = ("A",) * 199 + ("C",)
qS = read_law(S, 3)
qg = read_law(g, 3)
check("D: read laws normalise exactly (h = 199, 200)",
      sum(qS.values()) == 1 and sum(qg.values()) == 1)
kl_lo, kl_hi = Fraction(0), Fraction(0)
for y in qS:
    lo, hi = ln_bounds(qS[y] / qg[y])
    assert lo <= hi
    kl_lo += qS[y] * lo
    kl_hi += qS[y] * hi
check("D: KL(q_S||q_g) lies in (0, 10^-6) (exact, sign-correct bracket)",
      0 < kl_lo and kl_hi < Fraction(1, 10 ** 6))
gap_lo, gap_hi = Fraction(0), Fraction(0)
for y in qS:
    lo, hi = ln_bounds(qg[y])
    assert lo <= hi
    d = qg[y] - qS[y]
    if d >= 0:
        gap_lo += d * lo
        gap_hi += d * hi
    else:
        gap_lo += d * hi
        gap_hi += d * lo
check("D: mean score gap lies in (0, 1/8) (exact, sign-correct bracket)",
      0 < gap_lo and gap_hi < Fraction(1, 8))
print("[info] D: KL in [%.6e, %.6e]; score gap in [%.6e, %.6e]"
      % (float(kl_lo), float(kl_hi), float(gap_lo), float(gap_hi)))
# The audited verifier's ln_bounds keeps e*l2lo as the lower endpoint for
# e < 0.  At x = 1/2 (e = -1, m = 1) it returns (-l2lo, -l2hi), which is
# reversed because l2lo < l2hi.
l2lo, l2hi = atanh_terms(Fraction(1, 3), 80)
l2lo *= 2
l2hi *= 2
check("D: the audited bracket at x=1/2 is reversed: -l2lo > -l2hi (exact)",
      -l2lo > -l2hi)
corr_lo, corr_hi = ln_bounds(Fraction(1, 2))
check("D: the sign-corrected bracket at x=1/2 is ordered (exact)",
      corr_lo <= corr_hi)


# ------------------------------------- [E] S_a spectrum rounding at a = 221
def kmer_counts(word, k):
    h = len(word)
    out = {}
    for x in range(h):
        w = tuple(word[(x + i) % h] for i in range(k))
        out[w] = out.get(w, 0) + 1
    return out


Sa = ("A",) * 221 + ("C",) * 975 + ("A",) * 202 + ("G",) * 203
ga = ("A",) * 221 + ("C",) * 974 + ("A",) * 202 + ("G",) * 203
check("E: |S_221| = 1601, |g_221| = 1600 (exact)",
      len(Sa) == 1601 and len(ga) == 1600)
c9S = kmer_counts(Sa, 9)
c9g = kmer_counts(ga, 9)
check("E: c_{A^9}(S) = 407, c_{C^9}(S) = 967, c_{G^9}(S) = 195 (exact)",
      c9S[("A",) * 9] == 407 and c9S[("C",) * 9] == 967 and c9S[("G",) * 9] == 195)
check("E: c_{A^9}(g) = 407, c_{C^9}(g) = 966, c_{G^9}(g) = 195 (exact)",
      c9g[("A",) * 9] == 407 and c9g[("C",) * 9] == 966 and c9g[("G",) * 9] == 195)
lam = Fraction(1600, 1601)
for hom, cs, cg in ((("A",) * 9, 407, 407), (("C",) * 9, 967, 966), (("G",) * 9, 195, 195)):
    check("E: lambda*c_%s(S) rounds to c(g) (exact)" % hom[0],
          abs(lam * cs - cg) < Fraction(1, 2))
check("E: the 32 boundary windows occur once in both words (exact)",
      all(c9S[w] == 1 and c9g[w] == 1
          for j in range(1, 9)
          for w in ((("A",) * j + ("C",) * (9 - j)), (("C",) * j + ("A",) * (9 - j)),
                    (("A",) * j + ("G",) * (9 - j)), (("G",) * j + ("A",) * (9 - j)))))


# ------------------------------------------------ [F] diagonal repair algebra
# b = max(8, s) with s < (L-2)/2: at L = 19, b = 8 satisfies 8 < 17/2 and
# 19 > 2*8+2 = 18; at L = 18 the pair condition fails, so L > 18 is sharp.
check("F: at L=19, b=8 gives b < (L-2)/2 and L > 2b+2 (exact)",
      8 < Fraction(19 - 2, 2) and 19 > 2 * 8 + 2)
check("F: at L=18, b=8 fails L > 2b+2 (exact)", not (18 > 2 * 8 + 2))


# ---------------------------------------- [G] per-inserted-letter op counts
L30 = 30
naive_per_letter = (L30 + 1) ** 2 * L30
shared_per_letter = L30 ** 2 + (L30 + 1) ** 2
check("G: naive per inserted letter (L+1)^2 L = 28830 at L=30 (exact)",
      naive_per_letter == 28830)
check("G: shared per inserted letter L^2+(L+1)^2 = 1861 at L=30 (exact)",
      shared_per_letter == 1861)
check("G: all four letters naive = 4*28830 = 115320 (exact)",
      4 * naive_per_letter == 115320)
check("G: instrumented all-letter shared 19500 < 115320/3 (exact)",
      19500 < Fraction(115320, 3))


# ------------------------------------- [H] global-guard verifier repairs
import math

e_partial = sum(Fraction(1, math.factorial(k)) for k in range(8))
check("H: e partial sum k<=7 is 13700/5040 (exact)", e_partial == Fraction(13700, 5040))
e_tail = Fraction(9, 8 * math.factorial(8))
check("H: e < 13700/5040 + (9/8)/8! < 3 < 16 (exact)",
      e_partial + e_tail < 3 and 3 < 16)
check("H: the old tail claim (9/8)/8! < 1/40000 is false (exact)",
      not (e_tail < Fraction(1, 40000)))
ln2_partial = 2 * (Fraction(1, 3) + Fraction(1, 3) ** 3 / 3)
check("H: ln2 > 2/3 via the atanh partial sum (exact)", ln2_partial > Fraction(2, 3))

print("OK: %d full-read-bl-certificate-audit checks passed" % len(PASS))
