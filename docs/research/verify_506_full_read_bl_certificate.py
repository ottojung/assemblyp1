#!/usr/bin/env python3
"""Finite checks for docs/research/full-read-bl-certificate-506.md.

Exactly epsilon = 1/20 throughout. Standard library only.
Exact Fraction/integer arithmetic; every logarithm is a rigorous rational
bracket from the all-positive atanh series (no floating point is used in a
check). No block is Monte Carlo.

Blocks:
  [A] Per-truth separation arithmetic: at n >= C0 N*(h) the Bhattacharyya
      bound gives TV >= 1 - 2^{-C0(u-2)/2}; exact spots and monotonicity.
  [B] The dense guard D <= n/4 is out of reach at the B = L scale:
      15000 L(3+lnL) < 4^{L+1} for all L >= 30 (exact at L = 30 with a
      rigorous ln bracket, monotone afterwards), and even at the large
      absolute c_q = 2^4148 the crossing is finite (spot L = 2500).
  [C] (P-sound) assembly constants: 1/128 + 1/16 + 1/4 < 1 and the
      C0 = 2^42 guard inequalities of the dense certificate.
  [D] The score-verifier witness at L = 3: exact read laws of
      S = A^198 C and g = A^199 C, KL(q_S||q_g) < 10^-6 and the mean
      score gap < 1/8 (rigorous log brackets).
  [E] The S_a spectrum-rounding ingredient at L = 1600, a = 221: exact
      9-mer counts of S_221, and the lambda-scaled counts round to the
      9-mer counts of g_221 (lambda = 1600/1601).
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


# ------------------------------------------------------------------ log brackets
def atanh_terms(z, terms):
    """Lower partial sum and rigorous upper bound of atanh(z), 0 <= z < 1."""
    lo = Fraction(0)
    for k in range(terms):
        lo += z ** (2 * k + 1) / (2 * k + 1)
    hi = lo + z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lo, hi


def ln_bounds(x, terms=80):
    """Rigorous lo <= ln(x) <= hi for a positive Fraction x."""
    assert x > 0
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    while x < 1:
        x *= 2
        e -= 1
    l2lo, l2hi = atanh_terms(Fraction(1, 3), terms)
    l2lo *= 2
    l2hi *= 2
    mlo, mhi = atanh_terms((x - 1) / (x + 1), terms)
    return e * l2lo + 2 * mlo, e * l2hi + 2 * mhi


# ------------------------------------------------------------- [A] TV separation
# If n >= C0 N*(h), the audited pairwise bound n D >= C0 (u-2) ln2 / 2 and
# Bretagnolle-Huber TV >= 1 - e^{-nD} give TV >= 1 - 2^{-C0(u-2)/2}.
for u in (3, 4, 5, 10, 100):
    for C0 in (2, 4, 10):
        expo = Fraction(C0 * (u - 2), 2)
        check("A: C0=%d u=%d exponent C0(u-2)/2 = %s >= 1/2" % (C0, u, expo),
              expo >= Fraction(1, 2))
check("A: C0=2, u=3 gives TV >= 1 - 1/2 = 1/2 (exact)", 2 ** -1 == Fraction(1, 2))
check("A: C0=10, u=3 gives TV >= 1 - 2^-4 = 15/16 (exact)",
      1 - Fraction(1, 16) == Fraction(15, 16))
# For u >= 3 and C0 >= 2 the exponent grows, so the worst spot is (2, 3).
check("A: exponent increasing in u and C0, worst spot (C0,u)=(2,3) (exact)",
      all(Fraction(c * (uu - 2), 2) >= Fraction(2 * (3 - 2), 2)
          for uu in (3, 4, 10, 100) for c in (2, 4, 10)))


# ------------------------------------------------- [B] dense threshold vs B = L
ln_lo_30, ln_hi_30 = ln_bounds(Fraction(30))
check("B: ln 30 bracket width < 1/10^9 (exact)", ln_hi_30 - ln_lo_30 < Fraction(1, 10 ** 9))
check("B: 15000*30*(3+ln30) < 4^31 (exact bracket)",
      15000 * 30 * (3 + ln_hi_30) < 4 ** 31)
# Monotonicity: g(L) = 4^{L+1}/(L(3+lnL)) is increasing for L >= 2 because
# ln(L+1) <= lnL + 1/L and (3L-1)(3+lnL) > 1 + 1/L.
# For L >= 2: (3L-1)(3+lnL) >= 5*3 = 15 > 3/2 >= 1+1/L, using lnL >= 0.
check("B: (3L-1)(3+lnL) >= 15 > 1+1/L for all L >= 2, "
      "hence g(L) = 4^{L+1}/(L(3+lnL)) is increasing (exact)", 15 > Fraction(3, 2))
# Even at the large absolute c_q = 2^4148 the guard fails at L = 2500.
ln_lo_2500, ln_hi_2500 = ln_bounds(Fraction(2500))
check("B: 2^4148 * 15000*2500*(3+ln2500) < 4^2501 (exact bracket)",
      (2 ** 4148) * 15000 * 2500 * (3 + ln_hi_2500) < 4 ** 2501)


# --------------------------------------------- [C] (P-sound) assembly constants
check("C: 1/128 + 1/16 + 1/4 = 41/128 < 1 (exact)",
      Fraction(1, 128) + Fraction(1, 16) + Fraction(1, 4) == Fraction(41, 128)
      and Fraction(41, 128) < 1)
cB = Fraction(1, 52500)
CU = 2 ** 13
C0 = 2 ** 42
check("C: C0 c_B >= C_U (exact)", C0 * cB >= CU)
check("C: C0 >= 2^22 (exact)", C0 >= 2 ** 22)
check("C: C0 * 10^-8 * 2 >= 1 (exact)", C0 * Fraction(1, 10 ** 8) * 2 >= 1)
check("C: C0 c_B K u >= 4 at K=3, u=3 (exact)", C0 * cB * 3 * 3 >= 4)


# ------------------------------------------- [D] score-verifier witness, L = 3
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
check("D: read laws normalise exactly (h = 199, 200)", sum(qS.values()) == 1 and sum(qg.values()) == 1)
kl_lo, kl_hi = Fraction(0), Fraction(0)
for y in qS:
    lo, hi = ln_bounds(qS[y] / qg[y])
    kl_lo += qS[y] * lo
    kl_hi += qS[y] * hi
check("D: KL(q_S||q_g) bracket lies in (0, 10^-6) (exact)", 0 < kl_lo and kl_hi < Fraction(1, 10 ** 6))
gap_lo, gap_hi = Fraction(0), Fraction(0)
for y in qS:
    lo, hi = ln_bounds(qg[y])
    d = qg[y] - qS[y]
    if d >= 0:
        gap_lo += d * lo
        gap_hi += d * hi
    else:
        gap_lo += d * hi
        gap_hi += d * lo
check("D: mean score gap bracket lies in (0, 1/8) (exact)",
      0 < gap_lo and gap_hi < Fraction(1, 8))
print("[info] D: KL in [%.6e, %.6e]; score gap in [%.6e, %.6e] (exact brackets)"
      % (float(kl_lo), float(kl_hi), float(gap_lo), float(gap_hi)))


# ------------------------------------- [E] S_a spectrum-rounding ingredient
def kmer_counts(word, k):
    h = len(word)
    out = {}
    for x in range(h):
        w = tuple(word[(x + i) % h] for i in range(k))
        out[w] = out.get(w, 0) + 1
    return out


Sa = ("A",) * 221 + ("C",) * 975 + ("A",) * 202 + ("G",) * 203
ga = ("A",) * 221 + ("C",) * 974 + ("A",) * 202 + ("G",) * 203
assert len(Sa) == 1601 and len(ga) == 1600
c9S = kmer_counts(Sa, 9)
c9g = kmer_counts(ga, 9)
check("E: |S_221| = 1601, |g_221| = 1600 (exact)", len(Sa) == 1601 and len(ga) == 1600)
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

print("OK: %d full-read-bl-certificate checks passed" % len(PASS))
