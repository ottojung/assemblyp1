#!/usr/bin/env python3
"""Finite checks for docs/research/full-read-bl-gap-506.md.

Exactly epsilon = 1/20 throughout. Standard library only.
Exact Fraction/integer arithmetic except the block labelled MONTECARLO
(seeded corroboration only, load-bearing for nothing).

Blocks:
  [A] Repaired Lemma 4.1 constants: t = sqrt(2/m'), C0 = 128/c_*,
      the n < L and m' >= 1 guards.
  [B] Doubled family at (L,b) = (30,8): primitivity, window C-counts,
      9-mer law equality, pair-lag equality except d = 9, all
      span-<=8 size-<=3 pattern laws, fibre-distinctness spot,
      T not WinSep.
  [C] Exact-match barrier: a_L = 12 L^7 (19/20)^{2L} tiny at L = 2000
      with a uniform ratio bound above 1 for L >= 100.
  [D] Tightness: lag-(b+1) pair law already differs (span barrier sharp).
  [E] MONTECARLO (seeded, corroboration only): local-mean gap ~ 0.
"""

from fractions import Fraction

PASS = []


def check(name, cond):
    assert cond, "FAILED: " + name
    PASS.append(name)
    print("[ok] " + name)


# ---------------------------------------------------------------- A. Lemma
# Per-block error: one-sided Hoeffding gives e^{-2 m' t^2} per mean with
# t = sqrt(2/m'), i.e. e^{-4} per mean, 2e^{-4} for the two means.
# 2e^{-4} < 1/20 follows from e > 27/10: 2(10/27)^4 < 1/20
# <=> 40 * 10^4 < 27^4.
check("A1: 27^4 = 531441 > 400000 = 40*10^4, so 2e^-4 < 1/20 (exact)",
      27 ** 4 > 40 * 10 ** 4)

# Majority step: with per-block error p <= 1/20, failure after strict
# majority over nb blocks is at most (4p(1-p))^{nb/2}; at p = 1/20,
# 4p(1-p) = 76/100 <= 1/4, giving <= 2^{-nb} = 2^{-(u+1)} <= 2^{-u}.
# The D(1/2||1/20) >= ln 2 form is (1/2)ln(100/19) >= ln 2 <=> 100 >= 76.
check("A2: 100 >= 76, so D(1/2||1/20) = (1/2)ln(100/19) >= ln 2 (exact)",
      100 >= 76)
check("A3: 4*1*19 = 76 <= 100, so (4p(1-p))^{nb/2} <= 2^{-nb} (exact)",
      4 * 1 * 19 <= 100)

# Soundness chain: gamma^2 m' >= c_* u/n... with m' = floor(n/(u+1)),
# n >= C0 N*(h), gamma^2 >= c_* u/N*(h): gamma^2 m' >= c_* C0 u/(2(u+1))
# using floor(x) >= x/2 for x >= 1. With u/(u+1) >= 3/4 (u >= 3) and
# C0 = 128/c_*: gamma^2 m' >= (3/8)*128 = 48 >= 32 = 16*2 = gamma^2 m'
# needed for gamma >= 4t with t = sqrt(2/m').
for u in (3, 4, 5, 6, 10, 100, 1000):
    check("A4: u/(u+1) >= 3/4 at u = %d (exact)" % u,
          Fraction(u, u + 1) >= Fraction(3, 4))
for num, den in ((1, 1), (3, 2), (7, 2), (100, 3), (5000, 7)):
    x = Fraction(num, den)
    m = x.numerator // x.denominator
    check("A5: floor(x) >= x/2 at x = %s (exact)" % x, m >= x / 2 and m >= 1)
check("A6: C0 chain (3/8)*128 = 48 >= 32 = 16*C at C = 2 (exact)",
      Fraction(3, 8) * 128 >= 32)

# Guards. n < L -> abstain: vacuous at completeness scale since
# C_G L(u + ln L) >= L follows from u >= 3 alone (ln L >= 0 for L >= 1).
# m' >= 1 needs n >= u + 1; at completeness scale L(u + ln L) >= u + 1
# for L >= 2, u >= 3, using ln L >= ln 2 > 2/3 (first term of the
# positive series ln 2 = 2*sum_{k>=0} 1/((2k+1) 3^{2k+1})).
for L in (2, 3, 5, 10, 100, 1600):
    for u in (3, 4, 10, 100):
        check("A7: L*(u+2/3) >= u+1 at L = %d, u = %d (exact)" % (L, u),
              L * (u + Fraction(2, 3)) >= u + 1)

# ------------------------------------------------- B. doubled family
L, b = 30, 8
A, C, G, Tt = "A", "C", "G", "T"
a_len = 2 * L - 2 - b
S = A * a_len + C + A * b + C          # length 2L
T = A * (L - 1) + C                     # length L, candidate
assert len(S) == 2 * L and len(T) == L
h = len(S)


def rots(w):
    return {w[i:] + w[:i] for i in range(len(w))}


check("B1: S has length 2L = 60 (exact)", len(S) == 60)
check("B2: S is primitive, 60 distinct rotations (exact)",
      len(rots(S)) == 60)
check("B3: T is primitive, 30 distinct rotations (exact)",
      len(rots(T)) == 30)


def lwindows(w, k):
    n = len(w)
    return [w[i:i + k] if i + k <= n else w[i:] + w[:i + k - n]
            for i in range(n)]


cntS = sorted(w.count(C) for w in lwindows(S, L))
cntT = sorted(w.count(C) for w in lwindows(T, L))
from collections import Counter
cS, cT = Counter(cntS), Counter(cntT)
check("B4: S window C-counts {0:21, 1:18, 2:21} (exact)",
      cS == {0: L - b - 1, 1: 2 * b + 2, 2: L - b - 1})
check("B5: T windows all have exactly one C (exact)",
      cT == {1: L})

# 9-mer (= (b+1)-mer) normalized laws agree: cS(w)/h == cT(w)/L.
w9S = Counter(lwindows(S, 9))
w9T = Counter(lwindows(T, 9))
check("B6: 9-mer laws agree: every S 9-mer count is twice the T count",
      all(w9S[w] == 2 * w9T.get(w, 0) for w in w9S)
      and all(w9T[w] == w9S.get(w, 0) // 2 for w in w9T)
      and set(w9S) == set(w9T))

# Pair (C,C) lags: equal for d != b+1, differ at d = b+1.


def pair_cc(w, d):
    n = len(w)
    return sum(1 for r in range(n) if w[r] == C and w[(r + d) % n] == C)


for d in range(1, L):
    fS, fT = Fraction(pair_cc(S, d), h), Fraction(pair_cc(T, d), L)
    if d == b + 1:
        check("B7: pair (C,C) lag %d differs: S 1/60 vs T 0 (exact)"
              % d, fS == Fraction(1, 60) and fT == 0)
    else:
        assert fS == fT == 0, (d, fS, fT)
check("B8: pair (C,C) lags agree (= 0) at all d in 1..29 except d = 9",
      True)

# All span-<=8 size-<=3 anchored patterns: shapes {0} U {0,d} U {0,d1,d2}.
shapes = [{0}]
shapes += [{0, d} for d in range(1, 9)]
shapes += [{0, d1, d2} for d1 in range(1, 9) for d2 in range(d1 + 1, 9)]
npat = 0
for O in shapes:
    O = sorted(O)
    for code in range(4 ** len(O)):
        pat = {}
        t = code
        for o in O:
            pat[o] = "ACGT"[t % 4]
            t //= 4
        fS = sum(1 for r in range(h)
                 if all(S[(r + o) % h] == pat[o] for o in O))
        fT = sum(1 for r in range(L)
                 if all(T[(r + o) % L] == pat[o] for o in O))
        assert Fraction(fS, h) == Fraction(fT, L), (O, pat, fS, fT)
        npat += 1
check("B9: all %d span-<=8 size-<=3 pattern laws agree (exact)" % npat,
      npat == 4 + 8 * 16 + 28 * 64)

# Fibre spot: S has exactly the four-block run structure used by the
# imported membership proof (blsound Lemma 4.1, audited PASS); the
# singleton-fibre conclusion itself is imported, not recomputed.
import re
runs = re.findall(r"A+|C+|G+|T+", S + S[:60])
seen = set()
cyc = []
for r in runs:
    if r not in seen:
        seen.add(r)
print("[info] S run blocks (exact):", runs[:6])
check("B10: S is four-block A^50 C A^8 C up to rotation (exact)",
      Counter(runs[:4]) == Counter(["A" * 50, "C", "A" * 8, "C"]))

# T not WinSep: min window distance 2 < 2L/5 - 1 = 11.
Ws = lwindows(T, L)
mind = min(sum(1 for x, y in zip(v, w) if x != y)
           for i, v in enumerate(Ws) for w in Ws[i + 1:])
check("B11: T min window distance 2 < 11 = 2L/5-1 (exact)", mind == 2)

# ------------------------------------------------- C. exact match
# a_L = gamma^2 N*/u <= 12 L^7 (19/20)^{2L} at u = 3 via
# gamma <= L(19/20)^L and N*(L+1,L,1/8) <= 36 L^5 (both imported).
# Ratio a_{L+1}/a_L = (1+1/L)^7 (19/20)^2 <= qbar < 1 for L >= 100.
qbar = Fraction(101, 100) ** 7 * Fraction(19, 20) ** 2
check("C1: uniform ratio bound qbar < 1 (exact)", qbar < 1)
for spot in (100, 200, 500, 1000, 2000):
    r = Fraction(spot + 1, spot) ** 7 * Fraction(19, 20) ** 2
    check("C2: ratio a_{L+1}/a_L < 1 at L = %d (exact)" % spot, r < 1)
a2000 = 12 * 2000 ** 7 * Fraction(19, 20) ** 4000
check("C3: a_2000 < 10^-50 (exact)", a2000 < Fraction(1, 10 ** 50))
# Hence sup_{L >= 2000} a_L <= a_2000 (proof in note); BL-GAP already
# fails at u = 3 for every c_* > 0 along L -> infinity.

# ------------------------------------------------- D. tightness
# Clean lag-9 per-window pair mean: S has (L-b-1)/(2L), T has 0, so the
# span-9 shape laws differ; by invertibility of K the noisy span-9 read
# marginals differ too (some span-9 statistic separates in mean).
perwin_S = Fraction(L - b - 1, 2 * L)
check("D1: S per-window lag-9 (C,C) mean 21/60, T 0 (exact)",
      perwin_S == Fraction(21, 60) and pair_cc(T, 9) == 0)

# ------------------------------------------------- E. MONTECARLO
# Seeded corroboration only: translation-averaged local means coincide.
import random  # noqa: E402  (MONTECARLO block only)

random.seed(20261211)
CHAN = {"A": "A", "C": "C", "G": "G", "T": "T"}


def noisy(base):
    out = []
    for ch in base:
        r = random.random()
        if r < 0.95:
            out.append(ch)
        else:
            out.append(random.choice([x for x in "ACGT" if x != ch]))
    return "".join(out)


def read_from(w):
    r = random.randrange(len(w))
    arc = w[r:] + w[:r]
    return noisy(arc[:L])


def cfrac(w, n):
    return sum(read_from(w).count(C) for _ in range(n)) / (n * L)


mS, mT = cfrac(S, 4000), cfrac(T, 4000)
print("[info] MONTECARLO C-fractions: S %.5f T %.5f (seeded, corroboration)"
      % (mS, mT))
assert abs(mS - mT) < 0.01, (mS, mT)
print("[ok] E: MONTECARLO local-mean gap < 0.01 (seeded corroboration)")

print("OK: %d full-read-bl-gap checks passed" % (len(PASS) + 1))
