#!/usr/bin/env python3
"""Exact verifier for docs/research/full-read-bl-guard-506.md (#506).

Standard library only.  Every decision is exact integer / Fraction
arithmetic; there is no randomness and no floating point in any decision
(floats are printed only, after the exact decision has been made).

Blocks:
  [A] channel constants and the integer inverse channel
  [B] C_506 membership of the witnesses (primitivity, singleton L-fibre)
  [C] dominant-run deletion mixtures: exact rounding to D(T)
  [D] anchor (tag 11) static checks
  [E] ACAG (tag 7) witness: spectrum, parse, pair vector, unique split
  [F] concentration and tail arithmetic at the chosen n0
  [G] alignment (tag 9): the flat-profile obstruction on the witness
  [H] composition constants (U_aud''' roster arithmetic, C = 2^4149)
  [I] (GUARD): the linear-window identity and the h = 2L ambiguity
"""

from collections import Counter
from fractions import Fraction
import itertools
import math

FAILS = []


def check(cond, msg):
    if cond:
        print("[ok] " + msg)
    else:
        print("[FAIL] " + msg)
        FAILS.append(msg)


def cyc_counts(w, k):
    """Cyclic k-mer multiplicity of a circular word w."""
    h = len(w)
    c = Counter()
    for x in range(h):
        c["".join(w[(x + i) % h] for i in range(k))] += 1
    return c


def linear_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h - k + 1):
        c[w[x:x + k]] += 1
    return c


def pair_count(w, d, a, b):
    h = len(w)
    return sum(1 for x in range(h) if w[x] == a and w[(x + d) % h] == b)


def primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def singleton_fibre(w, L):
    """All (L-1)-mers of the circular word w are distinct (=> single cycle)."""
    h = len(w)
    mers = {"".join(w[(i + j) % h] for j in range(L - 1)) for i in range(h)}
    return len(mers) == h


def rotation_class(w):
    return min(w[r:] + w[:r] for r in range(len(w)))


def delete_block(w, d, g):
    h = len(w)
    return "".join(w[(d + g + i) % h] for i in range(h - g))


def mixture_spectrum(S, g, k=9):
    """Exact E[Dhat] over the h uniform deletion starts, with reads length L=h-g."""
    h = len(S)
    E = Counter()
    for d in range(h):
        R = delete_block(S, d, g)
        for w, v in cyc_counts(R, k).items():
            E[w] += Fraction(v, h)
    return E


def round_frac(f):
    """Nearest integer, ties away from zero (no tie occurs in the checks)."""
    n = math.floor(f)
    r = f - n
    if r > Fraction(1, 2):
        return n + 1
    if r < Fraction(1, 2):
        return n
    return n + 1 if f >= 0 else n


def rounded(E):
    out = Counter()
    for w, v in E.items():
        r = round_frac(v)
        if r:
            out[w] = r
    return out


def max_frac_dist(E):
    return max(abs(v - round_frac(v)) for v in E.values())


def margin_to_boundary(vals):
    """Minimum distance of a nonnegative value from the nearest half-integer."""
    out = None
    for v in vals:
        f = v - math.floor(v)
        d = min(abs(f - Fraction(1, 2)), abs(f + Fraction(1, 2)))
        out = d if out is None else min(out, d)
    return out


def frac_of(s):
    return Fraction(s)


# ---------------------------------------------------------------- [A]
print("== [A] channel constants ==")
Kdiag = Fraction(19, 20)
Koff = Fraction(1, 60)
check(Kdiag + 3 * Koff == 1, "K row sums to 1 (19/20 + 3/60)")
# M = K^{-1} on the 4-letter simplex: M(a,a)=59/56, M(a,b)=-1/56.
Mdiag = Fraction(59, 56)
Moff = Fraction(-1, 56)
prod_diag = Kdiag * Mdiag + 3 * Koff * Moff
prod_off = Kdiag * Moff + Koff * Mdiag + 2 * Koff * Moff
check(prod_diag == 1 and prod_off == 0, "K M = I on the 4-letter simplex")
check(56 * Mdiag == 59 and 56 * Moff == -1, "Mtilde = 56 M has entries 59 diag, -1 off")
alpha = Fraction(59, 56)
check(alpha ** 2 == Fraction(3481, 3136), "alpha^2 = 3481/3136")
check(alpha ** 18 < Fraction(3), "alpha^18 < 3")

# ---------------------------------------------------------------- [B]
print("== [B] C_506 membership of the witnesses ==")
L_A = 400
S_anchor = "A" * 9 + "C" * (L_A - 8)          # h = 401 = L+1
T_anchor = "A" * 9 + "C" * (L_A - 9)          # length 400 = L
check(len(S_anchor) == L_A + 1 and len(T_anchor) == L_A,
      "anchor witness: |S| = 401 = L+1, |T| = 400 = L")
check(primitive(S_anchor) and primitive(T_anchor), "anchor witness and candidate primitive")
check(singleton_fibre(S_anchor, L_A), "anchor witness: singleton L-spectrum fibre (all L-1 mers distinct)")
check(singleton_fibre(T_anchor, L_A), "anchor candidate: singleton L-spectrum fibre")

L_C = 1600
m8 = L_C // 8
a_run = L_C - 3 * m8
S_acag = "A" * (a_run + 1) + "C" * m8 + "A" * m8 + "G" * m8   # h = 1601
T_acag = "A" * a_run + "C" * m8 + "A" * m8 + "G" * m8         # length 1600
check(len(S_acag) == L_C + 1 and len(T_acag) == L_C,
      "ACAG witness: |S| = 1601 = L+1, |T| = 1600 = L (L = 1600)")
check(primitive(S_acag), "ACAG witness primitive")
check(singleton_fibre(S_acag, L_C), "ACAG witness: singleton L-spectrum fibre (all L-1 mers distinct)")
check(rotation_class(T_acag) != rotation_class(S_acag[:L_C]) or len(T_acag) != len(S_acag),
      "ACAG candidate is not a rotation of the witness (lengths differ)")

# The block pair with equal 9-spectra and its concatenation.
T_block = "A" * 9 + "B" * 9 + "A" * 9 + "C" * 9 + "A" * 9 + "D" * 9
T_block2 = "A" * 9 + "B" * 9 + "A" * 9 + "D" * 9 + "A" * 9 + "C" * 9
L_pair = len(T_block)
S_pair = T_block + T_block2
check(L_pair == 54 and len(S_pair) == 108 == 2 * L_pair, "pair witness: L = 54, h = 108 = 2L")
check(cyc_counts(T_block, 9) == cyc_counts(T_block2, 9),
      "block pair has identical cyclic 9-spectra")
check(primitive(S_pair), "pair witness S = T T' is primitive")
check(singleton_fibre(S_pair, L_pair), "pair witness: singleton L-spectrum fibre (all L-1 mers distinct)")
check(cyc_counts(S_pair, 9) == Counter({w: 2 * v for w, v in cyc_counts(T_block, 9).items()}),
      "cyclic 9-spectrum of S = T T' is exactly 2 D_9(T)")

# ---------------------------------------------------------------- [C]
print("== [C] dominant-run deletion mixtures ==")
# S = A^9 C^(h-9), T = A^9 C^(L-9); the rounded mixture is D(T).
anchor_rounds = []
for g in range(1, 13):
    S = "A" * 9 + "C" * (L_A + g - 9)
    E = mixture_spectrum(S, g)
    ok = rounded(E) == cyc_counts(T_anchor, 9)
    anchor_rounds.append((g, ok, float(max_frac_dist(E))))
    check(ok, "L=400 g=%d: rounded deletion mixture is D(T) (max frac dist %.4f)"
          % (g, float(max_frac_dist(E))))
# the sufficient inequality 4(g+8)^2 <= h
for L in [100, 200, 400]:
    T = "A" * 9 + "C" * (L - 9)
    for g in range(1, 40):
        h = L + g
        if 4 * (g + 8) ** 2 <= h:
            S = "A" * 9 + "C" * (h - 9)
            E = mixture_spectrum(S, g)
            if rounded(E) != cyc_counts(T, 9):
                check(False, "L=%d g=%d: inequality holds but rounding fails" % (L, g))
    check(True, "L=%d: for every g <= 39 with 4(g+8)^2 <= h the exact rounding is D(T)" % L)
# g outside the proved range is not claimed either way: the inequality is
# sufficient, not sharp (e.g. L=400, g=20 already fails to round).

# Exact range of the concentration condition 8(g+8)^2 <= h.
gmax = max(g for g in range(1, 100) if 8 * (g + 8) ** 2 <= 1601)
check(gmax == 6, "Theorem 2.3 exact range at h=1601: 8(g+8)^2 <= h iff g <= 6")
check(all(8 * (g + 8) ** 2 > 401 for g in range(1, 100)),
      "Theorem 2.3 exact range at h=401 (L=400) is empty")
poly = lambda h: h * h - 156672 * h + 21233664
check(poly(156536) < 0 <= poly(156537) and poly(401) < 0,
      "Corollary 2.4: g <= sqrt(h)/3 implies 8(g+8)^2 <= h only for h >= 156537")

# Audit counterexamples to Theorems 2.2-2.3 as stated: R >= g is not enough.
for (R, c) in ((200, 200), (100, 600)):
    h = R + c
    S = "A" * R + "C" * c
    T = "A" * (R - 1) + "C" * c
    E = mixture_spectrum(S, 1)
    DT = cyc_counts(T, 9)
    dev = abs(E["A" * 9] - DT["A" * 9])
    check(dev == Fraction(c, h) and dev > Fraction(162, h),
          "Theorem 2.2 is FALSE as stated: h=%d, S=A^%d C^%d, g=1: deviation %s > %s = 2(g+8)^2/h"
          % (h, R, c, dev, Fraction(162, h)))
    if 8 * 81 <= h:
        check(rounded(E) != DT and round_frac(E["A" * 9]) == 92 and DT["A" * 9] == 91,
              "Theorem 2.3 is FALSE as stated: h=%d, S=A^%d C^%d, g=1 satisfies "
              "8(g+8)^2 <= h but rounds to 92 at A^9, not to D_{A^9}(T) = 91" % (h, R, c))
    check(dev <= Fraction(h - R + 1, h) * 18,
          "general bound ((h-R+g)/h) 2(g+8) holds on the counterexample (h=%d)" % h)

# The repaired hypothesis R >= h-9 holds on the anchor word for g = 1..12.
okfix = True
for g in range(1, 13):
    S = "A" * 9 + "C" * (391 + g)
    h = len(S)
    E = mixture_spectrum(S, g)
    DT = cyc_counts(T_anchor, 9)
    dev = max(abs(E[w] - DT[w]) for w in set(E) | set(DT))
    if dev > Fraction(2 * (g + 8) ** 2, h):
        okfix = False
check(okfix, "repaired Theorem 2.2 (R >= h-9) holds on the anchor word for g=1..12")

# ---------------------------------------------------------------- [D]
print("== [D] anchor (tag 11) static checks ==")
DA = cyc_counts(T_anchor, 9)
check(DA["A" * 9] == 1, "anchor candidate T has exactly one A^9")


def Wweight(a, D=None):
    D = DA if D is None else D
    return sum(Fraction(v, 60 ** sum(1 for i in range(9) if w[i] != a[i]))
               for w, v in D.items() if w != a)


W0 = Wweight("A" * 9)
check(W0 <= Fraction(1, 20), "W(A^9) over D(T) = %.10f <= 1/20" % float(W0))
order = {c: i for i, c in enumerate("ACGT")}
admitted = sorted([w for w in DA if Wweight(w) <= Fraction(1, 20)],
                  key=lambda w: [order[c] for c in w])
check(len(admitted) >= 1 and admitted[0] == "A" * 9,
      "A^9 is the lexicographically least admitted unique 9-mer (%d admitted)" % len(admitted))
pT = Fraction(19, 20) ** 9
f = Fraction(L_A - 8, L_A + 1)
gap = Fraction(1097, 2000) - Fraction(1, 15)
check(pT >= Fraction(63, 100), "pT = (19/20)^9 >= 63/100")
check(gap == Fraction(2891, 6000), "gap = 2891/6000")
EZ = f * pT * Fraction(14, 15) - 2 * W0
check(EZ >= gap / 2 + Fraction(1, 4),
      "vote mean E[Z] = %.10f >= gap/2 + 1/4" % float(EZ))
check(all(8 * (g + 8) ** 2 > 401 + g for g in range(1, 100))
      and all(4 * (g + 8) ** 2 < 401 + g for g in (1, 2))
      and all(4 * (g + 8) ** 2 >= 401 + g for g in range(3, 100)),
      "anchor extension: Theorems 2.2-2.3 cover only g=1,2 for rounding and no g "
      "for concentration at L=400 (it is a finite computation)")


def Wfalse(S, g):
    """Average W(A^9) over the deletion mixture, exact (cached by rotation)."""
    h = len(S)
    cache = {}
    tot = Fraction(0)
    for d in range(h):
        R = delete_block(S, d, g)
        key = rotation_class(R)
        if key not in cache:
            cache[key] = Wweight("A" * 9, cyc_counts(R, 9))
        tot += cache[key]
    return tot / h


n0_A = max(Fraction(10 ** 14), Fraction(2 ** 27) * L_A * L_A * alpha ** 18)
EZmin = None
for g in range(1, 9):
    Sg = "A" * 9 + "C" * (391 + g)
    check(primitive(Sg) and singleton_fibre(Sg, L_A), "g=%d: S_g in C_506" % g)
    Eg = mixture_spectrum(Sg, g)
    mg = margin_to_boundary(Eg.values())
    cheb = Fraction(2 ** 18) * L_A * L_A * alpha ** 18 / (n0_A * mg * mg)
    check(rounded(Eg) == DA and cheb <= Fraction(1, 32),
          "g=%d finite computation: rounds to D(T), exact margin %.4f, Chebyshev union %.5f <= 1/32"
          % (g, float(mg), float(cheb)))
    fg = Fraction(L_A - 8, L_A + g)
    EZg = fg * pT * Fraction(14, 15) - 2 * Wfalse(Sg, g)
    EZmin = EZg if EZmin is None else min(EZmin, EZg)
check(EZmin >= Fraction(499686, 1000000),
      "g=1..8 finite computation: min vote mean (exact W_false) = %.6f >= 0.499686 "
      "> gap/2 + 1/4 = 0.49092" % float(EZmin))
check(all(not singleton_fibre("A" * 9 + "C" * (391 + g), L_A) for g in (9, 10, 11, 12)),
      "anchor extension stops at g=8: for g=9..12 the 399-mer C^399 repeats and S_g is not in C_506")

# ---------------------------------------------------------------- [E]
print("== [E] ACAG (tag 7) witness ==")
hC = len(S_acag)
runs = [("A", a_run + 1), ("C", m8), ("A", m8), ("G", m8)]
pos = 0
classes = []
for letter, ln in runs:
    classes.append((pos, ln))
    pos += ln
E_acag = Counter()
W_grid = L_C // 16
xjs = [j * W_grid for j in range(L_C) if j * W_grid < L_C - m8]
lags = [m8 + x for x in xjs]
Qexp = [Fraction(0) for _ in lags]
Qdist = [Counter() for _ in lags]
for d0, mult in classes:
    R = delete_block(S_acag, d0, 1)
    for w, v in cyc_counts(R, 9).items():
        E_acag[w] += Fraction(mult * v, hC)
    for j, d in enumerate(lags):
        q = pair_count(R, d, "G", "C")
        Qexp[j] += Fraction(mult, hC) * q
        Qdist[j][q] += Fraction(mult, hC)
DT = cyc_counts(T_acag, 9)
check(rounded(E_acag) == DT,
      "ACAG: rounded deletion mixture is D(T) (max frac dist %.4f)" % float(max_frac_dist(E_acag)))
n0_C = max(Fraction(10 ** 14), Fraction(2 ** 27) * L_C * L_C * alpha ** 18)
spec_margin = margin_to_boundary(E_acag.values())
spec_cheb = Fraction(2 ** 18) * L_C * L_C * alpha ** 18 / (n0_C * spec_margin * spec_margin)
check(spec_margin == Fraction(801, 3202)
      and spec_cheb == Fraction(2563201, 82124928) and spec_cheb <= Fraction(1, 32),
      "ACAG spectrum concentration by Chebyshev, not Theorem 2.3: exact margin %s = %.5f, "
      "union %.6f <= 1/32" % (spec_margin, float(spec_margin), float(spec_cheb)))
dev_acag = max(abs(E_acag[w] - DT[w]) for w in set(E_acag) | set(DT))
check(dev_acag > Fraction(162, hC),
      "Theorem 2.2 is FALSE on the ACAG witness: max deviation %.5f > 162/1601 = %.5f"
      % (float(dev_acag), float(Fraction(162, hC))))
check(1001 < hC - 9,
      "ACAG witness run R=1001 is outside the repaired hypothesis R >= h-9 = 1592")
Dhat = rounded(E_acag)
m2 = Dhat["C" * 9] + 8
m4 = Dhat["G" * 9] + 8
SA = Dhat["A" * 9] + 16
check((m2, m4, SA) == (m8, m8, a_run + m8), "ACAG parse: (m2,m4,S_A) = (%d,%d,%d)" % (m2, m4, SA))
check(SA + m2 + m4 == L_C, "ACAG parse: S_A + m2 + m4 = L")
support = set(Dhat)
expected_support = {"A" * 9, "C" * 9, "G" * 9}
for j in range(1, 9):
    expected_support |= {"A" * j + "C" * (9 - j), "C" * j + "A" * (9 - j),
                         "A" * j + "G" * (9 - j), "G" * j + "A" * (9 - j)}
check(support == expected_support, "ACAG parse: support is exactly the four-block pattern")
check(max_frac_dist(Counter(dict(zip(lags, Qexp)))) < Fraction(1, 2),
      "ACAG pair means round: max frac dist %.4f < 1/2"
      % float(max(abs(v - round_frac(v)) for v in Qexp)))
Qround = [round_frac(v) for v in Qexp]


def Vsplit(s):
    return [max(0, min(x + m4, s + m2) - max(x, s)) for x in xjs]


matches = [s for s in range(m8, SA - m8 + 1) if Vsplit(s) == Qround]
check(matches == [a_run], "ACAG pair vector matches exactly one split: s = %s" % matches)
check(Vsplit(a_run) == Qround, "ACAG pair vector equals V(a) at the true split a = %d" % a_run)
check(DT == Dhat, "ACAG candidate spectrum equals the estimated spectrum (check (ii))")
check(all(b >= m8 for b in (m2, m4)) and m8 <= a_run <= SA - m8,
      "ACAG candidate T is balanced (every block >= L/8)")
# nearest competing split in L1 distance
best = min((sum(abs(x - y) for x, y in zip(Vsplit(s), Qround)), s)
           for s in range(m8, SA - m8 + 1) if s != a_run)
check(best[0] > 0, "nearest competing split s=%d has L1 distance %d" % (best[1], best[0]))

# Pair concentration at the TRUE margins, with the exact variance of E[T|R].
pair_margins = [margin_to_boundary([v]) for v in Qexp]
pair_margin = min(pair_margins)
check(pair_margin == Fraction(401, 3202),
      "ACAG pair: true minimum margin %s = %.5f < 1/2 (the written 1/2 step is too coarse)"
      % (pair_margin, float(pair_margin)))
varf = [sum(cnt * (q - Qexp[j]) ** 2 for q, cnt in Qdist[j].items())
        for j in range(len(lags))]
max_varf = max(varf)
check(max_varf == Fraction(600600, 2563201) and max_varf <= Fraction(2344, 10000),
      "E[T|R] is NOT constant at h = L+1: max_lag Var(E[T|R]) = %s = %.5f <= 0.2344"
      % (max_varf, float(max_varf)))
bb = 2 * L_C * alpha ** 2
expos = []
for j in range(len(lags)):
    v = 3 * L_C * alpha ** 4 + varf[j]
    eps = pair_margins[j]
    expos.append(n0_C * eps * eps / (2 * v + Fraction(2, 3) * bb * eps))
min_expo = min(expos)
check(min_expo >= Fraction(11, 10) * 10 ** 9,
      "ACAG pair Bernstein exponent at n >= n0 is >= 1.1e9 (exact min %.1f)" % float(min_expo))
check(min_expo >= 100 and 34 * Fraction(1, 2) ** 100 <= Fraction(1, 32),
      "ACAG pair union bound 34 exp(-exponent) <= 34 2^-100 <= 1/32")

# ---------------------------------------------------------------- [F]
print("== [F] concentration and tail arithmetic ==")
for L in [400, 1600]:
    n0 = max(10 ** 14, 2 ** 27 * L * L * alpha ** 18)
    # Chebyshev union over 4^9 coordinates with margin >= 1/4
    union = Fraction(2 ** 18) * (L * L) * alpha ** 18 / (n0 * Fraction(1, 16))
    check(union <= Fraction(1, 32),
          "L=%d: Chebyshev union at n0 = %d is %.4g <= 1/32" % (L, n0, float(union)))
    check(n0 >= 14000 * L * (3 + 14), "L=%d: n0 above the front-end threshold" % L)
    check(n0 >= 24000 * L * (3 + math.ceil(math.log(L))), "L=%d: n0 above the 24000 L(t+lnL) branch scale" % L)
check(Fraction(24) * alpha ** 4 + Fraction(8, 3) * alpha ** 2 <= 33,
      "pair Bernstein denominator 24 alpha^4 + 8/3 alpha^2 <= 33")
check(34 <= 2 ** (726 * 3 - 2), "pair union bound 34 <= 2^(726 t - 2) at t = 3")
check(1 - Fraction(1, 32) - Fraction(1, 32) > Fraction(1, 8),
      "wrong-emission probability >= 1 - 1/32 - 1/32 > 1/8")
check(1 - Fraction(1, 32) - Fraction(1, 2 ** 40) > Fraction(7, 8),
      "anchor wrong-emission probability > 7/8")

# ---------------------------------------------------------------- [G]
print("== [G] alignment (tag 9): flat-profile obstruction ==")
k_a = math.ceil(math.log(L_A))
beta = Fraction(29, 813)
Wd = []
for d in range(1, L_A):
    H = sum(1 for x in range(L_A)
            if any(T_anchor[(x + i) % L_A] != T_anchor[(x + d + i) % L_A] for i in range(k_a)))
    Wd.append(sum(beta ** sum(1 for i in range(k_a)
                             if T_anchor[(x + i) % L_A] != T_anchor[(x + d + i) % L_A])
                  for x in range(L_A)))
check(min(Wd) >= L_A - 2 * (k_a + 8),
      "W_d(T) >= L - 2(k+8) for every d != 0 (min %.1f, k = %d)" % (float(min(Wd)), k_a))
check(max(Wd) > Fraction(L_A, 10), "(H) fails on T: max W_d = %.1f > L/10 = 40" % float(max(Wd)))
check(Fraction(L_A, L_A - 2 * (k_a + 8)) <= 2, "vote ratio L/(L-2(k+8)) <= 2 (flat profile)")


def R1(w, k=9):
    edges = Counter()
    for x in range(len(w)):
        edges["".join(w[(x + i) % len(w)] for i in range(k))] += 1
    exits = {}
    for c, v in edges.items():
        pre, suf = c[:-1], c[1:]
        if pre != suf:
            exits.setdefault(pre, set()).add(suf)
    return all(len(e) <= 1 for e in exits.values())


check(R1(T_anchor), "T is R1, so the tag-9 check (spectrum match plus R1) accepts D(T)")

# ---------------------------------------------------------------- [H]
print("== [H] composition constants ==")
C = 2 ** 4149
check(125 * Fraction(14, 10 ** 13) < 2 ** 4148 or 125 * (14 * 10 ** 12) < 2 ** 4148,
      "125 * 1.4e13 = 1.75e15 < 2^4148")
check(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")
check(C == 2 ** 4149, "final constant C = 2^4149")
check(125 * 65782743180000 < 2 ** 4148, "125 c_7(2) < 2^4148 (X7' bookkeeping)")
check(125 * 32891371590000 < 2 ** 4148, "125 C_0,7(2) < 2^4148 (X7' bookkeeping)")

# ---------------------------------------------------------------- [I]
print("== [I] (GUARD): linear-window identity and the h = 2L ambiguity ==")
# Identity: the read k-mer marginal equals c_k(w)/h exactly, for every h.
ok_identity = True
for h in range(4, 8):
    for L in range(2, h + 1):
        for k in range(1, min(3, L) + 1):
            words = ["".join(t) for t in itertools.product("AC", repeat=h)]
            for S in words:
                ck = cyc_counts(S, k)
                avg = Counter()
                for r in range(h):
                    for w, v in linear_counts((S[r:] + S[:r])[:L], k).items():
                        avg[w] += Fraction(v, h * (L - k + 1))
                for w in set(ck) | set(avg):
                    if avg[w] != Fraction(ck[w], h):
                        ok_identity = False
check(ok_identity, "read k-mer marginal = c_k(w)/h exactly (all binary S, h<=7, L<=h, k<=3)")

# h = L+1: if c_k(w)/h were a length-L law, all c_k(w) would be divisible by L+1.
ok_den = True
for L in range(2, 9):
    for S in ["".join(t) for t in itertools.product("AC", repeat=L + 1)]:
        if not primitive(S):
            continue
        ck = cyc_counts(S, 2)
        if all(v % (L + 1) == 0 for v in ck.values()):
            ok_den = False
check(ok_den, "h=L+1: no primitive binary S has every 2-mer count divisible by L+1 (L<=8)")

# h = 2L: S = T T' has c_9(S)/(2L) = c_9(T)/L.
cS = cyc_counts(S_pair, 9)
cT = cyc_counts(T_block, 9)
check(all(Fraction(cS[w], len(S_pair)) == Fraction(cT[w], len(T_block)) for w in set(cS) | set(cT)),
      "h=2L: c_9(S)/h equals c_9(T)/L exactly (S = T T', both in C_506)")

print()
if FAILS:
    print("FAILURES:", len(FAILS))
    raise SystemExit(1)
print("OK: all full-read B=L guard checks passed")
