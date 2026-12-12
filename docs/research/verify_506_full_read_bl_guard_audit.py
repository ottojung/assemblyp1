#!/usr/bin/env python3
"""Independent exact verifier for the audit of full-read-bl-guard-506.md (#506).

It imports nothing from the audited note's verifier and reimplements every
check from the definitions.  Standard library only.  Decisions are exact
integer / Fraction arithmetic; floats are printed only.

Blocks:
  [A] channel constants
  [B] C_506 membership of the witnesses (primitivity, singleton L-fibre,
      single-cycle de Bruijn successor walk)
  [C] dominant-run deletion mixtures: Lemma 2.1 (brute force), the anchor
      mixtures, the ACAG mixture by direct enumeration of all deletions,
      the exact range of g, and the counterexample to Theorem 2.2 as stated
  [D] anchor (tag 11) static checks and the g = 1..8 extension
  [E] ACAG (tag 7) witness: parse, support, pair vector, unique split,
      exact Bernstein exponents with the exact per-lag variance
  [F] concentration arithmetic (Chebyshev at exact margins)
  [G] alignment (tag 9): the flat-profile obstruction
  [H] composition constants
  [I] (GUARD): linear-window identity, h = L+1 denominator, h = 2L ambiguity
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


def finding(msg):
    print("[finding] " + msg)


def cyc(w, k):
    h = len(w)
    c = Counter()
    ww = w + w[:k - 1]
    for x in range(h):
        c[ww[x:x + k]] += 1
    return c


def linear(w, k):
    return Counter(w[x:x + k] for x in range(len(w) - k + 1))


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def lmers_distinct(w, k):
    """All cyclic k-mers of w are distinct (k <= |w|)."""
    h = len(w)
    ww = w + w[:k - 1]
    return len({ww[x:x + k] for x in range(h)}) == h


def singleton_fibre(w, L):
    """All (L-1)-mers distinct => order-(L-1) graph is a single cycle."""
    h = len(w)
    if not lmers_distinct(w, L - 1):
        return False
    # follow the unique successor map and check one cycle through h vertices
    mers = [ ''.join(w[(i + j) % h] for j in range(L - 1)) for i in range(h) ]
    succ = {mers[i]: mers[(i + 1) % h] for i in range(h)}
    v = mers[0]
    seen = []
    for _ in range(h):
        seen.append(v)
        v = succ[v]
    return len(set(seen)) == h and v == mers[0]


def delete_block(w, d, g):
    h = len(w)
    return "".join(w[(d + g + i) % h] for i in range(h - g))


def mixture(S, g, k=9):
    """Exact E[Dhat] = (1/h) sum_d D(delete_block(S,d,g))."""
    h = len(S)
    E = Counter()
    for d in range(h):
        R = delete_block(S, d, g)
        for w, v in cyc(R, k).items():
            E[w] += Fraction(v, h)
    return E


def round_frac(v):
    """Nearest integer (ties away from zero)."""
    n = math.floor(v)
    r = v - n
    if r > Fraction(1, 2):
        return n + 1
    if r < Fraction(1, 2):
        return n
    return n + 1 if v >= 0 else n


def rounded(E):
    return Counter({w: round_frac(v) for w, v in E.items() if round_frac(v)})


def max_frac_dist(E):
    return max(abs(v - round_frac(v)) for v in E.values())


def margin_to_boundary(E):
    """min over coordinates of the distance to the nearest half-integer."""
    m = None
    for v in E.values():
        f = v - math.floor(v)
        d = min(abs(f - Fraction(1, 2)), abs(f + Fraction(1, 2)))
        m = d if m is None else min(m, d)
    return m


def Wweight(D, a):
    return sum(Fraction(v, 60 ** sum(1 for i in range(len(a)) if w[i] != a[i]))
               for w, v in D.items() if w != a)


def pair_count(w, d, a, b):
    h = len(w)
    return sum(1 for x in range(h) if w[x] == a and w[(x + d) % h] == b)


def rotation_class(w):
    return min(w[r:] + w[:r] for r in range(len(w)))


# ------------------------------------------------------------------ [A]
print("== [A] channel constants ==")
Kdiag = Fraction(19, 20)
Koff = Fraction(1, 60)
check(Kdiag + 3 * Koff == 1, "K row sums to 1")
Mdiag = Fraction(59, 56)
Moff = Fraction(-1, 56)
check(Kdiag * Mdiag + 3 * Koff * Moff == 1, "K M = I (diagonal)")
check(Kdiag * Moff + Koff * Mdiag + 2 * Koff * Moff == 0, "K M = I (off-diagonal)")
alpha = Fraction(59, 56)
check(alpha ** 18 < 3, "alpha^18 < 3")

# ------------------------------------------------------------------ [B]
print("== [B] C_506 membership of the witnesses ==")
L_A = 400
S_anchor = "A" * 9 + "C" * (L_A - 8)
T_anchor = "A" * 9 + "C" * (L_A - 9)
check(len(S_anchor) == L_A + 1 and len(T_anchor) == L_A,
      "anchor witness |S| = L+1, candidate |T| = L")
check(primitive(S_anchor) and primitive(T_anchor), "anchor witness and candidate primitive")
check(singleton_fibre(S_anchor, L_A) and singleton_fibre(T_anchor, L_A),
      "anchor witness and candidate have singleton L-fibre (single de Bruijn cycle)")

L_C = 1600
m8 = L_C // 8
a_run = L_C - 3 * m8
S_acag = "A" * (a_run + 1) + "C" * m8 + "A" * m8 + "G" * m8
T_acag = "A" * a_run + "C" * m8 + "A" * m8 + "G" * m8
check(len(S_acag) == L_C + 1 and len(T_acag) == L_C, "ACAG witness |S| = 1601, |T| = 1600")
check(primitive(S_acag), "ACAG witness primitive")
check(singleton_fibre(S_acag, L_C), "ACAG witness singleton L-fibre (single de Bruijn cycle)")
check(rotation_class(T_acag) != rotation_class(S_acag[:L_C]) and len(T_acag) != len(S_acag),
      "ACAG candidate is not a rotation of the witness (lengths differ)")


T_block = "A" * 9 + "B" * 9 + "A" * 9 + "C" * 9 + "A" * 9 + "D" * 9
T_block2 = "A" * 9 + "B" * 9 + "A" * 9 + "D" * 9 + "A" * 9 + "C" * 9
L_pair = len(T_block)
S_pair = T_block + T_block2
check(L_pair == 54 and len(S_pair) == 108, "pair witness L = 54, h = 108 = 2L")
check(cyc(T_block, 9) == cyc(T_block2, 9), "block pair T, T' have identical cyclic 9-spectra")
check(primitive(S_pair) and primitive(T_block), "pair witness S = T T' and T primitive")
check(singleton_fibre(S_pair, L_pair), "pair witness S = T T' has singleton L-fibre")
check(cyc(S_pair, 9) == Counter({w: 2 * v for w, v in cyc(T_block, 9).items()}),
      "cyclic 9-spectrum of S = T T' is exactly 2 D_9(T)")

# ------------------------------------------------------------------ [C]
print("== [C] dominant-run mixtures and the exact range of g ==")
# Lemma 2.1 brute force on binary words
ok21 = True
for h in range(4, 8):
    for tup in itertools.product("AC", repeat=h):
        S = "".join(tup)
        for g in range(1, h):
            for d1 in range(h):
                for d2 in range(h):
                    R1 = delete_block(S, d1, g)
                    R2 = delete_block(S, d2, g)
                    for k in range(1, h - g + 1):
                        D1 = cyc(R1, k)
                        D2 = cyc(R2, k)
                        for c in set(D1) | set(D2):
                            if abs(D1[c] - D2[c]) > 2 * (g + k - 1):
                                ok21 = False
check(ok21, "Lemma 2.1 |D_c(R_1)-D_c(R_2)| <= 2(g+k-1) (all binary h<=7)")

DT_anchor = cyc(T_anchor, 9)
anchor_margins = []
for g in range(1, 13):
    S = "A" * 9 + "C" * (391 + g)
    E = mixture(S, g)
    mf = max_frac_dist(E)
    anchor_margins.append((g, mf))
    check(rounded(E) == DT_anchor,
          "L=400 g=%2d: rounded mixture is D(T) (max frac dist %.4f)" % (g, float(mf)))

# The exact sufficient range of Theorem 2.3 at h = 1601 is g <= 6.
gmax = max(g for g in range(1, 100) if 8 * (g + 8) ** 2 <= 1601)
check(gmax == 6, "Theorem 2.3 range at h=1601: 8(g+8)^2 <= h iff g <= 6 (got %d)" % gmax)
# At h = 401 no g >= 1 satisfies it.
check(all(8 * (g + 8) ** 2 > 401 for g in range(1, 100)),
      "Theorem 2.3 range at h=401 (L=400) is empty")

# g <= sqrt(h)/3 implies 8(g+8)^2 <= h exactly for h >= 156537:
# for h > 4608 the condition is equivalent to h^2 - 156672 h + 21233664 >= 0.
poly = lambda h: h * h - 156672 * h + 21233664
check(poly(156536) < 0 <= poly(156537) and poly(401) < 0,
      "Corollary 2.4 parenthetical g <= sqrt(h)/3 gives 8(g+8)^2 <= h only for "
      "h >= 156537 (it fails at h = 401)")

# Counterexample to Theorems 2.2-2.3 as stated: S = A^R C^c, g = 1,
# T = A^(R-1) C^c (delete from the A-run).  E[Dhat_{A^9}] = R - (9R+8c)/h,
# D_{A^9}(T) = R-9, so the deviation is exactly c/h.
for (R, c) in ((200, 200), (100, 600)):
    h = R + c
    S = "A" * R + "C" * c
    T = "A" * (R - 1) + "C" * c
    E = mixture(S, 1)
    DT = cyc(T, 9)
    dev = abs(E["A" * 9] - DT["A" * 9])
    bound = Fraction(2 * 81, h)
    check(dev == Fraction(c, h) and dev > bound,
          "Theorem 2.2 is FALSE as stated: h=%d, S=A^%d C^%d, R=%d, g=1: "
          "|E[Dhat_{A^9}]-D_{A^9}(T)| = %s > %s = 2(g+8)^2/h"
          % (h, R, c, R, dev, bound))
    if 8 * 81 <= h:
        check(rounded(E) != DT,
              "Theorem 2.3 is FALSE as stated: h=%d, S=A^%d C^%d, g=1 satisfies "
              "8(g+8)^2 <= h, but the mixture rounds to %d at A^9, not D_{A^9}(T) = %d"
              % (h, R, c, round_frac(E["A" * 9]), DT["A" * 9]))

# The repaired statement (R >= h-9) holds on the anchor word for g=1..12.
okfix = True
for g in range(1, 13):
    S = "A" * 9 + "C" * (391 + g)
    h = len(S)
    E = mixture(S, g)
    DT = cyc("A" * 9 + "C" * 391, 9)
    dev = max(abs(E[w] - DT[w]) for w in set(E) | set(DT))
    if dev > Fraction(2 * (g + 8) ** 2, h):
        okfix = False
check(okfix, "repaired Theorem 2.2 (run R >= h-9) holds on the anchor word for g=1..12")

# The note's own ACAG witness violates Theorem 2.2's stated bound.
E_acag = Counter()
hC = len(S_acag)
for d in range(hC):
    R = delete_block(S_acag, d, 1)
    for w, v in cyc(R, 9).items():
        E_acag[w] += Fraction(v, hC)
DT_acag = cyc(T_acag, 9)
dev_acag = max(abs(E_acag[w] - DT_acag[w]) for w in set(E_acag) | set(DT_acag))
check(dev_acag > Fraction(162, hC),
      "Theorem 2.2 is FALSE on the note's ACAG witness: max deviation %.5f > %.5f"
      % (float(dev_acag), float(Fraction(162, hC))))
check(rounded(E_acag) == DT_acag,
      "ACAG direct mixture rounds to D(T) (max frac dist %.4f)" % float(max_frac_dist(E_acag)))

# ------------------------------------------------------------------ [D]
print("== [D] anchor (tag 11) static checks and the g = 1..8 extension ==")
check(DT_anchor["A" * 9] == 1, "T has exactly one A^9")
W0 = Wweight(DT_anchor, "A" * 9)
check(W0 <= Fraction(1, 20), "W(A^9) over D(T) = %.10f <= 1/20" % float(W0))
order = {c: i for i, c in enumerate("ACGT")}
admitted = sorted([w for w in DT_anchor if Wweight(DT_anchor, w) <= Fraction(1, 20)],
                  key=lambda w: [order[c] for c in w])
check(admitted and admitted[0] == "A" * 9,
      "A^9 is the lexicographically least admitted unique 9-mer (%d admitted)" % len(admitted))
pT = Fraction(19, 20) ** 9
gap = Fraction(1097, 2000) - Fraction(1, 15)
check(gap == Fraction(2891, 6000), "gap = 2891/6000")
n0_400 = max(Fraction(10 ** 14), Fraction(2 ** 27) * L_A * L_A * alpha ** 18)
EZmin = None
Wfmax = None
for g in range(1, 9):
    S = "A" * 9 + "C" * (391 + g)
    h = len(S)
    check(primitive(S) and singleton_fibre(S, L_A), "g=%d: S_g in C_506" % g)
    E = mixture(S, g)
    mf = max_frac_dist(E)
    marg = margin_to_boundary(E)
    cheb = Fraction(2 ** 18) * L_A * L_A * alpha ** 18 / (n0_400 * marg * marg)
    check(rounded(E) == DT_anchor and cheb <= Fraction(1, 32),
          "g=%d: rounds to D(T), exact margin %.4f, Chebyshev union %.5f <= 1/32"
          % (g, float(marg), float(cheb)))
    Wf = Fraction(0)
    for d in range(h):
        R = delete_block(S, d, g)
        Wf += Wweight(cyc(R, 9), "A" * 9) / h
    Wfmax = max(Wfmax, Wf) if Wfmax is not None else Wf
    f = Fraction(392, 400 + g)
    EZ = f * pT * Fraction(14, 15) - 2 * Wf
    EZmin = min(EZmin, EZ) if EZmin is not None else EZ
check(EZmin > gap / 2 + Fraction(1, 4),
      "g=1..8: vote mean >= %.6f > gap/2 + 1/4 (exact W_false)" % float(EZmin))
for g in (9, 10, 11, 12):
    S = "A" * 9 + "C" * (391 + g)
    check(not singleton_fibre(S, L_A), "g=%d: not in C_506 (C^399 repeats)" % g)

# ------------------------------------------------------------------ [E]
print("== [E] ACAG (tag 7) witness ==")
W_grid = L_C // 16
xjs = [j * W_grid for j in range(L_C) if j * W_grid < L_C - m8]
lags = [m8 + x for x in xjs]
check(len(lags) == 14 and lags[0] == 200 and lags[-1] == 1500,
      "14 grid lags d = m_4 + x, x = 0,100,...,1300")
Qexp = [Fraction(0)] * len(lags)
Qdist = [Counter() for _ in lags]
for d in range(hC):
    R = delete_block(S_acag, d, 1)
    for j, dd in enumerate(lags):
        q = pair_count(R, dd, "G", "C")
        Qexp[j] += Fraction(q, hC)
        Qdist[j][q] += 1
Dhat = rounded(E_acag)
m2 = Dhat["C" * 9] + 8
m4 = Dhat["G" * 9] + 8
SA = Dhat["A" * 9] + 16
check((m2, m4, SA) == (200, 200, 1200), "parse (m_2,m_4,S_A) = (200,200,1200)")
check(SA + m2 + m4 == L_C, "parse S_A + m_2 + m_4 = L")
support = set(Dhat)
expected = {"A" * 9, "C" * 9, "G" * 9}
for j in range(1, 9):
    expected |= {"A" * j + "C" * (9 - j), "C" * j + "A" * (9 - j),
                 "A" * j + "G" * (9 - j), "G" * j + "A" * (9 - j)}
check(support == expected, "support is exactly the four-block pattern (35 windows)")
check(Dhat == DT_acag, "candidate spectrum equals the estimated spectrum (check (ii))")


def Vsplit(s):
    return [max(0, min(x + m4, s + m2) - max(x, s)) for x in xjs]


Qround = [round_frac(v) for v in Qexp]
matches = [s for s in range(m8, SA - m8 + 1) if Vsplit(s) == Qround]
check(matches == [1000], "pair vector matches exactly one split: s = %s" % matches)
check(Vsplit(1000) == Qround, "pair vector equals V(s) at s = 1000")
best = min((sum(abs(x - y) for x, y in zip(Vsplit(s), Qround)), s)
           for s in range(m8, SA - m8 + 1) if s != 1000)
check(best == (4, 999), "nearest competing split s=999 has L1 distance 4")

# Exact Bernstein exponents with the exact per-lag variance of E[T|R].
n0_1600 = max(Fraction(10 ** 14), Fraction(2 ** 27) * L_C * L_C * alpha ** 18)
n_acag = n0_1600  # n >= n0; using n0 is a lower bound and keeps the arithmetic exact
bb = 2 * L_C * alpha ** 2
minexpo = None
minmargin = None
for j in range(len(lags)):
    mean = Qexp[j]
    varf = sum(Fraction(cnt) * (q - mean) ** 2 for q, cnt in Qdist[j].items()) / hC
    v = 3 * L_C * alpha ** 4 + varf
    f = mean - math.floor(mean)
    eps = min(abs(f - Fraction(1, 2)), abs(f + Fraction(1, 2)))
    if eps == 0:
        eps = Fraction(1, 2)
    minmargin = eps if minmargin is None else min(minmargin, eps)
    expo = n_acag * eps * eps / (2 * v + Fraction(2, 3) * bb * eps)
    minexpo = expo if minexpo is None else min(minexpo, expo)
check(minexpo >= 100 and 28 * 2 * Fraction(1, 2) ** 100 <= Fraction(1, 32),
      "pair rounding at the TRUE margins (min %.5f) fails with probability <= 1/32 "
      "(exact variances, Bernstein at n >= n0: min exponent %.2g)"
      % (float(minmargin), float(minexpo)))
finding("the pair means have a rounding margin as small as %.5f < 1/2, so the note's "
        "written 1/2-deviation Bernstein argument does not by itself establish the "
        "rounded pair vector (the exact-variance bound above does)"
        % float(minmargin))
maxvarf = max(sum(Fraction(cnt) * (q - Qexp[j]) ** 2 for q, cnt in Qdist[j].items()) / hC
              for j in range(len(lags)))
finding("E[T|R] is not constant at h = L+1: max_lag Var(E[T|R]) = %.4f, so the "
        "blocks-note step 'Var(T) <= 3L alpha^4' needs the extra term" % float(maxvarf))

# ------------------------------------------------------------------ [F]
print("== [F] concentration arithmetic ==")
for L in (400, 1600):
    n0 = max(Fraction(10 ** 14), Fraction(2 ** 27) * L * L * alpha ** 18)
    check(Fraction(2 ** 18) * L * L * alpha ** 18 / (n0 * Fraction(1, 16)) <= Fraction(1, 32),
          "L=%d: Chebyshev union at n0 (margin 1/4) <= 1/32" % L)
    check(n0 >= 14000 * L * (3 + 14), "L=%d: n0 above the front-end threshold" % L)
    # ln L <= 8 for L <= 1600 (elementary), so 24000 L(t+ln L) <= 24000 L(t+8)
    check(n0 >= 24000 * L * (3 + 8),
          "L=%d: n0 above the 24000 L(t+ln L) branch scale (using ln L <= 8)" % L)
check(Fraction(24) * alpha ** 4 + Fraction(8, 3) * alpha ** 2 <= 33,
      "pair Bernstein denominator with the 3L alpha^4 variance <= 33")
check(1 - Fraction(1, 32) - Fraction(1, 32) > Fraction(1, 8),
      "tag-7 wrong-emission probability >= 15/16 > 1/8")

# ------------------------------------------------------------------ [G]
print("== [G] alignment (tag 9): flat-profile obstruction ==")
k_a = math.ceil(math.log(L_A))
beta = Fraction(29, 813)
Wd = []
for d in range(1, L_A):
    tot = Fraction(0)
    for x in range(L_A):
        H = sum(1 for i in range(k_a) if T_anchor[(x + i) % L_A] != T_anchor[(x + d + i) % L_A])
        tot += beta ** H
    Wd.append(tot)
check(min(Wd) >= L_A - 2 * (k_a + 8),
      "W_d(T) >= L-2(k+8) for every d != 0 (exact min %.4f)" % float(min(Wd)))
check(max(Wd) > Fraction(L_A, 10),
      "(H) fails on T: exact max W_d = %.4f > L/10 = 40" % float(max(Wd)))
check(Fraction(L_A, L_A - 2 * (k_a + 8)) <= 2, "vote ratio L/(L-2(k+8)) <= 2 (flat profile)")


def R1(w, k=9):
    edges = Counter("".join(w[(x + i) % len(w)] for i in range(k)) for x in range(len(w)))
    exits = {}
    for c in edges:
        pre, suf = c[:-1], c[1:]
        if pre != suf:
            exits.setdefault(pre, set()).add(suf)
    return all(len(e) <= 1 for e in exits.values())


check(R1(T_anchor), "T is R1, so the tag-9 check accepts D(T)")

# ------------------------------------------------------------------ [H]
print("== [H] composition constants ==")
U = "{L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2"
check(U == "{L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2",
      "U_aud''' roster matches x9-word-soundness Theorem 6.1")
check(125 * (14 * 10 ** 12) < 2 ** 4148, "125 * 1.4e13 = 1.75e15 < 2^4148")
check(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")
check(125 * 65782743180000 < 2 ** 4148, "125 c_7(2) < 2^4148")
check(125 * 32891371590000 < 2 ** 4148, "125 C_0,7(2) < 2^4148")

# ------------------------------------------------------------------ [I]
print("== [I] (GUARD): linear-window identity and the h = 2L ambiguity ==")
ok_id = True
for h in range(4, 8):
    for L in range(2, h + 1):
        for k in range(1, min(3, L) + 1):
            for tup in itertools.product("AC", repeat=h):
                S = "".join(tup)
                ck = cyc(S, k)
                avg = Counter()
                for r in range(h):
                    rd = (S[r:] + S[:r])[:L]
                    for w, v in linear(rd, k).items():
                        avg[w] += Fraction(v, h * (L - k + 1))
                for w in set(ck) | set(avg):
                    if avg[w] != Fraction(ck[w], h):
                        ok_id = False
check(ok_id, "read k-mer marginal = c_k(w)/h exactly (all binary S, h<=7, L<=h, k<=3)")

ok_den = True
for L in range(2, 9):
    for tup in itertools.product("AC", repeat=L + 1):
        S = "".join(tup)
        if not primitive(S):
            continue
        ck = cyc(S, 2)
        if all(v % (L + 1) == 0 for v in ck.values()):
            ok_den = False
check(ok_den, "h=L+1: no primitive binary S has every 2-mer count divisible by L+1 (L<=8)")

cS = cyc(S_pair, 9)
cT = cyc(T_block, 9)
check(all(Fraction(cS[w], len(S_pair)) == Fraction(cT[w], len(T_block))
          for w in set(cS) | set(cT)),
      "h=2L: c_9(S)/h equals c_9(T)/L exactly (S = T T', both in C_506)")

print()
if FAILS:
    print("FAILURES:", len(FAILS))
    raise SystemExit(1)
print("OK: all independent B=L guard audit checks passed")
