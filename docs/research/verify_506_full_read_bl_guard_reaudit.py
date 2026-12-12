#!/usr/bin/env python3
"""Independent exact verifier for docs/research/full-read-bl-guard-reaudit-506.md (#506).

Standard library only.  Every decision is exact integer / Fraction
arithmetic; there is no randomness and no floating point in any decision
(floats appear only in printed messages, after the exact decision).

This file is written from the definitions in the notes; it imports nothing
from verify_506_full_read_bl_guard.py, verify_506_full_read_bl_guard_audit.py
or any other shipped verifier.

Blocks:
  [A] channel and inverse-channel constants
  [B] C_506 membership of the witnesses used by the repaired note
  [C] F1: dominant-run mixtures, exact range, counterexamples, repaired bound
  [D] F5: anchor (tag 11) static checks and the g = 1..8 extension
  [E] F2-F3: ACAG (tag 7) spectrum, parse, pair vector, exact concentration
  [F] tail arithmetic at n0 and the 15/16 conclusion
  [G] tag 9 flat-profile obstruction
  [H] composition bookkeeping
  [I] (GUARD): linear-window identity, h = L+1 denominator fact, h = 2L ambiguity
"""

from collections import Counter
from fractions import Fraction
import math

FAILS = []


def check(cond, msg):
    if cond:
        print("[ok] " + msg)
    else:
        print("[FAIL] " + msg)
        FAILS.append(msg)


# ---------------------------------------------------------------- basics

def cyc_counts(w, k):
    """Cyclic k-mer multiplicity of a circular word."""
    h = len(w)
    ww = w + w
    return Counter(ww[i:i + k] for i in range(h))


def linear_counts(w, k):
    h = len(w)
    return Counter(w[i:i + k] for i in range(h - k + 1))


def delete_block(w, d, g):
    """Cyclic word w with the g letters starting at d deleted."""
    h = len(w)
    return "".join(w[(d + g + i) % h] for i in range(h - g))


def is_rotation(a, b):
    return len(a) == len(b) and a in b + b


def primitive(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and w == w[:p] * (h // p):
            return False
    return True


def singleton_fibre(w, L):
    """All (L-1)-mers of the circular word w are distinct."""
    h = len(w)
    ww = w + w
    return len({ww[i:i + L - 1] for i in range(h)}) == h


def round_frac(f):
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


def margin_to_boundary(E):
    """Minimum distance of a value from the nearest half-integer."""
    return min(min(abs(v - math.floor(v) - Fraction(1, 2)),
                   abs(v - math.floor(v) + Fraction(1, 2))) for v in E.values())


def mixture(S, g, k=9):
    """Exact E[Dhat] over the h uniform cyclic deletions of g letters."""
    h = len(S)
    E = Counter()
    for d in range(h):
        R = delete_block(S, d, g)
        for w, v in cyc_counts(R, k).items():
            E[w] += Fraction(v, h)
    return E


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def Wweight(a, D):
    """W(a) = sum_{w != a} D_w 60^{-dist(w,a)} over a spectrum D."""
    return sum(Fraction(v, 60 ** hamming(w, a)) for w, v in D.items() if w != a)


def max_run_length(w):
    h = len(w)
    best = 0
    run = 1
    for i in range(1, 2 * h):
        if w[i % h] == w[(i - 1) % h]:
            run += 1
        else:
            run = 1
        best = max(best, min(run, h))
    return best


# ---------------------------------------------------------------- [A]
print("== [A] channel and inverse-channel constants ==")
Kdiag, Koff = Fraction(19, 20), Fraction(1, 60)
Mdiag, Moff = Fraction(59, 56), Fraction(-1, 56)
alpha = Mdiag
check(Kdiag + 3 * Koff == 1, "K row sums to 1 (19/20 + 3/60 = 1)")
check(Kdiag * Mdiag + 3 * Koff * Moff == 1 and
      Kdiag * Moff + Koff * Mdiag + 2 * Koff * Moff == 0,
      "K M = I on the 4-letter simplex (both diagonal and off-diagonal)")
check(56 * Mdiag == 59 and 56 * Moff == -1,
      "Mtilde = 56 M has entries 59 on the diagonal and -1 off it")
check(alpha ** 18 < 3, "alpha^18 < 3 (alpha = 59/56 = %.6f)" % float(alpha))

# ---------------------------------------------------------------- [B]
print("== [B] C_506 membership of the witnesses ==")
L_A = 400
S_anchor = "A" * 9 + "C" * (L_A - 8)     # h = 401 = L+1
T_anchor = "A" * 9 + "C" * (L_A - 9)     # |T| = 400 = L
check(len(S_anchor) == L_A + 1 and len(T_anchor) == L_A,
      "anchor witness |S| = 401 = L+1 and |T| = 400 = L")
check(primitive(S_anchor) and primitive(T_anchor),
      "anchor witness and candidate are primitive")
check(singleton_fibre(S_anchor, L_A),
      "anchor witness has a singleton L-spectrum fibre (all 399-mers distinct)")
check(singleton_fibre(T_anchor, L_A),
      "anchor candidate has a singleton L-spectrum fibre")

L_C = 1600
m8 = L_C // 8
a_run = L_C - 3 * m8
S_acag = "A" * (a_run + 1) + "C" * m8 + "A" * m8 + "G" * m8
T_acag = "A" * a_run + "C" * m8 + "A" * m8 + "G" * m8
check(len(S_acag) == L_C + 1 and len(T_acag) == L_C,
      "ACAG witness |S| = 1601 = L+1 and |T| = 1600 = L (L = 1600)")
check(primitive(S_acag), "ACAG witness is primitive")
check(singleton_fibre(S_acag, L_C),
      "ACAG witness has a singleton L-spectrum fibre (all 1599-mers distinct)")
check(len(T_acag) != len(S_acag),
      "ACAG candidate is not a rotation of the witness (lengths 1600 vs 1601)")

T_block = "A" * 9 + "C" * 9 + "A" * 9 + "G" * 9 + "A" * 9 + "T" * 9
T_block2 = "A" * 9 + "C" * 9 + "A" * 9 + "T" * 9 + "A" * 9 + "G" * 9
L_pair = len(T_block)
S_pair = T_block + T_block2
check(L_pair == 54 and len(S_pair) == 108 == 2 * L_pair,
      "pair witness L = 54 and h = 108 = 2L")
check(cyc_counts(T_block, 9) == cyc_counts(T_block2, 9),
      "the block pair T, T' has identical cyclic 9-spectra")
check(primitive(S_pair), "pair witness S = T T' is primitive")
check(singleton_fibre(S_pair, L_pair),
      "pair witness has a singleton L-spectrum fibre (all 53-mers distinct)")
check(cyc_counts(S_pair, 9) == Counter({w: 2 * v for w, v in cyc_counts(T_block, 9).items()}),
      "cyclic 9-spectrum of S = T T' is exactly 2 D_9(T)")

# ---------------------------------------------------------------- [C]
print("== [C] F1: dominant-run mixtures, range, counterexamples ==")

# Lemma 2.1 on all binary words h <= 7.
lem_ok = True
for h in range(2, 8):
    for bits in range(2 ** h):
        w = "".join("AC"[(bits >> i) & 1] for i in range(h))
        L = h
        for g in range(1, h):
            for d1 in range(h):
                for d2 in range(h):
                    R1 = delete_block(w, d1, g)
                    R2 = delete_block(w, d2, g)
                    for k in range(1, L + 1):
                        c1 = cyc_counts(R1, k)
                        c2 = cyc_counts(R2, k)
                        m = max(abs(c1[x] - c2[x]) for x in set(c1) | set(c2))
                        if m > 2 * (g + k - 1):
                            lem_ok = False
check(lem_ok, "Lemma 2.1 |D_c(R_1)-D_c(R_2)| <= 2(g+k-1) (all binary h <= 7, all g, blocks, k)")

# Anchor mixtures g = 1..12.
anchor_fracs = []
for g in range(1, 13):
    S = "A" * 9 + "C" * (L_A + g - 9)
    E = mixture(S, g)
    anchor_fracs.append(max_frac_dist(E))
    check(rounded(E) == cyc_counts(T_anchor, 9),
          "L=400 g=%d: the rounded deletion mixture is D(T) (max frac dist %.4f)"
          % (g, float(max_frac_dist(E))))

# Grid check of the sufficient rounding inequality.
for L in (100, 200, 400):
    T = "A" * 9 + "C" * (L - 9)
    bad = []
    tested = 0
    for g in range(1, 40):
        h = L + g
        if 4 * (g + 8) ** 2 <= h:
            tested += 1
            E = mixture("A" * 9 + "C" * (h - 9), g)
            if rounded(E) != cyc_counts(T, 9):
                bad.append(g)
    check(not bad,
          "L=%d: for every g <= 39 with 4(g+8)^2 <= h (%d values) the exact rounding is D(T)"
          % (L, tested))

# Exact range.
gmax = max(g for g in range(1, 200) if 8 * (g + 8) ** 2 <= 1601)
check(gmax == 6, "Theorem 2.3 exact range at h=1601: 8(g+8)^2 <= h iff g <= 6")
check(all(8 * (g + 8) ** 2 > 401 for g in range(1, 200)),
      "Theorem 2.3 exact range at h=401 (L=400) is empty")

# sqrt(h)/3 threshold: the note's quadratic is the squared real-g form.
poly = lambda h: h * h - 156672 * h + 21233664
check(poly(156536) < 0 <= poly(156537),
      "Corollary 2.4: h^2-156672h+21233664 changes sign between 156536 and 156537")
check(all(8 * (g + 8) ** 2 <= h for h in range(156537, 160000)
          for g in [math.isqrt(h) // 3] if g >= 1),
      "for h >= 156537, g = floor(sqrt(h)/3) satisfies 8(g+8)^2 <= h")
sharp = max(h for h in range(2, 160000)
            if math.isqrt(h) // 3 >= 1 and
            8 * (math.isqrt(h) // 3 + 8) ** 2 > h)
check(sharp == 154567,
      "sharp integer threshold is h >= 154568, not 156537 (last failure h = %d)" % sharp)

# Counterexamples.
for (R, c) in ((200, 200), (100, 600)):
    h = R + c
    S = "A" * R + "C" * c
    T = "A" * (R - 1) + "C" * c
    E = mixture(S, 1)
    DT = cyc_counts(T, 9)
    dev = E["A" * 9] - DT["A" * 9]
    check(dev == Fraction(c, h) and dev > Fraction(162, h),
          "Theorem 2.2 is false as stated: h=%d, S=A^%d C^%d, g=1: deviation %s > %s = 2(g+8)^2/h"
          % (h, R, c, dev, Fraction(162, h)))
    check(dev <= Fraction(h - R + 1, h) * 18,
          "the general bound ((h-R+g)/h) 2(g+8) does hold on the h=%d counterexample" % h)
    if 8 * 81 <= h:
        check(rounded(E) != DT and round_frac(E["A" * 9]) == 92 and DT["A" * 9] == 91,
              "Theorem 2.3 is false as stated: h=%d satisfies 8(g+8)^2 <= h but rounds "
              "to 92 at A^9, not to D_{A^9}(T) = 91" % h)

# Repaired bound on the anchor word (R = h-9) for g = 1..12.
fix_ok = True
for g in range(1, 13):
    S = "A" * 9 + "C" * (391 + g)
    h = len(S)
    R = max_run_length(S)
    E = mixture(S, g)
    DT = cyc_counts(T_anchor, 9)
    dev = max(abs(E[w] - DT[w]) for w in set(E) | set(DT))
    if not (R >= h - 9 and dev <= Fraction(2 * (g + 8) ** 2, h)):
        fix_ok = False
check(fix_ok,
      "Theorem 2.2 under R >= h-9 holds on the anchor word for g = 1..12 "
      "(R = h-9 there)")

# ACAG witness violates the unrepaired bound.
E_acag = mixture(S_acag, 1)
DT_acag = cyc_counts(T_acag, 9)
dev_acag = max(abs(E_acag[w] - DT_acag[w]) for w in set(E_acag) | set(DT_acag))
check(dev_acag == Fraction(400, 1601) and dev_acag > Fraction(162, 1601),
      "Theorem 2.2 is false on the ACAG witness: max deviation %s > 162/1601 = %s"
      % (dev_acag, Fraction(162, 1601)))
check(1001 < 1601 - 9,
      "the ACAG witness run R = 1001 is outside the repaired hypothesis R >= h-9 = 1592")

# ---------------------------------------------------------------- [D]
print("== [D] F5: anchor (tag 11) static checks and the g = 1..8 extension ==")
DA = cyc_counts(T_anchor, 9)
check(DA["A" * 9] == 1, "anchor candidate T has exactly one A^9")
W0 = Wweight("A" * 9, DA)
check(W0 <= Fraction(1, 20),
      "W(A^9) over D(T) = %.10f <= 1/20" % float(W0))
order = {c: i for i, c in enumerate("ACGT")}
admitted = sorted([w for w in DA if Wweight(w, DA) <= Fraction(1, 20)],
                  key=lambda w: [order[c] for c in w])
check(len(admitted) == 14 and admitted[0] == "A" * 9,
      "A^9 is the lexicographically least admitted unique 9-mer (%d admitted)" % len(admitted))
pT = Fraction(19, 20) ** 9
check(pT >= Fraction(63, 100), "pT = (19/20)^9 = %.10f >= 63/100" % float(pT))
gap = Fraction(1097, 2000) - Fraction(1, 15)
check(gap == Fraction(2891, 6000), "gap = 1097/2000 - 1/15 = 2891/6000")
f = Fraction(L_A - 8, L_A + 1)
EZ = f * pT * Fraction(14, 15) - 2 * W0
check(EZ >= gap / 2 + Fraction(1, 4),
      "anchor vote mean E[Z] = %.10f >= gap/2 + 1/4 = %.10f" % (float(EZ), float(gap / 2 + Fraction(1, 4))))
check(all(8 * (g + 8) ** 2 > 401 + g for g in range(1, 100)) and
      all(4 * (g + 8) ** 2 < 401 + g for g in (1, 2)) and
      all(4 * (g + 8) ** 2 >= 401 + g for g in range(3, 100)),
      "at L=400 Theorems 2.2-2.3 cover only g=1,2 for rounding and no g for concentration")

n0_A = max(Fraction(10 ** 14), Fraction(2 ** 27) * L_A * L_A * alpha ** 18)
EZmin = None
for g in range(1, 9):
    Sg = "A" * 9 + "C" * (391 + g)
    check(primitive(Sg) and singleton_fibre(Sg, L_A), "g=%d: S_g is in C_506" % g)
    Eg = mixture(Sg, g)
    mg = margin_to_boundary(Eg)
    cheb = Fraction(2 ** 18) * L_A * L_A * alpha ** 18 / (n0_A * mg * mg)
    check(rounded(Eg) == DA and cheb <= Fraction(1, 32),
          "g=%d finite computation: rounds to D(T), exact margin %.4f, Chebyshev union %.5f <= 1/32"
          % (g, float(mg), float(cheb)))
    fg = Fraction(L_A - 8, L_A + g)
    Wf = sum(v * Fraction(1, 60) ** hamming(w, "A" * 9) for w, v in Eg.items() if w != "A" * 9)
    EZg = fg * pT * Fraction(14, 15) - 2 * Wf
    EZmin = EZg if EZmin is None else min(EZmin, EZg)
check(EZmin == Fraction(35669434449627649, 71383680000000000) and
      EZmin >= Fraction(499686, 1000000) and EZmin > gap / 2 + Fraction(1, 4),
      "g=1..8 finite computation: min vote mean (exact W_false) = %.6f >= 0.499686 > gap/2+1/4 = %.6f"
      % (float(EZmin), float(gap / 2 + Fraction(1, 4))))
check(all(not singleton_fibre("A" * 9 + "C" * (391 + g), L_A) for g in range(9, 13)),
      "anchor extension stops at g=8: for g=9..12 the 399-mer C^399 repeats and S_g is not in C_506")

# ---------------------------------------------------------------- [E]
print("== [E] F2-F3: ACAG (tag 7) spectrum, parse, pair vector, concentration ==")
hC = len(S_acag)

# Group deletions by rotation class: deleting anywhere in one run gives the
# same circular word, so the four classes have the four run lengths.
runs = []
i = 0
while i < hC:
    j = i
    while j < hC and S_acag[j] == S_acag[i]:
        j += 1
    runs.append((S_acag[i], i, j - i))
    i = j
classes = []
for (ch, st, ln) in runs:
    rep = delete_block(S_acag, st, 1)
    for d in range(st, st + ln):
        if not is_rotation(delete_block(S_acag, d, 1), rep):
            check(False, "deletion classes are not the four runs")
    classes.append((rep, ln))
check(sum(ln for _, ln in classes) == hC and len(classes) == 4,
      "the 1601 deletions fall into four rotation classes of sizes %s"
      % [ln for _, ln in classes])

E = Counter()
for rep, ln in classes:
    for w, v in cyc_counts(rep, 9).items():
        E[w] += Fraction(ln * v, hC)
mf = max_frac_dist(E)
check(mf == Fraction(400, 1601) and margin_to_boundary(E) == Fraction(801, 3202),
      "ACAG spectrum: max fractional distance %s, exact margin %s = 0.25016 >= 1/4"
      % (mf, margin_to_boundary(E)))
D = rounded(E)
check(D == DT_acag and sum(D.values()) == L_C,
      "ACAG spectrum rounds to D(T) (total L = 1600)")
check(len([w for w, v in D.items() if v]) == 35,
      "ACAG support is exactly the four-block pattern (35 windows)")
m2, m4, SA = D["C" * 9] + 8, D["G" * 9] + 8, D["A" * 9] + 16
check((m2, m4, SA) == (200, 200, 1200) and SA + m2 + m4 == L_C,
      "ACAG parse (m_2,m_4,S_A) = (%d,%d,%d) with S_A+m_2+m_4 = L" % (m2, m4, SA))
check(DT_acag == D,
      "ACAG candidate spectrum equals the estimated spectrum (check (ii))")
check(min(1000, 200, 200, 200) >= -(-L_C // 8),
      "ACAG candidate T is balanced (every block >= ceil(L/8) = 200)")

W = L_C // 16
xs = [j * W for j in range(14)]
ds = [m4 + x for x in xs]
check(all(x < L_C - m4 for x in xs) and len(ds) == 14,
      "14 grid lags d_j = m_4 + x_j, x_j = j*100 < L - m_4")


def Qd(R, d):
    L = len(R)
    return sum(1 for x in range(L) if R[x] == "G" and R[(x + d) % L] == "C")


means, variances = [], []
for d in ds:
    mean = sum(Fraction(Qd(rep, d) * ln, hC) for rep, ln in classes)
    var = sum(Fraction(ln, hC) * (Qd(rep, d) - mean) ** 2 for rep, ln in classes)
    means.append(mean)
    variances.append(var)
check(max(abs(v - round_frac(v)) for v in means) == Fraction(600, 1601),
      "ACAG pair means: max fractional part %s = 0.37477 < 1/2"
      % Fraction(600, 1601))


def V(s):
    return [max(0, min(x + m4, s + m2) - max(x, s)) for x in xs]


rounded_means = [round_frac(v) for v in means]
matches = [s for s in range(200, 1001) if V(s) == rounded_means]
dist = lambda s: sum(abs(a - b) for a, b in zip(V(s), rounded_means))
check(matches == [1000],
      "ACAG pair vector matches V(s) for exactly one split s in [200,1000], s = 1000")
check(min((dist(q), q) for q in range(200, 1001) if q != 1000) == (4, 999),
      "the nearest competing split s = 999 has L1 distance 4")
vmax = max(variances)
check(vmax == Fraction(600600, 2563201) and vmax <= Fraction(2344, 10000),
      "E[T|R] is not constant at h = L+1: max_lag Var = %s = %.5f <= 0.2344"
      % (vmax, float(vmax)))
check(ds[variances.index(vmax)] == 1100,
      "the maximum Var(E[T|R]) is attained at lag d = 1100")

margin = Fraction(401, 3202)
n0_C = max(Fraction(10 ** 14), Fraction(2 ** 27) * L_C * L_C * alpha ** 18)
check(n0_C > 10 ** 14,
      "L=1600: n0 = 2^27 L^2 alpha^18 = %.2f > 10^14" % float(n0_C))
Varr = 3 * L_C * alpha ** 4 + vmax
rng = 2 * L_C * alpha ** 2
expo = n0_C * margin ** 2 / (2 * Varr + Fraction(2, 3) * rng * margin)
check(expo == Fraction(905078437003879011003617977006457289075,
                       796043365509590112065883246592) and expo >= Fraction(11, 10) * 10 ** 9,
      "ACAG pair Bernstein exponent at n >= n0 is >= 1.1e9 (exact %.1f)" % float(expo))
check(expo >= 7 and 2718 ** 7 > 1088 * 1000 ** 7,
      "ACAG pair union bound 34 exp(-exponent) <= 1/32 (exponent >= 7 and 34*32 = 1088 < e^7)")

# ---------------------------------------------------------------- [F]
print("== [F] tail arithmetic at n0 and the 15/16 conclusion ==")
cheb1600 = Fraction(2 ** 18) * L_C * L_C * alpha ** 18 / (n0_C * margin_to_boundary(E) ** 2)
check(cheb1600 == Fraction(2563201, 82124928) and cheb1600 <= Fraction(1, 32),
      "L=1600 spectrum Chebyshev at n0: 2563201/82124928 = %.6f <= 1/32" % float(cheb1600))
marginA = margin_to_boundary(mixture("A" * 9 + "C" * 391, 1))
cheb400 = Fraction(2 ** 18) * L_A * L_A * alpha ** 18 / (n0_A * marginA ** 2)
check(cheb400 <= Fraction(1, 32),
      "L=400 spectrum Chebyshev at n0 = 10^14: %.5f <= 1/32" % float(cheb400))
check(n0_A >= 24000 * L_A * (3 + 6) and n0_C >= 24000 * L_C * (3 + 8),
      "n0 is above the branch scale 24000 L(t+ln L) at t=3 for both L (using ln 400 < 6, ln 1600 < 8)")
check(1 - Fraction(1, 32) - Fraction(1, 32) == Fraction(15, 16),
      "wrong-emission probability >= 1 - 1/32 - 1/32 = 15/16 > 1/8")

# ---------------------------------------------------------------- [G]
print("== [G] tag 9 flat-profile obstruction ==")
L_G = 400
T_G = "A" * 9 + "C" * (L_G - 9)
k_a = math.ceil(math.log(L_G))
check(k_a == 6, "k_a = ceil(ln 400) = 6")


def Wd(S, d, k, beta):
    L = len(S)
    return sum(beta ** sum(S[(x + i) % L] != S[(x + d + i) % L] for i in range(k))
               for x in range(L))


beta = Fraction(29, 813)
Ws = [Wd(T_G, d, k_a, beta) for d in range(1, L_G)]
check(min(Ws) >= L_G - 2 * (k_a + 8),
      "W_d(T) >= L-2(k+8) for every d != 0 (exact min %.4f)" % float(min(Ws)))
check(max(Ws) > Fraction(L_G, 10),
      "(H) fails on T: exact max W_d = %.4f > L/10 = 40" % float(max(Ws)))
check(L_G >= 4 * (k_a + 8) and Fraction(L_G, L_G - 2 * (k_a + 8)) <= 2,
      "vote ratio L/(L-2(k+8)) = %s <= 2 (flat profile), L >= 4(k+8) = %d"
      % (Fraction(L_G, L_G - 2 * (k_a + 8)), 4 * (k_a + 8)))


def R1(S, k=9):
    """Every de Bruijn vertex (a (k-1)-mer) has at most one non-loop out-edge."""
    h = len(S)
    ww = S + S
    edges = Counter()
    for i in range(h):
        e = ww[i:i + k]
        edges[(e[:-1], e[1:])] += 1
    nonloop = {}
    for (a, b) in edges:
        if a != b:
            nonloop[a] = nonloop.get(a, 0) + 1
    return all(v <= 1 for v in nonloop.values())


check(R1(T_G), "T is R1, so the tag-9 check (spectrum match plus R1) accepts D(T)")

# ---------------------------------------------------------------- [H]
print("== [H] composition bookkeeping ==")
check(125 * 14 * 10 ** 12 == 175 * 10 ** 13 and 175 * 10 ** 13 < 2 ** 4148,
      "125 * 1.4e13 = 1.75e15 < 2^4148")
check(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149 (so ceil(2^4148 N*) <= 2^4149 N*)")
check(125 * 24 * 10 ** 11 < 2 ** 4148 and 125 * 35 * 10 ** 9 < 2 ** 4148,
      "125 c_7(2) < 2^4148 and 125 C_0,7(2) < 2^4148 (X7' bookkeeping, using the 2.4e12 / 3.5e10 constants)")

# ---------------------------------------------------------------- [I]
print("== [I] (GUARD): linear-window identity, denominator fact, h = 2L ambiguity ==")
lin_ok = True
for h in range(2, 8):
    for bits in range(2 ** h):
        S = "".join("AC"[(bits >> i) & 1] for i in range(h))
        for L in range(2, h + 1):
            for k in range(1, min(3, L) + 1):
                avg = Counter()
                for r in range(h):
                    read = "".join(S[(r + x) % h] for x in range(L))
                    for w, v in linear_counts(read, k).items():
                        avg[w] += Fraction(v, h * (L - k + 1))
                for w, v in cyc_counts(S, k).items():
                    if avg[w] != Fraction(v, h):
                        lin_ok = False
check(lin_ok,
      "average linear k-window count / (L-k+1) = c_k(w)/h exactly (all binary S, h <= 7, L <= h, k <= 3)")

den_ok = True
for L in range(2, 9):
    h = L + 1
    for bits in range(2 ** h):
        S = "".join("AC"[(bits >> i) & 1] for i in range(h))
        if not primitive(S):
            continue
        c2 = cyc_counts(S, 2)
        if all(v % h == 0 for v in c2.values()):
            den_ok = False
check(den_ok,
      "h=L+1: no primitive binary S has every 2-mer count divisible by L+1 (L = 2..8)")

cS, cT = cyc_counts(S_pair, 9), cyc_counts(T_block, 9)
check(all(Fraction(cS[w], len(S_pair)) == Fraction(cT[w], len(T_block))
          for w in set(cS) | set(cT)),
      "h=2L: c_9(S)/h equals c_9(T)/L exactly for S = T T' in C_506, T = A^9C^9A^9G^9A^9T^9")

# ---------------------------------------------------------------- summary
print()
if FAILS:
    print("FAILED: %d check(s)" % len(FAILS))
    for m in FAILS:
        print("  - " + m)
    raise SystemExit(1)
print("OK: all independent B=L guard re-audit checks passed")
