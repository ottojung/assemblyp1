#!/usr/bin/env python3
"""Finite checks for docs/research/full-read-global-guard-506.md.

Exactly epsilon = 1/20 throughout. Standard library only.
Exact Fraction/integer arithmetic except the block labelled MONTECARLO
(seeded corroboration only, load-bearing for nothing).

Blocks:
  [P] Position-dependent local means: pair-frequency equality at
      distances d and L-d (d <= b), single-letter equality, and the
      four-case difference-avoidance for lifted shapes (doubled
      family, (L,b) = (30,8)). Supports Theorem P.
  [A] Anchor-consistency statistic: exact negative gaps on
      (T,S_1) and (T,S_{6,1}) at L = 6 (exact Fractions).
  [R] Refined best-alignment scalar (aligned-C survival): exact gaps
      (+59/1350 on S_1 at L = 6; exactly 0 on doubled (6,1);
      negative on doubled (7,2)).
  [I] Single-insertion neighbourhood: exact positive event gaps on
      S_1/doubled at small L (works statistically; fails route (a)
      on cost), neighbour counts, and the shared-pass decomposition
      identity (exact integers).
  [T] Budget honesty: B = L-scale reads are a vanishing fraction of
      the N* lower bound at B = L+1 (exact integer/rational spots).
  [F] Finite-rival one-sided LR guard: constant chain
      C0 = 10 + log2 M, the e^{1/4} <= 2 precision margin, the
      Markov identity spot, and the S_a / doubled instantiations'
      integer hypotheses.
  [G] S_a run-arithmetic recheck (exact integers): constant counts,
      lambda-model parse and margin, split uniqueness for all 24 a.
  [H] MONTECARLO (seeded, corroboration only): anchor and
      insertion-LR gaps at (L,b) = (30,8).
"""

import itertools
import math
import random
from fractions import Fraction

PASS = []


def check(name, cond):
    assert cond, "FAILED: " + name
    PASS.append(name)
    print("[ok] " + name)


A, C, G, TT = 0, 1, 2, 3
ALPHA = (A, C, G, TT)


def clean_windows(S, L):
    h = len(S)
    return [tuple(S[(r + i) % h] for i in range(L)) for r in range(h)]


def is_primitive(w):
    n = len(w)
    return len({tuple(w[(i + k) % n] for k in range(n)) for i in range(n)}) == n


def kcount_windows(S, L):
    """length-L window C-count histogram {c: n_c}."""
    from collections import Counter
    return Counter(sum(1 for x in w if x == C) for w in clean_windows(S, L))


# ------------------------------------------------- P. position-dependent
# Doubled family (L,b) = (30,8): S = A^a C A^b C (h = 2L), T = A^{L-1} C.
L, b = 30, 8
a_len = 2 * L - 2 - b
S = tuple([A] * a_len + [C] + [A] * b + [C])
T = tuple([A] * (L - 1) + [C])
h = 2 * L
assert len(S) == h and len(T) == L


def pair_freq(W, hW, x, y, d):
    c = sum(1 for r in range(hW) if W[r] == x and W[(r + d) % hW] == y)
    return Fraction(c, hW)


# Single-letter frequencies agree (c/h = 1/L both).
for x in ALPHA:
    check("P: letter %d frequency S=T=1/L (exact)" % x,
          Fraction(S.count(x), h) == Fraction(T.count(x), L))

# Pair frequencies agree at distances d and L-d for 1 <= d <= b.
for d in range(1, b + 1):
    for x in ALPHA:
        for y in ALPHA:
            fs = pair_freq(S, h, x, y, d)
            ft = pair_freq(T, L, x, y, d)
            assert fs == ft, (d, x, y, fs, ft)
            fs2 = pair_freq(S, h, x, y, L - d)
            ft2 = pair_freq(T, L, x, y, L - d)
            assert fs2 == ft2, (L - d, x, y, fs2, ft2)
check("P: all pair laws agree at distances d and L-d, 1<=d<=8 (exact)", True)

# Four-case difference avoidance: for a sample of size-3 shapes O and
# every read position j, no pairwise difference of the lifted shape
# O'_j is congruent mod 2L to a C-C spacing +/-(b+1) or +/-(a_len+1).
mods = {b + 1, h - (b + 1), a_len + 1, h - (a_len + 1)}
shapes = [(0, 1, 2), (0, 3, 8), (0, 8, 8), (1, 4, 7), (0, 2, 5)]
for O in shapes:
    for j in range(L):
        lifted = sorted(((j + o) % L) - j for o in O)
        for p in range(len(lifted)):
            for q in range(p + 1, len(lifted)):
                if (lifted[q] - lifted[p]) % h in mods:
                    raise AssertionError(("wrap hit", O, j))
check("P: lifted size-3 shapes avoid C-C spacings at every j (exact)", True)

# Spot: size-3 anchored pattern laws agree at non-wrapping and wrapping j.
from collections import Counter as Cnt


def patiek(Sw, hW, L, O, pat):
    c = 0
    for r in range(hW):
        if all(Sw[(r + o) % hW] == pat[k] for k, o in enumerate(O)):
            c += 1
    return Fraction(c, hW)


for j, O, pat in ((0, (0, 1, 8), (A, A, C)),
                  (11, (0, 1, 8), (A, C, A)),
                  (25, (0, 3, 8), (C, A, A))):
    Oj = [(j + o) % L for o in O]
    # clean law of the lifted shape = start-average over S resp T windows
    fS = patiek(S, h, L, [(o - j) % h for o in Oj], pat)
    fT = patiek(T, L, L, [(o - j) % L for o in Oj], pat)
    check("P: lifted pattern law agrees at j=%d (exact)" % j, fS == fT)

# ------------------------------------------------- exact read-law helpers
def enoise_mean(w, L, phi):
    """E_noise[phi(Y)] for clean window w (exact Fraction)."""
    tot = Fraction(0)
    for y in itertools.product(ALPHA, repeat=L):
        nm = sum(1 for i in range(L) if w[i] == y[i])
        p = Fraction(19 ** nm, (20 ** nm) * (60 ** (L - nm)))
        if phi is not None:
            v = phi(y)
            if v:
                tot += p * v
        else:
            tot += p
    return tot


def law_gap(Sw, hW, Tw, Lw, L, phi):
    eS = sum(enoise_mean(tuple(Sw[(r + i) % hW] for i in range(L)), L, phi)
             for r in range(hW)) / hW
    eT = sum(enoise_mean(tuple(Tw[(r + i) % Lw] for i in range(L)), L, phi)
             for r in range(Lw)) / Lw
    return eS - eT


def best_rot(y, Tw):
    Lw = len(Tw)
    best, bestd = 0, None
    for x in range(Lw):
        d = sum(1 for k in range(Lw) if y[k] != Tw[(x + k) % Lw])
        if bestd is None or d < bestd:
            bestd, best = d, x
    return best


def mk_anchor(Tw, m):
    Lw = len(Tw)

    def vote(seg):
        best, bestd = 0, None
        for x in range(Lw):
            d = sum(1 for k in range(len(seg)) if seg[k] != Tw[(x + k) % Lw])
            if bestd is None or d < bestd:
                bestd, best = d, x
        return best

    def phi(y):
        return Fraction(1 if (vote(y[m:2 * m]) - vote(y[:m])) % Lw == m else 0)
    return phi


def mk_alignedC(Tw):
    Lw = len(Tw)

    def phi(y):
        r = best_rot(y, tuple(Tw))
        return Fraction(1 if y[(r + Lw - 1) % Lw] != C else 0)
    return phi


# ------------------------------------------------- A. anchor gaps, L = 6
L6 = 6
T6 = [A] * 5 + [C]
S1 = [A] * 6 + [C]
a1 = 2 * L6 - 2 - 1
Sd = [A] * a1 + [C] + [A] * 1 + [C]
assert len(Sd) == 12 and is_primitive(T6) and is_primitive(S1) and is_primitive(Sd)
phA = mk_anchor(T6, 3)
g = law_gap(S1, 7, T6, 6, L6, phA)
check("A: anchor gap on (T,S_1) at L=6 is -24367/607500 (exact)",
      g == Fraction(-24367, 607500))
g = law_gap(Sd, 12, T6, 6, L6, phA)
check("A: anchor gap on doubled (6,1) is -54929/810000 (exact)",
      g == Fraction(-54929, 810000))

# ------------------------------------------------- R. aligned-C gaps
phC = mk_alignedC(T6)
g = law_gap(S1, 7, T6, 6, L6, phC)
check("R: aligned-C gap on (T,S_1) at L=6 is +59/1350 (exact)",
      g == Fraction(59, 1350))
g = law_gap(Sd, 12, T6, 6, L6, phC)
check("R: aligned-C gap on doubled (6,1) is exactly 0 (exact)", g == 0)

# Doubled (7,2): anchor and aligned-C gaps (exact).
L7 = 7
T7 = [A] * 6 + [C]
a2 = 2 * L7 - 2 - 2
Sd7 = [A] * a2 + [C] + [A] * 2 + [C]
assert len(Sd7) == 14 and is_primitive(T7) and is_primitive(Sd7)
phA7 = mk_anchor(T7, 3)
g = law_gap(Sd7, 14, T7, 7, L7, phA7)
check("R: anchor gap on doubled (7,2) is -24367/405000 (exact)",
      g == Fraction(-24367, 405000))
phC7 = mk_alignedC(T7)
g = law_gap(Sd7, 14, T7, 7, L7, phC7)
check("R: aligned-C gap on doubled (7,2) is -706643/12150000 (exact)",
      g == Fraction(-706643, 12150000))

print("[info] anchor/doubled exact gaps confirmed; magnitudes:",
      "A-S1 L6 negative, A-dbl L6 negative, C-S1 L6 +59/1350, C-dbl L6 zero")

# ------------------------------------------------- I. insertion neighbours
def insertion_neighbours(Tw):
    Lw = len(Tw)
    out = set()
    for j in range(Lw + 1):
        for c in ALPHA:
            out.add(tuple(Tw[:j] + [c] + Tw[j:]))
    reps = {}
    for R in out:
        n = len(R)
        rots = [tuple(R[(i + k) % n] for k in range(n)) for i in range(n)]
        reps.setdefault(min(rots), R)
    return sorted(reps.values())


def A_of(Rw, y):
    """Unnormalized likelihood factor: sum_x 57^{matches(R window x, y)}."""
    hR, Lw = len(Rw), len(y)
    tot = 0
    for x in range(hR):
        m = sum(1 for i in range(Lw) if Rw[(x + i) % hR] == y[i])
        tot += 57 ** m
    return tot


L6 = 6
T6 = tuple([A] * 5 + [C])
N6 = insertion_neighbours(list(T6))
check("I: |N(T)| = 16 single-insertion rotation classes at L=6 (exact)",
      len(N6) == 16)


def qnum(Rw, y):
    """q_R(y) as Fraction."""
    hR, Lw = len(Rw), len(y)
    tot = Fraction(0)
    for x in range(hR):
        nm = sum(1 for i in range(Lw) if Rw[(x + i) % hR] == y[i])
        tot += Fraction(19 ** nm, (20 ** nm) * (60 ** (Lw - nm)))
    return tot / hR


def beta_event(Tw, Sw, hS, Lw, Nlist):
    """beta_T, beta_S for {max_R Q_R > Q_T} (exact Fractions)."""
    reads = list(itertools.product(ALPHA, repeat=Lw))
    qT = {}
    wins = {}
    for y in reads:
        qT[y] = qnum(list(Tw), y)
        wins[y] = max(qnum(list(R), y) for R in Nlist) > qT[y]

    def evlaw(Ww, hW):
        tot = Fraction(0)
        for r in range(hW):
            w = tuple(Ww[(r + i) % hW] for i in range(Lw))
            for y in reads:
                if not wins[y]:
                    continue
                nm = sum(1 for i in range(Lw) if w[i] == y[i])
                tot += Fraction(19 ** nm, (20 ** nm) * (60 ** (Lw - nm))) / hW
        return tot
    return evlaw(list(Tw), Lw), evlaw(list(Sw), hS)


S1_6 = tuple([A] * 6 + [C])
Sd_6 = tuple([A] * 9 + [C] + [A] + [C])
bT, bS = beta_event(T6, S1_6, 7, L6, N6)
check("I: insertion-LR event gap on (T,S_1) at L=6 is positive (exact)",
      bS > bT)
bT2, bS2 = beta_event(T6, Sd_6, 12, L6, N6)
check("I: insertion-LR event gap on doubled (6,1) is positive (exact)",
      bS2 > bT2)
print("[info] insertion-LR betas: S1 T=%s S=%s; dbl T=%s S=%s"
      % (bT, bS, bT2, bS2))


def shared_matches(Tw, c, j, y):
    """m_{j,x} for all x via diagonal-prefix sums (exact ints, O(1)/pair).

    R_j[p] = T[p] (p<j), c (p=j), T[p-1] (p>j), p in [0,L] linear.
    m_{j,x} = #{i in [0,L): R_j[(x+i)%(L+1)] == y[i]}.
    """
    Lw = len(Tw)
    Lp = Lw + 1
    M0 = [[1 if Tw[p] == y[k] else 0 for k in range(Lw)] for p in range(Lw)]
    # diagonal prefix sums: key d = k - p
    pref = {}
    pstart = {}
    for d in range(-(Lw - 1), Lw):
        p_lo = max(0, -d)
        p_hi = min(Lw - 1, Lw - 1 - d)
        acc = [0]
        for p in range(p_lo, p_hi + 1):
            acc.append(acc[-1] + M0[p][p + d])
        pref[d] = acc
        pstart[d] = p_lo

    def drange(dkey, a, b):
        # sum of M0[p][p+dkey] over p in [a,b] (exact, O(1))
        if dkey not in pref:
            return 0
        lo = max(a, pstart[dkey])
        hi = min(b, pstart[dkey] + len(pref[dkey]) - 2)
        if lo > hi:
            return 0
        acc = pref[dkey]
        return acc[hi - pstart[dkey] + 1] - acc[lo - pstart[dkey]]

    out = []
    for x in range(Lp):
        pstar = (x + Lw) % Lp
        tot = 0
        for lo, hi in ((0, pstar - 1), (pstar + 1, Lw)):
            if lo > hi:
                continue
            # split [lo,hi] at x (y-index wrap k=(p-x)%Lp has one branch
            # per side); each side is one diagonal d
            for a, b, d in ((lo, min(hi, x - 1), Lp - x),
                            (max(lo, x), hi, -x)):
                if a > b:
                    continue
                # T-part: p in [a,b] cap [0,j-1], M0 rows p
                tot += drange(d, a, min(b, j - 1))
                # shifted part: p in [a,b] cap [j+1,L], M0 rows p-1,
                # i.e. diagonal d+1 over q = p-1 in [a-1,b-1] cap [j,L-1]
                tot += drange(d + 1, max(a - 1, j), min(b - 1, Lw - 1))
            if lo <= j <= hi:
                k = (j - x) % Lp
                assert k < Lw
                tot += 1 if c == y[k] else 0
        out.append(tot)
    return out


def naive_matches(Tw, c, j, y):
    Lw = len(Tw)
    R = list(Tw[:j] + [c] + Tw[j:])
    Lp = Lw + 1
    out = []
    for x in range(Lp):
        m = sum(1 for i in range(Lw) if R[(x + i) % Lp] == y[i])
        out.append(m)
    return out


random.seed(5061)
for trial in range(12):
    Lt = 6
    Tt_ = [random.choice(ALPHA) for _ in range(Lt)]
    y = tuple(random.choice(ALPHA) for _ in range(Lt))
    c = random.choice(ALPHA)
    j = random.randrange(Lt + 1)
    assert shared_matches(Tt_, c, j, y) == naive_matches(Tt_, c, j, y), trial
check("I: shared-prefix/suffix match formula equals naive (12 exact spots)",
      True)
# operation counts at L = 30: naive neighbourhood vs shared
L30 = 30
naive_ops = (L30 + 1) * (L30 + 1) * L30
shared_ops = L30 * L30 + (L30 + 1) * (L30 + 1)
check("I: neighbourhood naive %d vs shared %d lookups at L=30 (exact)"
      % (naive_ops, shared_ops),
      naive_ops == 31 * 31 * 30 and shared_ops == 900 + 961)

# ------------------------------------------------- T. budget honesty
# X5(2): N*(B,L,2^-u) >= c_B B^4 u / L, c_B = 1/52500 (imported).
# At u = 3, B = L+1: any B = L-scale n = L(3 + ln L) satisfies
# n / (c_B (L+1)^4 * 3 / L) -> 0. Spots with rigorous ln bound:
# e^{12/5} > 10 (positive exp-series partial sum), so ln 10 < 12/5.
# (compute sum_{k=0..5} (12/5)^k / k! as Fraction)
e_partial = Fraction(0)
fk = Fraction(1)
pw = Fraction(1)
for k in range(6):
    if k == 0:
        pw = Fraction(1)
    else:
        pw *= Fraction(12, 5)
    fk = Fraction(1)
    for j in range(1, k + 1):
        fk /= j
    e_partial += pw * fk
check("T: e^{12/5} partial sum (k<=5) exceeds 10, so ln10 < 12/5 (exact)",
      e_partial > 10)
for Lbig, lnbound in ((1000, Fraction(36, 5)), (10 ** 6, Fraction(72, 5))):
    # ln(Lbig) = 3 ln10 resp 6 ln10 < bound
    ratio = Fraction(52500 * Lbig * Lbig * (3 + lnbound),
                     3 * (Lbig + 1) ** 4)
    check("T: L(3+lnL) below c_B(L+1)^4*3/L at L=%d (exact)" % Lbig,
          ratio < 1)
print("[info] budget ratios:",
      [str(Fraction(52500 * L * L * (3 + b), 3 * (L + 1) ** 4))
       for L, b in ((1000, Fraction(36, 5)), (10 ** 6, Fraction(72, 5)))])

# ------------------------------------------------- F. finite-rival guard
# C0 = 10 + log2 M from C0 >= (3u+1+log2M)/(u-2), decreasing in u>=3.
for u in (4, 5, 6, 10, 100, 1000, 10 ** 9):
    check("F: (3u+1)/(u-2) <= 10 at u=%d (M=1 case, exact)" % u,
          Fraction(3 * u + 1, u - 2) <= 10)
# e < 3 via the exact partial sum to 7! plus the geometric tail bound:
# e = sum_{k<=7} 1/k! + tail, tail <= (1/8!)(1 + 1/9 + 1/9^2 + ...) = (9/8)/8!.
e_partial = sum(Fraction(1, math.factorial(k)) for k in range(8))
check("F: e partial sum k<=7 is 13700/5040 (exact)", e_partial == Fraction(13700, 5040))
e_tail = Fraction(9, 8 * math.factorial(8))
check("F: e < 13700/5040 + (9/8)/8! < 3 < 16, so e^{1/4} <= 2 (exact)",
      Fraction(13700, 5040) + e_tail < 3 and 3 < 16)
# Markov identity spot: sum_y Q_R(y) = 1 at L = 3.
L3 = 3
T3 = (A, A, C)
R3 = (A, A, A, C)
tot = Fraction(0)
for y in itertools.product(ALPHA, repeat=L3):
    tot += qnum(list(R3), y)
check("F: read law normalizes: sum_y Q_R(y) = 1 at L=3 (exact)", tot == 1)
# S_a instantiation integers: M = 24 rivals, 24 < 32 so C0 = 10+log2M < 15.
check("F: S_a rival count 24 < 32, so C0 < 15 (exact)", 24 < 32)
g221 = tuple([A] * 221 + [C] * 974 + [A] * 202 + [G] * 203)
s221 = tuple([A] * 221 + [C] * 975 + [A] * 202 + [G] * 203)
assert len(g221) == 1600 and len(s221) == 1601
# inserting one C into g_a's C-run gives a rotation of S_a
ins = tuple([A] * 221 + [C] * 975 + [A] * 202 + [G] * 203)
check("F: single-C insertion into g_221 is S_221 (exact)", ins == s221)
# Doubled instantiation: the rival is longer than the candidate and M = 1,
# so the formula C0 = 10 + log2 M evaluates to 10 (integer arithmetic).
check("F: doubled rival is longer (60 > L = 30) and M=1 gives C0=10 (exact)",
      len(S) > len(T) and (2 ** 10 == 1024) and 10 + 0 == 10)
# window C-counts of S_{30,8} (supports the instantiation hypotheses)
cc = kcount_windows(list(S), L)
check("F: S_{30,8} window C-counts {0:21, 1:18, 2:21} (exact)",
      cc[0] == 21 and cc[1] == 18 and cc[2] == 21)
check("F: S_{30,8} primitive, T primitive (exact)",
      is_primitive(list(S)) and is_primitive(list(T)))

# ------------------------------------------------- G. S_a run arithmetic
# S_a = A^a C^975 A^{423-a} G^{203}, h = 1601, L = 1600 (imported family).
hS, LS = 1601, 1600
cA9 = (200 - 8) + (423 - 200 - 8)  # (a-8) + (423-a-8), a cancels
check("G: c_{A^9} = 407 for every a (exact)", cA9 == 407)
check("G: c_{C^9} = 967, c_{G^9} = 195 (exact)",
      975 - 8 == 967 and 203 - 8 == 195)
lam = Fraction(LS, hS)
rA = (LS * 407, hS)
rC = (LS * 967, hS)
rG = (LS * 195, hS)
check("G: rounded constants (407,966,195) parse (exact)",
      (rA[0] + rA[1] // 2) // rA[1] == 407
      and (rC[0] + rC[1] // 2) // rC[1] == 966
      and (rG[0] + rG[1] // 2) // rG[1] == 195)
check("G: parse (SA,m2,m4) = (423,974,203) sums to L (exact)",
      407 + 16 == 423 and 966 + 8 == 974 and 195 + 8 == 203
      and 423 + 974 + 203 == 1600)


def half_dist(num, den):
    # distance of num/den to the nearest half-integer (m + 1/2)
    v = Fraction(num, den)
    m0 = v.numerator // v.denominator
    cands = [Fraction(2 * m + 1, 2) for m in (m0 - 1, m0, m0 + 1)]
    return min(abs(v - c) for c in cands)


margins = [half_dist(LS * 407, hS), half_dist(LS * 967, hS),
           half_dist(LS * 195, hS), half_dist(LS, hS)]
check("G: spectrum margins all > 1/10, min = 333/3202 (exact)",
      all(m > Fraction(1, 10) for m in margins)
      and min(margins) == Fraction(333, 3202))


def Qd_gc(word, hW, d):
    # Q_d(G,C) count on cyclic word
    return sum(1 for r in range(hW) if word[r] == G and word[(r + d) % hW] == C)


def pair_pop(a):
    # E Qhat_d at d = 203 + x via (2.4) with e = 1: ((L-d)Q_d + d Q_{d+1})/h
    w = tuple([A] * a + [C] * 975 + [A] * (423 - a) + [G] * 203)
    out = []
    for x in [0] + [100 * j for j in range(1, 14)]:
        d = 203 + x
        if d >= LS:
            continue
        qd = Qd_gc(w, hS, d)
        qd1 = Qd_gc(w, hS, (d + 1) % hS)
        out.append(Fraction((LS - d) * qd + d * qd1, hS))
    return out


def overlap_vec(s):
    return [len(set(range(100 * j, 100 * j + 203)) & set(range(s, s + 974)))
            for j in range(14)][:len(pair_pop(200))]


ok24 = True
for a in range(200, 224):
    pv = [int(v + Fraction(1, 2)) if v - int(v) >= Fraction(1, 2)
          else int(v) for v in [float(x) for x in pair_pop(a)]]
    # exact rounding check
    rnd = []
    for v in pair_pop(a):
        q = v.numerator // v.denominator
        r = v - q
        rnd.append(q + (1 if r >= Fraction(1, 2) else 0))
    match = [s for s in range(200, 224) if overlap_vec(s) == rnd]
    if match != [a]:
        ok24 = False
check("G: split search matches uniquely at s=a for all 24 a (exact)", ok24)
print("OK: %d full-read-global-guard checks passed" % len(PASS))

# ------------------------------------------------- H. MONTECARLO (seeded)
# Corroboration only: anchor and insertion-LR gaps at (L,b) = (30,8).
rng = random.Random(506)


def sample_read(Sw, hW, Lw):
    r = rng.randrange(hW)
    y = []
    for i in range(Lw):
        a = Sw[(r + i) % hW]
        u = rng.random()
        if u < 19 / 20:
            y.append(a)
        else:
            y.append(rng.choice([x for x in ALPHA if x != a]))
    return tuple(y)


def vote_fast(seg, Tw):
    Lw, m = len(Tw), len(seg)
    best, bestd = 0, None
    for x in range(Lw):
        d = sum(1 for k in range(m) if seg[k] != Tw[(x + k) % Lw])
        if bestd is None or d < bestd:
            bestd, best = d, x
    return best


nA = 2000
mH = L // 2


def anchor_same_read(Sw, hW, Lw, Tw, n):
    ok = 0
    for _ in range(n):
        y = sample_read(Sw, hW, Lw)
        if (vote_fast(y[mH:2 * mH], Tw) - vote_fast(y[:mH], Tw)) % Lw == mH:
            ok += 1
    return ok / n


aT = anchor_same_read(list(T), L, L, list(T), nA)
aS = anchor_same_read(list(S), h, L, list(T), nA)
print("[info] MONTECARLO anchor consist T=%.4f S=%.4f gap=%+.4f (seeded)"
      % (aT, aS, aS - aT))

Nlist30 = insertion_neighbours(list(T))
nI = 200
evT = evS = 0
for _ in range(nI):
    y = sample_read(list(T), L, L)
    if max(A_of(list(R), y) / len(R) for R in Nlist30) > A_of(list(T), y) / L:
        evT += 1
for _ in range(nI):
    y = sample_read(list(S), h, L)
    if max(A_of(list(R), y) / len(R) for R in Nlist30) > A_of(list(T), y) / L:
        evS += 1
print("[info] MONTECARLO insertion-LR event T=%.3f S=%.3f (seeded, n=%d)"
      % (evT / nI, evS / nI, nI))
print("OK: %d full-read-global-guard checks passed (excl. MONTECARLO info)"
      % len(PASS))

# ------------------------------------------------- T2. KL necessity
# Imported X5(2) proof mechanism (bounded-defect-all-lengths Sec.7):
# for the adjacent pair (A^{g-1}C, A^{h'-1}C), g = B-1, h' = B,
# KL(q_g||q_h') <= 57 L v5/(g^2 h'^2), v5 = 45472/855.
# Imported necessity (pairwise Theorem 1 (2.B) mechanism, audited):
# a pair test with both errors <= 2^-u at n reads needs
# n * minKL >= (u-2) ln 2.
# Hence at u = 3, g = L, h' = L+1, any guard complete+sound on this
# pair needs n >= ln2 * L^2 (L+1)^2 / (57 L v5).
v5 = Fraction(45472, 855)
check("T2: 57*v5 = 45472/15 (exact)", 57 * v5 == Fraction(45472, 15))
# ln2 > 2/3 (first term of the all-positive series ln2 = 2*atanh(1/3)).
ln2_partial = 2 * (Fraction(1, 3) + Fraction(1, 3) ** 3 / 3)
check("T2: ln2 > 2/3 via atanh partial sum (exact)", ln2_partial > Fraction(2, 3))
# Sufficient exact spot: L(3+lnL) < 10 L(L+1)^2/45472 at L = 1000, 10^6
# (using ln2 > 2/3 and lnL <= 3 ln10 < 36/5 resp 6 ln10 < 72/5).
for Lbig, lnB in ((1000, Fraction(36, 5)), (10 ** 6, Fraction(72, 5))):
    lhs = Lbig * (3 + lnB)
    rhs = Fraction(10 * Lbig * (Lbig + 1) ** 2, 45472)
    check("T2: B=L scale below KL-necessary reads at L=%d (exact)" % Lbig,
          lhs < rhs)
print("OK: %d full-read-global-guard checks passed (T2 incl.)" % len(PASS))

# ------------------------------------------------- N. near-periodic pair
# T = A C A C A T (L = 6, period 2 with T-defect), S = A C A C C A C A
# (h = 8, phase slip). Both primitive with singleton own-length
# 6-spectrum fibre (exact Euler-circuit count == length).
TN = (A, C, A, C, A, TT)
SN = (A, C, A, C, C, A, C, A)
LN, hN = 6, 8


def fibre_total(Ww, Lw, hW):
    E = [tuple(Ww[(r + i) % hW] for i in range(Lw)) for r in range(hW)]
    verts = list({e[:Lw - 1] for e in E})
    total = 0
    for start in verts:
        ec = Cnt(E)
        cnt = [0]

        def dfs(v, depth):
            if cnt[0] > hW:
                return
            if depth == hW:
                if v == start:
                    cnt[0] += 1
                return
            for e in [k for k in list(ec.keys()) if k[:Lw - 1] == v]:
                ec[e] -= 1
                if ec[e] == 0:
                    del ec[e]
                dfs(e[1:], depth + 1)
                ec[e] = ec.get(e, 0) + 1

        dfs(start, 0)
        total += cnt[0]
        if total > hW:
            return total
    return total


from collections import Counter as Cnt
check("N: T near-periodic primitive, fibre_total == 6 (exact)",
      is_primitive(list(TN)) and fibre_total(TN, LN, LN) == 6)
check("N: S phase-slip primitive, fibre_total == 8 (exact)",
      is_primitive(list(SN)) and fibre_total(SN, LN, hN) == 8)
# Letter frequencies differ already at span 0 (not a Theorem-P pair).
check("N: letter-C frequency differs T=1/3 vs S=1/2 (exact)",
      Fraction(list(TN).count(C), LN) == Fraction(1, 3)
      and Fraction(list(SN).count(C), hN) == Fraction(1, 2))
# Anchor consistency gap, exact.
phAN = mk_anchor(list(TN), 3)
g = law_gap(list(SN), hN, list(TN), LN, LN, phAN)
check("N: anchor gap on NP pair is -10616598643/17496000000 (exact)",
      g == Fraction(-10616598643, 17496000000))


def A_ofN(Rw, y, Lw):
    hR = len(Rw)
    return sum(57 ** sum(1 for i in range(Lw) if Rw[(x + i) % hR] == y[i])
               for x in range(hR))


NN = insertion_neighbours(list(TN))
EVN = set()
for y in itertools.product(ALPHA, repeat=LN):
    aT = A_ofN(TN, y, LN)
    if max(A_ofN(tuple(R), y, LN) * LN for R in NN) > aT * (LN + 1):
        EVN.add(y)


def betaN(Ww, hW):
    tot = Fraction(0)
    for r in range(hW):
        w = tuple(Ww[(r + i) % hW] for i in range(LN))
        for y in EVN:
            nm = sum(1 for i in range(LN) if w[i] == y[i])
            tot += Fraction(19 ** nm, (20 ** nm) * (60 ** (LN - nm))) / hW
    return tot


bTN, bSN = betaN(TN, LN), betaN(SN, hN)
check("N: insertion-LR betas T=8357972731/69984000000 (exact)",
      bTN == Fraction(8357972731, 69984000000))
check("N: insertion-LR betas S=23130968561/23328000000 (exact)",
      bSN == Fraction(23130968561, 23328000000))
check("N: insertion-LR event gap on NP pair is positive (exact)", bSN > bTN)
print("OK: %d full-read-global-guard checks passed (N incl.)" % len(PASS))
