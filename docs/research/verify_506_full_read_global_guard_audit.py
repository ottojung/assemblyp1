#!/usr/bin/env python3
"""Independent finite verifier for the audit of
docs/research/full-read-global-guard-506.md (branch
research/506-s49-blglob-20261211 at 84a0e155).

Written from scratch for this audit (integer-weight read laws, not the
audited verifier's code structure). Exactly epsilon = 1/20 throughout.
Standard library only. All checks exact Fraction/integer arithmetic;
no Monte Carlo.

Blocks:
  [P] Theorem P finite support: pair laws at lags d and L-d, lifted-shape
      C-C-spacing avoidance for every j, lifted pattern-law equality
      (doubled family), and lag-(b+1) sharpness.
  [A] Anchor-consistency and aligned-C exact gaps (integer weights).
  [I] Single-insertion max-event betas (exact), neighbourhood count, and
      an independently coded diagonal-prefix sharing implementation with
      instrumented operation counts.
  [T] Lemma N constants: ln2 bracket (atanh series), ln10 bracket
      (exponential series), 57*v5, necessary-vs-scale spots.
  [F] Theorem S chain: C0 algebra and monotonicity identity, corrected
      e<3 bound (exact partial sum + tail), Markov normalization spot,
      S_a insertion identity for all 24 a, doubled/S_a rival counts.
  [G] S_a brute-force run counts, margins, split uniqueness (formula
      (2.4) of full-read-blocks-abstain-506.md, imported), and
      (L-1)-mer distinctness for all 24 truths.
  [N] Near-periodic pair: primitivity and singleton fibre via distinct
      (L-1)-mers, letter frequencies.
"""

import itertools
import random
from collections import Counter
from fractions import Fraction

PASS = []


def check(name, cond):
    assert cond, "FAILED: " + name
    PASS.append(name)
    print("[ok] " + name)


A, C, G, TT = 0, 1, 2, 3
ALPHA = (A, C, G, TT)
POW57 = [57 ** m for m in range(40)]


def rotations(w):
    n = len(w)
    return [tuple(w[(i + k) % n] for k in range(n)) for i in range(n)]


def is_primitive(w):
    return len(set(rotations(w))) == len(w)


def doubled(L, b):
    a = 2 * L - 2 - b
    S = tuple([A] * a + [C] + [A] * b + [C])
    T = tuple([A] * (L - 1) + [C])
    return S, T, a


# --------------------------------------------------------------- [P]
for (L, b) in ((30, 8), (19, 8)):
    S, T, a_len = doubled(L, b)
    h = 2 * L
    assert len(S) == h and len(T) == L

    def pair_freq(W, hW, x, y, d):
        c = sum(1 for r in range(hW) if W[r] == x and W[(r + d) % hW] == y)
        return Fraction(c, hW)

    for d in range(1, b + 1):
        for x in ALPHA:
            for y in ALPHA:
                assert pair_freq(S, h, x, y, d) == pair_freq(T, L, x, y, d), (L, d, x, y)
                assert pair_freq(S, h, x, y, L - d) == pair_freq(T, L, x, y, L - d), (L, L - d, x, y)
    check("P: all pair laws agree at d and L-d (d<=b) at (L,b)=(%d,%d) (exact)" % (L, b), True)

    # Sharpness spot: (C,C) at lag b+1.
    check("P: (C,C) lag b+1 is 1/(2L) in S and 0 in T at L=%d (exact)" % L,
          pair_freq(S, h, C, C, b + 1) == Fraction(1, 2 * L)
          and pair_freq(T, L, C, C, b + 1) == 0)

    # Difference avoidance for every shape of size <= 4 inside [0,b], every j.
    mods = {b + 1, h - (b + 1), a_len + 1, h - (a_len + 1)}
    shapes_le4 = []
    for k in range(1, 5):
        shapes_le4.extend(itertools.combinations(range(b + 1), k))
    bad = False
    for O in shapes_le4:
        for j in range(L):
            lifted = sorted(((j + o) % L) for o in O)
            for p in range(len(lifted)):
                for q in range(p + 1, len(lifted)):
                    if (lifted[q] - lifted[p]) % h in mods:
                        bad = True
    check("P: lifted shapes (size<=4) avoid C-C spacings at every j, L=%d (exact)" % L, not bad)

    # Lifted pattern-law equality: size<=2 shapes, all patterns, all j;
    # size-3 sample shapes, A/C patterns plus one G pattern, all j.
    def pat_freq(W, hW, offs, pat):
        c = sum(1 for r in range(hW)
                if all(W[(r + o) % hW] == pat[t] for t, o in enumerate(offs)))
        return Fraction(c, hW)

    same = True
    shapes_le2 = []
    for k in (1, 2):
        shapes_le2.extend(itertools.combinations(range(b + 1), k))
    for O in shapes_le2:
        pats = list(itertools.product(ALPHA, repeat=len(O)))
        for j in range(L):
            offs = [(j + o) % L for o in O]
            for pat in pats:
                if pat_freq(S, h, offs, pat) != pat_freq(T, L, offs, pat):
                    same = False
    check("P: lifted pattern laws agree, size<=2 all patterns/j, L=%d (exact)" % L, same)

    same3 = True
    sample3 = [(0, 1, 8), (0, 3, 8), (0, 2, 5), (1, 4, 7), (0, 8, 8 - 8 + 0)]
    sample3 = [s for s in sample3 if max(s) <= b and len(set(s)) == 3]
    sample3 += [(0, 1, 2), (0, 4, 8)]
    pats3 = list(itertools.product((A, C), repeat=3)) + [(A, G, C), (C, C, C)]
    for O in sample3:
        for j in range(L):
            offs = [(j + o) % L for o in O]
            for pat in pats3:
                if pat_freq(S, h, offs, pat) != pat_freq(T, L, offs, pat):
                    same3 = False
    check("P: lifted pattern laws agree, size-3 sample all j, L=%d (exact)" % L, same3)


# ------------------------------------------------- integer read weights
def weights_of(W, L, reads):
    """arr[y] = sum_r 57^{matches(window_r(W), y)}; E = sum(arr*phi)/(h*60^L)."""
    h = len(W)
    arr = [0] * len(reads)
    for r in range(h):
        w = tuple(W[(r + i) % h] for i in range(L))
        for idx, y in enumerate(reads):
            m = 0
            for u, v in zip(w, y):
                m += (u == v)
            arr[idx] += POW57[m]
    return arr


def expect(W, L, reads, phi_arr):
    arr = weights_of(W, L, reads)
    return Fraction(sum(a * p for a, p in zip(arr, phi_arr)), len(W) * 60 ** L), arr


def least_vote(seg, Tw):
    Lw = len(Tw)
    best, bd = 0, None
    for x in range(Lw):
        d = sum(1 for k in range(len(seg)) if seg[k] != Tw[(x + k) % Lw])
        if bd is None or d < bd:
            bd, best = d, x
    return best


def anchor_phi(Tw, reads):
    Lw = len(Tw)
    m = Lw // 2
    return [1 if (least_vote(y[m:2 * m], Tw) - least_vote(y[:m], Tw)) % Lw == m else 0
            for y in reads]


def alignedC_phi(Tw, reads):
    Lw = len(Tw)
    out = []
    for y in reads:
        r = least_vote(y, Tw)
        out.append(1 if y[(r + Lw - 1) % Lw] != C else 0)
    return out


def gap_of(Sw, Tw, phi_arr, reads):
    L = len(Tw)
    eS, _ = expect(Sw, L, reads, phi_arr)
    eT, _ = expect(Tw, L, reads, phi_arr)
    return eS - eT


# --------------------------------------------------------------- [A]
L6 = 6
T6 = (A,) * 5 + (C,)
S1_6 = (A,) * 6 + (C,)
Sd_6 = doubled(6, 1)[0]
reads6 = list(itertools.product(ALPHA, repeat=L6))
phA6 = anchor_phi(list(T6), reads6)
check("A: anchor gap on (T,S_1) L=6 is -24367/607500 (exact)",
      gap_of(list(S1_6), list(T6), phA6, reads6) == Fraction(-24367, 607500))
check("A: anchor gap on doubled (6,1) is -54929/810000 (exact)",
      gap_of(list(Sd_6), list(T6), phA6, reads6) == Fraction(-54929, 810000))
phC6 = alignedC_phi(list(T6), reads6)
check("A: aligned-C gap on (T,S_1) L=6 is +59/1350 (exact)",
      gap_of(list(S1_6), list(T6), phC6, reads6) == Fraction(59, 1350))
check("A: aligned-C gap on doubled (6,1) is exactly 0 (exact)",
      gap_of(list(Sd_6), list(T6), phC6, reads6) == 0)

L7 = 7
T7 = (A,) * 6 + (C,)
Sd_7 = doubled(7, 2)[0]
reads7 = list(itertools.product(ALPHA, repeat=L7))
phA7 = anchor_phi(list(T7), reads7)
check("A: anchor gap on doubled (7,2) is -24367/405000 (exact)",
      gap_of(list(Sd_7), list(T7), phA7, reads7) == Fraction(-24367, 405000))
phC7 = alignedC_phi(list(T7), reads7)
check("A: aligned-C gap on doubled (7,2) is -706643/12150000 (exact)",
      gap_of(list(Sd_7), list(T7), phC7, reads7) == Fraction(-706643, 12150000))


# --------------------------------------------------------------- [N]
TN = (A, C, A, C, A, TT)
SN = (A, C, A, C, C, A, C, A)


def distinct_kmers(W, k):
    h = len(W)
    dbl = tuple(W) + tuple(W)
    return len({dbl[i:i + k] for i in range(h)})


check("N: T near-periodic primitive, distinct 5-mers (fibre singleton) (exact)",
      is_primitive(list(TN)) and distinct_kmers(TN, 5) == 6)
check("N: S phase-slip primitive, distinct 5-mers (fibre singleton) (exact)",
      is_primitive(list(SN)) and distinct_kmers(SN, 5) == 8)
check("N: letter-C frequency T=1/3 vs S=1/2 (exact)",
      Fraction(list(TN).count(C), 6) == Fraction(1, 3)
      and Fraction(list(SN).count(C), 8) == Fraction(1, 2))
phAN = anchor_phi(list(TN), reads6)
check("N: anchor gap on NP pair is -10616598643/17496000000 (exact)",
      gap_of(list(SN), list(TN), phAN, reads6) == Fraction(-10616598643, 17496000000))


# --------------------------------------------------------------- [I]
def neighbours(Tw):
    Lw = len(Tw)
    reps = set()
    for j in range(Lw + 1):
        for c in ALPHA:
            R = tuple(Tw[:j]) + (c,) + tuple(Tw[j:])
            reps.add(min(rotations(R)))
    return sorted(reps)


def A_factor(R, y):
    hR = len(R)
    L = len(y)
    tot = 0
    for x in range(hR):
        w = tuple(R[(x + i) % hR] for i in range(L))
        m = sum(1 for u, v in zip(w, y) if u == v)
        tot += POW57[m]
    return tot


def event_beta(Tw, W, N, reads, hit_arr):
    L = len(Tw)
    arr = weights_of(W, L, reads)
    num = sum(arr[i] for i in range(len(reads)) if hit_arr[i])
    return Fraction(num, len(W) * 60 ** L)


def hit_array(Tw, N, reads):
    L = len(Tw)
    out = []
    for y in reads:
        aT = A_factor(Tw, y)
        out.append(any(A_factor(R, y) * L > aT * len(R) for R in N))
    return out


N6 = neighbours(list(T6))
check("I: |N(T6)| = 16 rotation classes (exact)", len(N6) == 16)
hit6 = hit_array(list(T6), N6, reads6)
bT_6 = event_beta(list(T6), list(T6), N6, reads6, hit6)
bS1 = event_beta(list(T6), list(S1_6), N6, reads6, hit6)
check("I: insertion betas (T,S_1) exact values (exact)",
      bT_6 == Fraction(75967733, 288000000) and bS1 == Fraction(34358167, 96000000))
check("I: insertion event gap on (T,S_1) positive (exact)", bS1 > bT_6)
bSd = event_beta(list(T6), list(Sd_6), N6, reads6, hit6)
check("I: insertion beta on doubled (6,1) exact, gap positive (exact)",
      bSd == Fraction(1866749917, 2592000000) and bSd > bT_6)
NN = neighbours(list(TN))
hitN = hit_array(list(TN), NN, reads6)
bTN = event_beta(list(TN), list(TN), NN, reads6, hitN)
bSN = event_beta(list(TN), list(SN), NN, reads6, hitN)
check("I: insertion betas on NP pair exact (exact)",
      bTN == Fraction(8357972731, 69984000000)
      and bSN == Fraction(23130968561, 23328000000))
check("I: insertion event gap on NP pair positive (exact)", bSN > bTN)


# Independent diagonal-prefix sharing implementation (instrumented).
class DiagShared:
    def __init__(self, Tw, y):
        self.L = len(Tw)
        self.T = list(Tw)
        self.y = tuple(y)
        self.ops = 0
        self.pref = {}
        self.pstart = {}
        L = self.L
        for d in range(-(L - 1), L):
            p_lo = max(0, -d)
            p_hi = min(L - 1, L - 1 - d)
            acc = [0]
            p = p_lo
            while p <= p_hi:
                self.ops += 1
                acc.append(acc[-1] + (1 if self.T[p] == self.y[p + d] else 0))
                p += 1
            self.pref[d] = acc
            self.pstart[d] = p_lo

    def range_sum(self, d, lo, hi):
        self.ops += 1
        if d not in self.pref or lo > hi:
            return 0
        st = self.pstart[d]
        acc = self.pref[d]
        lo = max(lo, st)
        hi = min(hi, st + len(acc) - 2)
        if lo > hi:
            return 0
        return acc[hi - st + 1] - acc[lo - st]

    def match(self, c, j, x):
        L = self.L
        Lp = L + 1
        pstar = (x + L) % Lp
        tot = 0
        for lo, hi in ((0, pstar - 1), (pstar + 1, L)):
            if lo > hi:
                continue
            for a, b, d in ((lo, min(hi, x - 1), Lp - x), (max(lo, x), hi, -x)):
                if a > b:
                    continue
                tot += self.range_sum(d, a, min(b, j - 1))
                tot += self.range_sum(d + 1, max(a - 1, j), min(b - 1, L - 1))
            if lo <= j <= hi:
                self.ops += 1
                k = (j - x) % Lp
                assert 0 <= k < L
                tot += 1 if c == self.y[k] else 0
        return tot


def naive_matches(Tw, c, j, y):
    R = list(Tw[:j]) + [c] + list(Tw[j:])
    Lp = len(R)
    L = len(y)
    return [sum(1 for i in range(L) if R[(x + i) % Lp] == y[i]) for x in range(Lp)]


rng = random.Random(20261211)
shared_ok = True
for _ in range(400):
    Lt = rng.choice([4, 5, 6, 7, 8, 10, 12])
    Tw = [rng.choice(ALPHA) for _ in range(Lt)]
    y = tuple(rng.choice(ALPHA) for _ in range(Lt))
    c = rng.choice(ALPHA)
    j = rng.randrange(Lt + 1)
    ds = DiagShared(Tw, y)
    got = [ds.match(c, j, x) for x in range(Lt + 1)]
    if got != naive_matches(Tw, c, j, y):
        shared_ok = False
        break
check("I: diagonal-prefix sharing equals naive (400 seeded exact trials)", shared_ok)

L30_T = tuple([A] * 29 + [C])
y30 = tuple((i * 7 + 3) % 4 for i in range(30))
ds30 = DiagShared(list(L30_T), y30)
shared_ops = ds30.ops
for c in ALPHA:
    for j in range(31):
        for x in range(31):
            ds30.match(c, j, x)
shared_ops = ds30.ops
naive_ops_all = 4 * 31 * 31 * 30
check("I: instrumented shared ops < naive/3 at L=30, all (c,j,x) (exact count)",
      shared_ops < naive_ops_all // 3)
print("[info] sharing ops at L=30: shared=%d naive(all c)=%d; per-c prefix+pair count=%d"
      % (shared_ops, naive_ops_all, 31 * 31 + 30 * 30))


# --------------------------------------------------------------- [T]
# ln2 = 2*sum_{k>=0} (1/3)^{2k+1}/(2k+1), all terms positive.
def ln2_partial(K):
    s = Fraction(0)
    for k in range(K + 1):
        s += Fraction(1, 3 ** (2 * k + 1) * (2 * k + 1))
    return 2 * s


ln2_lo = ln2_partial(2)
ln2_tail = 2 * Fraction(1, 7 * 3 ** 7) * Fraction(9, 8)
check("T: ln2 > 2/3 via atanh partial sum (exact)", ln2_lo > Fraction(2, 3))
check("T: ln2 < 7/10 via atanh tail bound (exact)", ln2_lo + ln2_tail < Fraction(7, 10))
# ln10 < 12/5: e^{12/5} partial sum (positive terms) exceeds 10.
import math
e125 = sum(Fraction(12, 5) ** k / math.factorial(k) for k in range(6))
check("T: e^{12/5} partial sum k<=5 exceeds 10, so ln10 < 12/5 (exact)", e125 > 10)
v5 = Fraction(45472, 855)
check("T: 57*v5 = 45472/15 (exact)", 57 * v5 == Fraction(45472, 15))


def needed_lb(Lb):
    # n >= ln2 / KLbound > (2/3)*15*L(L+1)^2/45472 at u=3.
    return Fraction(10 * Lb * (Lb + 1) ** 2, 45472)


for Lb, lnub in ((1000, Fraction(36, 5)), (10 ** 6, Fraction(72, 5))):
    check("T: B=L scale L(3+lnL) below KL-necessary reads at L=%d (exact)" % Lb,
          Lb * (3 + lnub) < needed_lb(Lb))


def X52_ratio(Lb, lnub):
    # [L(3+lnL)] / [c_B (L+1)^4 * 3 / L], c_B = 1/52500.
    return Fraction(52500 * Lb * Lb * (3 + lnub), 3 * (Lb + 1) ** 4)


check("T: X5(2) budget ratio < 1 at L=1000 and L=10^6 (exact)",
      X52_ratio(1000, Fraction(36, 5)) < 1 and X52_ratio(10 ** 6, Fraction(72, 5)) < 1)
check("T: necessary reads beat C_G=10^6 scale at L=10^6 (exact)",
      10 ** 6 * (10 ** 6 * (3 + Fraction(72, 5))) < needed_lb(10 ** 6))


# --------------------------------------------------------------- [F]
for u in (3, 4, 5, 6, 10, 100, 1000, 10 ** 9):
    check("F: (3u+1)/(u-2) <= 10 at u=%d (exact)" % u,
          Fraction(3 * u + 1, u - 2) <= 10)
mono_ok = True
for cexp in (0, 1, 2, 3, 5):  # c = log2 M for M = 1,2,4,8,32
    for u in (3, 4, 5, 10, 100):
        lhs = Fraction(3 * u + 1 + cexp, u - 2) - Fraction(3 * (u + 1) + 1 + cexp, u - 1)
        if lhs != Fraction(7 + cexp, (u - 2) * (u - 1)):
            mono_ok = False
check("F: f(u)-f(u+1) = (7+log2M)/((u-2)(u-1)) > 0 identity (exact)", mono_ok)
check("F: f(3) = 10 + log2 M; M=24 gives 24<32 so C0<15; M=1 gives C0=10 (exact)",
      (3 * 3 + 1) == 10 and 24 < 32)

# Correct e<3: partial sum to 7! is 13700/5040; tail <= (9/8)/8!.
partial7 = sum(Fraction(1, math.factorial(k)) for k in range(8))
tail8 = Fraction(9, 8) / math.factorial(8)
check("F: e partial sum k<=7 is 13700/5040 (exact)", partial7 == Fraction(13700, 5040))
check("F: e < 13700/5040 + tail < 3 < 16, so e^{1/4} <= 2 (exact)",
      partial7 + tail8 < 3 and 3 < 16)


def qfrac(R, y):
    hR = len(R)
    L = len(y)
    tot = Fraction(0)
    for x in range(hR):
        p = Fraction(1)
        for i in range(L):
            p *= Fraction(19, 20) if R[(x + i) % hR] == y[i] else Fraction(1, 60)
        tot += p
    return tot / hR


reads3 = list(itertools.product(ALPHA, repeat=3))
T3 = (A, A, C)
R3 = (A, A, A, C)
check("F: sum_y Q_R(y) = 1 at L=3 (exact)",
      sum(qfrac(R3, y) for y in reads3) == 1)
check("F: E_T[Q_R/Q_T] = 1 at L=3 (exact)",
      sum(qfrac(T3, y) * (qfrac(R3, y) / qfrac(T3, y)) for y in reads3) == 1)
check("F: Q_T != Q_{S1-like} somewhere at L=3, D>0 mechanism spot (exact)",
      any(qfrac(T3, y) != qfrac((A, A, A, C), y) for y in reads3))

# S_a insertion identity for all 24 a (independent construction).
ins_ok = True
for a in range(200, 224):
    ga = tuple([A] * a + [C] * 974 + [A] * (423 - a) + [G] * 203)
    Sa = tuple([A] * a + [C] * 975 + [A] * (423 - a) + [G] * 203)
    ins = ga[:a + 974] + (C,) + ga[a + 974:]
    if not (len(ga) == 1600 and len(Sa) == 1601 and ins == Sa):
        ins_ok = False
check("F: single-C insertion into g_a is S_a for all 24 a (exact)", ins_ok)

S30, T30, _ = doubled(30, 8)
cc30 = Counter(sum(1 for x in rot[:30] if x == C) for rot in
               [tuple(S30[(r + i) % 60] for i in range(60)) for r in range(60)])
cc30 = Counter(sum(1 for i in range(30) if S30[(r + i) % 60] == C) for r in range(60))
check("F: S_{30,8} window C-counts {0:21,1:18,2:21}, both primitive (exact)",
      cc30[0] == 21 and cc30[1] == 18 and cc30[2] == 21
      and is_primitive(list(S30)) and is_primitive(list(T30)))


# --------------------------------------------------------------- [G]
LS, HS = 1600, 1601


def Sa_word(a):
    return bytes([A] * a + [C] * 975 + [A] * (423 - a) + [G] * 203)


counts_ok = True
for a in range(200, 224):
    w = Sa_word(a)
    dbl = w + w
    cA9 = sum(1 for i in range(HS) if dbl[i:i + 9] == bytes([A] * 9))
    cC9 = sum(1 for i in range(HS) if dbl[i:i + 9] == bytes([C] * 9))
    cG9 = sum(1 for i in range(HS) if dbl[i:i + 9] == bytes([G] * 9))
    if not (cA9 == 407 and cC9 == 967 and cG9 == 195):
        counts_ok = False
check("G: brute-force c_{A^9}=407, c_{C^9}=967, c_{G^9}=195 for all 24 a (exact)",
      counts_ok)


def half_dist(fr):
    n = fr.numerator // fr.denominator
    return min(abs(fr - Fraction(2 * m + 1, 2)) for m in (n - 1, n, n + 1))


lam = Fraction(LS, HS)
margins = [half_dist(lam * 407), half_dist(lam * 967), half_dist(lam * 195), half_dist(lam)]
check("G: spectrum margins all > 1/10, min = 333/3202 (exact)",
      all(m > Fraction(1, 10) for m in margins) and min(margins) == Fraction(333, 3202))
check("G: parse (423,974,203) sums to L=1600 (exact)",
      407 + 16 == 423 and 966 + 8 == 974 and 195 + 8 == 203 and 423 + 974 + 203 == 1600)


def Qd_gc(word_bytes, d):
    hW = len(word_bytes)
    return sum(1 for r in range(hW)
               if word_bytes[r] == G and word_bytes[(r + d) % hW] == C)


def pair_pop(a):
    w = Sa_word(a)
    out = []
    for x in [0] + [100 * j for j in range(1, 14)]:
        d = 203 + x
        qd = Qd_gc(w, d)
        qd1 = Qd_gc(w, (d + 1) % HS)
        out.append(Fraction((LS - d) * qd + d * qd1, HS))  # formula (2.4), e=1
    return out


def overlap_vec(s):
    return [len(set(range(100 * j, 100 * j + 203)) & set(range(s, s + 974)))
            for j in range(14)]


split_ok = True
for a in range(200, 224):
    rnd = []
    for v in pair_pop(a):
        q = v.numerator // v.denominator
        rnd.append(q + (1 if v - q >= Fraction(1, 2) else 0))
    if [s for s in range(200, 224) if overlap_vec(s) == rnd] != [a]:
        split_ok = False
check("G: split search matches uniquely at s=a for all 24 a (exact)", split_ok)

distinct_ok = True
for a in range(200, 224):
    w = Sa_word(a)
    dbl = w + w
    if len({dbl[i:i + 1599] for i in range(HS)}) != HS:
        distinct_ok = False
check("G: all 1601 distinct 1599-mers for every S_a (fibre mechanism) (exact)",
      distinct_ok)

print("OK: %d independent global-guard-audit checks passed" % len(PASS))
