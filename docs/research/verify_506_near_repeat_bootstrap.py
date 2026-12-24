#!/usr/bin/env python3
"""Finite verifier for near-repeat-bootstrap-506.md (#506, exactly epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_near_repeat_bootstrap.py [--mutate]

Blocks
  [A] channel constants and the twin statistics, exactly (Fractions, full
      enumeration of the noise on one or two columns): Lemma A (exact Bayes
      error by enumeration, d = 1, 2, 3); p0, q1, lambda^2,
      lambda^4; inverse channel 59/56, -1/56 and its second moment 3307/3136;
      orientation statistic mean lambda^2 (fixed frame) and 2 lambda^2 (folded);
      folded-pair gap 209/240; column-classification means 43/60, 1/4, 1/60.
  [B] Theorem NS (TWIN) parameters: Delta_N, tau_N, ell_N, the integer form of
      the join threshold, the margins, tau_N >= tau_W, the first L with
      3 tau_N <= L (456), m against the four union bounds, the block budget
      and the amplification.
  [C] Theorem NS read constant c_NS = 5 x 10^5 against X5(2).
  [D] Theorem NS0 (TWIN0): sepgen's per-comparison bound at tau_0 on even L
      (floating point, as in sepgen's own verifier), the extra union terms,
      p_group <= 1/(16 sqrt L), and vacuity failing at L = 30 (why L >= 32);
      the BRA (Q = 2) constants, tau_0 < 5a on every even L <= 10^6, the
      exact first non-empty L = 22666, and the length certificate's first
      h not excluded by the verifier's isqrt + 1 form (2585134).
  [E] structure lemmas by brute force: step-1 continuity of d_s, a gap makes
      near shifts global, gap width >= kappa makes them a subgroup, conditions
      (G)+(P) leave only the half turn, all-near words have < 2 kappa defects.
  [F] near squares: (L-1)-windows pairwise distinct (exhaustive, binary U),
      so the de Bruijn graph is one cycle.
  [G] explicit members of H_NS outside H_WS: L = 1000, h = 1400 (outside the
      marker band 3h < 4L) and h = 1100.
  [H] simulations of TWIN (L = 96, h = 120) and TWIN0 (L = 64) [numerical].
  [I] homometric obstruction: two sparse words with identical 1- and 2-point
      gapped spectra at every gap, not rotations of each other, separated by a
      3-point gapped count inside one read; exact 2-column read marginals equal.
  [J] gray zone: exact-convolution join probability of the Theorem WS
      threshold for a window pair at the threshold distance [numerical].
  [K] every relative link of the note resolves in docs/research.

--mutate replaces one claim per block by a false variant; every block must
then fail.  The script exits 1 if all 11 blocks catch their mutation and 2
otherwise.
"""
import math
import os
import random
import re
import sys
from fractions import Fraction as F
from itertools import product

MUTATE = "--mutate" in sys.argv

P0 = F(29, 300)
Q1 = F(871, 900)
LAM = F(14, 15)
LAM2 = LAM * LAM
LAM4 = LAM2 * LAM2
SIG2 = F(7859, 90000)
CB = F(1, 52500)
KEEP = F(19, 20)
SUB = F(1, 60)
ALPH = "ACGT"
LN2_UP = F(6932, 10000)

checks = 0
failures = {}


def ok(block, cond, msg=""):
    global checks
    checks += 1
    if not cond:
        failures.setdefault(block, []).append(msg)


def K(a, b):
    return KEEP if a == b else SUB


def least_delta(L, ell, sig2=SIG2):
    a, bq = sig2.numerator, sig2.denominator
    def good(D):   # D^2 >= 2 ell (sig2 L + D/3), exact integers
        return 3 * bq * D * D >= 2 * ell * (3 * a * L + bq * D)
    r = ell / 3.0 + math.sqrt(ell * ell / 9.0 + 2.0 * ell * float(sig2) * L)
    D = max(1, int(r) - 2)
    while D > 1 and good(D - 1):
        D -= 1
    while not good(D):
        D += 1
    return D


def ws_params(L):     # Theorem WS of the list-completeness map
    H = 2 * L
    m1 = 7 * (384 * L * L).bit_length()
    M = H * m1
    ell = -(-7 * (192 * M * M).bit_length() // 10)
    D = least_delta(L, ell)
    return dict(M=M, ell=ell, Delta=D, tau=-(-450 * D // 196))


def ns_params(L, mcoef=51):   # Theorem NS of this note
    H = 2 * L
    m = mcoef * (4608 * L * L).bit_length()
    M = H * m
    ell = -(-7 * (192 * M * M).bit_length() // 10)
    D = least_delta(L, ell)
    return dict(H=H, m=m, M=M, ell=ell, Delta=D, tau=-(-450 * D // 196))


def tau0(L):     # sepgen-506.md section 1
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


# ---------------------------------------------------------------- [A]
def block_A():
    b = "A"
    ok(b, P0 == 1 - (KEEP ** 2 + 3 * SUB ** 2), "p0")
    ok(b, Q1 == P0 + LAM2 and LAM == KEEP - SUB, "q1, lambda")
    ok(b, LAM4 == F(38416, 50625), "lambda^4")
    # inverse channel M = (15/14)(I - J/60): entries 59/56, -1/56
    Minv = lambda a, y: F(59, 56) if a == y else F(-1, 56)
    for a in ALPH:
        for c in ALPH:
            s = sum(K(c, y) * Minv(a, y) for y in ALPH)
            ok(b, s == (1 if a == c else 0), "K M = I")
    m2_same = sum(K("A", y) * Minv("A", y) ** 2 for y in ALPH)
    m2_diff = sum(K("C", y) * Minv("A", y) ** 2 for y in ALPH)
    # Lemma A: exact Bayes error (1/2) sum_y min(P_W(y), P_W'(y)) on the d
    # differing columns (the common columns cancel), by enumeration
    for d in (1, 2, 3):
        pairs = list(product([(x, y) for x in ALPH for y in ALPH if x != y], repeat=d)) if d <= 2 \
            else [(("A", "C"), ("G", "T"), ("C", "A"))]
        for cols in pairs:
            err = F(0)
            for ys in product(ALPH, repeat=d):
                pw = F(1)
                pv = F(1)
                for (x, y), yy in zip(cols, ys):
                    pw *= K(x, yy)
                    pv *= K(y, yy)
                err += min(pw, pv)
            err /= 2
            ok(b, err >= F(1, 2) / 15 ** d, "Lemma A bound d=%d" % d)
            if d == 1:
                ok(b, err == F(1, 30), "Lemma A exact 1/30")
    rho = F(3307, 3136) if not MUTATE else F(3306, 3136)
    ok(b, m2_same == rho and m2_diff == F(3540, 188160) and m2_diff < m2_same, "second moments")
    # fixed-frame orientation statistic: E X = lambda^2 for reads of either window
    for (a0, b0, a1, b1) in [("A", "C", "G", "T"), ("A", "C", "C", "A"), ("A", "C", "A", "C")]:
        for (t0, t1) in [(a0, a1), (b0, b1)]:       # window x shows (a0,a1), window y (b0,b1)
            EX = F(0)
            for y0 in ALPH:
                for y1 in ALPH:
                    p = K(t0, y0) * K(t1, y1)
                    if (y0, y1) in ((a0, a1), (b0, b1)):
                        EX += p
                    elif (y0, y1) in ((a0, b1), (b0, a1)):
                        EX -= p
            ok(b, EX == LAM2, "fixed-frame orientation mean")
    # folded statistics at h = L: column pair (j, j+L/2) and (e, e+L/2)
    probs = []
    for (a, c) in [("A", "A"), ("A", "C")]:
        pr = {}
        for y0 in ALPH:
            for y1 in ALPH:
                key = frozenset((y0, y1)) if y0 != y1 else frozenset((y0,))
                pr[key] = pr.get(key, F(0)) + K(a, y0) * K(c, y1)
        true = frozenset((a, c)) if a != c else frozenset((a,))
        gap = pr[true] - max(v for k, v in pr.items() if k != true)
        probs.append(gap)
        ok(b, len(pr) == 10, "ten unordered pairs")
    gap_claim = F(209, 240)
    ok(b, min(probs) == gap_claim and probs[0] == gap_claim, "folded gap 209/240")
    ok(b, gap_claim ** 2 / 2 > F(379, 1000), "folded exponent > 0.379")
    # folded orientation: sigma - kappa, swap invariant, mean 2 lambda^2
    a, bb, a2, b2 = "A", "C", "G", "A"     # S frame: e: a, e+L/2: bb ; e': a2, e'+L/2: b2
    def sig_kap(z):   # z = (z_e, z_{e+L/2}, z_e', z_{e'+L/2})
        co = {(a, a2), (bb, b2)}
        cr = {(a, b2), (bb, a2)}
        s = int((z[0], z[2]) in co) + int((z[1], z[3]) in co)
        k = int((z[0], z[2]) in cr) + int((z[1], z[3]) in cr)
        return s - k
    E = F(0)
    for z in product(ALPH, repeat=4):
        ok(b, sig_kap(z) == sig_kap((z[1], z[0], z[3], z[2])), "swap invariance")
        p = K(a, z[0]) * K(bb, z[1]) * K(a2, z[2]) * K(b2, z[3])
        E += p * sig_kap(z)
    ok(b, E == 2 * LAM2, "folded orientation mean 2 lambda^2")
    ok(b, LAM4 / 2 >= F(3794, 10000), "orientation exponent >= 0.3794 (exact)")
    # column classification means for w in [1/4, 3/4]
    top = KEEP * F(3, 4) + SUB * F(1, 4)
    low = KEEP * F(1, 4) + SUB * F(3, 4)
    ok(b, top == F(43, 60) and low == F(1, 4), "variable-column means")
    ok(b, F(5, 6) - top == F(7, 60) and KEEP - F(5, 6) == F(7, 60), "5/6 is the midpoint")
    ok(b, F(1, 8) - SUB == F(13, 120) and low - F(1, 8) == F(1, 8), "1/8 margins")
    ok(b, 2 * F(13, 120) ** 2 == F(169, 7200) and 2 * F(7, 60) ** 2 == F(49, 1800), "exponents")


# ---------------------------------------------------------------- [B]
def block_B():
    b = "B"
    Ls = list(range(2, 4001)) + [10 ** e for e in range(4, 16)] + [123457, 999983]
    first = None
    for L in Ls:
        p = ns_params(L)
        D, ell, tau, M, m = p["Delta"], p["ell"], p["tau"], p["M"], p["m"]
        ok(b, F(D * D) >= 2 * ell * (SIG2 * L + F(D, 3)), "Bernstein L=%d" % L)
        if D > 1:
            ok(b, not (F((D - 1) ** 2) >= 2 * ell * (SIG2 * L + F(D - 1, 3))), "minimal L=%d" % L)
        ok(b, LAM2 * tau >= 2 * D, "margin lambda^2 tau_N/2 >= Delta L=%d" % L)
        x = 192 * M * M
        ok(b, F(x.bit_length()) * LN2_UP <= F(7, 10) * x.bit_length() <= ell, "ell L=%d" % L)
        # integer form of the join threshold: 900 Ham <= 87 L + 1960 tau
        ok(b, F(87 * L + 1960 * tau, 900) == P0 * L + F(5, 2) * LAM2 * tau, "threshold form")
        # tau_N >= tau_W
        ok(b, tau >= ws_params(L)["tau"], "tau_N >= tau_W L=%d" % L)
        # m >= (3600/49) ln(4608 L^2): ln x < 0.6932 bitlen x
        y = 4608 * L * L
        ok(b, F(3600, 49) * LN2_UP * y.bit_length() <= m, "m column bound L=%d" % L)
        # 12 L^2 exp(-(49/3600) m) <= 1/384  <=  m >= (3600/49) ln(4608 L^2)
        ok(b, m / 10.0 >= math.log(1536 * L), "m count bound L=%d" % L)
        ok(b, 0.3794 * m >= math.log(384 * L * L), "m orientation bound L=%d" % L)
        if first is None and 3 * tau <= L:
            first = L
    first_claim = 456 if not MUTATE else 455
    ok(b, first == first_claim, "first L with 3 tau_N <= L is %s" % first)
    # block budget 4/384 <= 1/64 and amplification (2 sqrt p)^g <= 4^-g <= 2^-u
    pblk = F(4, 384)
    ok(b, pblk <= F(1, 64), "block budget")
    for u in range(3, 400):
        g = -(-u // 2)
        # exact tail: Pr[Bin(g, p) >= g/2] <= 2^g p^{g/2}; check 2^g p^g <= 2^{-2u} squared form
        ok(b, (2 ** g) ** 2 * pblk ** g <= F(1, 4 ** g) ** 2 and 4 ** g >= 2 ** u, "amplification u=%d" % u)
    for u in range(3, 60):
        g = -(-u // 2)
        tail = sum(math.comb(g, k) * float(pblk) ** k * (1 - float(pblk)) ** (g - k)
                   for k in range(-(-g // 2), g + 1))
        ok(b, tail <= 2.0 ** (-u), "exact binomial tail u=%d" % u)
    # Chernoff constants for the per-window counts (eta = 1/2)
    eta = F(1, 2)
    ok(b, eta ** 2 / 2 == F(1, 8) and eta ** 2 / (2 + eta) == F(1, 10), "Chernoff 1/8, 1/10")
    ok(b, F(1, 4) == (F(1, 2)) / (F(1, 2) + F(3, 2)), "w in [1/4, 3/4]")
    # tau_N table
    tab = {400: 145, 1000: 214, 2000: 297, 10 ** 4: 657, 10 ** 6: 6959}
    for L, t in tab.items():
        ok(b, ns_params(L)["tau"] == t, "table tau_N(%d)" % L)
    return first


# ---------------------------------------------------------------- [C]
def block_C():
    b = "C"
    c_claim = F(5 * 10 ** 5) if not MUTATE else F(4 * 10 ** 5)
    worst = F(0)
    for L in list(range(456, 200001)):
        m = 51 * (4608 * L * L).bit_length()
        need = F(8, 3) * m / (CB * L)
        if need > worst:
            worst = need
    ok(b, worst <= c_claim, "c_NS")
    # beyond 2e5: m <= 51 (2 bitlen(L) + 14), and 51 (2 log2 L + 15)/L is decreasing
    for L in [2 * 10 ** 5, 10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15]:
        m = 51 * (4608 * L * L).bit_length()
        ok(b, m <= 51 * (2 * L.bit_length() + 14), "m bound L=%d" % L)
        ok(b, F(8, 3) * m / (CB * L) <= c_claim, "c_NS grid L=%d" % L)
    ok(b, all(math.ceil(u / 2) / u <= 2 / 3 for u in range(3, 10000)), "ceil(u/2)/u <= 2/3")
    return float(worst)


# ---------------------------------------------------------------- [D]
def kl(a, p):
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def p_cmp_bound(L, D):     # sepgen-506.md section 4.3, as in its verifier
    p0 = 29.0 / 300.0
    lam2 = 196.0 / 225.0
    q1 = 871.0 / 900.0
    var = p0 * (1.0 - p0)
    Ec = L * kl(p0 + 0.5 * lam2 * D / L, p0)
    s = lam2 * D / (2.0 * L * var)
    T = L * p0 + 0.5 * lam2 * D
    Ew = (-s * T - D * math.log(1.0 - q1 + q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - p0 + p0 * math.exp(-s)))
    return math.exp(-Ec) + L * math.exp(-Ew)


def block_D():
    b = "D"
    Ls = list(range(32, 2001, 2)) + [2500, 3000, 5000, 10000, 10 ** 5, 10 ** 6, 10 ** 9, 10 ** 12]
    for L in Ls:
        bl = (L - 1).bit_length()
        m = 32 * bl
        p = p_cmp_bound(L, tau0(L))
        ok(b, p <= 1.0 / (1000.0 * L), "p_cmp L=%d" % L)
        extra = 5 * L * math.exp(-0.3791 * m)
        ok(b, extra <= L ** (-11.0), "extra terms L=%d" % L)
        k = 1000.0 if not MUTATE else 10.0
        pg = m / (k * L) + L ** (-11.0) + extra * 0
        ok(b, pg <= 1.0 / (16.0 * math.sqrt(L)), "p_group L=%d" % L)
    # exponent: (209/240)^2/2 and lambda^4/2 both >= 0.3791 ; 0.3791*32/ln 2 >= 17.5
    ok(b, float(F(209, 240) ** 2 / 2) >= 0.3791 and float(LAM4 / 2) >= 0.3791, "0.3791")
    ok(b, 0.3791 * 32 / math.log(2) >= 17.5, "L^-17.5")
    # vacuity of the class for L <= 30 fails at L = 30 (so the home class starts at 32)
    vac = [L for L in range(4, 32, 2) if tau0(L) > F(3 * L * L, 4 * (L - 2))]
    ok(b, 30 not in vac, "vacuity fails at 30")
    # bounded-rotation-ambiguity (Q = 2) at h = L: threshold 5a, a = ceil(sqrt(A_Q L b))
    Q = 2
    RQ = 2 ** (Q * Q)
    CQ = 8 * Q * Q * RQ * RQ * (Q + 10 + math.ceil(math.log2(128 * Q * Q * 4 ** (Q * Q))))
    AQ = 16 + (CQ + 1 - 1).bit_length()          # ceil(log2(C_Q + 1)) for C_Q + 1 not a power of 2
    ok(b, CQ == 237568 and AQ == 34, "BRA constants")
    first_bra = None
    for L in range(32, 200000, 2):
        bl = (L - 1).bit_length()
        a = math.isqrt(AQ * L * bl)
        if a * a < AQ * L * bl:
            a += 1
        if first_bra is None and F(5 * a) <= F(3 * L * L, 4 * (L - 2)):
            first_bra = L
            break
    bra_claim = 22666 if not MUTATE else 22668
    ok(b, first_bra == bra_claim, "BRA Q=2 first non-empty L = %s" % first_bra)
    bad5a = 0
    for L in range(32, 10 ** 6 + 1, 2):
        bl = (L - 1).bit_length()
        a = math.isqrt(AQ * L * bl)
        if a * a < AQ * L * bl:
            a += 1
        if not tau0(L) < 5 * a:
            bad5a += 1
    ok(b, bad5a == 0, "tau_0 < 5a on every even L <= 10^6 (%d failures)" % bad5a)
    # bounded-ambiguity length certificate (Q = 2) in R1: 36 a_h with A_Q = 51
    r = 2
    RQ2 = 6 * 2 ** r
    CQ2 = 8 * Q * Q * RQ2 * RQ2 * (r + 10 + math.ceil(math.log2(128 * Q * r * 4 ** r)))
    AQ2 = 32 + math.ceil(math.log2(CQ2 + 1))
    ok(b, CQ2 == 460800 and AQ2 == 51, "certificate constants")
    lo, hi = 10 ** 3, 10 ** 9
    def okh(h):
        bh = (h - 1).bit_length()
        ah = math.isqrt(AQ2 * h * bh) + 1
        return 36 * ah <= F(3 * h * h, 4 * (h - 2))
    ok(b, not okh(lo) and okh(hi), "bracket")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if okh(mid):
            hi = mid
        else:
            lo = mid
    ok(b, hi == 2585134 and not okh(hi - 1), "certificate first h not excluded %d" % hi)
    return first_bra, hi


# ---------------------------------------------------------------- [E]
def windows_dist(S, L):
    h = len(S)
    W = [tuple(S[(x + j) % h] for j in range(L)) for x in range(h)]
    d = [[sum(1 for j in range(L) if W[x][j] != W[y][j]) for y in range(h)] for x in range(h)]
    return d


def block_E():
    b = "E"
    words = []
    for h in range(4, 10):
        for bits in range(2 ** h):
            words.append("".join("AC"[(bits >> i) & 1] for i in range(h)))
    for h in range(4, 7):
        for t in product("ACG", repeat=h):
            words.append("".join(t))
    ncase = 0
    for S in words:
        h = len(S)
        for L in range(h // 2 + 1, h):
            d = windows_dist(S, L)
            ds = [[d[x][(x + s) % h] for x in range(h)] for s in range(h)]
            # continuity of d_s
            for s in range(1, h):
                ok(b, all(abs(ds[s][(x + 1) % h] - ds[s][x]) <= 1 for x in range(h)), "continuity")
            vals = sorted(set(ds[s][x] for s in range(1, h) for x in range(h)))
            for kap in range(1, L + 1):
                above = [v for v in vals if v >= kap]
                wmax = (above[0] - kap) if above else L + 1 - kap
                if wmax < 1:
                    continue          # no gap [kap, kap + w) for any w >= 1
                ncase += 1
                near = [s for s in range(1, h) if min(ds[s]) < kap]
                ok(b, all(max(ds[s]) < kap for s in near), "near shifts are global")
                if wmax >= kap:
                    Nz = set(near) | {0}
                    ok(b, all((s + t) % h in Nz for s in Nz for t in Nz), "subgroup")
                    if len(Nz) == h:
                        f = h - max(S.count(c) for c in set(S))
                        ok(b, f < 2 * kap, "all-near => few defects")
                if all(sum(1 for y in range(h) if y != x and d[x][y] < kap) <= 1 for x in range(h)):
                    allowed = ({h // 2} if h % 2 == 0 else set()) if not MUTATE else set()
                    ok(b, set(near) <= allowed, "(G)+(P) => half turn")
    ok(b, ncase > 1000, "enough gap cases (%d)" % ncase)
    return ncase


# ---------------------------------------------------------------- [F]
def block_F():
    b = "F"
    n = 0
    for q in range(2, 7):
        for ub in range(2 ** q):
            U = [(ub >> i) & 1 for i in range(q)]
            for vb in range(2 ** q):
                if vb == ub:
                    continue
                V = [(vb >> i) & 1 for i in range(q)]
                S = U + V
                h = 2 * q
                for L in range(q + 1, h):        # L - 1 >= h/2 and L < h
                    wl = [tuple(S[(x + j) % h] for j in range(L - 1)) for x in range(h)]
                    for x in range(q):
                        n += 1
                        ok(b, wl[x] != wl[x + q], "twin (L-1)-windows differ")
    # the arc of length L-1 >= h/2 covers every residue mod h/2; even h < 2L gives h <= 2L - 2
    for L in range(2, 500):
        for h in range(L + 1, 2 * L):
            if h % 2 == 0:
                ok(b, L - 1 >= h // 2, "L - 1 >= h/2")
    if MUTATE:   # claim it also holds with L - 1 < h/2 (false: h = 2L would break it)
        S = [0, 0, 0, 1, 0, 0, 0, 0]
        wl = [tuple(S[(x + j) % 8] for j in range(3)) for x in range(8)]
        ok(b, all(wl[x] != wl[x + 4] for x in range(4)), "mutation")
    return n


# ---------------------------------------------------------------- [G]
def window_profile(S, L):
    """For every shift s, (min_x, max_x) of Ham(W_x, W_{x+s}) by sliding sums."""
    h = len(S)
    out = {}
    for s in range(1, h):
        delta = [1 if S[i] != S[(i + s) % h] else 0 for i in range(h)]
        cur = sum(delta[i % h] for i in range(L))
        lo = hi = cur
        for x in range(1, h):
            cur += delta[(x + L - 1) % h] - delta[x - 1]
            lo = min(lo, cur)
            hi = max(hi, cur)
        out[s] = (lo, hi)
    return out


def near_square(q, defects, seed):
    rng = random.Random(seed)
    U = [rng.choice(ALPH) for _ in range(q)]
    V = list(U)
    for i in rng.sample(range(q), defects):
        V[i] = rng.choice([c for c in ALPH if c != U[i]])
    return "".join(U + V)


def block_G():
    b = "G"
    L = 1000
    tauN = ns_params(L)["tau"]
    tauW = ws_params(L)["tau"]
    ok(b, tauW == 200 and tauN == 214, "tau_W, tau_N at 1000")
    res = {}
    for h, mE in [(1400, 3), (1100, 3)]:
        S = near_square(h // 2, mE, 506)
        prof = window_profile(S, L)
        tw = prof[h // 2]
        far = min(prof[s][0] for s in prof if s != h // 2)
        ok(b, 1 <= tw[0] and tw[1] < 2 * tauN, "twin distances h=%d" % h)
        lim = 3 * tauN if not MUTATE else far + 1
        ok(b, far >= lim, "non-twin distances h=%d (min %d)" % (h, far))
        ok(b, tw[0] < tauW, "dmin < tau_W (outside H_WS) h=%d" % h)
        res[h] = (tw, far)
    ok(b, 3 * 1400 >= 4 * L and 5 * 1100 < 6 * L, "bands")
    return res


# ---------------------------------------------------------------- [H]
def enc(s):
    lo = hi = 0
    for i, c in enumerate(s):
        k = ALPH.index(c)
        lo |= (k & 1) << i
        hi |= (k >> 1) << i
    return lo, hi


def ham(a, b):
    return ((a[0] ^ b[0]) | (a[1] ^ b[1])).bit_count()


def noisy(w, rng):
    out = []
    for c in w:
        if rng.random() < 0.95:
            out.append(c)
        else:
            out.append(rng.choice([x for x in ALPH if x != c]))
    return "".join(out)


def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def twin_block(reads, L, theta_num, theta_den, flip=False):
    """TWIN steps (a)-(c) on one block; join iff theta_den*Ham <= theta_num."""
    E = [enc(r) for r in reads]
    seeds, clusters = [], []
    for i, e in enumerate(E):
        best = None
        for k, s in enumerate(seeds):
            hd = ham(e, E[s])
            if theta_den * hd <= theta_num and (best is None or hd < best[0]):
                best = (hd, k)
        if best is None:
            seeds.append(i)
            clusters.append([i])
        else:
            clusters[best[1]].append(i)
    words = []
    for cl in clusters:
        N = len(cl)
        cons, var = [], []
        for j in range(L):
            cnt = {c: 0 for c in ALPH}
            for i in cl:
                cnt[reads[i][j]] += 1
            order = sorted(ALPH, key=lambda c: (-cnt[c], c))
            if 6 * cnt[order[0]] >= 5 * N:
                cons.append(order[0])
            else:
                cons.append(None)
                var.append((j, tuple(sorted(order[:2]))))
        if not var:
            words.append("".join(cons))
            continue
        j0, (a0, b0) = var[0]
        w1, w2 = list(cons), list(cons)
        w1[j0], w2[j0] = a0, b0
        for j, (a, bb) in var[1:]:
            X = 0
            for i in cl:
                pr = (reads[i][j0], reads[i][j])
                if pr in ((a0, a), (b0, bb)):
                    X += 1
                elif pr in ((a0, bb), (b0, a)):
                    X -= 1
            link = (X > 0) != flip
            w1[j], w2[j] = (a, bb) if link else (bb, a)
        words += ["".join(w1), "".join(w2)]
    r = len(words)
    if r <= L or len(set(words)) < r:
        return None
    pre = {w[:-1]: w for w in words}
    if len(pre) < r:
        return None
    succ = {}
    for w in words:
        nxt = pre.get(w[1:])
        if nxt is None:
            return None
        succ[w] = nxt
    start = words[0]
    seq, w = [], start
    for _ in range(r):
        seq.append(w[0])
        w = succ[w]
    if w != start or len(set(seq)) == 0:
        return None
    # one cycle of length r?
    seen, w = set(), start
    for _ in range(r):
        seen.add(w)
        w = succ[w]
    if len(seen) != r:
        return None
    return canon("".join(seq))


def twin0_group(reads, L, flip=False):
    """TWIN0 group step: align to the anchor, folded pairs, orientation."""
    half = L // 2
    A = enc(reads[0])
    mask = (1 << L) - 1
    def rot(e, r):
        return tuple(((x >> r) | (x << (L - r))) & mask for x in e) if r else e
    aligned = [reads[0]]
    for y in reads[1:]:
        ey = enc(y)
        best = min(range(L), key=lambda r: (ham(A, rot(ey, r)), r))
        aligned.append(y[best:] + y[:best])
    pairs = []
    for j in range(half):
        cnt = {}
        for z in aligned:
            key = tuple(sorted((z[j], z[j + half])))
            cnt[key] = cnt.get(key, 0) + 1
        pairs.append(min(cnt, key=lambda k: (-cnt[k], k)))
    Eset = [j for j in range(half) if pairs[j][0] != pairs[j][1]]
    if not Eset:
        return None
    e0 = Eset[0]
    a0, b0 = pairs[e0]
    word = [None] * L
    for j in range(half):
        if pairs[j][0] == pairs[j][1]:
            word[j] = word[j + half] = pairs[j][0]
    word[e0], word[e0 + half] = a0, b0
    for e in Eset[1:]:
        a, bb = pairs[e]
        co = {(a0, a), (b0, bb)}
        cr = {(a0, bb), (b0, a)}
        Y = 0
        for z in aligned:
            Y += int((z[e0], z[e]) in co) + int((z[e0 + half], z[e + half]) in co)
            Y -= int((z[e0], z[e]) in cr) + int((z[e0 + half], z[e + half]) in cr)
        link = (Y > 0) != flip
        word[e], word[e + half] = (a, bb) if link else (bb, a)
    return canon("".join(word))


def block_H():
    b = "H"
    rng = random.Random(50613)
    # TWIN on near squares, L = 96, h = 120 (word-specific threshold: code path check)
    L, h = 96, 120
    good = 0
    trials = 4
    for tr in range(trials):
        S = near_square(h // 2, 3, 1000 + tr)
        prof = window_profile(S, L)
        nmax = prof[h // 2][1]
        fmin = min(prof[s][0] for s in prof if s != h // 2)
        ok(b, fmin > nmax + 20, "sim word separated (trial %d)" % tr)
        mid2 = nmax + fmin      # threshold p0 L + lambda^2 (nmax + fmin)/2, scaled by 900*450... exact
        num = F(87 * L, 900) + LAM2 * F(mid2, 2)
        reads = []
        for _ in range(h * 150):
            x = rng.randrange(h)
            reads.append(noisy((S + S)[x:x + L], rng))
        out = twin_block(reads, L, num.numerator, num.denominator, flip=MUTATE)
        good += int(out == canon(S))
    ok(b, good == trials, "TWIN recovers S in %d/%d" % (good, trials))
    twin_good = good
    # TWIN0 on near squares at h = L = 64
    L = 64
    good = 0
    trials = 8
    for tr in range(trials):
        sd = 2000 + tr
        while True:
            S = near_square(L // 2, 2, sd)
            if all(sum(1 for i in range(L) if S[i] != S[(i + s) % L]) >= tau0(L)
                   for s in range(1, L) if s != L // 2):
                break
            sd += 1000
        m = 32 * (L - 1).bit_length()
        reads = []
        for _ in range(m):
            r = rng.randrange(L)
            reads.append(noisy(S[r:] + S[:r], rng))
        out = twin0_group(reads, L, flip=MUTATE)
        good += int(out == canon(S))
    ok(b, good == trials, "TWIN0 recovers S in %d/%d" % (good, trials))
    return twin_good, good


# ---------------------------------------------------------------- [I]
def block_I():
    b = "I"
    h, L = 40, 30
    P1 = [0, 1, 4, 10, 12, 17]
    P2 = [0, 1, 8, 11, 13, 17] if not MUTATE else [0, 1, 8, 11, 13, 18]
    S1 = "".join("C" if i in P1 else "A" for i in range(h))
    S2 = "".join("C" if i in P2 else "A" for i in range(h))
    def spec2(S, g):
        c = {}
        for x in range(h):
            k = (S[x], S[(x + g) % h])
            c[k] = c.get(k, 0) + 1
        return c
    ok(b, all(spec2(S1, g) == spec2(S2, g) for g in range(h)), "2-point gapped spectra equal")
    ok(b, sorted(S1) == sorted(S2), "letter counts equal")
    ok(b, canon(S1) != canon(S2), "not rotations")
    # 2-column read marginals equal exactly (they depend only on spec2)
    for g in range(1, L):
        for y0 in "AC":
            for y1 in "AG":
                p1 = sum(F(v, h) * K(k[0], y0) * K(k[1], y1) for k, v in spec2(S1, g).items())
                p2 = sum(F(v, h) * K(k[0], y0) * K(k[1], y1) for k, v in spec2(S2, g).items())
                ok(b, p1 == p2, "2-column marginal")
    # a 3-point gapped count with span < L separates them
    def spec3(S, g1, g2):
        return sum(1 for x in range(h) if S[x] == S[(x + g1) % h] == S[(x + g2) % h] == "C")
    sep = [(g1, g2) for g1 in range(1, L) for g2 in range(g1 + 1, L) if spec3(S1, g1, g2) != spec3(S2, g1, g2)]
    ok(b, len(sep) > 0, "3-point statistic separates")
    # both primitive with pairwise distinct (L-1)-windows (so both in C_506(L)), all windows near
    for S in (S1, S2):
        ok(b, len(set(S[x:] + S[:x] for x in range(h))) == h, "primitive")
        wl = set(tuple(S[(x + j) % h] for j in range(L - 1)) for x in range(h))
        ok(b, len(wl) == h, "(L-1)-windows distinct")
        prof = window_profile(S, L)
        ok(b, max(v[1] for v in prof.values()) <= 12, "every window pair within 12")
    return sep[0]


# ---------------------------------------------------------------- [J]
def pmf_binom(n, p):
    out = [0.0] * (n + 1)
    lp, lq = math.log(p), math.log(1 - p)
    for k in range(n + 1):
        out[k] = math.exp(math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * lp + (n - k) * lq)
    return out


def block_J():
    b = "J"
    L = 1000
    p = ws_params(L)
    theta = float(P0) * L + p["Delta"]
    d = round(p["Delta"] / float(LAM2))
    A = pmf_binom(L - d, float(P0))
    Bq = pmf_binom(d, float(Q1))
    conv = [0.0] * (L + 1)
    for i, x in enumerate(A):
        if x < 1e-300:
            continue
        for j, y in enumerate(Bq):
            conv[i + j] += x * y
    pj = sum(conv[k] for k in range(L + 1) if k <= theta)
    claim = 0.493 if not MUTATE else 0.6
    ok(b, abs(pj - claim) < 5e-4, "gray-zone join probability %.4f" % pj)
    return d, pj


# ---------------------------------------------------------------- [K]
def block_K():
    b = "K"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "near-repeat-bootstrap-506.md")
    cands = [os.path.join(here, "repo", "docs", "research"), here]
    root = next((c for c in cands if os.path.exists(os.path.join(c, "sepgen-506.md"))), None)
    ok(b, root is not None and os.path.exists(note), "docs/research and the note found")
    if root is None or not os.path.exists(note):
        return 0
    text = open(note, encoding="utf-8").read()
    links = set(re.findall(r"\]\(([^)#:\s]+\.(?:md|py))(?:#[^)]*)?\)", text))
    # this note's own package sits next to this script (in docs/research once merged)
    own = {"near-repeat-bootstrap-506.md", "verify_506_near_repeat_bootstrap.py",
           "near-repeat-bootstrap-506-review.md", "verify_506_near_repeat_bootstrap_audit.py"}
    dropped = "sepgen-506.md" if MUTATE else None    # mutation: a linked note removed from the root
    ok(b, "sepgen-506.md" in links, "the note links sepgen-506.md")
    for ln in sorted(links):
        if ln in own:
            found = os.path.exists(os.path.join(here, ln))
        else:
            found = ln != dropped and os.path.exists(os.path.join(root, ln))
        ok(b, found, "missing link " + ln)
    return len(links)


def main():
    info = {}
    for name, fn in [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
                     ("E", block_E), ("F", block_F), ("G", block_G), ("H", block_H),
                     ("I", block_I), ("J", block_J), ("K", block_K)]:
        info[name] = fn()
    blocks = "ABCDEFGHIJK"
    if MUTATE:
        caught = [x for x in blocks if x in failures]
        print("mutations caught: %d/%d (%s)" % (len(caught), len(blocks), "".join(caught)))
        sys.exit(1 if len(caught) == len(blocks) else 2)
    if failures:
        for k, v in sorted(failures.items()):
            print("FAIL [%s]: %d failures, e.g. %s" % (k, len(v), v[0]))
        sys.exit(1)
    print("OK: %d checks passed (first L with 3 tau_N <= L: %s; c_NS need %.4g; gap cases %s; "
          "BRA/certificate first nonvacuous %s; witnesses %s; sims TWIN %s/4, TWIN0 %s/8; homometric 3-point gap %s; gray zone d=%s p=%.3f; links %s)"
          % (checks, info["B"], info["C"], info["E"], info["D"], info["G"], info["H"][0], info["H"][1],
             info["I"], info["J"][0], info["J"][1], info["K"]))


if __name__ == "__main__":
    main()
