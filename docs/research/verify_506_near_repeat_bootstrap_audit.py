#!/usr/bin/env python3
"""Independent audit checker for near-repeat-bootstrap-506.md (#506, epsilon = 1/20).

Standard library only, no code shared with the target verifier.
Run:  python3 -I verify_506_near_repeat_bootstrap_audit.py [--mutate]

Blocks
  [A] channel constants, Lemma A (exact Bayes error by enumeration), the
      fixed-frame and folded link means for every letter configuration,
      swap invariance, the folded-pair gap 209/240, column means and the
      Hoeffding/Chernoff exponents, Lemma GS second moments.
  [B] TWIN parameters in exact integers: Delta_N (Bernstein, minimal),
      tau_N, ell_N >= ln(192 M^2) with a rational ln 2 bound, margins,
      threshold integer form, tau_N >= tau_W (and its monotone proof),
      first L with 3 tau_N <= L, the tau_N / tau_W tables, the four union
      bounds analytically for every L, block budget, exact rational binomial
      tails of the vote.
  [C] c_NS against X5(2): exact rationals, exhaustive 456..2e5, envelope.
  [D] TWIN0: sepgen per-comparison bound (log1p floats) on every even
      L in 32..20000 and a dense geometric grid to 1e15; read count; the
      L^-17.5 step; p_group; amplification; BRA Q=2 constants, exact
      emptiness below 22666, tau_0 < 5a on every even L <= 10^6 and by an
      analytic chain beyond; length certificate Q=2 emptiness (exact ceil).
  [E] Proposition ST by brute force on binary h <= 10, ternary h <= 7,
      quaternary h <= 6; plus two counterexamples used by the review: an
      exact square meeting ST(4)'s hypotheses, and a narrow-gap word whose
      near shifts are not a subgroup.
  [F] near squares: (L-1)-windows distinct AND own-length L-spectrum fibre
      a singleton, by full enumeration of binary words (h <= 12).
  [G] the two witnesses at L = 1000 (h = 1400, 1100): exact window-distance
      profile, (W0), (G), (P), band and row exclusions.
  [H] TWIN at its own threshold theta_N on the h = 1400 member (L = 1000),
      and TWIN0 at L = 64 with the real m = 32 b [numerical].
  [I] Proposition HOM exactly: every 2-point gapped spectrum, every exact
      1- and 2-column read marginal; non-rotation, non-reflection; and the
      3-column marginal that makes the joint law of pair counts differ.
  [J] Proposition GZ: exact rational join probability.
  [K] relative links of the note resolve (updated at repair time: the map
      is merged, so all links resolve in docs/research; mutation drops a
      link the note contains).

--mutate injects one false claim per block; every block must catch it.
"""
import math
import os
import random
import re
import sys
from fractions import Fraction as Fr
from itertools import product

MUT = "--mutate" in sys.argv
N_CHECKS = 0
BAD = {}


def check(blk, cond, what):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        BAD.setdefault(blk, []).append(what)


LET = "ACGT"
STAY, FLIP = Fr(19, 20), Fr(1, 60)
P0, Q1, LAM = Fr(29, 300), Fr(871, 900), Fr(14, 15)
LAM2 = LAM ** 2
LAM4 = LAM2 ** 2
SIG2 = Fr(7859, 90000)
LN2_HI = Fr(69315, 100000)      # ln 2 = 0.693147... < 0.69315
LN2_LO = Fr(69314, 100000)
CB = Fr(1, 52500)


def ker(a, y):
    return STAY if a == y else FLIP


def ceil_div(a, b):
    return -(-a // b)


def ceil_sqrt(x):
    r = math.isqrt(x)
    return r if r * r == x else r + 1


# ------------------------------------------------------------------ [A]
def blk_A():
    B = "A"
    check(B, 1 - sum(ker("A", y) ** 2 for y in LET) == P0, "p0")
    check(B, 1 - sum(ker("A", y) * ker("C", y) for y in LET) == Q1, "q1")
    check(B, Q1 - P0 == LAM2 and STAY - FLIP == LAM, "lambda")
    check(B, P0 * (1 - P0) == SIG2 and Q1 * (1 - Q1) < SIG2, "sigma2 dominates")
    # Lemma A: exact Bayes error for words differing in d columns (L = d + 1)
    for d in (1, 2, 3):
        W = "A" * (d + 1)
        Wp = "C" * d + "A"
        err = Fr(0)
        for y in product(LET, repeat=d + 1):
            pw = pv = Fr(1)
            for j in range(d + 1):
                pw *= ker(W[j], y[j])
                pv *= ker(Wp[j], y[j])
            err += min(pw, pv)
        err /= 2
        check(B, err >= Fr(1, 2) * Fr(1, 15) ** d, "Lemma A bound d=%d" % d)
        if d == 1:
            claim = Fr(1, 30) if not MUT else Fr(1, 60)
            check(B, err == claim, "Lemma A exact 1/30")
    # fixed-frame link mean: for every (a0 != b0, a != b), reads of either twin
    for a0, b0, a1, b1 in product(LET, repeat=4):
        if a0 == b0 or a1 == b1:
            continue
        al0, be0 = sorted((a0, b0))
        al1, be1 = sorted((a1, b1))
        # the true co-occurrence: twin x shows (a0, a1), twin y shows (b0, b1)
        right = ((al0, al1) in ((a0, a1), (b0, b1)))
        for t0, t1 in ((a0, a1), (b0, b1)):
            e = Fr(0)
            for y0, y1 in product(LET, repeat=2):
                p = ker(t0, y0) * ker(t1, y1)
                if (y0, y1) in ((al0, al1), (be0, be1)):
                    e += p
                elif (y0, y1) in ((al0, be1), (be0, al1)):
                    e -= p
            check(B, e == (LAM2 if right else -LAM2), "fixed-frame link mean")
    # folded orientation: z = (z_e0, z_e0', z_e, z_e') with ' = +L/2
    for x0, x0p, x1, x1p in product(LET, repeat=4):
        if x0 == x0p or x1 == x1p:
            continue
        al0, be0 = sorted((x0, x0p))
        al1, be1 = sorted((x1, x1p))
        co = {(al0, al1), (be0, be1)}
        cr = {(al0, be1), (be0, al1)}
        right = (x0, x1) in co
        def stat(z):
            s = int((z[0], z[2]) in co) + int((z[1], z[3]) in co)
            k = int((z[0], z[2]) in cr) + int((z[1], z[3]) in cr)
            return s - k
        e = Fr(0)
        for z in product(LET, repeat=4):
            check(B, stat(z) == stat((z[1], z[0], z[3], z[2])), "swap invariance")
            check(B, -2 <= stat(z) <= 2, "range [-2,2]")
            e += ker(x0, z[0]) * ker(x0p, z[1]) * ker(x1, z[2]) * ker(x1p, z[3]) * stat(z)
        check(B, e == (2 * LAM2 if right else -2 * LAM2), "folded mean")
    # folded pair gap: min over (a, c) of P(true unordered pair) - max rival
    gaps = []
    for a, c in product(LET, repeat=2):
        pr = {}
        for y0, y1 in product(LET, repeat=2):
            k = tuple(sorted((y0, y1)))
            pr[k] = pr.get(k, Fr(0)) + ker(a, y0) * ker(c, y1)
        t = tuple(sorted((a, c)))
        check(B, len(pr) == 10, "10 unordered pairs")
        gaps.append(pr[t] - max(v for k, v in pr.items() if k != t))
    gclaim = Fr(209, 240) if not MUT else Fr(210, 240)
    check(B, min(gaps) == gclaim, "folded gap 209/240")
    check(B, min(gaps) ** 2 / 2 >= Fr(3791, 10000) and LAM4 / 2 >= Fr(3791, 10000), "0.3791")
    check(B, LAM4 / 2 >= Fr(3794, 10000), "lambda^4/2 >= 0.3794 (exact)")
    # column means for twin share w in [1/4, 3/4]
    for w in (Fr(1, 4), Fr(1, 2), Fr(3, 4)):
        m_a = w * STAY + (1 - w) * FLIP
        check(B, Fr(1, 4) <= m_a <= Fr(43, 60), "variable-column mean range")
    check(B, Fr(3, 4) * STAY + Fr(1, 4) * FLIP == Fr(43, 60), "43/60")
    check(B, Fr(1, 4) * STAY + Fr(3, 4) * FLIP == Fr(1, 4), "1/4")
    check(B, (Fr(43, 60) + STAY) / 2 == Fr(5, 6), "5/6 midpoint")
    check(B, 2 * (STAY - Fr(5, 6)) ** 2 == Fr(49, 1800), "49/1800")
    check(B, 2 * (Fr(1, 8) - FLIP) ** 2 == Fr(169, 7200), "169/7200")
    check(B, 2 * (Fr(1, 4) - Fr(1, 8)) ** 2 == Fr(1, 32), "1/32")
    check(B, min(Fr(49, 1800), Fr(1, 32), Fr(169, 7200)) >= Fr(49, 3600) and Fr(49, 1800) / 2 == Fr(49, 3600),
          "worst column exponent 49/3600")
    # Chernoff with eta = 1/2
    eta = Fr(1, 2)
    check(B, eta ** 2 / 2 == Fr(1, 8) and eta ** 2 / (2 + eta) == Fr(1, 10), "Chernoff 1/8, 1/10")
    check(B, Fr(1, 2) / (Fr(1, 2) + Fr(3, 2)) == Fr(1, 4), "share >= 1/4")
    # Lemma GS second moments
    Mi = lambda a, y: Fr(59, 56) if a == y else Fr(-1, 56)
    for a, c in product(LET, repeat=2):
        check(B, sum(ker(c, y) * Mi(a, y) for y in LET) == (1 if a == c else 0), "E M = indicator")
        m2 = sum(ker(c, y) * Mi(a, y) ** 2 for y in LET)
        check(B, m2 == (Fr(3307, 3136) if a == c else Fr(59, 3136)), "second moment")


# ------------------------------------------------------------------ [B]
def least_D(L, ell):
    # least integer D >= 1 with D^2 >= 2 ell (sigma2 L + D/3), exact
    a, q = SIG2.numerator, SIG2.denominator
    ok = lambda D: 3 * q * D * D >= 2 * ell * (3 * a * L + q * D)
    lo, hi = 0, 1
    while not ok(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return max(1, hi)


def params(L, kind):
    if kind == "N":
        m = 51 * (4608 * L * L).bit_length()
    else:
        m = 7 * (384 * L * L).bit_length()
    M = 2 * L * m
    ell = ceil_div(7 * (192 * M * M).bit_length(), 10)
    D = least_D(L, ell)
    return m, M, ell, D, ceil_div(450 * D, 196)


def blk_B():
    B = "B"
    Ls = list(range(2, 6001)) + [10 ** k for k in range(4, 16)] + [7 * 10 ** 7 + 3, 999999937]
    first = None
    for L in Ls:
        m, M, ell, D, tau = params(L, "N")
        mw, Mw, ellw, Dw, tauw = params(L, "W")
        check(B, Fr(D * D) >= 2 * ell * (SIG2 * L + Fr(D, 3)), "Bernstein")
        check(B, D == 1 or Fr((D - 1) ** 2) < 2 * ell * (SIG2 * L + Fr(D - 1, 3)), "minimal")
        x = 192 * M * M
        check(B, LN2_HI * x.bit_length() <= ell, "ell >= ln(192 M^2)")
        check(B, LAM2 * tau >= 2 * D, "margin")
        check(B, Fr(87 * L + 1960 * tau, 900) == P0 * L + Fr(5, 2) * LAM2 * tau, "threshold")
        # tau_N >= tau_W, and why: m > m1 => ell_N >= ell_W => Delta_N >= Delta_W
        check(B, m > mw and ell >= ellw and D >= Dw and tau >= tauw, "tau_N >= tau_W chain")
        if first is None and 3 * tau <= L:
            first = L
    claim = 456 if not MUT else 457
    check(B, first == claim, "first L with 3 tau_N <= L: %s" % first)
    # every L < 456 has 3 tau_N > L (scan was from 2 upward, so 'first' says it)
    for L, t in {400: 145, 1000: 214, 2000: 297, 10 ** 4: 657, 10 ** 6: 6959}.items():
        check(B, params(L, "N")[4] == t, "tau_N table %d" % L)
    for L, t in {400: 131, 1000: 200, 10 ** 4: 623, 10 ** 6: 6615}.items():
        check(B, params(L, "W")[4] == t, "tau_W table %d" % L)
    # union bounds for every L, analytically: m >= 51 log2(4608 L^2) = (51/ln2) ln(4608 L^2)
    c = Fr(51) / LN2_HI          # lower bound on 51/ln 2
    check(B, c >= Fr(3600, 49), "(E3): m >= (3600/49) ln(4608 L^2) for every L")
    check(B, c / 10 >= 1, "(E2): m/10 >= ln(4608 L^2) >= ln(1536 L)")
    check(B, Fr(3794, 10000) * c >= 1, "(E4): 0.3794 m >= ln(4608 L^2) >= ln(384 L^2)")
    check(B, 6 * 2 <= 12 and Fr(1, 384) * 4 == Fr(1, 96) and Fr(1, 96) < Fr(1, 64), "block budget")
    # vote: exact rational tails Pr[Bin(g, 1/96) >= g/2] <= 2^-u
    p = Fr(1, 96)
    for u in range(3, 161):
        g = ceil_div(u, 2)
        tail = sum(math.comb(g, k) * p ** k * (1 - p) ** (g - k) for k in range(ceil_div(g, 2), g + 1))
        check(B, tail <= Fr(1, 2 ** u), "exact vote tail u=%d" % u)
        check(B, (4 * p) ** g <= Fr(1, 16 ** g), "2^g p^(g/2) <= 4^-g (squared)")
    return first


# ------------------------------------------------------------------ [C]
def blk_C():
    B = "C"
    claim = Fr(5 * 10 ** 5) if not MUT else Fr(4 * 10 ** 5)
    worst, argw = Fr(0), None
    for L in range(456, 200001):
        m = 51 * (4608 * L * L).bit_length()
        need = Fr(8, 3) * m / (CB * L)
        if need > worst:
            worst, argw = need, L
    check(B, worst <= claim and argw == 456, "c_NS worst %s at %s" % (float(worst), argw))
    # envelope beyond 2e5: bitlen(4608 L^2) <= 13 + 2 bitlen(L) <= 15 + 2 log2 L,
    # (15 + 2 log2 L)/L is decreasing for L >= 3
    L = 200000
    env = Fr(8, 3) * 51 * (15 + 2 * math.log2(L)) * 52500 / L
    check(B, env <= claim, "envelope at 2e5")
    for u in range(3, 2000):
        check(B, 3 * ceil_div(u, 2) <= 2 * u, "ceil(u/2)/u <= 2/3")
    return float(worst)


# ------------------------------------------------------------------ [D]
def tau0(L):
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


def pcmp(L, D):
    p0, l2, q1 = 29 / 300, 196 / 225, 871 / 900
    v = p0 * (1 - p0)
    x = l2 * D / (2 * L)
    a = p0 + x
    kl = a * math.log1p(x / p0) + (1 - a) * math.log1p(-x / (1 - p0))
    s = l2 * D / (2 * L * v)
    T = L * p0 + l2 * D / 2
    em = math.expm1(-s)
    Ew = -s * T - D * math.log1p(q1 * em) - (L - D) * math.log1p(p0 * em)
    return math.exp(-L * kl) + L * math.exp(-Ew)


def blk_D():
    B = "D"
    grid = list(range(32, 20001, 2))
    x = 20000.0
    while x < 1e15:
        x *= 1.07
        grid.append(int(x) // 2 * 2)
    worst = 0.0
    for L in grid:
        v = pcmp(L, tau0(L)) * L
        worst = max(worst, v)
        check(B, v <= 1e-3, "p_cmp L=%d" % L)
        b = (L - 1).bit_length()
        k = 1000.0 if not MUT else 30.0
        check(B, 32 * b / (k * L) + L ** -11.0 <= 1 / (16 * math.sqrt(L)), "p_group L=%d" % L)
    check(B, Fr(3791, 10000) * 32 >= Fr(35, 2) * LN2_HI, "exp(-0.3791*32b) <= 2^(-17.5 b)")
    check(B, all(5 <= L ** 5.5 for L in (32,)), "5 L^-16.5 <= L^-11 from L = 32")
    # reads: mg <= 128u + 32b, b <= 1 + log2 L; 32 + 32 log2 L <= 192 u + 320 ln L
    check(B, Fr(32) <= 192 * 3 and Fr(32) / LN2_LO <= 320, "mg <= 320(u + ln L)")
    for L in (32, 33, 1000, 2 ** 20 + 1):
        for u in (3, 4, 10, 100):
            b = (L - 1).bit_length()
            check(B, 32 * b * ceil_div(4 * u, b) <= 320 * (u + math.log(L)), "mg direct")
    # amplification: p <= 1/(16 sqrt L), L >= 2^(b-1): 2^g p^(g/2) <= 2^(-g(b+3)/4) <= 2^-u
    for b in range(5, 61):
        for u in range(3, 200):
            g = ceil_div(4 * u, b)
            check(B, g * (b + 3) >= 4 * u, "amplification b=%d u=%d" % (b, u))
    # BRA (Q = 2): constants, exact emptiness, tau_0 < 5a
    Q = 2
    RQ = 2 ** (Q * Q)
    CQ = 8 * Q * Q * RQ * RQ * (Q + 10 + math.ceil(math.log2(128 * Q * Q * 4 ** (Q * Q))))
    AQ = 16 + math.ceil(math.log2(CQ + 1))
    check(B, CQ == 237568 and AQ == 34, "BRA constants")
    first_bra = None
    for L in range(4, 10 ** 6 + 1, 2):
        b = (L - 1).bit_length()
        a = ceil_sqrt(AQ * L * b)
        if L >= 32:
            check(B, tau0(L) < 5 * a, "tau_0 < 5a at %d" % L)
        if first_bra is None and 5 * a * 4 * (L - 2) <= 3 * L * L:
            first_bra = L
    bra_claim = 22666 if not MUT else 22668
    check(B, first_bra == bra_claim, "BRA Q=2 first non-excluded L: %s" % first_bra)
    # analytic beyond 10^6: tau_0 <= sqrt(L ln(4L+4)/0.4355) + 2 + ln(8L)/1.255
    # <= 2 sqrt(L ln L) (L >= 10^6) < 5 sqrt(34 L log2 L) <= 5a
    L = 10 ** 6
    check(B, math.sqrt(L * math.log(4 * L + 4) / 0.4355) + 2 + math.log(8 * L) / 1.255
          <= 2 * math.sqrt(L * math.log(L)) and 2 < 5 * math.sqrt(34 / math.log(2)), "tau_0 < 5a analytic")
    # bounded-ambiguity length certificate, Q = 2: (h-2)(36 a_h) <= 3h^2/4 needed
    r = 2
    RQ2 = 6 * 2 ** r
    CQ2 = 8 * Q * Q * RQ2 * RQ2 * (r + 10 + math.ceil(math.log2(128 * Q * r * 4 ** r)))
    AQ2 = 32 + math.ceil(math.log2(CQ2 + 1))
    check(B, CQ2 == 460800 and AQ2 == 51, "certificate constants")
    first_cert = None
    for h in range(1002, 2600001):
        bh = (h - 1).bit_length()
        ah = ceil_sqrt(AQ2 * h * bh)
        if 36 * ah * 4 * (h - 2) <= 3 * h * h:
            first_cert = h
            break
    check(B, first_cert is not None and first_cert >= 2585000, "certificate empty below %s" % first_cert)
    return worst, first_bra, first_cert


# ------------------------------------------------------------------ [E]
def win_dist(S, L):
    h = len(S)
    W = [S[x:] + S[:x] for x in range(h)]
    W = [w[:L] for w in W] if L <= h else None
    return W, [[sum(1 for j in range(L) if W[x][j] != W[y][j]) for y in range(h)] for x in range(h)]


def blk_E():
    B = "E"
    cases = 0
    pools = [("AC", range(4, 11)), ("ACG", range(4, 8)), ("ACGT", range(4, 7))]
    for alph, hs in pools:
        for h in hs:
            for t in product(alph, repeat=h):
                S = "".join(t)
                if len(alph) > 2 and len(set(S)) < len(alph):
                    continue           # covered by a smaller alphabet
                for L in range(h // 2 + 1, h):
                    W, d = win_dist(S, L)
                    ds = [[d[x][(x + s) % h] for x in range(h)] for s in range(h)]
                    for s in range(1, h):
                        check(B, all(abs(ds[s][(x + 1) % h] - ds[s][x]) <= 1 for x in range(h)), "Lemma C")
                    vals = set(ds[s][x] for s in range(1, h) for x in range(h))
                    for kap in range(1, L + 1):
                        nxt = min([v for v in vals if v >= kap], default=L + 1)
                        w = nxt - kap
                        if w < 1:
                            continue
                        cases += 1
                        near = [s for s in range(1, h) if min(ds[s]) < kap]
                        check(B, all(max(ds[s]) < kap for s in near), "ST(1)")
                        if w >= kap:
                            Nz = set(near) | {0}
                            check(B, all((p + q) % h in Nz for p in Nz for q in Nz), "ST(2) subgroup")
                            q = min(Nz - {0}) if len(Nz) > 1 else h
                            check(B, h % q == 0, "ST(2) q | h")
                            if q < h:
                                Dq = sum(1 for i in range(h) if S[i] != S[(i + q) % h])
                                check(B, Dq <= 2 * (kap - 1), "ST(2) D(S,q) <= 2(kappa-1)")
                            if any(math.gcd(s, h) == 1 for s in near):
                                check(B, len(Nz) == h, "ST(3) all near")
                                cmax = max(S.count(c) for c in set(S))
                                f = h - cmax
                                lim = 4 * kap
                                check(B, f < lim, "ST(3) f < 4 kappa")
                                if 2 * cmax >= h:
                                    check(B, f < 2 * kap, "ST(3) f < 2 kappa")
                        if all(sum(1 for y in range(h) if y != x and d[x][y] < kap) <= 1 for x in range(h)):
                            check(B, set(near) <= ({h // 2} if h % 2 == 0 and not MUT else set()), "ST(4)")
    check(B, cases > 7925, "gap cases %d" % cases)
    # counterexample 1: an exact square meets ST(4)'s hypotheses (no (W0)), so
    # "S is a near square" needs U != U'
    S, L, kap = "ACGTACGT", 5, 1
    W, d = win_dist(S, L)
    h = len(S)
    vals = set(d[x][(x + s) % h] for s in range(1, h) for x in range(h))
    check(B, 1 not in vals, "square: gap [1,2)")
    check(B, all(sum(1 for y in range(h) if y != x and d[x][y] < kap) <= 1 for x in range(h)), "square: (P)")
    check(B, S[:4] == S[4:], "square is exact (U = U')")
    # counterexample 2: a gap narrower than kappa does not force a subgroup
    S, L, kap = "AAACCAACCC", 9, 5
    W, d = win_dist(S, L)
    h = len(S)
    vals = set(d[x][(x + s) % h] for s in range(1, h) for x in range(h))
    w = min(v for v in vals if v >= kap) - kap
    near = [s for s in range(1, h) if min(d[x][(x + s) % h] for x in range(h)) < kap]
    check(B, len(set(W)) == h and 1 <= w < kap, "narrow gap, distinct windows")
    check(B, near == [1, 4, 5, 6, 9] and (1 + 1) not in near, "near shifts not a subgroup")
    return cases


# ------------------------------------------------------------------ [F]
def spectrum(S, L):
    h = len(S)
    return tuple(sorted((S + S)[x:x + L] for x in range(h)))


def canon(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


def blk_F():
    B = "F"
    n = 0
    for q in range(2, 7):
        h = 2 * q
        words = ["".join("AC"[(v >> i) & 1] for i in range(h)) for v in range(2 ** h)]
        for L in range(q + 1, h):
            fib = {}
            for w in words:
                fib.setdefault(spectrum(w, L), set()).add(canon(w))
            for ub in range(2 ** q):
                for vb in range(2 ** q):
                    if ub == vb:
                        continue
                    S = "".join("AC"[(ub >> i) & 1] for i in range(q)) + "".join("AC"[(vb >> i) & 1] for i in range(q))
                    wl = [(S + S)[x:x + L - 1] for x in range(h)]
                    check(B, all(wl[x] != wl[x + q] for x in range(q)), "twin (L-1)-windows differ")
                    Lw = [(S + S)[x:x + L] for x in range(h)]
                    far_ok = all(sum(a != b for a, b in zip(Lw[x], Lw[y])) >= 2
                                 for x in range(h) for y in range(x + 1, h) if (y - x) != q)
                    if not far_ok or any(Lw[x] == Lw[x + q] for x in range(q)):
                        continue          # outside the membership hypotheses of H_NS
                    prim = len(set(S[x:] + S[:x] for x in range(h))) == h
                    single = len(fib[spectrum(S, L)]) == 1
                    n += 1
                    check(B, len(set(wl)) == h and prim and single, "near square, non-twin distance >= 2: in C_506")
    # L - 1 < h/2 breaks it: h = 2L, U != U' with equal (L-1)-windows exists
    S = "AACAAAAA"   # U = AACA, U' = AAAA; L = 4 gives (L-1) = 3 < h/2 = 4
    wl = [(S + S)[x:x + 3] for x in range(8)]
    sharp = any(wl[x] == wl[x + 4] for x in range(4))
    check(B, sharp if not MUT else not sharp, "h/2 <= L-1 is needed")
    return n


# ------------------------------------------------------------------ [G]
def profile(S, L):
    h = len(S)
    out = {}
    for s in range(1, h):
        dl = [S[i] != S[(i + s) % h] for i in range(h)]
        pre = [0]
        for v in dl + dl:
            pre.append(pre[-1] + v)
        vals = [pre[x + L] - pre[x] for x in range(h)]
        out[s] = (min(vals), max(vals))
    return out


def witness(q, k, seed):
    # the note's definition (target verifier near_square), re-derived
    rng = random.Random(seed)
    U = [rng.choice(LET) for _ in range(q)]
    V = list(U)
    for i in rng.sample(range(q), k):
        V[i] = rng.choice([c for c in LET if c != U[i]])
    return "".join(U + V)


def blk_G():
    B = "G"
    L = 1000
    tN = params(L, "N")[4]
    tW = params(L, "W")[4]
    out = {}
    for h, want_tw, want_far in ((1400, (3, 6), 689), (1100, (4, 6), 691)):
        S = witness(h // 2, 3, 506)
        pr = profile(S, L)
        tw = pr[h // 2]
        far = min(v[0] for s, v in pr.items() if s != h // 2)
        allv = sorted(set(v for s, mm in pr.items() for v in mm))
        check(B, tw == want_tw and far == want_far, "profile h=%d: %s %s" % (h, tw, far))
        check(B, tw[0] >= 1, "(W0)")
        lim = 3 * tN if not MUT else far + 1
        check(B, far >= lim and tw[1] < 2 * tN, "(G) and (P) via ST(1)")
        check(B, tw[0] < tW, "dmin < tau_W")
        E = sum(1 for i in range(h // 2) if S[i] != S[i + h // 2])
        check(B, E == 3 and sum(1 for i in range(h) if S[i] != S[(i + h // 2) % h]) == 6, "m_E = 3, D(S,h/2) = 6")
        check(B, len(set(S)) > 2 or S.count(S[0]) < h - 1, "not a^{h-1}c")
        out[h] = (tw, far)
    check(B, 5 * 1400 >= 6 * L and 3 * 1400 >= 4 * L, "h=1400: R2, outside the marker band")
    check(B, 5 * 1100 < 6 * L, "h=1100 in R1")
    return out


# ------------------------------------------------------------------ [H]
def code(s):
    a = b = 0
    for i, c in enumerate(s):
        k = LET.index(c)
        a |= (k & 1) << i
        b |= (k >> 1) << i
    return a, b


def hd(x, y):
    return ((x[0] ^ y[0]) | (x[1] ^ y[1])).bit_count()


def noise(w, rng):
    return "".join(c if rng.random() < 0.95 else rng.choice([e for e in LET if e != c]) for c in w)


def noise_fast(w, rng):
    """Each letter is replaced w.p. 1/20 by a uniform other letter (geometric skips)."""
    out = list(w)
    i = -1
    lq = math.log(0.95)
    while True:
        i += 1 + int(math.log(1.0 - rng.random()) / lq)
        if i >= len(out):
            return "".join(out)
        out[i] = rng.choice([e for e in LET if e != out[i]])


def leader(reads, num, den):
    """TWIN step (a): join iff den * Ham <= num; least seed of minimal distance."""
    enc = [code(r) for r in reads]
    seeds, cl = [], []
    for i, e in enumerate(enc):
        best = None
        for k, sd in enumerate(seeds):
            dd = hd(e, enc[sd])
            if den * dd <= num and (best is None or dd < best[0]):
                best = (dd, k)
        if best is None:
            seeds.append(i)
            cl.append([i])
        else:
            cl[best[1]].append(i)
    return cl


def phase_assemble(clusters, L, flip=False):
    """TWIN steps (b)-(d) on clusters given as lists of read strings."""
    words = []
    for c in clusters:
        N = len(c)
        cols = list(zip(*c))
        cons, var = [], []
        for j, col in enumerate(cols):
            cnt = {a: col.count(a) for a in LET}
            top = sorted(LET, key=lambda a: (-cnt[a], a))
            if 6 * cnt[top[0]] >= 5 * N:
                cons.append(top[0])
            else:
                cons.append(None)
                var.append((j, tuple(sorted(top[:2]))))
        if not var:
            words.append("".join(cons))
            continue
        j0, (a0, b0) = var[0]
        w1, w2 = list(cons), list(cons)
        w1[j0], w2[j0] = a0, b0
        for j, (a, bb) in var[1:]:
            X = 0
            for y0, y1 in zip(cols[j0], cols[j]):
                if (y0, y1) == (a0, a) or (y0, y1) == (b0, bb):
                    X += 1
                elif (y0, y1) == (a0, bb) or (y0, y1) == (b0, a):
                    X -= 1
            lk = (X > 0) != flip
            w1[j], w2[j] = (a, bb) if lk else (bb, a)
        words += ["".join(w1), "".join(w2)]
    r = len(words)
    if r <= L or len(set(words)) < r:
        return None
    pre = {}
    for w in words:
        pre.setdefault(w[:-1], []).append(w)
    succ = {}
    for w in words:
        nx = pre.get(w[1:], [])
        if len(nx) != 1:
            return None
        succ[w] = nx[0]
    w, seq, seen = words[0], [], set()
    for _ in range(r):
        seen.add(w)
        seq.append(w[0])
        w = succ[w]
    if w != words[0] or len(seen) != r:
        return None
    return canon("".join(seq))


def twin0(reads, L, flip=False):
    half = L // 2
    A = code(reads[0])
    mask = (1 << L) - 1
    def rot(e, r):
        return tuple(((v >> r) | (v << (L - r))) & mask for v in e) if r else e
    al = [reads[0]]
    for y in reads[1:]:
        ey = code(y)
        r = min(range(L), key=lambda r: (hd(A, rot(ey, r)), r))
        al.append(y[r:] + y[:r])
    P = []
    for j in range(half):
        cnt = {}
        for z in al:
            k = tuple(sorted((z[j], z[j + half])))
            cnt[k] = cnt.get(k, 0) + 1
        P.append(min(cnt, key=lambda k: (-cnt[k], k)))
    E = [j for j in range(half) if P[j][0] != P[j][1]]
    if not E:
        return None
    e0 = E[0]
    a0, b0 = P[e0]
    w = [None] * L
    for j in range(half):
        if P[j][0] == P[j][1]:
            w[j] = w[j + half] = P[j][0]
    w[e0], w[e0 + half] = a0, b0
    for e in E[1:]:
        a, bb = P[e]
        co, cr = {(a0, a), (b0, bb)}, {(a0, bb), (b0, a)}
        Y = 0
        for z in al:
            Y += ((z[e0], z[e]) in co) + ((z[e0 + half], z[e + half]) in co)
            Y -= ((z[e0], z[e]) in cr) + ((z[e0 + half], z[e + half]) in cr)
        lk = (Y > 0) != flip
        w[e], w[e + half] = (a, bb) if lk else (bb, a)
    return canon("".join(w))


def blk_H():
    B = "H"
    rng = random.Random(14506)
    # TWIN at theta_N itself, on the explicit member L = 1000, h = 1400.
    # (1) leader pass at theta_N: clusters must be exactly the twin classes
    L, h = 1000, 1400
    q = h // 2
    tN = params(L, "N")[4]
    S = witness(q, 3, 506)
    SS = S + S
    pos = [rng.randrange(h) for _ in range(h * 14)]
    reads = [noise_fast(SS[x:x + L], rng) for x in pos]
    cl = leader(reads, 87 * L + 1960 * tN, 900)
    pure = all(len(set(pos[i] % q for i in c)) == 1 for c in cl)
    check(B, pure and len(cl) == q, "leader pass at theta_N: %d clusters = twin classes" % len(cl))
    # (2) an oversized threshold merges different classes
    sub = 4000
    cl2 = leader(reads[:sub], 87 * L + 2900 * tN, 900)
    check(B, any(len(set(pos[i] % q for i in c)) > 1 for c in cl2), "oversized threshold merges classes")
    # (3) column split, phasing and assembly on the twin classes (the clusters
    # (1) produces), 100 reads per window
    clusters = []
    for x in range(q):
        c = [noise_fast(SS[y:y + L], rng) for y in (x, x + q) for _ in range(100)]
        rng.shuffle(c)
        clusters.append(c)
    rng.shuffle(clusters)
    out = phase_assemble(clusters, L, flip=MUT)
    check(B, out == canon(S), "TWIN steps (b)-(d) recover S (L=1000, h=1400)")
    ncl = len(cl)
    # TWIN0 at L = 64 with m = 32 b reads per group, near squares with 2 defects
    L = 64
    good = 0
    for tr in range(6):
        sd = 700 + tr
        while True:
            S = witness(L // 2, 2, sd)
            if all(sum(1 for i in range(L) if S[i] != S[(i + s) % L]) >= tau0(L)
                   for s in range(1, L) if s != L // 2):
                break
            sd += 1000
        m = 32 * (L - 1).bit_length()
        rd = [noise_fast(S[r:] + S[:r], rng) for r in (rng.randrange(L) for _ in range(m))]
        good += twin0(rd, L, flip=MUT) == canon(S)
    check(B, good == 6, "TWIN0 recovers 6/6 (got %d)" % good)
    return ncl, good


# ------------------------------------------------------------------ [I]
def blk_I():
    B = "I"
    h, L = 40, 30
    P1 = {0, 1, 4, 10, 12, 17}
    P2 = {0, 1, 8, 11, 13, 17} if not MUT else {0, 1, 8, 11, 13, 19}
    S1 = "".join("C" if i in P1 else "A" for i in range(h))
    S2 = "".join("C" if i in P2 else "A" for i in range(h))
    def law(S, cols):
        # exact law of the read letters at the given columns
        out = {}
        for x in range(h):
            for y in product("AC" + "GT", repeat=len(cols)):
                p = Fr(1, h)
                for c, yc in zip(cols, y):
                    p *= ker(S[(x + c) % h], yc)
                out[y] = out.get(y, Fr(0)) + p
        return out
    for g in range(h):
        c1 = sorted((S1[x], S1[(x + g) % h]) for x in range(h))
        c2 = sorted((S2[x], S2[(x + g) % h]) for x in range(h))
        check(B, c1 == c2, "2-point spectrum g=%d" % g)
    check(B, law(S1, [0]) == law(S2, [0]), "1-column marginal")
    # uniform start: the law of columns (j, j') equals that of (0, j' - j)
    for gap in range(1, L):
        check(B, law(S1, [0, gap]) == law(S2, [0, gap]), "2-column marginal gap %d" % gap)
    check(B, law(S1, [3, 17]) == law(S1, [0, 14]), "stationarity spot check")
    rots = lambda S: {S[i:] + S[:i] for i in range(h)}
    check(B, S2 not in rots(S1) and S2[::-1] not in rots(S1), "not rotations or reflections")
    for S in (S1, S2):
        check(B, len(rots(S)) == h, "primitive")
        check(B, len(set((S + S)[x:x + L - 1] for x in range(h))) == h, "29-windows distinct")
        pr = profile(S, L)
        check(B, max(v[1] for v in pr.values()) <= 12, "all window pairs within 12")
    l1, l2 = law(S1, [0, 1, 4]), law(S2, [0, 1, 4])
    check(B, l1[("C", "C", "C")] != l2[("C", "C", "C")], "3-column marginal separates")
    # hence the per-read covariance of the indicators CC@(0,1) and CC@(1,4)
    # differs: the joint law of the pair-count vector depends on S beyond its
    # 2-column marginals
    return float(l1[("C", "C", "C")] - l2[("C", "C", "C")])


# ------------------------------------------------------------------ [J]
def blk_J():
    B = "J"
    L = 1000
    D = params(L, "W")[3]
    check(B, D == 87, "Delta_W(1000) = 87")
    d = round(D * 225 / 196)
    check(B, d == 100, "d = 100")
    theta = P0 * L + D          # 96.67 + 87
    kmax = math.floor(theta)
    n1, n2 = L - d, d
    # P[Bin(900, 29/300) + Bin(100, 871/900) <= kmax], exact integers
    A = [math.comb(n1, i) * 29 ** i * 271 ** (n1 - i) for i in range(n1 + 1)]
    Bq = [math.comb(n2, j) * 871 ** j * 29 ** (n2 - j) for j in range(n2 + 1)]
    pref = [0]
    for v in Bq:
        pref.append(pref[-1] + v)
    num = sum(A[i] * pref[min(n2, kmax - i) + 1] for i in range(min(n1, kmax) + 1))
    p = Fr(num, 300 ** n1 * 900 ** n2)
    claim = 0.493 if not MUT else 0.6
    check(B, abs(float(p) - claim) < 5e-4, "join probability %.5f" % float(p))
    return float(p)


# ------------------------------------------------------------------ [K]
def blk_K():
    B = "K"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "near-repeat-bootstrap-506.md")
    # Repair-time update (R-NB-11 merge): the map is merged, so every other link
    # resolves in docs/research; the note's own package sits next to this script.
    cands = [os.path.join(here, "repo", "docs", "research"), here]
    root = next((c for c in cands if os.path.exists(os.path.join(c, "sepgen-506.md"))), cands[0])
    text = open(note, encoding="utf-8").read()
    links = set(re.findall(r"\]\(([^)#:\s]+\.(?:md|py))(?:#[^)]*)?\)", text))
    own = ("near-repeat-bootstrap-506.md", "verify_506_near_repeat_bootstrap.py",
           "near-repeat-bootstrap-506-review.md", "verify_506_near_repeat_bootstrap_audit.py")
    gone = "sepgen-506.md" if MUT else None
    check(B, "sepgen-506.md" in links, "note links sepgen")
    for ln in sorted(links):
        if ln in own:
            ok = os.path.exists(os.path.join(here, ln))
        else:
            ok = ln != gone and os.path.exists(os.path.join(root, ln))
        check(B, ok, "link " + ln)
    return len(links)


def main():
    info = {}
    for k, f in (("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("E", blk_E), ("F", blk_F),
                 ("G", blk_G), ("H", blk_H), ("I", blk_I), ("J", blk_J), ("K", blk_K)):
        info[k] = f()
    names = "ABCDEFGHIJK"
    if MUT:
        caught = [k for k in names if k in BAD]
        print("mutations caught: %d/%d (%s)" % (len(caught), len(names), "".join(caught)))
        sys.exit(1 if len(caught) == len(names) else 3)
    if BAD:
        for k in sorted(BAD):
            print("FAIL [%s] %d: %s" % (k, len(BAD[k]), BAD[k][:3]))
        sys.exit(1)
    print("OK: %d checks passed (first L 3tau_N<=L %s; c_NS %.4g; p_cmp*L max %.3g, BRA first %s, cert first %s; "
          "ST cases %s; fibres %s; witnesses %s; TWIN clusters %s, TWIN0 %s/6; HOM 3-col diff %.3g; GZ %.4f; links %s)"
          % (N_CHECKS, info["B"], info["C"], info["D"][0], info["D"][1], info["D"][2], info["E"], info["F"],
             info["G"], info["H"][0], info["H"][1], info["I"], info["J"], info["K"]))


if __name__ == "__main__":
    main()
