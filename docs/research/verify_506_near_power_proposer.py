#!/usr/bin/env python3
"""Finite checks for near-power-proposer-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  A normal run prints
"OK: <n> checks passed (...)" and exits 0.  With --mutate every block is run
with a semantic mutation; the script prints how many blocks caught their
mutation and exits 1 when all of them did (2 if some block missed it).

Blocks
  [A] exact channel constants; the per-pattern expectation bounds of the
      hierarchical read partition (band) and of the symmetrised partition
      (h = L), by exact enumeration; frame invariance; the exponents.
  [B] band parameters: tau_N (TWIN's), m_P, the three block events, the
      amplification (exact rationals), the read constant c_NP.
  [C] h = L parameters: K(L), P0(L), the group bound, the guard/budget and
      c_NP0, the containments of the sepgen, TWIN0 and BRA classes.
  [D] Proposition ST-P (gap + transitivity => cosets) by brute force, and the
      non-transitive counterexample.
  [E] membership: (W1) gives a singleton own-length spectrum fibre (brute
      force), and (W1) is not implied by (W0) for p >= 3.
  [F] the deterministic refinement lemmas (all-parts and one-path).
  [G] the explicit members and the rows they lie outside.
  [H] simulations at the theorems' own thresholds.
  [I] Proposition HOM-4 (exact).
  [J] obstructions: P0 <= 8 always; coprime near shifts; growth of m.
  [K] relative links of the note, resolved in docs/research/ only.
"""

from __future__ import annotations

import math
import os
import random
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product

getcontext().prec = 50
CHECKS = 0
SIM = []
LETTERS = "ACGT"


class Fail(Exception):
    pass


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------- constants
P0C = F(29, 300)
LAM2 = F(196, 225)
Q1 = F(871, 900)
SIG2 = F(7859, 90000)
KEEP = F(19, 20)
FLIP = F(1, 60)
LN_BIT = F(6932, 10000)  # ln x < LN_BIT * bitlen(x) for every integer x >= 1
P_BAND = 16
P_MAX0 = 8
K_MAX0 = 512


def pi(w, x):
    return KEEP if w == x else FLIP


def bitlen(x):
    return int(x).bit_length()


def ceil_div(a, b):
    return -((-a) // b)


# ------------------------------------------------------------ band params
def tau_N(L):
    """TWIN's threshold (near-repeat-bootstrap note, Section 3), verbatim."""
    H = 2 * L
    mN = 51 * bitlen(4608 * L * L)
    MN = H * mN
    ell = ceil_div(7 * bitlen(192 * MN * MN), 10)
    D = 1
    while F(D * D) < 2 * ell * (SIG2 * L + F(D, 3)):
        D += 1
    return ceil_div(450 * D, 196), D, ell, mN


def g_band(P):
    return KEEP ** (P - 1) * F(171 - 5 * P, 600 * P)


def e_band(P):
    return F(3, 2) * g_band(P) ** 2


def K1_band(P=P_BAND):
    return math.ceil(LN_BIT / e_band(P))


def m_P(L, P=P_BAND):
    return K1_band(P) * bitlen(3072 * L * L)


# ------------------------------------------------------------- h = L params
def tau_0(L):
    a = Decimal(L) * (Decimal(4 * L + 4)).ln() / Decimal("0.4355")
    d1 = int(a.sqrt().to_integral_value(rounding="ROUND_CEILING"))
    b = (Decimal(8 * L)).ln() / Decimal("1.255")
    return d1 + int(b.to_integral_value(rounding="ROUND_CEILING"))


def b_of(L):
    return bitlen(L - 1)


def gam0(d):
    return KEEP ** (d - 1) * F(57 - d, 120)


def e0(d):
    return 2 * gam0(d) ** 2 / (d * d)


E0 = {d: e0(d) for d in range(1, 12)}


def K0(L, Kmax=K_MAX0):
    b = b_of(L)
    return min(Kmax, math.isqrt(10 ** 6 * L) // (32 * b))


def P0(L, Kmax=K_MAX0, Pmax=P_MAX0):
    b = b_of(L)
    m = K0(L, Kmax) * b
    best = 0
    for d in range(1, Pmax + 1):
        e = E0[d]
        # 2 m e_d >= 0.6932 * bitlen(16384 d^2 L^3)
        if 2 * m * e.numerator * 10000 >= 6932 * bitlen(16384 * d * d * L ** 3) * e.denominator:
            best = d
    return best


def thr0_int(L):
    """A_i test: 900 * Sc <= 87 L + 392 tau_0, i.e. Sc <= p0 L + lambda^2 tau_0 / 2."""
    return 87 * L + 392 * tau_0(L)


# --------------------------------------------------------------- word tools
def rot(w, r):
    r %= len(w)
    return w[r:] + w[:r]


def canon(w):
    return min(rot(w, r) for r in range(len(w)))


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def Dshift(S, g):
    h = len(S)
    return sum(1 for i in range(h) if S[i] != S[(i + g) % h])


def window_profile(S, L):
    """For every shift r in [1, h): (min_x, max_x) of Hamming(W_x, W_{x+r})."""
    h = len(S)
    out = {}
    for r in range(1, h):
        mm = [1 if S[i] != S[(i + r) % h] else 0 for i in range(h)]
        w = sum(mm[:L])
        lo = hi = w
        for x in range(1, h):
            w += mm[(x + L - 1) % h] - mm[x - 1]
            if w < lo:
                lo = w
            if w > hi:
                hi = w
        out[r] = (lo, hi)
    return out


def windows(S, k):
    SS = S + S
    return [SS[x:x + k] for x in range(len(S))]


def primitive(S):
    h = len(S)
    return all(rot(S, r) != S for r in range(1, h) if h % r == 0)


def mseq8():
    """Binary m-sequence of period 255 from x^8 + x^4 + x^3 + x^2 + 1."""
    s = [1, 0, 0, 0, 0, 0, 0, 0]
    while len(s) < 255:
        n = len(s) - 8
        s.append(s[n + 4] ^ s[n + 3] ^ s[n + 2] ^ s[n])
    return "".join("AC"[v] for v in s)


# ---------------------------------------------------- refinement (exact)
def refine_all(hap_weights, L, decide):
    """All-parts refinement.  hap_weights: list of (word, weight).
    decide(r, sig, c, b) -> bool (present).  Returns list of words or None."""
    parts = [([], list(range(len(hap_weights))), [None] * L)]
    for c in range(L):
        new = []
        for sig, K, word in parts:
            pres = [b for b in LETTERS if decide(len(sig), sig, c, b)]
            if not pres:
                return None
            if len(pres) == 1:
                word[c] = pres[0]
                new.append((sig, K, word))
            else:
                for b in pres:
                    w2 = list(word)
                    w2[c] = b
                    new.append((sig + [(c, b)], [k for k in K if hap_weights[k][0][c] == b], w2))
        parts = new
    return ["".join(w) for _, _, w in parts], max(len(s) for s, _, _ in parts)


def oracle_present(haps, sig, c, b):
    return any(all(h[ci] == a for ci, a in sig) and h[c] == b for h in haps)


# ================================================================ block A
def block_A(mut):
    # p0: two independent noisy copies of one letter mismatch
    p0 = 1 - (KEEP ** 2 + 3 * FLIP ** 2)
    ok(p0 == P0C, "p0")
    q1 = 1 - (2 * KEEP * FLIP + 2 * FLIP * FLIP)
    ok(q1 == Q1 and Q1 == P0C + LAM2, "q1")
    ok(SIG2 == P0C * (1 - P0C) and Q1 * (1 - Q1) < SIG2, "sigma2")
    # product formula for pattern indicators (independent columns), |J| <= 3
    for J in range(1, 4):
        for true in product(LETTERS, repeat=J):
            for pat in product(LETTERS, repeat=J):
                tot = F(0)
                for y in product(LETTERS, repeat=J):
                    pr = F(1)
                    for yy, tt in zip(y, true):
                        pr *= pi(yy, tt)
                    if y == pat:
                        tot += pr
                pr2 = F(1)
                for a, t in zip(pat, true):
                    pr2 *= pi(a, t)
                ok(tot == pr2, "pattern product formula")
    rng = random.Random(5061)
    P = P_BAND
    kfac = F(3, 5) if not mut else F(4, 5)
    # band statistic: E Gamma = sum_k N_k prod pi; present/absent bounds
    for trial in range(400):
        p = rng.randint(1, 6)
        Lw = 7
        haps = set()
        while len(haps) < p:
            haps.add("".join(rng.choice("AC" if rng.random() < .5 else LETTERS) for _ in range(Lw)))
        haps = sorted(haps)
        mu = F(rng.randint(40, 400))
        Nk = [mu * F(rng.randint(75, 125), 100) for _ in haps]
        N = sum(Nk)
        # random signature consistent with a nonempty subset
        r = rng.randint(0, min(p - 1, 3))
        cols = rng.sample(range(Lw), r + 1)
        sigc, c = cols[:-1], cols[-1]
        base = rng.choice(haps)
        sig = [(cc, base[cc] if rng.random() < .8 else rng.choice(LETTERS)) for cc in sigc]
        for b in LETTERS:
            E = F(0)
            for hh, nk in zip(haps, Nk):
                pr = F(1)
                for cc, a in sig:
                    pr *= pi(a, hh[cc])
                pr *= pi(b, hh[c])
                E += nk * pr
            present = oracle_present(haps, sig, c, b)
            if present:
                ok(E >= N * KEEP ** r * kfac * KEEP / P * 1, "band present bound")
                ok(E >= N * KEEP ** r * F(57, 100 * P), "band present bound (57/(100P))")
            else:
                ok(E <= N * KEEP ** r * FLIP, "band absent bound")
    # min share: N_k >= 3 mu/4, N <= p 5mu/4 => N_k >= 3N/(5p)
    ok(F(3, 4) / (F(5, 4)) == F(3, 5), "share ratio")
    # h = L symmetrised statistic: exact E V per read, present/absent
    for trial in range(300):
        d = rng.choice([1, 2, 3, 4, 6])
        s = rng.randint(2, 4)
        Lw = d * s
        while True:
            R = "".join(rng.choice("ACG") for _ in range(Lw))
            if primitive(R):
                break
        G = [k * s for k in range(d)]
        r = rng.randint(0, d - 1)
        cols = rng.sample(range(Lw), min(Lw, r + 1))
        sigc, c = cols[:-1], cols[-1]
        g0 = rng.choice(G)
        sig = [(cc, R[(cc + g0) % Lw] if rng.random() < .8 else rng.choice(LETTERS)) for cc in sigc]
        r = len(sig)
        haps = [rot(R, g) for g in G]
        for b in LETTERS:
            E = F(0)
            for hh in haps:
                pr = F(1)
                for cc, a in sig:
                    pr *= pi(a, hh[cc])
                pr *= pi(b, hh[c])
                E += pr
            if oracle_present(haps, sig, c, b):
                ok(E >= KEEP ** (r + 1), "h=L present bound")
            else:
                ok(E <= d * KEEP ** r * FLIP, "h=L absent bound")
            # midpoint and half-gap identities
            thr = KEEP ** r * (KEEP + d * FLIP) / 2
            gap = KEEP ** r * (KEEP - d * FLIP) / 2
            ok(thr == KEEP ** r * F(57 + d, 120) and gap == KEEP ** r * F(57 - d, 120), "thresholds")
    # frame invariance of the symmetrised multiset
    for trial in range(200):
        d = rng.choice([2, 3, 4])
        s = rng.randint(2, 5)
        Lw = d * s
        z = "".join(rng.choice(LETTERS) for _ in range(Lw))
        G = [k * s for k in range(d)]
        f = rng.choice(G) if not mut else rng.choice(G) + 1
        A = sorted(rot(z, g) for g in G)
        B = sorted(rot(rot(z, f), g) for g in G)
        ok(A == B, "frame invariance of the virtual reads")
    # exponents
    ok(all(E0[d + 1] < E0[d] for d in range(1, 10)), "e_d decreasing")
    ok(float(E0[2]) > 0.0947 and float(E0[6]) > 0.006 and float(E0[8]) > 0.00254, "e_d values")
    eP = e_band(P_BAND)
    ok(171 - 5 * P_BAND > 0 and 5 * 34 < 171 < 5 * 35, "P < 34.2")
    ok(K1_band() == 23962, "K1 = 23962")
    ok(K1_band() * eP >= LN_BIT, "K1 e_P >= 0.6932")
    ok(F(6931471805599453, 10 ** 16) < LN_BIT, "ln 2 < 0.6932")
    for x in [1, 2, 3, 7, 1000, 3072 * 456 ** 2, 10 ** 30]:
        ok(math.log(x) < float(LN_BIT) * bitlen(x), "ln x < 0.6932 bitlen x")


# ================================================================ block B
def block_B(mut):
    table = {400: 145, 1000: 214, 2000: 297, 10 ** 4: 657, 10 ** 6: 6959}
    for L, t in table.items():
        ok(tau_N(L)[0] == t, "tau_N table %d" % L)
    # first L with 3 tau_N <= L
    first = next(L for L in range(2, 2000) if 3 * tau_N(L)[0] <= L)
    ok(first == 456, "first L with 3 tau_N <= L is 456")
    # TWIN margins: lambda^2 tau_N / 2 >= Delta_N
    for L in [456, 1000, 5000, 10 ** 5]:
        t, D, ell, mN = tau_N(L)
        ok(LAM2 * t / 2 >= D, "margin")
        MN = 2 * L * mN
        ok(math.exp(-ell) <= 1 / (192 * MN * MN), "e^-ell <= 1/(192 M_N^2)")
    # m_P <= m_N^2 / 2  (E1 with read-seed pairs), every L >= 8
    K1 = K1_band() - (20000 if mut else 0)
    for L in list(range(8, 5000)) + [10 ** k for k in range(4, 16)]:
        mP = K1 * bitlen(3072 * L * L)
        mN = 51 * bitlen(4608 * L * L)
        ok(2 * mP <= mN * mN, "m_P <= m_N^2/2 at %d" % L)
    # E3: 8 L^2 exp(-e_P m_P) <= 1/384  <=  e_P m_P >= 0.6932 bitlen(3072 L^2) > ln(3072 L^2),
    # in exact rationals for 456 <= L <= 20000 and on a grid to 1e18
    eP = e_band(P_BAND)
    for L in list(range(456, 20001)) + [10 ** k for k in range(5, 19)] + [2 ** k + 1 for k in range(15, 60)]:
        bl = bitlen(3072 * L * L)
        ok(eP * (K1 * bl) >= LN_BIT * bl, "E3 union at %d (exact)" % L)
    ok(LN_BIT > F(6931471805599453, 10 ** 16), "0.6932 > ln 2")
    # R-NP-1: the word CAGATTTTCATATTAT (h = 16, L = 15) meets (W1), (G), (T), (P); (L) removes it
    Sw, Lw = "CAGATTTTCATATTAT", 15
    hw = len(Sw)
    Ww = windows(Sw, Lw)
    ok(len(set(windows(Sw, Lw - 1))) == hw, "(W1) at L = 15")
    tw = tau_N(Lw)[0]
    ok(all(ham(Ww[x], Ww[y]) < 2 * tw for x in range(hw) for y in range(hw)), "(G), (T) vacuous at L = 15")
    ok(hw - 1 <= P_BAND - 1, "(P) at L = 15")
    ok(Lw < 456, "(L) excludes the L = 15 word")
    # E2: 4L exp(-m_P/48) <= 1/384
    for L in [456, 10 ** 6, 10 ** 15]:
        ok(m_P(L) / 48 >= math.log(1536 * L), "E2")
    # block failure 3/384 = 1/128 and amplification, exact rationals
    pb = F(3, 384)
    ok(pb == F(1, 128), "block failure")
    for u in range(3, 161):
        g = ceil_div(u, 2)
        tail = sum(math.comb(g, j) * pb ** j * (1 - pb) ** (g - j) for j in range(ceil_div(g, 2), g + 1))
        ok(tail <= F(1, 2 ** u), "amplification u=%d" % u)
        ok(F(g) <= F(2 * u, 3), "ceil(u/2) <= 2u/3")
    # read constant: c >= (8/3) m_P / (c_B L), c_B = 1/52500; max over L >= 456
    worst = F(0)
    argw = None
    for L in range(456, 200001):
        v = F(8, 3) * 52500 * m_P(L) / L
        if v > worst:
            worst, argw = v, L
    ok(argw == 456, "argmax at L = 456")
    ok(F(22, 100) * 10 ** 9 < worst < F(23, 100) * 10 ** 9 if not mut else worst < 10 ** 8, "c_NP max 2.207e8")
    # envelope beyond 2e5: m_P <= K1 (log2(3072 L^2) + 1), and (2 log2 L + 12.6)/L decreases
    for L in [200001, 10 ** 6, 10 ** 9]:
        env = F(8, 3) * 52500 * K1_band() * (2 * math.log2(L) + math.log2(3072) + 1) / L
        ok(env < F(23, 100) * 10 ** 9, "envelope")


# ================================================================ block C
def block_C(mut):
    # P0 table and thresholds
    expect = {31: 2, 200: 3, 1000: 4, 1020: 4, 4000: 5, 20000: 6, 50000: 7, 10 ** 8: 8}
    for L, d in expect.items():
        ok(P0(L) == d, "P0(%d) = %d" % (L, d))
    # P0 >= 2 on [31, 3e5], P0 >= 6 on [20000, 3e5]
    lo = 31 if not mut else 30
    for L in range(lo, 300001):
        p = P0(L)
        ok(p >= 2, "P0 >= 2 at %d" % L)
        if L >= 12746:
            ok(p >= 6, "P0 >= 6 at %d" % L)
        if L >= 36668:
            ok(p >= 7, "P0 >= 7 at %d" % L)
    # first L from which P0 >= 3, 4, 5 stays (on the checked range)
    firsts = {}
    for d in (3, 4, 5, 6, 7):
        L = 300000
        while L > 31 and P0(L - 1) >= d:
            L -= 1
        firsts[d] = L
    ok(firsts == {3: 145, 4: 886, 5: 3775, 6: 12746, 7: 36668}, "P0 thresholds %s" % firsts)
    # analytic regime L >= 3e5: K = 512 and conditions for d = 7, and d = 8 from b >= 28
    for b in range(19, 200):
        ok(268.44 * b * b <= 2 ** (b - 1) or b < 20, "K=512 regime")
        ok(1024 * b * float(E0[7]) >= 0.6932 * (3 * b + 21), "d=7 analytic b=%d" % b)
        if b >= 28:
            ok(1024 * b * float(E0[8]) >= 0.6932 * (3 * b + 21), "d=8 analytic")
    ok(all(K0(L) == 512 for L in [300000, 10 ** 6, 10 ** 9]), "K = 512")
    # group failure: alignment term and statistics term, at sample L
    for L in [31, 64, 1000, 1020, 22666, 10 ** 6]:
        b = b_of(L)
        K = K0(L)
        m = K * b
        ok((32 * K * b) ** 2 <= 10 ** 6 * L, "alignment budget")
        ok((m - 1) / (1000 * L) <= 1 / (32 * math.sqrt(L)), "alignment term")
        d = P0(L)
        ok(4 * L * d * math.exp(-m * float(E0[d])) <= 1 / (32 * math.sqrt(L)), "stat term")
    # amplification as sepgen: p <= 1/(16 sqrt L), L > 2^(b-1), g = ceil(4u/b)
    for b in range(5, 61):
        p = 1 / (16 * math.sqrt(2 ** (b - 1)))
        for u in range(3, 201):
            g = ceil_div(4 * u, b)
            ok(g * math.log2(1 / (2 * math.sqrt(p))) >= u, "amplification")
    # budget: m g <= 2048 (u + ln L)
    cap = 2048 if not mut else 1024
    for L in list(range(31, 3000)) + [10 ** k for k in range(4, 13)]:
        b = b_of(L)
        m = K0(L) * b
        lnL = math.log(L)
        for u in (3, 4, 5, 7, 10, 20, 50, 100, 400):
            g = ceil_div(4 * u, b)
            ok(m * g <= cap * (u + lnL), "budget L=%d u=%d" % (L, u))
    ok(F(205, 100) * 10 ** 11 * F(1, 10 ** 8) >= 2048, "c_NP0 = 2.05e11")
    # BRA constants: A_Q >= 34, a_Q increasing in Q, 5 a_Q >= tau_0 at L >= 22666 (grid + analytic)
    A = {}
    for Q in range(1, 7):
        RQ = 2 ** (Q * Q)
        CQ = 8 * Q * Q * RQ * RQ * (Q + 10 + math.ceil(math.log2(128 * Q * Q * 4 ** (Q * Q))))
        A[Q] = 16 + math.ceil(math.log2(CQ + 1))
    ok(A[2] == 34 and all(A[Q + 1] > A[Q] for Q in range(1, 6)), "A_Q")
    # a_Q = ceil(sqrt(A_Q L ceil(log2 L))) with exact ceilings; tau_0 bounded above rigorously
    def ceil_sqrt(x):
        return math.isqrt(x - 1) + 1
    up = Decimal(1) + Decimal(10) ** -40

    def tau_0_upper(L):
        a = (Decimal(L) * (Decimal(4 * L + 4)).ln() / Decimal("0.4355")).sqrt() * up
        b = (Decimal(8 * L)).ln() / Decimal("1.255") * up
        return int(a.to_integral_value(rounding="ROUND_CEILING")) + int(b.to_integral_value(rounding="ROUND_CEILING"))
    ok(all(ceil_sqrt(x * x) == x and ceil_sqrt(x * x + 1) == x + 1 for x in range(1, 2000)), "exact ceil sqrt")
    def tau_0_upper_float(L):
        # float evaluation inflated by 1e-9 relative: above the exact value (float error < 1e-14)
        a = math.sqrt(L * math.log(4 * L + 4) / 0.4355) * (1 + 1e-9)
        b = math.log(8 * L) / 1.255 * (1 + 1e-9)
        return math.ceil(a) + math.ceil(b)
    for L in range(22666, 300001):
        a2 = ceil_sqrt(A[2] * L * b_of(L))
        ok(5 * a2 >= tau_0_upper_float(L), "5 a_2 >= tau_0 at %d" % L)
    for L in list(range(22666, 300001, 997)) + [10 ** k for k in range(6, 16)] + [3 * 10 ** k + 7 for k in range(5, 15)]:
        a2 = ceil_sqrt(A[2] * L * b_of(L))
        ok(b_of(L) == math.ceil(math.log2(L)) or L > 10 ** 12, "ceil(log2 L)")
        ok(tau_0(L) <= tau_0_upper(L) and tau_0_upper(L) <= tau_0_upper_float(L), "upper bounds on tau_0")
        ok(5 * a2 >= tau_0_upper(L), "5 a_2 >= tau_0 at %d (Decimal)" % L)
    for L in [22666, 30000, 77814, 10 ** 5, 10 ** 6, 10 ** 9]:
        ok(tau_0(L) <= tau_0_upper(L), "upper bound on tau_0")
        # analytic: tau_0 <= 2 sqrt(L ln L) < 35 sqrt(L ln L) <= 5 sqrt(34 L log2 L)
        ok(tau_0(L) <= 2 * math.sqrt(L * math.log(L)), "tau_0 <= 2 sqrt(L ln L)")
    # family count (R-NP-2): map 35 + TWIN, TWIN0 + MR_0..2, ONEDEF0 = 41; + NPOW, NPOW0 - TWIN, sepgen, TWIN0
    k_before = 35 + 2 + 4
    k_after = k_before + 2 - 3
    ok(k_before == 41 and k_after == 40 and k_after <= 128, "family count 40")
    ok(k_after - 5 == 35, "retiring the five BRA generators too would give 35")
    # containments: TWIN0 class needs P0 >= 2 at every even L >= 32 (checked above);
    # BRA(Q) needs P0 >= Q wherever BRA(Q) is nonempty (L >= 22666): P0 >= 6 above.
    ok(P0(22666) >= 6, "BRA containment")


# ================================================================ block D
def near_shifts(S, L, kappa):
    h = len(S)
    W = windows(S, L)
    return {s for s in range(1, h) if min(ham(W[x], W[(x + s) % h]) for x in range(h)) < kappa}


def block_D(mut):
    cases = 0
    cases3 = 0
    for alpha, hmax in (("AC", 10), ("ACG", 7)):
        for h in range(3, hmax + 1):
            seen = set()
            for t in product(alpha, repeat=h):
                S = "".join(t)
                c = canon(S)
                if c in seen:
                    continue
                seen.add(c)
                for L in range(h // 2 + 1, h):
                    W = windows(S, L)
                    dist = [[ham(W[x], W[y]) for y in range(h)] for x in range(h)]
                    vals = sorted({dist[x][y] for x in range(h) for y in range(h) if x != y})
                    for kappa in range(1, L + 1):
                        # gap of width 1 at [kappa, kappa+1)
                        if kappa in vals:
                            continue
                        near = [[x != y and dist[x][y] < kappa for y in range(h)] for x in range(h)]
                        trans = all(not (near[x][y] and near[y][z]) or x == z or near[x][z]
                                    for x in range(h) for y in range(h) for z in range(h))
                        if not trans and not mut:
                            continue
                        N = {s for s in range(1, h) if near[0][s]}
                        # each shift near everywhere or nowhere (Lemma C + gap)
                        for s in range(1, h):
                            col = [near[x][(x + s) % h] for x in range(h)]
                            ok(all(col) or not any(col), "near everywhere or nowhere")
                        grp = N | {0}
                        ok(all(((a + b) % h) in grp for a in grp for b in grp), "subgroup")
                        q = min(grp - {0}) if len(grp) > 1 else h
                        ok(h % q == 0 and grp == set(range(0, h, q)), "coset structure")
                        # ST-P(3): p >= 2 and distinct windows => near p-th power, D(S, k q) <= 2(kappa - 1)
                        if q < h and len(set(W)) == h:
                            ok(rot(S, q) != S, "not a p-th power")
                            ok(all(Dshift(S, k * q) <= 2 * (kappa - 1) for k in range(1, h // q)), "ST-P(3)")
                            cases3 += 1
                        cases += 1
    ok(cases > 3000, "case count %d" % cases)
    ok(cases3 > 0, "ST-P(3) case count %d" % cases3)
    # non-transitive counterexample (audit R-NB-2): AAACCAACCC, L = 9, kappa = 5
    S = "AAACCAACCC"
    N = near_shifts(S, 9, 5)
    ok(N == {1, 4, 5, 6, 9}, "near shifts of the counterexample")
    ok((1 + 1) not in N, "not a subgroup")
    W = windows(S, 9)
    vals = {ham(W[x], W[y]) for x in range(10) for y in range(10) if x != y}
    ok(5 not in vals and 6 not in vals, "gap [5,7)")


# ================================================================ block E
def fibre(S, L, alpha):
    h = len(S)
    spec = sorted(windows(S, L))
    out = set()
    for t in product(alpha, repeat=h):
        T = "".join(t)
        if sorted(windows(T, L)) == spec:
            out.add(canon(T))
    return out


def block_E(mut):
    cnt = 0
    for h in range(4, 13):
        seen = set()
        for t in product("AC", repeat=h):
            S = "".join(t)
            c = canon(S)
            if c in seen:
                continue
            seen.add(c)
            for L in range(h // 2 + 1, h):
                if L < 2:
                    continue
                w1 = len(set(windows(S, L - 1))) == h
                if not w1 and not mut:
                    continue
                if h > 10 and (int(c.replace("A", "0").replace("C", "1"), 2) % 7):
                    continue  # subsample the largest lengths
                ok(primitive(S), "W1 => primitive")
                ok(fibre(S, L, "AC") == {c}, "W1 => singleton fibre (%s, L=%d)" % (S, L))
                cnt += 1
    ok(cnt > 300, "fibre cases %d" % cnt)
    # (W0) does not imply (W1) for a near cube with one private defect, L <= 2h/3
    s, p = 6, 3
    U = "ACCAGT"
    V = list(U)
    V[2] = "G"
    S = U + U + "".join(V)
    h = len(S)
    L = 12  # h/2 < L = 2h/3
    ok(h // 2 < L < h, "band")
    ok(len(set(windows(S, L))) == h, "W0 holds")
    ok(len(set(windows(S, L - 1))) < h, "W1 fails")


# ================================================================ block F
def block_F(mut):
    rng = random.Random(5062)
    for trial in range(300):
        p = rng.randint(1, 8)
        Lw = rng.randint(5, 14)
        haps = set()
        base = "".join(rng.choice(LETTERS) for _ in range(Lw))
        while len(haps) < p:
            w = list(base)
            for _ in range(rng.randint(1, 3)):
                w[rng.randrange(Lw)] = rng.choice(LETTERS)
            haps.add("".join(w))
        haps = sorted(haps)
        dec = (lambda r, sig, c, b: oracle_present(haps, sig, c, b))
        if mut:
            dec = (lambda r, sig, c, b: oracle_present(haps, sig, c, b) and not (c == 0 and b == haps[-1][0] and len(haps) > 1 and haps[0][0] != haps[-1][0]))
        res = refine_all([(h, 1) for h in haps], Lw, dec)
        ok(res is not None, "refinement ran")
        words, depth = res
        ok(sorted(words) == haps, "all-parts refinement recovers every haplotype")
        ok(len(words) <= p and depth <= p - 1, "parts and depth bounds")
    # one-path refinement on rotations (h = L)
    for trial in range(300):
        d = rng.choice([1, 2, 3, 4, 5, 6])
        s = rng.randint(2, 4)
        Lw = d * s
        while True:
            R = "".join(rng.choice("ACG") for _ in range(Lw))
            if primitive(R):
                break
        haps = [rot(R, k * s) for k in range(d)]
        sig, X = [], []
        for c in range(Lw):
            pres = [b for b in LETTERS if oracle_present(haps, sig, c, b)]
            b = pres[0]
            X.append(b)
            if len(pres) > 1:
                sig.append((c, b))
        X = "".join(X)
        ok(X in haps, "one-path output is a rotation")
        ok(len(sig) <= d - 1, "one-path depth <= d-1")
        ok(canon(X) == canon(R), "canon")


# ================================================================ block G
def near_power(s, p, defs, seed):
    rng = random.Random(seed)
    U = [rng.choice(LETTERS) for _ in range(s)]
    S = []
    for k in range(p):
        V = list(U)
        for kk, j in defs:
            if kk == k:
                V[j] = rng.choice([c for c in LETTERS if c != V[j]])
        S += V
    return "".join(S)


BAND_MEMBERS = [
    (1000, 1500, 3, [(1, 37), (1, 250), (2, 120), (2, 401), (0, 300)], 506),
    (1000, 1600, 4, [(1, 37), (2, 150), (3, 260), (0, 333), (2, 70)], 506),
    (1000, 1500, 5, [(1, 37), (2, 150), (3, 260), (4, 111), (0, 201), (4, 20)], 506),
]
BAND_EXPECT = {3: (6, 8, 700), 4: (5, 7, 679), 5: (6, 10, 665)}


def h_eq_L_member(defs=((1, 40, "G"), (2, 100, "G"), (3, 170, "T"), (3, 210, "G"))):
    U = mseq8()
    copies = [list(U) for _ in range(4)]
    for k, j, ch in defs:
        copies[k][j] = ch
    return "".join("".join(c) for c in copies), U, copies


def W_anchor(S, a_pos):
    W9 = windows(S, 9)
    a = W9[a_pos]
    return sum(F(1, 60 ** ham(w, a)) for j, w in enumerate(W9) if w != a)


def block_G(mut):
    L = 1000
    tN = tau_N(L)[0]
    for (L, h, p, defs, seed) in BAND_MEMBERS:
        S = near_power(h // p, p, defs, seed)
        s = h // p
        prof = window_profile(S, L)
        intra = [prof[r] for r in prof if r % s == 0]
        inter = [prof[r] for r in prof if r % s != 0]
        lo_in, hi_in = min(v[0] for v in intra), max(v[1] for v in intra)
        lo_out = min(v[0] for v in inter)
        exp = BAND_EXPECT[p]
        ok((lo_in, hi_in, lo_out) == exp, "member profile p=%d %s" % (p, (lo_in, hi_in, lo_out)))
        bound = 2 * tN if not mut else lo_in
        ok(hi_in < bound and lo_out >= 3 * tN, "class distances")
        ok(len(set(windows(S, L - 1))) == h, "(W1)")
        ok(p <= P_BAND and s * p == h and L < h < 2 * L, "shape")
        # outside merged rows: dmin < tau_W(1000) = 200; h >= 4L/3; 5h >= 6L; not a^{h-1}c; >= 2 partners
        ok(lo_in < 200, "outside WSEP/W_R1/W_band/H_gamma3")
        ok(3 * h >= 4 * L and 5 * h >= 6 * L, "outside marker band and R1 rows")
        ok(len(set(S)) >= 3, "not a^{h-1}c")
        ok(p >= 3, "two near partners: outside H_NS")
    # h = L member
    S, U, copies = h_eq_L_member()
    L = len(S)
    ok(L == 1020 and P0(L) == 4, "h=L member size and P0")
    ok(all(Dshift(U, t) == 128 for t in range(1, 255)), "m-sequence autocorrelation")
    t0 = tau_0(L)
    ok(t0 == 148, "tau_0(1020)")
    Ds = [Dshift(S, g) for g in range(L)]
    ok(all(Ds[g] >= t0 for g in range(1, L) if g % 255), "D(S,g) >= tau_0 off G")
    ok(min(Ds[g] for g in range(1, L) if g % 255) >= 512 - 2 * 4, "analytic bound 4*128 - 2f")
    ok(Ds[255] < t0 and Ds[510] < t0 and Ds[765] < t0 and Ds[255] > 0, "near shifts in G")
    ok(primitive(S), "primitive")
    # outside rows at h = L
    ok(min(Ds[1:]) < t0, "outside sepgen")
    ok(Ds[255] < t0, "outside NS0 (255 not in {0, 510})")
    ok(L < 22666, "BRA classes empty below 22666 (imported)")
    W9 = windows(S, 9)
    cnt9 = {}
    for w in W9:
        cnt9[w] = cnt9.get(w, 0) + 1
    uniq = [j for j, w in enumerate(W9) if cnt9[w] == 1]
    ok(len(uniq) > 0, "unique 9-mers exist")
    thr = F(1, 20) if not mut else F(1, 10)
    ok(all(W_anchor(S, j) > thr for j in uniq), "outside A_dag: every unique 9-mer has W > 1/20")
    # R1mult fails: some 8-mer vertex with non-loop out-multiplicity >= 2
    outm = {}
    for w in W9:
        if w[:8] != w[1:]:
            outm[w[:8]] = outm.get(w[:8], 0) + 1
    ok(max(outm.values()) >= 2, "R1 / R1mult fail")
    ok(len(set(windows(S, 15))) < L, "k* >= 16: 15-windows not distinct")
    # E_16 and 9-mer rigidity fail: permuted copies have equal 16-mer spectrum, not a rotation
    S2 = "".join("".join(copies[i]) for i in (0, 2, 1, 3))
    ok(sorted(windows(S2, 16)) == sorted(windows(S, 16)), "equal 16-mer spectra")
    ok(sorted(windows(S2, 9)) == sorted(windows(S, 9)), "equal 9-mer spectra")
    ok(canon(S2) != canon(S), "permuted copies not a rotation")
    # folding row: no period q <= sqrt(L/ln L) = 12 with one defect
    ok(all(Dshift(S, q) > 2 for q in range(1, 13)), "outside folding")
    ok(L < 2000, "outside NP1-home (L >= 2000)")
    runs = sum(1 for i in range(L) if S[i] != S[i - 1])
    ok(runs > 8, "not a four-block word: outside H_ACAG^bal")
    # contrast: a near cube at h = L = 765 with the same kind of private defects lies in A_dag
    U3 = mseq8()
    cps = [list(U3) for _ in range(3)]
    cps[1][40] = "G"
    cps[2][100] = "G"
    S3 = "".join("".join(c) for c in cps)
    W9 = windows(S3, 9)
    cnt9 = {}
    for w in W9:
        cnt9[w] = cnt9.get(w, 0) + 1
    ws = [W_anchor(S3, j) for j, w in enumerate(W9) if cnt9[w] == 1]
    ok(min(ws) <= F(1, 20) and min(ws) > F(2, 60), "near cube with private defects is in A_dag")


# ================================================================ block H
def noisy(word, rng):
    w = list(word)
    n = len(w)
    i = -1
    # errors at rate 1/20, each to a uniform other letter
    while True:
        i += 1 + int(math.log(1.0 - rng.random()) / math.log(19 / 20))
        if i >= n:
            break
        w[i] = rng.choice([c for c in LETTERS if c != w[i]])
    return "".join(w)


ENC = {"A": 0, "C": 1, "G": 2, "T": 3}


def pack(w):
    v = 0
    for ch in reversed(w):
        v = (v << 2) | ENC[ch]
    return v


def pham(a, b, mask01):
    x = a ^ b
    return ((x | (x >> 1)) & mask01).bit_count()


def band_refine(reads, L, P):
    """Hierarchical read partition with the band thresholds; returns words or None."""
    N = len(reads)
    parts = [(0, list(range(N)), [None] * L)]
    for c in range(L):
        new = []
        for r, lst, word in parts:
            cnt = {b: 0 for b in LETTERS}
            for i in lst:
                cnt[reads[i][c]] += 1
            lhs_fac = 600 * P * 20 ** r
            rhs = N * 19 ** r * (171 + 5 * P)
            pres = [b for b in LETTERS if lhs_fac * cnt[b] > rhs]
            if not pres:
                return None
            if len(pres) == 1:
                word[c] = pres[0]
                new.append((r, lst, word))
            else:
                for b in pres:
                    w2 = list(word)
                    w2[c] = b
                    new.append((r + 1, [i for i in lst if reads[i][c] == b], w2))
        parts = new
        if len(parts) > P:
            return None
    return ["".join(w) for _, _, w in parts]


def npow0_group(reads, L, Kmax=K_MAX0, starts=None, frames=None):
    """One group of NPOW0: alignment, A_i, G', one-path symmetrised refinement.
    If starts is given (simulation only), the true frames are appended to frames."""
    d0 = P0(L)
    T = thr0_int(L)
    mask = (1 << (2 * L)) - 1
    mask01 = int("01" * L, 2)
    anchor = reads[0]
    A = pack(anchor)
    aligned = [anchor]
    gens = []
    for y in reads[1:]:
        Y = pack(y)
        sc = []
        for r in range(L):
            # rot_r y = y[r:] + y[:r]; packed little-endian: shift right by 2r
            Z = ((Y >> (2 * r)) | (Y << (2 * (L - r)))) & mask
            sc.append(pham(Z, A, mask01))
        best = min(range(L), key=lambda r: (sc[r], r))
        Ai = [g for g in range(L) if 900 * sc[(best + g) % L] <= T]
        if len(Ai) > d0:
            return None, "A_i too large"
        gens += Ai
        if starts is not None:
            rstar = (starts[0] - starts[len(aligned)]) % L
            frames.append((best - rstar) % L)
        aligned.append(rot(y, best))
    gam = L
    for g in gens:
        gam = math.gcd(gam, g)
    d = L // gam
    if d > d0:
        return None, "G' too large"
    G = [k * gam for k in range(d)]
    m = len(reads)
    virt = [(i, g) for i in range(m) for g in G]
    r = 0
    X = []
    for c in range(L):
        cnt = {b: 0 for b in LETTERS}
        for i, g in virt:
            cnt[aligned[i][(c + g) % L]] += 1
        pres = [b for b in LETTERS if 120 * 20 ** r * cnt[b] > m * 19 ** r * (57 + d)]
        if not pres:
            return None, "no letter"
        b = pres[0]
        X.append(b)
        if len(pres) > 1:
            virt = [(i, g) for i, g in virt if aligned[i][(c + g) % L] == b]
            r += 1
            if r >= d:
                return None, "depth cap"
    return canon("".join(X)), d


def block_H(mut):
    rng = random.Random(5063)
    # (1) band leader pass at theta_N on the p = 3 member, 5 reads per window
    L, h, p, defs, seed = BAND_MEMBERS[0]
    S = near_power(h // p, p, defs, seed)
    s = h // p
    tN = tau_N(L)[0]
    rhs = 87 * L + 1960 * tN if not mut else 87 * L + 1960 * 3 * tN
    mask01 = int("01" * L, 2)
    SS = S + S
    starts = [x for x in range(h) for _ in range(5)]
    rng.shuffle(starts)
    seeds, labels = [], []
    for x in starts:
        R = pack(noisy(SS[x:x + L], rng))
        best = None
        for j, (sv, _) in enumerate(seeds):
            dd = pham(R, sv, mask01)
            if 900 * dd <= rhs and (best is None or dd < best[0]):
                best = (dd, j)
        if best is None:
            seeds.append((R, x % s))
            labels.append((x % s, len(seeds) - 1))
        else:
            labels.append((x % s, best[1]))
    cls = {}
    for c, j in labels:
        cls.setdefault(j, set()).add(c)
    ok(len(seeds) == s and all(len(v) == 1 for v in cls.values()), "leader pass = classes (%d seeds)" % len(seeds))
    SIM.append("band leader pass L=1000 h=1500 p=3: %d reads, %d clusters = %d classes" % (len(starts), len(seeds), s))
    # (2) band refinement at P = 16 thresholds on two classes (p = 3 and p = 5)
    for idx, per in ((0, 2000), (2, 2000)):
        L, h, p, defs, seed = BAND_MEMBERS[idx]
        S = near_power(h // p, p, defs, seed)
        s = h // p
        SS = S + S
        x0 = rng.randrange(s)
        wins = [SS[(x0 + k * s) % h:(x0 + k * s) % h + L] for k in range(p)]
        reads = []
        for w in wins:
            nk = int(per * rng.uniform(0.8, 1.2))
            reads += [noisy(w, rng) for _ in range(nk)]
        rng.shuffle(reads)
        P = P_BAND if not mut else 40
        out = band_refine(reads, L, P)
        ok(out is not None and sorted(out) == sorted(wins), "band refinement recovers the %d windows" % p)
        SIM.append("band refinement P=16, p=%d, N=%d: all %d windows exact" % (p, len(reads), p))
    # (3) NPOW0, full group at L = 1020 on the p = 4 member, m = K(L) b reads
    S, U, copies = h_eq_L_member()
    L = len(S)
    m = K0(L) * b_of(L)
    ok(m == 990, "m(1020) = 990")
    S1d = h_eq_L_member(((1, 40, "G"),))[0]
    ok(primitive(S1d) and Dshift(S1d, 255) == 2 and all(Dshift(S1d, g) >= tau_0(L) for g in range(1, L) if g % 255), "one-defect word in H_NP0")
    for grp, Sw in enumerate([S, S1d] if not mut else [S]):
        S = Sw
        st = [rng.randrange(L) for _ in range(m)]
        reads = [noisy(rot(S, x), rng) for x in st]
        if mut:
            reads, st = reads[: m // 8], st[: m // 8]
        frames = []
        res, d = npow0_group(reads, L, starts=st, frames=frames)
        ok(res == canon(S), "NPOW0 group returns canon(S) (d=%s)" % d)
        nz = sum(1 for f in frames if f)
        ok(d == 4 and set(frames) <= {0, 255, 510, 765} and nz >= 10,
           "frames lie in G and are used (%d of %d nonzero)" % (nz, len(frames)))
        SIM.append("NPOW0 L=1020 m=%d, D(S,255)=%d: d=%d, %d/%d reads in a nonzero frame" % (m, Dshift(S, 255), d, nz, len(frames)))


# ================================================================ block I
def block_I(mut):
    U = mseq8()
    s = 255
    L = 4 * s
    j1, j2, j3 = 50, 120, 190
    prof = {j1: "xxyy", j2: "xyyx", j3: "xyxy"}

    def build(p3):
        cps = [list(U) for _ in range(4)]
        for j, pr in ((j1, prof[j1]), (j2, prof[j2]), (j3, p3)):
            for k in range(4):
                if pr[k] == "y":
                    cps[k][j] = "G"
        return "".join("".join(c) for c in cps)

    S1 = build("xyxy")
    S2 = build("yxyx" if not mut else "xyxy")
    G = [0, s, 2 * s, 3 * s]
    ok(canon(S1) != canon(S2), "not rotations")
    t0 = tau_0(L)
    for S in (S1, S2):
        ok(primitive(S), "primitive")
        ok(all(Dshift(S, g) >= t0 for g in range(1, L) if g % s), "in H_NP0 (G of order 4)")
    # one-column and two-column G-symmetrised counts agree at every column pair
    for c in range(L):
        ok(sorted(S1[(c + g) % L] for g in G) == sorted(S2[(c + g) % L] for g in G), "1-col")
    diff = 0
    for c in range(L):
        a1 = [S1[(c + g) % L] for g in G]
        a2 = [S2[(c + g) % L] for g in G]
        for c2 in range(c + 1, L):
            b1 = sorted(zip(a1, [S1[(c2 + g) % L] for g in G]))
            b2 = sorted(zip(a2, [S2[(c2 + g) % L] for g in G]))
            if b1 != b2:
                diff += 1
    global CHECKS
    CHECKS += L * (L - 1) // 2
    ok(diff == 0, "2-col symmetrised counts agree (%d differ)" % diff)
    # a 3-column count separates them
    trip = lambda S: sorted((S[(j1 + g) % L], S[(j2 + g) % L], S[(j3 + g) % L]) for g in G)
    ok(trip(S1) != trip(S2), "3-col count separates")
    # the residue-pair joint necklace separates them too
    neck = lambda S: min(tuple((S[(j1 + g + k * s) % L], S[(j3 + g + k * s) % L]) for k in range(4)) for g in G)
    ok(neck(S1) != neck(S2), "pair-of-residue necklace separates")


# ================================================================ block J
def block_J(mut):
    # P0 <= 8 for every L: d = 9 fails asymptotically (1024 e_9 < 3 * 0.6932)
    ok(1024 * float(E0[9]) < 3 * 0.6932, "d = 9 never admitted at K_max = 512")
    ok(all(P0(L, Pmax=11) <= 8 for L in [31, 10 ** 4, 10 ** 8, 10 ** 15, 10 ** 30]), "P0 <= 8 on a grid")
    # constant growth: the needed group size m grows like d^2 (20/19)^(2d)
    need = [math.log(128 * d) / float(E0[d]) for d in range(1, 12)]
    ok(all(need[i + 1] > need[i] for i in range(10)), "m needed increases in d")
    ok(need[10] / need[7] > 2.0, "growth")
    # d = 7 is admitted at b = 40 (the analytic regime); the mutation claims it never is
    Lb = 2 ** 39 + 1
    ok(b_of(Lb) == 40 and K0(Lb) == 512, "b = 40, K = 512")
    ok(P0(Lb) >= 7 if not mut else P0(Lb) < 7, "d = 7 never admitted at b = 40" if mut else "d = 7 admitted at b = 40")
    # coprime near shift: two-run words A^x C^y have D(S, k) = 2k for k <= min(x, y)
    for L in (40, 64, 101):
        x = L // 2
        S = "A" * x + "C" * (L - x)
        for k in range(1, min(x, L - x) + 1):
            ok(Dshift(S, k) == 2 * k, "two-run D(S,k) = 2k")
        t0 = tau_0(L)
        near = [k for k in range(1, L) if Dshift(S, k) < t0]
        g = L
        for k in near:
            g = math.gcd(g, k)
        ok(g == 1, "near shifts generate Z_L: outside every H_NP0")
    # band: number of parts per class is p; the class with p > 16 is excluded
    ok(171 - 5 * 35 < 0, "band statistic has no gap at P >= 35")


# ================================================================ block K
NOTE = "near-power-proposer-506.md"


def block_K(mut):
    import re
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, NOTE)
    # docs/research/: the script's own folder, or docs/research/ of a clone next to it,
    # plus the note's own folder (the same folder once merged)
    clone = os.path.join(here, "repo", "docs", "research")
    ok(os.path.exists(note), "note present")
    avail = set(os.listdir(here))
    if os.path.isdir(clone):
        avail |= set(os.listdir(clone))
    ok("list-completeness-map-506.md" in avail, "docs/research/ found")
    txt = open(note, encoding="utf-8").read()
    links = sorted(set(re.findall(r"\]\(([^)#\s]+)\)", txt)))
    ok("near-repeat-bootstrap-506.md" in links and "almost-constant-proposer-506.md" in links, "merged notes linked")
    if mut:
        avail.discard("near-repeat-bootstrap-506.md")
    ok(len(links) >= 10, "link count %d" % len(links))
    for ln in links:
        ok("/" not in ln and not ln.startswith("http"), "relative link %s" % ln)
        ok(ln in avail, "link resolves: %s" % ln)


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E),
          ("F", block_F), ("G", block_G), ("H", block_H), ("I", block_I), ("J", block_J),
          ("K", block_K)]


def main():
    t0 = time.time()
    if "--mutate" in sys.argv:
        caught = 0
        for name, fn in BLOCKS:
            try:
                fn(True)
                print("MISSED: block [%s] passed under mutation" % name)
            except Fail as e:
                caught += 1
                print("caught [%s]: %s" % (name, e))
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        sys.exit(1 if caught == len(BLOCKS) else 2)
    only = [a for a in sys.argv[1:] if not a.startswith("-")]
    for name, fn in BLOCKS:
        if only and name not in only:
            continue
        t = time.time()
        try:
            fn(False)
        except Fail as e:
            print("FAIL [%s]: %s" % (name, e))
            sys.exit(1)
        print("[%s] ok (%.1fs)" % (name, time.time() - t))
    for line in SIM:
        print("  sim: " + line)
    print("OK: %d checks passed (%d blocks, %.0fs)" % (CHECKS, len(BLOCKS), time.time() - t0))


if __name__ == "__main__":
    main()
