#!/usr/bin/env python3
"""Independent audit checker for near-power-proposer-506.md (#506, epsilon = 1/20).

Standard library only; run with  python3 -I verify_506_near_power_proposer_audit.py
Prints "OK: N checks passed" and exits 0.  With --mutate, every block runs with
one corrupted expectation; the run prints which blocks caught it and exits 1
(exits 2 if some block missed its mutation, i.e. the checker is too weak).

Written from the note's statements and the merged notes (bootstrap note §3,
sepgen §1/§4, bounded-rotation-ambiguity §1, composition3 X5), not from the
author's verifier.  Blocks:
  [A] exact constants, threshold integer forms, Lemma S (a)(b)(c) by enumeration
  [B] Theorem NP numbers: tau_N, emptiness range, (E1)-(E3), vote tail, c_NP,
      and the L <= 15 gap of the H_NP definition (finding R-NP-1); after the
      repair, that (L) L >= 456 excludes the L = 15 word
  [C] Theorem NP0 numbers: P0(L) exhaustive to 3e5 + analytic, alignment and
      statistics terms, amplification, read budget, c_NP0, BRA / TWIN0 / sepgen
      containment constants, sepgen per-comparison bound (numerical recheck)
  [D] Proposition ST-P by brute force (binary h<=10, ternary h<=7, random
      quaternary h<=12) incl. item (3); the non-transitive counterexample
  [E] (W1) => primitive and singleton L-spectrum fibre (binary h <= 12, full);
      the near cube with (W0) but not (W1)
  [F] Lemma HP (PARTITION / PATH) with an exact oracle, incl. near-power windows
      and rotation sets; exact-expectation threshold oracle (Lemma S at P=16)
  [G] explicit members (band p = 3,4,5 at L = 1000; h = L p = 4 at L = 1020)
      and their outside-row facts; near-cube A_dag contrast
  [H] simulations: band leader pass + PARTITION (p = 4), NPOW0 groups on the
      h = L member and on both HOM-4 words
  [I] Proposition HOM-4 exactly
  [J] Propositions CAP and COP
"""
import math
import random
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import product

getcontext().prec = 60
MUT = "--mutate" in sys.argv
NCHK = 0
SIMS = []
ACGT = "ACGT"


class Bad(Exception):
    pass


def chk(c, msg):
    global NCHK
    NCHK += 1
    if not c:
        raise Bad(msg)


def bl(x):
    return int(x).bit_length()


def cdiv(a, b):
    return -((-a) // b)


def csqrt(x):
    r = math.isqrt(x)
    return r if r * r == x else r + 1


KEEP, FLIP = Fr(19, 20), Fr(1, 60)
P0C, Q1, LAM2, SIG2 = Fr(29, 300), Fr(871, 900), Fr(196, 225), Fr(7859, 90000)
LNB = Fr(6932, 10000)


def pi(w, x):
    return KEEP if w == x else FLIP


def ln2_upper():
    # ln 2 = sum_{k>=1} 1/(k 2^k); tail after K terms < 1/((K+1) 2^K)
    s = sum(Fr(1, k * 2 ** k) for k in range(1, 40))
    return s + Fr(1, 40 * 2 ** 39)


# ---------------------------------------------------------------- parameters
def tauN(L):
    H = 2 * L
    mN = 51 * bl(4608 * L * L)
    MN = H * mN
    ell = cdiv(7 * bl(192 * MN * MN), 10)
    D = 1
    while Fr(D * D) < 2 * ell * (SIG2 * L + Fr(D, 3)):
        D += 1
    return cdiv(450 * D, 196), D, ell, mN


def gP(P):
    return KEEP ** (P - 1) * Fr(171 - 5 * P, 600 * P)


def eP(P):
    return Fr(3, 2) * gP(P) ** 2


K1 = math.ceil(LNB / eP(16))


def mP(L):
    return K1 * bl(3072 * L * L)


def gam(d):
    return KEEP ** (d - 1) * Fr(57 - d, 120)


def ed(d):
    return 2 * gam(d) ** 2 / (d * d)


ED = {d: ed(d) for d in range(1, 21)}
EDN = {d: (ED[d].numerator, ED[d].denominator) for d in ED}


def bof(L):
    return (L - 1).bit_length()  # ceil(log2 L) for L >= 2


def K0(L):
    b = bof(L)
    return min(512, math.isqrt(10 ** 6 * L) // (32 * b))


def cond0(m, d, L):
    n, q = EDN[d]
    return 2 * m * n * 10000 >= 6932 * bl(16384 * d * d * L ** 3) * q


def P0(L, dmax=8):
    m = K0(L) * bof(L)
    best = 0
    for d in range(1, dmax + 1):
        if cond0(m, d, L):
            best = d
    return best


def tau0(L):
    x = Decimal(L) * Decimal(4 * L + 4).ln() / Decimal("0.4355")
    a = x.sqrt()
    ai = int(a)
    a1 = ai if Decimal(ai) >= a else ai + 1
    y = Decimal(8 * L).ln() / Decimal("1.255")
    yi = int(y)
    y1 = yi if Decimal(yi) >= y else yi + 1
    return a1 + y1


def tau0_float_upper(L):
    return math.sqrt(L * math.log(4 * L + 4) / 0.4355) + 1 + math.log(8 * L) / 1.255 + 1 + 1e-6


# ---------------------------------------------------------------- word tools
def rot(w, r):
    r %= len(w)
    return w[r:] + w[:r]


def canon(w):
    return min(rot(w, r) for r in range(len(w)))


def wins(S, k):
    SS = S * (1 + k // len(S) + 1)
    return [SS[i:i + k] for i in range(len(S))]


def ham(a, b):
    return sum(x != y for x, y in zip(a, b))


def Dsh(S, g):
    h = len(S)
    return sum(S[i] != S[(i + g) % h] for i in range(h))


def primitive(S):
    h = len(S)
    return all(rot(S, d) != S for d in range(1, h) if h % d == 0)


def profile(S, L):
    """shift r -> (min_x, max_x) of Hamming(W_x, W_{x+r})."""
    h = len(S)
    out = {}
    for r in range(1, h):
        mm = [1 if S[i] != S[(i + r) % h] else 0 for i in range(h)]
        mm2 = mm + mm
        acc = [0]
        for v in mm2:
            acc.append(acc[-1] + v)
        vals = [acc[x + L] - acc[x] for x in range(h)]
        out[r] = (min(vals), max(vals))
    return out


def lfsr8():
    """x^8 + x^4 + x^3 + x^2 + 1 as a Fibonacci LFSR; state (1,0,...,0)."""
    st = [1, 0, 0, 0, 0, 0, 0, 0]
    out = []
    for _ in range(255):
        out.append(st[0])
        new = st[0] ^ st[2] ^ st[3] ^ st[4]
        st = st[1:] + [new]
    return "".join("AC"[v] for v in out)


ENC = {"A": 0, "C": 1, "G": 2, "T": 3}


def pk(w):
    v = 0
    for i, ch in enumerate(w):
        v |= ENC[ch] << (2 * i)
    return v


def noisy(w, rng):
    out = list(w)
    for i, ch in enumerate(out):
        if rng.random() < 0.05:
            out[i] = rng.choice([c for c in ACGT if c != ch])
    return "".join(out)


# ===================================================================== [A]
def blk_A():
    chk(1 - (KEEP ** 2 + 3 * FLIP ** 2) == P0C, "p0")
    chk(1 - (2 * KEEP * FLIP + 2 * FLIP ** 2) == Q1 == P0C + LAM2, "q1")
    chk(SIG2 == P0C * (1 - P0C), "sigma2 = p0(1-p0)")
    chk(ln2_upper() < LNB, "ln 2 < 0.6932")
    # band constants
    g, e = gP(16), eP(16)
    chk(abs(float(g) - 0.0043916) < 5e-8 and abs(float(e) - 2.8929e-5) < 5e-10, "g_P, e_P values")
    chk(K1 == (23962 if not MUT else 23961), "K1 = ceil(0.6932/e_P) = 23962")
    chk(K1 * e >= LNB and (K1 - 1) * e < LNB, "K1 minimal with K1 e_P >= 0.6932")
    chk(all(171 - 5 * P > 0 for P in range(1, 35)) and 171 - 5 * 35 < 0, "gap positive iff P <= 34")
    # integer forms of the thresholds
    for P in (2, 8, 16, 34):
        for r in range(0, P):
            thr = KEEP ** r * (Fr(57, 100 * P) + FLIP) / 2
            chk(thr == Fr(19 ** r * (171 + 5 * P), 600 * P * 20 ** r), "band threshold integer form")
            half = KEEP ** r * (Fr(57, 100 * P) - FLIP) / 2
            chk(half == KEEP ** r * Fr(171 - 5 * P, 600 * P) and half >= gP(P), "band half-gap >= g_P")
    for d in range(1, 9):
        for r in range(d):
            thr = (KEEP ** (r + 1) + d * KEEP ** r * FLIP) / 2
            chk(thr == Fr(19 ** r * (57 + d), 120 * 20 ** r), "h=L threshold integer form")
            half = (KEEP ** (r + 1) - d * KEEP ** r * FLIP) / 2
            chk(half == KEEP ** r * Fr(57 - d, 120) and half >= gam(d), "h=L half-gap >= gamma_d")
    vals = [0.4356, 0.09479, 0.03665, 0.01792, 0.009966, 0.006008, 0.003829, 0.002541]
    for d in range(1, 9):
        chk(abs(float(ED[d]) - vals[d - 1]) / vals[d - 1] < 1e-3, "e_%d value" % d)
    chk(all(ED[d + 1] < ED[d] for d in range(1, 20)), "e_d decreasing")
    # Lemma S(a): direct enumeration of noisy letters on the constrained columns
    rng = random.Random(17)
    P = 16
    for trial in range(250):
        p = rng.randint(1, 5)
        Lw = 6
        haps = set()
        base = "".join(rng.choice(ACGT) for _ in range(Lw))
        while len(haps) < p:
            w = list(base)
            for _ in range(rng.randint(0, 3)):
                w[rng.randrange(Lw)] = rng.choice(ACGT)
            haps.add("".join(w))
        haps = sorted(haps)
        r = rng.randint(0, min(3, p - 1))
        cols = rng.sample(range(Lw), r + 1)
        sig = [(c, rng.choice(ACGT)) for c in cols[:-1]]
        c = cols[-1]
        # shares: N_k >= 3N/(5P) (worst case allowed by (E2))
        wts = [Fr(rng.randint(3, 9)) for _ in haps]
        N = sum(wts)
        for b in ACGT:
            cons = sig + [(c, b)]
            E = Fr(0)
            for hh, wk in zip(haps, wts):
                pr = Fr(0)
                for ys in product(ACGT, repeat=len(cons)):
                    q = Fr(1)
                    for (cc, _), y in zip(cons, ys):
                        q *= pi(y, hh[cc])
                    if all(y == a for (_, a), y in zip(cons, ys)):
                        pr += q
                E += wk * pr
            pres = any(all(hh[cc] == a for cc, a in cons) for hh in haps)
            if pres:
                k0 = [wk for hh, wk in zip(haps, wts) if all(hh[cc] == a for cc, a in cons)]
                chk(E >= max(k0) * KEEP ** (r + 1), "S(a) present")
            else:
                chk(E <= N * KEEP ** r * FLIP, "S(a) absent")
    # Lemma S(b),(c): rotations by a subgroup, symmetrised count, frame invariance
    for trial in range(200):
        d = rng.choice([1, 2, 3, 4, 6])
        s = rng.randint(2, 3)
        Lw = d * s
        while True:
            R = "".join(rng.choice("ACG") for _ in range(Lw))
            if primitive(R):
                break
        G = [k * s for k in range(d)]
        r = rng.randint(0, min(3, d - 1))
        cols = rng.sample(range(Lw), r + 1)
        g0 = rng.choice(G)
        sig = [(cc, R[(cc + g0) % Lw]) for cc in cols[:-1]]
        c = cols[-1]
        for b in ACGT:
            cons = sig + [(c, b)]
            EV = Fr(0)
            for g in G:
                hh = rot(R, g)
                q = Fr(1)
                for cc, a in cons:
                    q *= pi(a, hh[cc])
                EV += q
            pres = any(all(rot(R, g)[cc] == a for cc, a in cons) for g in G)
            if pres:
                chk(EV >= KEEP ** (r + 1), "S(b) present")
            else:
                chk(EV <= d * KEEP ** r * FLIP, "S(b) absent")
        z = "".join(rng.choice(ACGT) for _ in range(Lw))
        f = rng.choice(G)
        chk(sorted(rot(z, g) for g in G) == sorted(rot(rot(z, f), g) for g in G), "S(c) frame invariance")


# ===================================================================== [B]
def blk_B():
    table = {400: 145, 1000: 214, 2000: 297, 10 ** 4: 657, 10 ** 6: 6959}
    for L, t in table.items():
        chk(tauN(L)[0] == t, "tau_N(%d)" % L)
    # 3 tau_N > L for all L < 456, and 3 tau_N(456) <= 456
    for L in range(2, 456):
        chk(3 * tauN(L)[0] > L, "3 tau_N > L at %d" % L)
    chk(3 * tauN(456)[0] <= 456, "3 tau_N(456) <= 456")
    # margin and ell
    for L in (456, 1000, 10 ** 5, 10 ** 9):
        t, D, ell, mN = tauN(L)
        MN = 2 * L * mN
        chk(LAM2 * t / 2 >= D, "lambda^2 tau_N/2 >= Delta_N")
        chk(ell >= math.log(192 * MN * MN), "ell_N >= ln(192 M_N^2)")
        chk(87 * L + 1960 * t == 900 * (P0C * L + Fr(5, 2) * LAM2 * t), "theta_N integer form")
    # (E1): 2 m_P <= m_N^2 for 8 <= L (exhaustive to 1e5, analytic beyond)
    for L in list(range(8, 100001)) + [10 ** k for k in range(6, 19)]:
        mN = 51 * bl(4608 * L * L)
        chk(2 * mP(L) <= mN * mN, "2 m_P <= m_N^2 at %d" % L)
    chk(2 * K1 <= 2601 * 19 and 2 * K1 > 2601 * 18, "analytic: 2 K1 b1 <= 51^2 b2^2 once b2 >= 19 (b1 <= b2)")
    chk(bl(4608 * 8 * 8) >= 19 and bl(4608 * 7 * 7) < 19, "bitlen(4608 L^2) >= 19 from L = 8")
    # E1 total m_P/(192 m_N^2) <= 1/384
    for L in (456, 1000, 10 ** 6):
        mN = 51 * bl(4608 * L * L)
        chk(Fr(mP(L), 192 * mN * mN) <= Fr(1, 384), "E1 total")
    # (E2) 4 L exp(-m_P/48) <= 1/384  <=  m_P/48 >= ln(1536 L)
    for L in (456, 10 ** 6, 10 ** 18):
        chk(mP(L) / 48 >= math.log(1536 * L), "E2")
    # (E3) e_P m_P >= 0.6932 bitlen(3072 L^2) > ln(3072 L^2), exactly
    for L in list(range(456, 20001)) + [10 ** k for k in range(5, 19)]:
        chk(eP(16) * mP(L) >= LNB * bl(3072 * L * L), "E3 at %d" % L)
    # m_P table
    chk((mP(456), mP(1000), mP(10 ** 6)) == (718860, 766784, 1246024), "m_P table")
    # vote: Pr[#fail >= ceil(g/2)] <= 2^-u, g = ceil(u/2), block failure 1/128, exact
    pb = Fr(1, 128) if not MUT else Fr(1, 8)
    for u in range(3, 161):
        g = cdiv(u, 2)
        tail = sum(math.comb(g, j) * pb ** j * (1 - pb) ** (g - j) for j in range(cdiv(g, 2), g + 1))
        chk(tail <= Fr(1, 2 ** u), "vote tail u=%d" % u)
        chk(2 * cdiv(u, 2) <= Fr(4 * u, 3), "ceil(u/2) <= 2u/3")
    # c_NP: max over L >= 456 of (8/3) 52500 m_P / L
    best, arg = Fr(0), None
    for L in range(456, 200001):
        v = Fr(8 * 52500 * mP(L), 3 * L)
        if v > best:
            best, arg = v, L
    chk(arg == 456 and 2.2e8 < best < 2.21e8, "c_NP max 2.207e8 at 456 (%s, %s)" % (arg, float(best)))
    chk(abs(float(Fr(8 * 52500 * mP(1000), 3000)) - 1.07e8) < 0.01e8, "1.07e8 at L = 1000")
    # beyond 2e5: bitlen(3072 L^2) <= 2 log2 L + 12.6 and the envelope decreases
    for L in (200001, 10 ** 7, 10 ** 12):
        chk(bl(3072 * L * L) <= 2 * math.log2(L) + 12.6, "bitlen envelope")
    env = lambda L: 8 * 52500 * K1 * (2 * math.log2(L) + 12.6) / (3 * L)
    chk(env(200001) < 2.3e8 and env(10 ** 6) < env(200001), "envelope below c_NP and decreasing")
    # R-NP-1: the bulleted H_NP(15, 16) is non-empty (one class of p = h = 16 windows)
    S = "CAGATTTTCATATTAT"
    L, h = 15, 16
    t = tauN(L)[0]
    W = wins(S, L)
    chk(len(set(wins(S, L - 1))) == h, "(W1) at L = 15")
    dists = [ham(W[x], W[y]) for x in range(h) for y in range(h) if x != y]
    chk(max(dists) < 2 * t, "(G),(T) vacuous: all window distances < 2 tau_N(15) = %d" % (2 * t))
    chk(h - 1 <= 16 - 1, "(P) at P = 16")
    # the c_NP derivation fails there: (8/3) m_P L^3/(c_B h^4) > 2.3e8
    chk(Fr(8 * 52500 * mP(L) * L ** 3, 3 * h ** 4) > Fr(23, 10) * 10 ** 8, "c_NP not derived at L = 15")
    # after the repair the home class starts with (L) L >= 456, which excludes this word
    chk(L < 456, "repaired class: (L) excludes the L = 15 word")


# ===================================================================== [C]
def blk_C():
    # spot values
    chk((K0(31), K0(31) * bof(31)) == (34, 170), "K, m at 31")
    chk((K0(1020), K0(1020) * bof(1020)) == (99, 990), "K, m at 1020")
    chk((K0(10 ** 5), K0(10 ** 5) * bof(10 ** 5)) == (512, 8704), "K, m at 1e5")
    # exhaustive P0 on [31, 3e5] and thresholds L_d (first L from which P0 >= d holds)
    Ld = {2: 31, 3: 145, 4: 886, 5: 3775, 6: 12746, 7: 36668}
    if MUT:
        Ld[4] = 885
    first = {d: None for d in Ld}
    p_prev = None
    LMAX = 300000
    lastbad = {d: 30 for d in Ld}
    for L in range(31, LMAX + 1):
        m = K0(L) * bof(L)
        chk(m >= 1, "K >= 1")
        chk(1024 * (m - 1) ** 2 <= 10 ** 6 * L, "alignment term (m-1)/(1000L) <= 1/(32 sqrt L)")
        p = P0(L)
        for d in Ld:
            if p < d:
                lastbad[d] = L
    for d in Ld:
        chk(lastbad[d] + 1 == Ld[d], "L_%d = %d (got %d)" % (d, Ld[d], lastbad[d] + 1))
    chk(P0(1020) == 4, "P0(1020) = 4")
    # beyond 3e5: K = 512, bitlen(16384 d^2 L^3) <= 3b + 21, d = 7 from b >= 8, d = 8 from b >= 28
    chk(K0(300000) == 512, "K = 512 at 3e5")
    for b in range(19, 400):
        lo = max(2 ** (b - 1) + 1, 300001)
        chk(10 ** 6 * lo >= (16384 * b) ** 2, "K = 512 on (2^(b-1), 2^b], b=%d" % b)
        for d in range(1, 9):
            chk(bl(16384 * d * d * (2 ** b) ** 3) <= 3 * b + 21, "bitlen bound")
        n7, q7 = EDN[7]
        chk(2 * 512 * b * n7 * 10000 >= 6932 * (3 * b + 21) * q7, "d=7 analytic b=%d" % b)
        n8, q8 = EDN[8]
        if b >= 28:
            chk(2 * 512 * b * n8 * 10000 >= 6932 * (3 * b + 21) * q8, "d=8 analytic b=%d" % b)
    chk(not (2 * 512 * 27 * EDN[8][0] * 10000 >= 6932 * (3 * 27 + 21) * EDN[8][1]),
        "d=8 analytic bound fails at b = 27 (so 2^27 + 1 is only an upper bound)")
    chk(P0(2 ** 27 + 1) == 8 and P0(2 ** 28) == 8 and P0(10 ** 12) == 8, "P0 = 8 at 2^27+1, 2^28, 1e12")
    # statistics term: m e_{P0} >= ln(128 P0 L^{3/2}) (from the definition of P0)
    for L in (31, 145, 886, 1020, 3775, 12746, 36668, 10 ** 6, 10 ** 9):
        d = P0(L)
        m = K0(L) * bof(L)
        chk(m * ED[d] >= Fr(1, 2) * LNB * bl(16384 * d * d * L ** 3), "def of P0")
        chk(float(m * ED[d]) >= math.log(128 * d * L ** 1.5), "stat union 1/(32 sqrt L)")
    # amplification: p_group <= 1/(16 sqrt L) < 2^(-4-(b-1)/2); need g (b+3)/4 >= u
    for b in range(5, 121):
        for u in range(3, 201):
            g = cdiv(4 * u, b)
            chk(g * (b + 3) >= 4 * u, "amplification b=%d u=%d" % (b, u))
    # exact binomial tail at the worst L of each b (L = 2^(b-1)+1), b <= 30, u <= 60
    for b in range(5, 31):
        L = 2 ** (b - 1) + 1
        pg = Fr(1, 16 * math.isqrt(L))  # >= 1/(16 sqrt L)
        for u in (3, 5, 10, 30, 60):
            g = cdiv(4 * u, b)
            tail = sum(math.comb(g, j) * pg ** j for j in range(cdiv(g, 2), g + 1))
            chk(tail <= Fr(1, 2 ** u), "exact vote tail")
    # read budget m g <= 2048 (u + ln L); b <= 4 ln L
    cap = 2048 if not MUT else 1500
    for L in range(31, 300001, 7):
        b = bof(L)
        chk(b <= 4 * math.log(L), "b <= 4 ln L")
        m = K0(L) * b
        for u in (3, 4, 5, 8, 17, 64, 333):
            chk(m * cdiv(4 * u, b) <= cap * (u + math.log(L)), "budget L=%d u=%d" % (L, u))
    chk(Fr(205, 100) * 10 ** 11 * Fr(1, 10 ** 8) >= 2048, "c_NP0 = 2.05e11 covers 2048")
    chk(2048 * 10 ** 8 > 2.04e11, "2.05e11 is within 1% of the needed 2.048e11")
    # sepgen class and TWIN0 class need P0 >= 1, 2 from L = 31 (checked above); tau_0(1020)
    chk(tau0(1020) == 148, "tau_0(1020) = 148")
    chk(all(3 * L * L / (4 * (L - 1)) < tau0(L) for L in range(2, 31)), "sepgen class empty for L <= 30")
    # BRA constants and 5 a_Q >= tau_0 wherever the classes can be non-empty (L >= 22666)
    AQ, CQ = {}, {}
    for Q in range(1, 7):
        R = 2 ** (Q * Q)
        CQ[Q] = 8 * Q * Q * R * R * (Q + 10 + math.ceil(math.log2(128 * Q * Q * 4 ** (Q * Q))))
        AQ[Q] = 16 + math.ceil(math.log2(CQ[Q] + 1))
    chk(CQ[2] == 237568 and AQ[2] == 34 and all(AQ[Q + 1] > AQ[Q] for Q in range(2, 6)), "C_Q, A_Q")
    for L in range(22666, 300001):
        a2 = csqrt(34 * L * bof(L))
        chk(5 * a2 >= tau0_float_upper(L), "5 a_2 >= tau_0 at %d" % L)
    for L in (22666, 10 ** 6, 10 ** 9, 10 ** 12, 10 ** 15):
        chk(5 * csqrt(34 * L * bof(L)) >= tau0(L), "5 a_2 >= tau_0 (exact) at %d" % L)
        chk(tau0(L) <= 2 * math.sqrt(L * math.log(L)), "tau_0 <= 2 sqrt(L ln L)")
    for L in range(22666, 300001, 97):
        chk(P0(L) >= 6, "P0 >= 6 where BRA(Q<=6) can be non-empty")
    # sepgen per-comparison bound (imported, numerical beyond L = 2000): recheck in floats
    p0, q1, lam2 = 29 / 300, 871 / 900, 196 / 225

    def kl(a, b):
        return a * math.log(a / b) + (1 - a) * math.log((1 - a) / (1 - b))

    def pcmp(L, D):
        T = p0 * L + lam2 * D / 2
        Ec = L * kl(T / L, p0)
        s0 = lam2 * D / (2 * L * p0 * (1 - p0))
        lw = s0 * T + D * math.log(1 - q1 + q1 * math.exp(-s0)) + (L - D) * math.log(1 - p0 + p0 * math.exp(-s0))
        return math.exp(-Ec) + L * math.exp(lw)

    worst = 0.0
    Ls = list(range(31, 5001)) + [int(10 ** (k / 4)) for k in range(14, 49)]
    for L in Ls:
        v = pcmp(L, tau0(L)) * L
        worst = max(worst, v)
        chk(v <= 1e-3, "sepgen p_cmp <= 1/(1000 L) at %d" % L)
    chk(worst < 3e-4, "worst p_cmp L = %.6f" % worst)
    # monotone in D at the fixed threshold T0 (the form NPOW0 uses)
    for L in (31, 500, 1020, 10 ** 5):
        t = tau0(L)
        T = p0 * L + lam2 * t / 2
        prev = None
        for D in range(t, min(L, t + 200), 7):
            s0 = lam2 * t / (2 * L * p0 * (1 - p0))
            lw = s0 * T + D * math.log(1 - q1 + q1 * math.exp(-s0)) + (L - D) * math.log(1 - p0 + p0 * math.exp(-s0))
            if prev is not None:
                chk(lw <= prev + 1e-12, "wrong tail decreases in D at fixed T0")
            prev = lw


# ===================================================================== [D]
def blk_D():
    cases = 0
    rng = random.Random(23)
    samples = []
    for alpha, hmax in (("AC", 10), ("ACG", 7)):
        for h in range(3, hmax + 1):
            seen = set()
            for t in product(alpha, repeat=h):
                S = "".join(t)
                c = canon(S)
                if c not in seen:
                    seen.add(c)
                    samples.append(S)
    for _ in range(120):
        h = rng.randint(8, 11)
        U = "".join(rng.choice(ACGT) for _ in range(h // 2 if h % 2 == 0 else h // 3 or 1))
        S = (U * h)[:h]
        S = list(S)
        for _ in range(rng.randint(0, 2)):
            S[rng.randrange(h)] = rng.choice(ACGT)
        samples.append("".join(S))
    for S in samples:
        h = len(S)
        for L in range(h // 2 + 1, h):
            W = wins(S, L)
            dist = [[ham(W[x], W[y]) for y in range(h)] for x in range(h)]
            present = {dist[x][y] for x in range(h) for y in range(h) if x != y}
            distinct = len(set(W)) == h
            for kap in range(1, L + 1):
                if kap in present:
                    continue
                rel = [[dist[x][y] < kap for y in range(h)] for x in range(h)]
                msk = [sum(1 << y for y in range(h) if rel[x][y]) for x in range(h)]
                trans = all((msk[y] & ~msk[x]) == 0 for x in range(h) for y in range(h) if rel[x][y])
                if not trans:
                    continue
                Nset = {s for s in range(1, h) if min(dist[x][(x + s) % h] for x in range(h)) < kap}
                for s in Nset:
                    chk(max(dist[x][(x + s) % h] for x in range(h)) < kap, "ST-P(1)")
                grp = Nset | {0}
                closed = all((a + b) % h in grp for a in grp for b in grp)
                chk(closed if not MUT else not closed, "ST-P(2) subgroup")
                s0 = min(grp - {0}) if len(grp) > 1 else h
                chk(h % s0 == 0 and grp == set(range(0, h, s0)), "ST-P(2) = s0 Z_h")
                for x in range(h):
                    for y in range(h):
                        chk(rel[x][y] == (((y - x) % h) in grp), "classes are cosets")
                p = h // s0
                if p >= 2 and distinct:
                    chk(rot(S, s0) != S, "ST-P(3) not a p-th power")
                    for k in range(1, p):
                        chk(Dsh(S, k * s0) <= 2 * (kap - 1), "ST-P(3) D(S, k s0) <= 2(kappa-1)")
                cases += 1
    chk(cases > 4000, "ST-P cases %d" % cases)
    # the audit's non-transitive counterexample
    S, L = "AAACCAACCC", 9
    W = wins(S, L)
    pres = {ham(W[x], W[y]) for x in range(10) for y in range(10) if x != y}
    chk(5 not in pres and 6 not in pres, "gap [5,7)")
    Nset = {s for s in range(1, 10) if min(ham(W[x], W[(x + s) % 10]) for x in range(10)) < 5}
    chk(Nset == {1, 4, 5, 6, 9} and 2 not in Nset, "N not a subgroup")


# ===================================================================== [E]
def blk_E():
    n = 0
    for h in range(4, 13):
        allw = ["".join(t) for t in product("AC", repeat=h)]
        for L in range(h // 2 + 1, h):
            spec = {}
            for T in allw:
                spec.setdefault(tuple(sorted(wins(T, L))), set()).add(canon(T))
            done = set()
            for S in allw:
                c = canon(S)
                if c in done:
                    continue
                done.add(c)
                if len(set(wins(S, L - 1))) != h and not MUT:
                    continue
                chk(primitive(S), "(W1) => primitive")
                chk(spec[tuple(sorted(wins(S, L)))] == {c}, "(W1) => singleton fibre")
                n += 1
    chk(n > 1000, "fibre cases %d" % n)
    S = "ACCAGT" + "ACCAGT" + "ACGAGT"
    chk(len(S) == 18 and 9 < 12 < 18, "band")
    chk(len(set(wins(S, 12))) == 18 and len(set(wins(S, 11))) < 18, "(W0) holds, (W1) fails at L = 12")


# ===================================================================== [F]
def partition(haps, L, ans, P):
    parts = [([], [None] * L)]
    maxsig = 0
    for c in range(L):
        new = []
        for sig, word in parts:
            pres = [b for b in ACGT if ans(sig, c, b)]
            if not pres:
                return None
            if len(pres) == 1:
                word[c] = pres[0]
                new.append((sig, word))
            else:
                for b in pres:
                    w2 = list(word)
                    w2[c] = b
                    new.append((sig + [(c, b)], w2))
        parts = new
        if len(parts) > P:
            return None
        maxsig = max(maxsig, max(len(s) for s, _ in parts))
    return sorted("".join(w) for _, w in parts), maxsig, len(parts)


def path(L, ans, cap):
    sig, word = [], []
    for c in range(L):
        pres = [b for b in ACGT if ans(sig, c, b)]
        if not pres:
            return None
        word.append(pres[0])
        if len(pres) > 1:
            sig.append((c, pres[0]))
            if len(sig) >= cap:
                return None
    return "".join(word), len(sig)


def blk_F():
    rng = random.Random(31)
    for trial in range(600):
        kind = trial % 3
        if kind == 0:  # sparse-defect haplotypes
            p = rng.randint(1, 16)
            Lw = rng.randint(6, 16)
            base = "".join(rng.choice(ACGT) for _ in range(Lw))
            hs = set()
            while len(hs) < p:
                w = list(base)
                for _ in range(rng.randint(1, 3)):
                    w[rng.randrange(Lw)] = rng.choice(ACGT)
                hs.add("".join(w))
            haps = sorted(hs)
        elif kind == 1:  # windows of one coset class of a near power
            p = rng.randint(2, 6)
            s = rng.randint(3, 6)
            U = [rng.choice("AC") for _ in range(s)]
            cps = []
            for k in range(p):
                V = list(U)
                for _ in range(rng.randint(0, 2)):
                    V[rng.randrange(s)] = "G"
                cps += V
            S = "".join(cps)
            h = len(S)
            Lw = rng.randint(h // 2 + 1, h - 1)
            haps = sorted(set(wins(S, Lw)[x] for x in range(0, h, s)))
        else:  # rotations by a subgroup (h = L)
            d = rng.randint(1, 8)
            s = rng.randint(2, 3)
            Lw = d * s
            while True:
                R = "".join(rng.choice("ACG") for _ in range(Lw))
                if primitive(R):
                    break
            haps = sorted(set(rot(R, k * s) for k in range(d)))
        truth = lambda sig, c, b: any(all(hh[cc] == a for cc, a in sig) and hh[c] == b for hh in haps)
        ans = truth
        if MUT and len(haps) >= 2:
            cstar = min(c for c in range(Lw) if len({hh[c] for hh in haps}) > 1)
            bstar = max(hh[cstar] for hh in haps)
            ans = lambda sig, c, b: truth(sig, c, b) and not (c == cstar and b == bstar)
        res = partition(haps, Lw, ans, 16)
        chk(res is not None and res[0] == haps, "PARTITION outputs the haplotype set")
        chk(res[1] <= len(haps) - 1 and res[2] == len(haps), "signature <= |K0|-1, |K0| parts")
        pr = path(Lw, truth, len(haps))
        chk(pr is not None and pr[0] in haps and pr[1] <= len(haps) - 1, "PATH outputs one haplotype")
    # exact-expectation threshold oracle: band shares >= 3/(5P), P = 16, depth <= 15
    for trial in range(60):
        p = rng.randint(2, 6)
        Lw = 8
        base = "".join(rng.choice(ACGT) for _ in range(Lw))
        hs = set()
        while len(hs) < p:
            w = list(base)
            w[rng.randrange(Lw)] = rng.choice(ACGT)
            hs.add("".join(w))
        haps = sorted(hs)
        wts = [Fr(rng.randint(3, 6)) for _ in haps]  # max/min share ratio <= 2 < 5/3 * ... ok
        N = sum(wts)
        chk(min(wts) >= Fr(3, 5 * 16) * N, "shares >= 3N/(5P)")

        def ans(sig, c, b):
            cons = sig + [(c, b)]
            E = Fr(0)
            for hh, wk in zip(haps, wts):
                q = Fr(1)
                for cc, a in cons:
                    q *= pi(a, hh[cc])
                E += wk * q
            r = len(sig)
            return 600 * 16 * 20 ** r * E > N * 19 ** r * (171 + 5 * 16)

        res = partition(haps, Lw, ans, 16)
        chk(res is not None and res[0] == haps, "threshold on exact expectations answers truly")


# ===================================================================== [G]
def near_power(s, p, defs, seed):
    rng = random.Random(seed)
    U = [rng.choice(ACGT) for _ in range(s)]
    S = []
    for k in range(p):
        V = list(U)
        for kk, j in defs:
            if kk == k:
                V[j] = rng.choice([c for c in ACGT if c != V[j]])
        S += V
    return "".join(S)


BAND = [(1500, 3, [(1, 37), (1, 250), (2, 120), (2, 401), (0, 300)], (6, 8, 700)),
        (1600, 4, [(1, 37), (2, 150), (3, 260), (0, 333), (2, 70)], (5, 7, 679)),
        (1500, 5, [(1, 37), (2, 150), (3, 260), (4, 111), (0, 201), (4, 20)], (6, 10, 665))]


def hL_member(defs=((1, 40, "G"), (2, 100, "G"), (3, 170, "T"), (3, 210, "G"))):
    U = lfsr8()
    cps = [list(U) for _ in range(4)]
    for k, j, ch in defs:
        cps[k][j] = ch
    return "".join("".join(c) for c in cps), U, cps


def Wscore(W9, a):
    return sum(Fr(1, 60 ** ham(w, a)) for w in W9 if w != a)


def blk_G():
    L = 1000
    t = tauN(L)[0]
    chk(t == 214, "tau_N(1000)")
    for h, p, defs, exp in BAND:
        s = h // p
        S = near_power(s, p, defs, 506)
        prof = profile(S, L)
        intra = [prof[r] for r in prof if r % s == 0]
        inter = [prof[r] for r in prof if r % s]
        got = (min(v[0] for v in intra), max(v[1] for v in intra), min(v[0] for v in inter))
        if MUT and p == 4:
            exp = (5, 7, 680)
        chk(got == exp, "band member p=%d profile %s" % (p, got))
        chk(got[1] < 2 * t and got[2] >= 3 * t, "(G),(T),(P): classes = cosets of s Z_h")
        chk(len(set(wins(S, L - 1))) == h, "(W1)")
        chk(got[0] < 200 and 3 * h >= 4 * L and 5 * h >= 6 * L and len(set(S)) >= 3 and p >= 3,
            "outside WSEP/W_band/H_gamma3 (dmin <= 10), markers, R1 rows, D1, H_NS")
        chk(got[0] < 2 * L // 5 - 1 and got[0] < 13 * L // 50 - 1, "dmin below W_band and H_gamma3")
    S, U, cps = hL_member()
    L = len(S)
    chk(L == 1020, "length 1020")
    chk(len({rot(U, r) for r in range(255)}) == 255, "m-sequence has period 255")
    chk(all(Dsh(U, r) == 128 for r in range(1, 255)), "D(U, t) = 128")
    Ds = [Dsh(S, g) for g in range(L)]
    off = [Ds[g] for g in range(1, L) if g % 255]
    chk(min(off) >= 504 and min(off) == 513, "D off G: >= 504, min 513 (%d)" % min(off))
    chk(Ds[255] == Ds[510] == Ds[765] == 8 and primitive(S), "D(S, 255k) = 8; primitive")
    chk(P0(L) == 4 and tau0(L) == 148 and min(off) >= 148, "S in H_NP0(1020) with |G| = 4")
    chk(Ds[255] < 148 and 255 not in (0, 510), "outside sepgen and TWIN0")
    W9 = wins(S, 9)
    cnt = {}
    for w in W9:
        cnt[w] = cnt.get(w, 0) + 1
    uniq = [w for w in W9 if cnt[w] == 1]
    chk(len(uniq) > 0, "unique 9-mers exist")
    thr = Fr(1, 20) if not MUT else Fr(1, 2)
    chk(all(Wscore(W9, a) > thr for a in uniq), "outside A_dag")
    outm = {}
    for w in W9:
        if w[:8] != w[1:]:
            outm[w[:8]] = outm.get(w[:8], 0) + 1
    chk(max(outm.values()) >= 2, "R1mult fails")
    chk(len(set(wins(S, 15))) < L, "15-windows not distinct")
    S2 = "".join("".join(cps[i]) for i in (0, 2, 1, 3))
    chk(sorted(wins(S2, 16)) == sorted(wins(S, 16)) and sorted(wins(S2, 9)) == sorted(wins(S, 9)),
        "equal 16- and 9-mer spectra")
    chk(canon(S2) != canon(S), "not a rotation")
    # near cube at L = 765 is in A_dag
    cps3 = [list(U) for _ in range(3)]
    cps3[1][40] = "G"
    cps3[2][100] = "G"
    S3 = "".join("".join(c) for c in cps3)
    W9 = wins(S3, 9)
    cnt = {}
    for w in W9:
        cnt[w] = cnt.get(w, 0) + 1
    ws = [Wscore(W9, a) for a in W9 if cnt[a] == 1]
    chk(primitive(S3) and min(ws) <= Fr(1, 20), "near cube at 765 lies in A_dag")


# ===================================================================== [H]
def pham(a, b, m01):
    x = a ^ b
    return bin((x | (x >> 1)) & m01).count("1")


def band_partition(reads, L, P):
    N = len(reads)
    parts = [(0, list(range(N)), [None] * L)]
    for c in range(L):
        new = []
        for r, lst, word in parts:
            cnt = {b: 0 for b in ACGT}
            for i in lst:
                cnt[reads[i][c]] += 1
            pres = [b for b in ACGT if 600 * P * 20 ** r * cnt[b] > N * 19 ** r * (171 + 5 * P)]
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
    return sorted("".join(w) for _, _, w in parts)


def npow0(reads, L):
    d0 = P0(L)
    T = 87 * L + 392 * tau0(L)
    m = len(reads)
    mask = (1 << (2 * L)) - 1
    m01 = int("01" * L, 2)
    A = pk(reads[0])
    al = [reads[0]]
    gens = []
    frames_r = []
    for y in reads[1:]:
        Y = pk(y)
        sc = [pham(((Y >> (2 * r)) | (Y << (2 * (L - r)))) & mask, A, m01) for r in range(L)]
        ri = min(range(L), key=lambda r: (sc[r], r))
        Ai = [g for g in range(L) if 900 * sc[(ri + g) % L] <= T]
        if len(Ai) > d0:
            return None, "A_i"
        gens += Ai
        frames_r.append(ri)
        al.append(rot(y, ri))
    gg = L
    for g in gens:
        gg = math.gcd(gg, g)
    d = L // gg
    if d > d0:
        return None, "G'"
    G = [k * gg for k in range(d)]
    pairs = [(i, g) for i in range(m) for g in G]
    r = 0
    out = []
    for c in range(L):
        cnt = {b: 0 for b in ACGT}
        for i, g in pairs:
            cnt[al[i][(c + g) % L]] += 1
        pres = [b for b in ACGT if 120 * 20 ** r * cnt[b] > m * 19 ** r * (57 + d)]
        if not pres:
            return None, "none"
        out.append(pres[0])
        if len(pres) > 1:
            pairs = [(i, g) for i, g in pairs if al[i][(c + g) % L] == pres[0]]
            r += 1
            if r >= d:
                return None, "depth"
    return canon("".join(out)), d


def blk_H():
    rng = random.Random(41)
    # band, p = 4 member: leader pass at theta_N (3 reads per window), then PARTITION on one class
    h, p, defs, _ = BAND[1]
    L = 1000
    s = h // p
    S = near_power(s, p, defs, 506)
    SS = S + S
    t = tauN(L)[0]
    rhs = 87 * L + 1960 * t
    m01 = int("01" * L, 2)
    starts = [x for x in range(h) for _ in range(3)]
    rng.shuffle(starts)
    seeds, lab = [], []
    for x in starts:
        R = pk(noisy(SS[x:x + L], rng))
        best = None
        for j, sv in enumerate(seeds):
            dd = pham(R, sv, m01)
            if 900 * dd <= rhs and (best is None or dd < best[0]):
                best = (dd, j)
        if best is None:
            seeds.append(R)
            lab.append((x % s, len(seeds) - 1))
        else:
            lab.append((x % s, best[1]))
    cl = {}
    for res, j in lab:
        cl.setdefault(j, set()).add(res)
    chk(len(seeds) == s and all(len(v) == 1 for v in cl.values()), "leader pass = %d classes" % s)
    SIMS.append("band p=4 leader pass: %d reads -> %d clusters = classes" % (len(starts), len(seeds)))
    x0 = rng.randrange(s)
    wl = [SS[(x0 + k * s) % h:(x0 + k * s) % h + L] for k in range(p)]
    reads = []
    for w in wl:
        reads += [noisy(w, rng) for _ in range(rng.randint(1400, 2000))]
    rng.shuffle(reads)
    out = band_partition(reads, L, 16 if not MUT else 60)
    chk(out == sorted(wl), "PARTITION at P=16 thresholds recovers the 4 windows")
    SIMS.append("band p=4 PARTITION: N=%d, 4 windows exact" % len(reads))
    # NPOW0 groups: the h = L member, and the two HOM-4 words
    S, _, _ = hL_member()
    L = len(S)
    m = K0(L) * bof(L)
    words = [("member", S)] + list(hom4_words().items())
    for name, W in words:
        st = [rng.randrange(L) for _ in range(m)]
        reads = [noisy(rot(W, x), rng) for x in st]
        res, d = npow0(reads, L)
        chk(res == canon(W) and d == 4, "NPOW0 group on %s returns canon (d=%s)" % (name, d))
        SIMS.append("NPOW0 L=1020 m=%d on %s: canon(S) recovered, d=%d" % (len(reads), name, d))


# ===================================================================== [I]
def hom4_words():
    U = lfsr8()
    j1, j2, j3 = 50, 120, 190

    def build(p3):
        cps = [list(U) for _ in range(4)]
        for j, pr in ((j1, "xxyy"), (j2, "xyyx"), (j3, p3)):
            for k in range(4):
                if pr[k] == "y":
                    cps[k][j] = "G"
        return "".join("".join(c) for c in cps)

    return {"S1": build("xyxy"), "S2": build("yxyx")}


def blk_I():
    w = hom4_words()
    S1, S2 = w["S1"], w["S2"]
    if MUT:
        S2 = S1[:190] + S1[190:]
    L = 1020
    G = [0, 255, 510, 765]
    chk(canon(S1) != canon(S2), "not rotations")
    t = tau0(L)
    for S in (S1, S2):
        chk(primitive(S) and all(Dsh(S, g) >= t for g in range(1, L) if g % 255), "in H_NP0(1020), |G| = 4")
    col1 = [tuple(S1[(c + g) % L] for g in G) for c in range(L)]
    col2 = [tuple(S2[(c + g) % L] for g in G) for c in range(L)]
    for c in range(L):
        chk(sorted(col1[c]) == sorted(col2[c]), "1-column")
    bad = 0
    for c in range(L):
        a1, a2 = col1[c], col2[c]
        for c2 in range(c + 1, L):
            if sorted(zip(a1, col1[c2])) != sorted(zip(a2, col2[c2])):
                bad += 1
    global NCHK
    NCHK += L * (L - 1) // 2
    chk(bad == 0, "2-column symmetrised counts agree (%d differ)" % bad)
    tr = lambda S: sorted((S[(50 + g) % L], S[(120 + g) % L], S[(190 + g) % L]) for g in G)
    chk(tr(S1) != tr(S2), "3-column count separates")
    # even- vs odd-weight codes
    code = lambda S: sorted(tuple(int(S[(j + g) % L] == "G") for j in (50, 120, 190)) for g in G)
    chk(all(sum(v) % 2 == 0 for v in code(S1)) and all(sum(v) % 2 == 1 for v in code(S2)), "codes")


# ===================================================================== [J]
def blk_J():
    n9, q9 = EDN[9]
    chk(1024 * float(ED[9]) < 3 * 0.6932 and abs(1024 * float(ED[9]) - 1.781) < 1e-3, "1024 e_9 = 1.781")
    for b in range(1, 500):
        # m <= 512 b, bitlen(16384*81*L^3) >= 3b + 18 for L > 2^(b-1)
        chk(bl(16384 * 81 * (2 ** (b - 1) + 1) ** 3) >= 3 * b + 18, "bitlen lower bound")
        chk(not (2 * 512 * b * n9 * 10000 >= 6932 * (3 * b + 18) * q9), "d = 9 never admitted b=%d" % b)
    for L in (31, 1000, 10 ** 6, 2 ** 40, 10 ** 30):
        chk(P0(L, dmax=12) <= 8, "P0 <= 8")
    # CAP(b): needed m ~ ln(128 d L^1.5)/e_d increases in d
    need = [math.log(128 * d * 1e6) / float(ED[d]) for d in range(1, 16)]
    chk(all(need[i + 1] > need[i] for i in range(14)), "CAP(b)")
    # COP: two-run words
    for L in (40, 64, 101, 500):
        for x in (1, L // 3, L // 2):
            S = "A" * x + "C" * (L - x)
            chk(all(Dsh(S, k) == 2 * k for k in range(1, min(x, L - x) + 1)), "two-run D(S,k) = 2k")
            if L >= 31:
                chk(Dsh(S, 1) == 2 < tau0(L) and math.gcd(1, L) == 1 and L > 8, "outside H_NP0")
    dd = 9 if not MUT else 7
    nd, qd = EDN[dd]
    chk(not (2 * 512 * 40 * nd * 10000 >= 6932 * (3 * 40 + 18) * qd), "d = %d not admitted at b = 40" % dd)


BLOCKS = [("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("E", blk_E), ("F", blk_F),
          ("G", blk_G), ("H", blk_H), ("I", blk_I), ("J", blk_J)]


def main():
    t0 = time.time()
    failed = []
    for name, fn in BLOCKS:
        t = time.time()
        try:
            fn()
            print("[%s] ok (%.1fs)" % (name, time.time() - t))
        except Bad as e:
            failed.append(name)
            print("[%s] FAIL: %s" % (name, e))
    for s in SIMS:
        print("  sim: " + s)
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (len(failed), len(BLOCKS)))
        sys.exit(1 if len(failed) == len(BLOCKS) else 2)
    if failed:
        print("FAILED blocks: %s" % failed)
        sys.exit(1)
    print("OK: %d checks passed (%d blocks, %.0fs)" % (NCHK, len(BLOCKS), time.time() - t0))


if __name__ == "__main__":
    main()
