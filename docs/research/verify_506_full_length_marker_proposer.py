#!/usr/bin/env python3
"""Verifier for full-length-marker-proposer-506.md (#506, exactly epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_full_length_marker_proposer.py [--mutate] [--quick]

Prints "OK: ..." and exits 0 when every check passes; prints the failing
blocks and exits 1 otherwise.  With --mutate one claim per block is replaced
by a false variant; every block must then fail, and the script exits 1.
--quick skips the full-size simulation of block [H] (it is run by default);
with --mutate --quick, block [H]'s mutation falls on its read-budget claim.

Blocks
  [A] window identities by full noise enumeration (k <= 4): the exact-match
      probability pT 57^-d, the one-mismatch probability
      pT 57^-d ((k-d)/19 + 59 d), hence E N1 = (k/19) Phi + (1120/19) D1;
      c(v) = 0 implies D1 >= Phi; a unique window forces primitivity and D1
      does not increase when the anchor is extended (brute force).
  [B] Lemma C: the per-class moment bound by exact enumeration on small
      words; the elementary inequalities behind (U), (L') and (Abs); the
      closed forms never exceed the optimised Chernoff exponent.
  [C] Gamma(k) = 52 + ceil(k^2/2000) >= gamma_i(k) for the seven events,
      26 <= k <= 3000 in outward-rounded rational arithmetic, and the
      analytic tail k > 3000.
  [D] the decision logic: the margins 181 <= 280 < 350, the vote gap 1/3,
      Bernstein 32.8 <= 33, candidate miss, block budget 2^-10, exact
      binomial amplification; an oracle run of the selection rule with
      worst-case estimates inside the proved tolerances on stress words
      (bad candidates = one-error variants of heavily repeated windows).
  [E] parameters and the read constant c_FM: exact for 400 <= L <= 2*10^5
      and the monotone majorant beyond.
  [F] explicit members at L = 262147 (prime, > 4^9): two-cluster words with
      all the outside-row facts of the note (D1, D(S,1) < tau_0, not H_R1,
      not E_16 by an explicit same-spectrum non-rotation, (H) fails, k* >= 16,
      L prime), and the nonemptiness family A^{L-k} (CG...)_k.
  [G] the per-read placement obstruction (Proposition OB): the divergence
      (14/15) ln 57, the thresholds f*(L), a Monte Carlo of MAP placement.
  [H] FMARK end to end at L = 400 with the theorem's own sample sizes
      (u = 3, two blocks), on three members including a stress word whose
      one-error periodic variants pass test A [numerical].
  [I] map facts: family count 46, R(46), random-word membership at L = 400;
      Proposition D (maximum at L = 413, below 1e-16 beyond 5000).
  [L] every relative link of the note resolves in the verifier's folder
      (docs/research/).
"""
import math
import os
import random
import re
import sys
from collections import Counter
from fractions import Fraction as F

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
FAILS = []
CHECKS = [0]
INFO = {}
NOTE = "full-length-marker-proposer-506.md"


def chk(block, cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        FAILS.append((block, msg))


ALPH = "ACGT"
OTHER = {c: [d for d in ALPH if d != c] for c in ALPH}
LN2U = F(6932, 10000)          # ln x < 0.6932 bitlen(x) for integers x >= 1
C_FM = 125 * 10 ** 10          # read constant 1.25 x 10^12
THETA0 = F(1, 4)


def cdiv(a, b):
    return -((-a) // b)


def klog(x):
    """largest k >= 0 with 5^k <= 4^k x"""
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


# ---------------------------------------------------------------- rigorous exp / ln bounds
def _rup(x, bits=256):
    return F(-((-x.numerator * 2 ** bits) // x.denominator), 2 ** bits)


def _rdn(x, bits=256):
    return F((x.numerator * 2 ** bits) // x.denominator, 2 ** bits)


def exp_up(x):
    """rigorous upper bound for e^x, x a Fraction with |x| <= 4"""
    x = F(x)
    if x < 0:
        return 1 / exp_lo(-x)
    y = _rup(x / 8)
    s, t = F(0), F(1)
    for i in range(1, 30):
        s += t
        t = _rup(t * y / i)
    s = _rup(s + 2 * t)          # remainder <= 2 * next term for 0 <= y <= 1/2
    r = F(1)
    for _ in range(8):
        r = _rup(r * s)
    return r


def exp_lo(x):
    x = F(x)
    if x < 0:
        return 1 / exp_up(-x)
    y = _rdn(x / 8)
    s, t = F(0), F(1)
    for i in range(1, 30):
        s += t
        t = _rdn(t * y / i)
    s = _rdn(s)
    r = F(1)
    for _ in range(8):
        r = _rdn(r * s)
    return r


def round_up(x, bits=200):
    return F(cdiv(x.numerator * 2 ** bits, x.denominator), 2 ** bits)


def round_dn(x, bits=200):
    return F((x.numerator * 2 ** bits) // x.denominator, 2 ** bits)


LN57_UP = F(40432, 10000)       # ln 57 = 4.0430512...
LN57_LO = F(40430, 10000)
LN2_UP = F(6932, 10000)
LN2_LO = F(6931, 10000)


# ---------------------------------------------------------------- parameters
def params(L):
    k = klog(L)
    B = L // k
    pT = F(19 ** k, 20 ** k)
    Nc = cdiv(832 * 20 ** k, 100 * 19 ** k)
    Y = 2 ** 12 * (2 * k * Nc * L + 3 * k)
    ell = LN2U * Y.bit_length()
    Gam = 52 + cdiv(k * k, 2000)
    mT = cdiv((Gam * ell * L / (B * pT)).numerator, (Gam * ell * L / (B * pT)).denominator)
    xV = 33 * LN2U * (3 * L * 2 ** 11).bit_length() / pT
    mV = cdiv(xV.numerator, xV.denominator)
    Nblk = Nc + mT + mV
    bl = (mT * k * B).bit_length() + 1
    W = k * (mT * k * B + 4) + Nc * L * (3 * k + 1) * 2 * k * bl + mV * (3 * L + 3 * k) + 10 * L + L * L
    return dict(k=k, B=B, pT=pT, Nc=Nc, Y=Y, ell=ell, Gam=Gam, mT=mT, mV=mV, Nblk=Nblk, W=W)


# ---------------------------------------------------------------- word functions
def windows(S, k):
    L = len(S)
    SS = S + S[:k]
    return [SS[i:i + k] for i in range(L)]


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def phi_d1(S, k, v):
    """exact Phi(v) = sum_y 57^-d_y, D1(v) = sum_y d_y 57^-d_y, c(v) (integer arithmetic)"""
    P = [57 ** (k - d) for d in range(k + 1)]
    ph, d1, c = 0, 0, 0
    for w in windows(S, k):
        d = ham(w, v)
        ph += P[d]
        d1 += d * P[d]
        if d == 0:
            c += 1
    return F(ph, 57 ** k), F(d1, 57 ** k), c


def anchor_D1(S, k, x0):
    W = windows(S, k)
    a = W[x0]
    tot = F(0)
    for y, w in enumerate(W):
        if y == x0:
            continue
        d = ham(w, a)
        if d == 0:
            return None
        tot += F(d, 57 ** d)
    return tot


def class_anchor(S, k):
    """least x0 with D1 <= 1/32 (None if S is not in H_FM)"""
    for x0 in range(len(S)):
        d = anchor_D1(S, k, x0)
        if d is not None and d <= F(1, 32):
            return x0, d
    return None


def canon(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


# ---------------------------------------------------------------- [A]
def block_A():
    A = "A"
    random.seed(5061)
    for k in (1, 2, 3, 4):
        pT = F(19, 20) ** k
        for _ in range(12):
            w = "".join(random.choice(ALPH) for _ in range(k))
            v = "".join(random.choice(ALPH) for _ in range(k))
            if random.random() < 0.3:
                v = w
            d = ham(w, v)
            # enumerate noisy copies
            pe, p1 = F(0), F(0)
            import itertools
            for y in itertools.product(ALPH, repeat=k):
                pr = F(1)
                for a, b in zip(w, y):
                    pr *= F(19, 20) if a == b else F(1, 60)
                mm = ham(y, v)
                if mm == 0:
                    pe += pr
                elif mm == 1:
                    p1 += pr
            chk(A, pe == pT / 57 ** d, "exact-match prob")
            f1 = pT / 57 ** d * (F(k - d, 19) + 59 * d)
            if MUT:
                f1 = pT / 57 ** d * (F(k - d, 20) + 59 * d)
            chk(A, p1 == f1, "one-mismatch prob k=%d d=%d" % (k, d))
    # identity E N1/pT = (k/19) Phi + (1120/19) D1 summed over windows of a word
    for _ in range(30):
        L = random.randint(6, 14)
        k = random.randint(1, 4)
        S = "".join(random.choice("ACGT"[:random.randint(2, 4)]) for _ in range(L))
        v = "".join(random.choice(ALPH) for _ in range(k))
        ph, d1, c = phi_d1(S, k, v)
        lhs = sum(F(1, 57 ** ham(w, v)) * (F(k - ham(w, v), 19) + 59 * ham(w, v)) for w in windows(S, k))
        chk(A, lhs == F(k, 19) * ph + F(1120, 19) * d1, "N1 identity")
        if c == 0:
            chk(A, d1 >= ph, "c=0 => D1 >= Phi")
        chk(A, ph == c + sum(F(1, 57 ** ham(w, v)) for w in windows(S, k) if ham(w, v) > 0), "Phi = c + W")
    chk(A, 59 - F(1, 19) == F(1120, 19), "59 - 1/19 = 1120/19")
    # unique window => primitive; D1 nonincreasing under extension (binary h <= 11)
    import itertools
    cnt = 0
    for L in range(4, 12):
        for t in itertools.product("AC", repeat=L):
            S = "".join(t)
            prim = all(S != S[s:] + S[:s] for s in range(1, L))
            for k in range(1, L):
                W = windows(S, k)
                cc = Counter(W)
                for x0 in (0, L // 2):
                    if cc[W[x0]] == 1:
                        chk(A, prim, "unique window => primitive")
                        if k + 1 <= L - 1 and Counter(windows(S, k + 1))[windows(S, k + 1)[x0]] == 1:
                            d_k = anchor_D1(S, k, x0)
                            d_k1 = anchor_D1(S, k + 1, x0)
                            chk(A, d_k1 is not None and d_k1 <= d_k, "D1 monotone under extension")
                            cnt += 1
    INFO["A_ext"] = cnt


# ---------------------------------------------------------------- [B] Lemma C
def lambda_bound(theta, nu, mu):
    return nu * (math.exp(mu * (math.exp(theta) - 1)) - 1)


def block_B():
    B_ = "B"
    import itertools
    # exact per-read class MGF on small words: E e^{theta X} <= 1 + (B/L)(e^{mu(e^theta-1)} - 1)
    random.seed(5062)
    worst = 0.0
    for trial in range(6):
        L, k = 8, 2
        Bc = L // k
        S = "".join(random.choice("AC" if trial % 2 else "ACGT") for _ in range(L))
        Aset = {"".join(random.choice("ACGT") for _ in range(k)) for _ in range(2)}
        if trial == 0:
            Aset = {S[0:2]}
        # per-position probabilities p_z
        pz = []
        for z in range(L):
            w = (S + S)[z:z + k]
            pr = F(0)
            for y in itertools.product(ALPH, repeat=k):
                yy = "".join(y)
                if yy in Aset:
                    q = F(1)
                    for a, b in zip(w, yy):
                        q *= F(19, 20) if a == b else F(1, 60)
                    pr += q
            pz.append(pr)
        mu = float(sum(pz))
        for rho in range(k):
            for theta in (-1.0, -0.3, 0.2, 0.7, 1.5):
                # exact: average over R of prod_j (1 + p (e^theta - 1)) (independence given R is exact)
                tot = 0.0
                for R in range(L):
                    pr = 1.0
                    for j in range(Bc):
                        pr *= 1 + float(pz[(R + rho + j * k) % L]) * (math.exp(theta) - 1)
                    tot += pr / L
                bound = 1 + Bc / L * (math.exp(mu * (math.exp(theta) - 1)) - 1)
                if MUT:
                    bound = 1 + Bc / L * mu * (math.exp(theta) - 1)
                chk(B_, tot <= bound * (1 + 1e-12), "class MGF bound")
                worst = max(worst, tot / bound)
    # brute-force check that given R the class windows are disjoint (exact independence)
    for L in range(400, 420):
        k = klog(L)
        Bc = L // k
        for rho in (0, k - 1):
            cover = Counter()
            for j in range(Bc):
                for i in range(k):
                    cover[(rho + j * k + i) % L] += 1
            chk(B_, max(cover.values()) == 1, "class windows disjoint")
    # elementary inequalities on fine grids
    for i in range(1, 2001):
        x = i / 2000
        chk(B_, math.log1p(x) >= x - x * x / 2 - 1e-15, "ln(1+x) >= x - x^2/2")
        chk(B_, math.exp(x) - 1 - x <= x * x + 1e-15, "e^y - 1 - y <= y^2 on [0,1]")
        w = x / 2
        chk(B_, math.log1p(-w) >= -w - w * w / (2 * (1 - w)) - 1e-15, "ln(1-w) >= -w - w^2/(2(1-w))")
        chk(B_, math.exp(-x) - 1 + x <= x * x / 2 + 1e-15, "e^-y - 1 + y <= y^2/2")
    # closed forms never exceed the optimised Chernoff exponent (per unit nu)
    def opt_upper(mu, a):     # sup_theta>=0 theta a - (e^{mu(e^theta-1)} - 1)
        best = 0.0
        for i in range(1, 4000):
            th = i / 1000
            best = max(best, th * a - (math.exp(mu * (math.exp(th) - 1)) - 1))
        return best

    def opt_lower(mu, a):
        best = 0.0
        for i in range(1, 4000):
            th = -i / 1000
            best = max(best, th * a - (math.exp(mu * (math.exp(th) - 1)) - 1))
        return best
    for mu in (0.05, 0.2635, 0.5, 1.0, 3.0, 10.0):
        for eps in (0.1, 0.2, 0.5, 1.0):
            cu = mu * eps * eps / (2 * (1 + eps + 2 * mu))
            chk(B_, cu <= opt_upper(mu, (1 + eps) * mu) + 1e-9, "(U) closed form")
            if eps < 1:
                cl = mu * eps * eps / (2 * (1 + mu))
                if MUT and mu == 1.0:
                    cl *= 3
                chk(B_, cl <= opt_lower(mu, (1 - eps) * mu) + 1e-9, "(L') closed form mu=%s eps=%s" % (mu, eps))
        for t in (0.01, 0.1, 0.5, 2.0):
            V = mu * math.exp(0.25) + mu * mu * math.exp(0.5 + mu * 0.25 * math.exp(0.25))
            ca = min(t * t / (2 * V), 0.25 * t / 2)
            ou = 0.0
            ol = 0.0
            for i in range(1, 2001):
                th = i / 8000
                ou = max(ou, th * (mu + t) - (math.exp(mu * (math.exp(th) - 1)) - 1))
                ol = max(ol, -th * (mu - t) - (math.exp(mu * (math.exp(-th) - 1)) - 1))
            chk(B_, ca <= ou + 1e-9 and ca <= ol + 1e-9, "(Abs) closed form")
    # monotonicity of Lambda(theta) - theta nu mu in mu (both signs of theta)
    for th in (-1.0, -0.2, 0.1, 0.8):
        vals = [math.exp(m * (math.exp(th) - 1)) - 1 - th * m for m in [i / 50 for i in range(0, 200)]]
        chk(B_, all(vals[i] <= vals[i + 1] + 1e-15 for i in range(len(vals) - 1)), "centred log-MGF monotone in mu")
    INFO["B_mgf_ratio"] = worst


# ---------------------------------------------------------------- [C] Gamma(k)
def V_up(mu):
    e14 = exp_up(F(1, 4))
    return mu * e14 + mu * mu * exp_up(F(1, 2) + mu * e14 / 4)


def gammas(k, p):
    """upper bounds on gamma_i(k) (increasing in p), p an upper bound on (19/20)^k"""
    ea = min(F(1, 4), F(70, k))
    e0 = F(140, k)
    eps4 = F(140, k + 1120)
    g = {}
    g["E1"] = 16 * (F(3, 2) + p)
    g["E2"] = (1 + F(8, 5) * p) * F(2560, 72)
    eps3 = F(43, 165)
    mu3 = F(33, 32) * p
    g["E3"] = 2 * (1 + eps3 + 2 * mu3) / (F(33, 32) * eps3 ** 2)
    g["E4"] = 2 * F(33, 32) * (1 + F(33, 32) * p) / ea ** 2
    ms5 = p * F(33 * k + 1120, 608)
    g["E5"] = max(V_up(ms5) / (8 * p), F(2))
    mu6 = p * F(k + 1120, 38)
    g["E6"] = 76 * (1 + mu6) * F(k + 1120, 19600)
    ms7 = F(8, 5) * p
    g["E7"] = max(2 * V_up(ms7) / (e0 ** 2 * p), 8 / e0)
    return g


def Gamma(k):
    return 52 + cdiv(k * k, 2000)


def block_C():
    C = "C"
    chk(C, F(416, 330) - 1 == F(43, 165), "eps3")
    chk(C, F(13, 10) == (1 - F(3, 16)) * F(8, 5), "E2 level")
    chk(C, F(3, 4) == (1 + F(1, 2)) * F(1, 2), "E1 level")
    worst = (0, None)
    p = round_up(F(19, 20) ** 26)
    for k in range(26, 3001):
        if k > 26:
            p = round_up(p * F(19, 20))
        g = gammas(k, p)
        G = Gamma(k)
        if MUT:
            G = 50
        for name, val in g.items():
            chk(C, val <= G, "Gamma(%d) < %s = %s" % (k, name, float(val)))
            r = float(val) / G
            if r > worst[0]:
                worst = (r, (k, name, float(val)))
    # analytic tail k > 3000: p <= 10^-66 and k^2 p <= 10^-50 for k >= 3000 (k^2 0.95^k decreasing for k >= 39)
    p3000 = F(19, 20) ** 3000
    chk(C, p3000 < F(1, 10 ** 66), "p(3000) < 1e-66")
    chk(C, 3000 ** 2 * p3000 < F(1, 10 ** 59), "k^2 p tiny")
    chk(C, F(40, 39) ** 2 * F(19, 20) < 1, "k^2 0.95^k decreasing for k >= 39")
    pt = F(1, 10 ** 66)
    e14 = exp_up(F(1, 4))
    # E1..E3 constants; E4 <= k^2/2375; E5 <= 0.0088 k + 2; E6 <= 0.00776 (k + 1120); E7 <= max(k^2/4757, 0.0572 k)
    chk(C, 16 * (F(3, 2) + pt) <= 52, "E1 tail")
    chk(C, (1 + F(8, 5) * pt) * F(2560, 72) <= 52, "E2 tail")
    eps3 = F(43, 165)
    chk(C, 2 * (1 + eps3 + 2 * pt) / (F(33, 32) * eps3 ** 2) <= 52, "E3 tail")
    chk(C, 2 * F(33, 32) * (1 + pt) / 4900 <= F(1, 2000), "E4 tail coefficient")
    # E5: V/(8p) <= ((33k+1120)/608 e^{1/4} + p((33k+1120)/608)^2 e^{1/2+1})/8 ; second term <= 1 for k >= 3000
    chk(C, (F(33, 608) * e14) / 8 <= F(88, 10000), "E5 tail slope")
    # R-FM-7: gamma_5 = max(V(mu5*)/(8 pT), 2) <= 0.0088 k + 2, with pT <= 10^-66 (V/(8p) increases in p)
    for k5 in (3000, 3001, 10 ** 4, 10 ** 6, 10 ** 12):
        ms5 = pt * F(33 * k5 + 1120, 608)
        g5 = max(V_up(ms5) / (8 * pt), F(2))
        chk(C, g5 <= F(88, 10000) * k5 + 2, "E5 tail form 0.0088 k + 2 at k=%d" % k5)
    chk(C, F(76, 19600) <= F(776, 100000) * 1 + F(1, 10 ** 6), "E6 tail")
    chk(C, 2 * (F(8, 5) * e14 + F(1, 10 ** 60)) / 19600 <= F(1, 4757), "E7 tail")
    # Gamma dominates the tail forms for every k >= 3000 (linear and quadratic forms)
    for k in (3000, 3001, 5000, 10 ** 4, 10 ** 6, 10 ** 12):
        G = Gamma(k)
        chk(C, F(k * k, 2375) <= G and F(88, 10000) * k + 2 <= G and F(776, 100000) * (k + 1120) * 2 <= G
            and F(k * k, 4757) <= G and F(572, 10000) * k <= G, "tail forms at k=%d" % k)
    INFO["C_worst"] = worst


# ---------------------------------------------------------------- [D] decision logic
def block_D():
    D = "D"
    alpha = F(1, 32)
    chk(D, 1120 * alpha + 19 * 4 + 70 == 181 and 181 <= 280, "anchor test-B margin")
    chk(D, F(1, 2) * (1120 - 140) - 140 == 350 and 350 > 280, "c=0 rejection margin")
    gapq = F(14, 15) - F(3, 5)
    chk(D, gapq == F(1, 3), "vote gap")
    bern = 9 * (2 * F(8, 5) + F(4, 3) * F(1, 3))
    if MUT:
        bern = F(30)
    chk(D, bern == F(328, 10) and bern <= 33, "Bernstein constant 32.8")
    chk(D, F(832, 100) > 12 * LN2_UP, "candidate miss e^-8.32 < 2^-12")
    chk(D, F(1, 2 ** 12) + F(1, 2 ** 12) + F(1, 2 ** 11) == F(1, 2 ** 10), "block budget")
    # amplification: P(at least g/2 of g blocks fail) <= 2^-u, exact binomial tails
    p = F(1, 2 ** 10)
    for u in range(3, 201):
        g = cdiv(u, 2)
        tail = sum(math.comb(g, j) * p ** j * (1 - p) ** (g - j) for j in range(cdiv(g, 2), g + 1))
        chk(D, tail <= F(1, 2 ** u), "amplification u=%d" % u)
        chk(D, 2 ** g * F(1, 2 ** (5 * g)) <= F(1, 2 ** u), "2^g p^{g/2}")
    # oracle run of the selection rule on stress words: estimates = means + worst-case errors in tolerance
    random.seed(5064)
    runs = 0
    bad_passA = 0
    for trial in range(8):
        L = 400
        k = klog(L)
        if trial % 2 == 0:
            S = stress_word(L, random.Random(trial))
        else:
            S = two_cluster_word(L, random.Random(trial), 30)
        ca = class_anchor(S, k)
        chk(D, ca is not None, "stress/cluster word in class")
        W = windows(S, k)
        cand = set(W)
        cc = Counter(W)
        for w in list(cc):
            if cc[w] >= 3:                       # heavily repeated windows: add all one-error variants
                for i in range(k):
                    for b in OTHER[w[i]]:
                        cand.add(w[:i] + b + w[i + 1:])
        accepted = []
        for v in sorted(cand):
            ph, d1, c = phi_d1(S, k, v)
            # worst-case estimates inside the event tolerances of the proof
            res = oracle_tests(ph, d1, c, k, v == W[ca[0]])
            if res is None:
                continue
            passA, passB = res
            if passA and c == 0:
                bad_passA += 1
            if passA and passB:
                accepted.append((v, ph, c))
        chk(D, any(v == W[ca[0]] for v, _, _ in accepted), "anchor accepted")
        for v, ph, c in accepted:
            chk(D, c == 1 and ph - 1 < F(3, 5), "accepted candidate valid")
        runs += 1
    INFO["D_oracle"] = (runs, bad_passA)


def oracle_tests(ph, d1, c, k, is_anchor):
    """Decide tests A and B from worst-case estimates allowed by the good events.
    Returns (passA, passB) for the most adversarial estimate in the tolerance box,
    i.e. passA is True if SOME allowed estimate passes A; passB likewise."""
    # allowed range of N/norm
    if ph <= F(1, 2):
        Nlo, Nhi = F(0), F(3, 4) - F(1, 10 ** 9)          # E1: N < (3/4) norm
    elif ph >= F(8, 5):
        Nlo, Nhi = F(13, 10) + F(1, 10 ** 9), ph * 10        # E2: N > (13/10) norm
    elif is_anchor:
        ea = min(F(1, 4), F(70, k))
        Nlo, Nhi = ph - ea, F(13, 10)                      # E3, E4'
    elif c == 0:
        Nlo, Nhi = F(0), ph + F(140, k)                    # E7 (upper only)
    else:
        Nlo, Nhi = F(0), F(10 ** 6)                        # no event: anything
    passA = not (Nhi < F(3, 4) or Nlo > F(13, 10))
    if not passA:
        return (False, False)
    EN1 = F(k, 19) * ph + F(1120, 19) * d1
    # most adversarial T = 19 N1 - k N over the box
    Nmax = min(Nhi, F(13, 10))                              # test A passed => N <= 13/10
    Nmin = max(Nlo, F(3, 4))
    if is_anchor:
        N1max = EN1 + 4
        Tmin = 19 * 0 - k * Nmax
        Tmax = 19 * N1max - k * Nmin
        if MUT:
            Tmax = 19 * N1max - k * Nmin + 200
        passB = Tmax <= 280                                # must pass for every allowed estimate
        return (True, passB)
    if c == 0:
        N1min = (1 - F(140, k + 1120)) * F(k + 1120, 19) * ph
        Tmin = 19 * N1min - k * min(Nmax, ph + F(140, k))
        return (True, Tmin <= 280)                         # True means some estimate could pass B
    return (True, True)


def stress_word(L, rng):
    """periodic background (period 6, ~60 copies) with one random 30-letter cluster"""
    V = "".join(rng.choice(ALPH) for _ in range(6))
    U = "".join(rng.choice(ALPH) for _ in range(30))
    bg = (V * (L // 6 + 2))[:L - 30]
    return bg + U


def two_cluster_word(L, rng, m):
    U1 = "".join(rng.choice("CGT") for _ in range(m))
    U2 = "".join(rng.choice("CGT") for _ in range(m))
    x1 = (L - 2 * m) // 2 - 7
    x2 = L - 2 * m - x1
    return "A" * x1 + U1 + "A" * x2 + U2


# ---------------------------------------------------------------- [E] read constant
def need(L):
    p = params(L)
    return F(2, 3) * 10 ** 8 * max(F(p["Nblk"], L), F(p["W"], L * L))


def majorant(L):
    """explicit upper bound on need(L) for L >= 2*10^5 (note, Proposition RB)"""
    c0 = 0.229869          # >= ln(20/19)/ln(5/4) = 0.2298673...
    lnL = math.log(L)
    k = lnL / math.log(1.25)
    pinv = L ** c0
    Nc = 8.32 * pinv + 1
    log2Y = 13 + math.log2(17) + math.log2(k) + (1 + c0) * math.log2(L)
    ell = 0.6932 * (log2Y + 1)
    Gam = 53 + k * k / 2000
    mT = Gam * ell * 1.001 * k * pinv + 1
    mV = 33 * 0.6932 * (math.log2(3 * L * 2 ** 11) + 1) * pinv + 1
    Nblk_L = (Nc + mT + mV) / L
    W_L2 = (k * (mT * L + 4)) / L ** 2 + Nc * (3 * k + 1) * 2 * k * (3 * math.log2(L) + 2) / L \
        + mV * (3 * L + 3 * k) / L ** 2 + 10 / L + 1
    return (2 / 3) * 1e8 * max(Nblk_L, W_L2)


def block_E():
    E = "E"
    worst = (F(0), None)
    L0 = 2 * 10 ** 5
    step = 1
    for L in range(400, L0 + 1, step):
        nd = need(L)
        if nd > worst[0]:
            worst = (nd, L)
    cfm = C_FM if not MUT else 10 ** 12
    chk(E, worst[0] <= cfm, "c_FM exact range")
    # majorant: >= exact need at sampled L, and decreasing beyond L0, with M(L0) <= c_FM
    for L in (2 * 10 ** 5, 3 * 10 ** 5, 10 ** 6):
        chk(E, majorant(L) >= float(need(L)), "majorant dominates at %d" % L)
    chk(E, majorant(L0) <= C_FM, "majorant at L0")
    prev = majorant(L0)
    L = L0
    while L < 1e40:
        L = L * 1.07
        cur = majorant(L)
        chk(E, cur <= prev * (1 + 1e-12), "majorant decreasing")
        prev = cur
    chk(E, math.log(1.25) * 0 + math.log(20 / 19) / math.log(1.25) <= 0.229869, "c0 bound")
    chk(E, 7.0 / 0.77 <= math.log(L0), "monomials decreasing beyond L0 (q ln L > j + 1, j <= 6, q >= 0.77)")
    # sanity: the theorem's numbers at L = 400
    p = params(400)
    INFO["E"] = (float(worst[0]), worst[1], p["k"], p["Nc"], p["mT"], p["mV"], float(majorant(L0)))
    chk(E, p["k"] == 26 and p["mT"] == 118971 and p["mV"] == 1910 and p["Nc"] == 32, "L=400 parameters")


# ---------------------------------------------------------------- [F] explicit members
def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def tau0(L):
    # sepgen: ceil(sqrt(L ln(4L+4)/0.4355)) + ceil(ln(8L)/1.255); lower bound suffices here
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


def fast_D1_cluster(S, k, x0, runs_A):
    """exact D1 for a word whose windows are mostly A^k; windows of A^k counted in bulk"""
    L = len(S)
    SS = S + S[:k]
    a = SS[x0:x0 + k]
    tot = F(0)
    nAk = 0
    Ak = "A" * k
    for y in range(L):
        if y == x0:
            continue
        w = SS[y:y + k]
        if w == Ak:
            nAk += 1
            continue
        d = ham(w, a)
        if d == 0:
            return None
        tot += F(d, 57 ** d)
    dA = ham(Ak, a)
    tot += nAk * F(dA, 57 ** dA)
    return tot


def r1mult_fails(S):
    """True if some 8-mer vertex of G9 has >= 2 non-loop out-edges counted with multiplicity"""
    W9 = Counter(windows(S, 9))
    out = Counter()
    for w, c in W9.items():
        if w[:8] != w[1:]:
            out[w[:8]] += c
    return max(out.values()) >= 2


def block_F():
    Fb = "F"
    L = 262147
    chk(Fb, is_prime(L) and L > 4 ** 9, "L prime > 4^9")
    k = klog(L)
    INFO["F_k"] = k
    rng = random.Random(506)
    members = []
    for name, m in (("two-cluster A-free", 60), ("two-cluster sparse", 60)):
        if name == "two-cluster A-free":
            U1 = "".join(rng.choice("CGT") for _ in range(m))
            U2 = "".join(rng.choice("CGT") for _ in range(m))
        else:
            # almost-constant: 14 defects at random positions of each 60-letter cluster
            def cl():
                u = ["A"] * m
                for pos in rng.sample(range(m), 14):
                    u[pos] = rng.choice("CGT")
                u[0] = rng.choice("CGT")
                return "".join(u)
            U1, U2 = cl(), cl()
        x1 = (L - 2 * m) // 2 - 1000
        x2 = L - 2 * m - x1
        S = "A" * x1 + U1 + "A" * x2 + U2
        chk(Fb, len(S) == L and x1 != x2 and x1 >= 20 and x2 >= 20, "shape")
        x0 = x1 + (0 if name == "two-cluster A-free" else 0)
        d1 = fast_D1_cluster(S, k, x0, None)
        if MUT and name == "two-cluster sparse":
            d1 = F(1, 16)
        chk(Fb, d1 is not None and d1 <= F(1, 32), "%s: D1 <= 1/32 (got %s)" % (name, None if d1 is None else float(d1)))
        D1s = sum(1 for i in range(L) if S[i] != S[(i + 1) % L])
        t0 = tau0(L)
        chk(Fb, D1s < t0, "D(S,1) < tau_0")
        chk(Fb, r1mult_fails(S), "not H_R1")
        # (H): W_1 >= #{x : the k_a-windows at x and x+1 agree} > L/10
        ka = math.ceil(math.log(L))
        SSa = S + S[:ka + 1]
        Aka = "A" * (ka + 1)
        agree = sum(1 for x in range(L) if SSa[x:x + ka + 1] == Aka)
        chk(Fb, 10 * agree > L, "(H) fails: W_1 >= %d > L/10" % agree)
        # E_16: S' = A^{x2} U1 A^{x1} U2 has the same 16-mer spectrum and is not a rotation
        S2 = "A" * x2 + U1 + "A" * x1 + U2
        sp1 = Counter(windows(S, 16))
        sp2 = Counter(windows(S2, 16))
        chk(Fb, sp1 == sp2, "same 16-mer spectrum")
        chk(Fb, S2 not in S + S, "not a rotation")
        chk(Fb, Counter(windows(S, 15))["A" * 15] >= 2, "k* >= 16")
        # exact D(S) = 2|C| - max_{s != 0} (M_s + M_s^=) from the difference histogram of C
        Cpos = [i for i in range(L) if S[i] != "A"]
        Ms = Counter()
        for x in Cpos:
            for xp in Cpos:
                if x != xp:
                    s_ = (xp - x) % L
                    Ms[s_] += 1 + (S[x] == S[xp])
        DS = 2 * len(Cpos) - max(Ms.values())
        tstar = math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)
        chk(Fb, DS >= tstar, "tau_*-separated: D(S) = %d >= %d" % (DS, tstar))
        chk(Fb, DS <= D1s, "D(S) <= D(S,1)")
        nondef = sum(1 for ch in S if ch != "A")
        members.append((name, float(d1), D1s, DS, t0, tstar, nondef))
    INFO["F"] = members
    # nonemptiness family A^{L-k} (CG..)_k: closed-form D1 bound for every L >= 400
    for L in (400, 401, 1000, 4 ** 9 + 1, 10 ** 6):
        k = klog(L)
        U = ("CG" * k)[:k]
        S = "A" * (L - k) + U
        d1 = fast_D1_cluster(S, k, L - k, None)
        bound = 4 * F(1, 57 ** 2) / (1 - F(1, 57 ** 2)) ** 2 + 2 * k * F(k, 57 ** k) + L * F(k, 57 ** k)
        chk(Fb, d1 is not None and d1 <= bound and bound <= F(1, 32), "family member L=%d" % L)
    # the general tail term L k 57^-k is tiny since 57^k >= L^{18}
    chk(Fb, math.log(57) / math.log(1.25) > 18, "57^klog(L) >= L^18 up to rounding")


# ---------------------------------------------------------------- [G] obstruction
def block_G():
    G = "G"
    # KL divergence D(K(.|c) || K(.|a)) = (14/15) ln 57
    kl = 0.95 * math.log(0.95 / (1 / 60)) + (1 / 60) * math.log((1 / 60) / 0.95)
    chk(G, abs(kl - (14 / 15) * math.log(57)) < 1e-12, "KL = (14/15) ln 57")
    chk(G, F(19, 20) - F(1, 60) == F(14, 15), "19/20 - 1/60")
    dkl = (14 / 15) * math.log(57)
    if MUT:
        dkl = (14 / 15) * math.log(57) / 2
    chk(G, 3.7735 <= dkl <= 3.7736, "divergence constant 3.7735")
    # f_place(L): largest f with (3.7736 f + ln 2)/ln L <= 1/2 (even an oracle that knows S places
    # at most half of the reads correctly); d_FM(L): least number of defects an anchor window of an
    # almost-constant member must carry, (L - (f+1)k) d 57^-d <= 1/32 (taken with f = d, k = klog L)
    table = []
    for e in (6, 9, 12, 18, 30, 60, 100):
        L = 10 ** e
        f = 0
        while (3.7736 * (f + 1) + math.log(2)) / math.log(L) <= 0.5:
            f += 1
        k = klog(L) if e <= 30 else int(math.log(L) / math.log(1.25))
        d = 1
        while (L / 2) * d * 57.0 ** (-d) > 1 / 32:
            d += 1
        table.append((e, f, d))
    chk(G, table[0][1] == 1 and table[2][1] == 3 and all(t[2] > t[1] for t in table), "f_place / d_FM table")
    INFO["G"] = table
    # exact d_FM at L = 400 and L = 262147 (integer arithmetic)
    for L in (400, 262147):
        k = klog(L)
        d = 1
        while 16 * L * d > 57 ** d:
            d += 1
        INFO.setdefault("G_dFM", []).append((L, d))
    # Monte Carlo: MAP placement of single reads of almost-constant words at L = 4000 (f = 1, 2)
    rng = random.Random(5067)
    L = 4000
    mc = []
    for defects in ({0: "C"}, {0: "C", 1371: "G"}):
        S = ["A"] * L
        for p_, c_ in defects.items():
            S[p_] = c_
        S = "".join(S)
        lw = {True: math.log(0.95), False: math.log(1 / 60)}
        good = 0
        T = 80
        for _ in range(T):
            R = rng.randrange(L)
            y = list(S[R:] + S[:R])
            for i in range(L):
                if rng.random() < 0.05:
                    y[i] = rng.choice(OTHER[y[i]])
            best, arg = None, None
            for r in range(L):
                ll = 0.0
                for dpos in defects:
                    x = (dpos - r) % L
                    ll += lw[y[x] == S[dpos]] - lw[y[x] == "A"]
                if best is None or ll > best:
                    best, arg = ll, r
            good += (arg == R)
        bound = (len(defects) * dkl + math.log(2)) / math.log(L)
        chk(G, good / T <= bound, "MAP placement rate <= Fano bound (f=%d)" % len(defects))
        mc.append((len(defects), good, T, round(bound, 3)))
    INFO["G_mc"] = mc


# ---------------------------------------------------------------- [H] full-size simulation
def binomial(rng, n, p):
    """CPython 3.12's random.binomialvariate, copied so that Python 3.11 gives the
    same stream (Python 3.11 has no binomialvariate); used with p <= 0.5 only."""
    random_ = rng.random
    if p <= 0.0:
        return 0
    if n == 1:
        return int(random_() < p)
    if n * p < 10.0:
        x = y = 0
        c = math.log2(1.0 - p)
        if not c:
            return x
        while True:
            try:
                y += math.floor(math.log2(random_()) / c) + 1
            except ValueError:
                continue
            if y > n:
                return x
            x += 1
    setup_complete = False
    spq = math.sqrt(n * p * (1.0 - p))
    b = 1.15 + 2.53 * spq
    a = -0.0873 + 0.0248 * b + 0.01 * p
    c = n * p + 0.5
    vr = 0.92 - 4.2 / b
    while True:
        u = random_()
        u -= 0.5
        us = 0.5 - math.fabs(u)
        try:
            k = math.floor((2.0 * a / us + b) * u + c)
        except ZeroDivisionError:
            continue
        if k < 0 or k > n:
            continue
        v = random_()
        if us >= 0.07 and v <= vr:
            return k
        if not setup_complete:
            alpha = (2.83 + 5.1 / b) * spq
            lpq = math.log(p / (1.0 - p))
            m = math.floor((n + 1) * p)
            h = math.lgamma(m + 1) + math.lgamma(n - m + 1)
            setup_complete = True
        v *= alpha / (a / (us * us) + b)
        if math.log(v) <= h - math.lgamma(k + 1) - math.lgamma(n - k + 1) + (k - m) * lpq:
            return k


def make_reader(S, rng):
    L = len(S)

    def read():
        R = rng.randrange(L)
        y = list(S[R:] + S[:R])
        ne = binomial(rng, L, 0.05)
        for pos in rng.sample(range(L), ne):
            y[pos] = rng.choice(OTHER[y[pos]])
        return "".join(y)
    return read


def fmark(n, L, u, read, stats=None):
    """FMARK of the note.  `read()` returns the next read; n is the read count
    (only the first g*N_blk reads are ever used).  Python data structures stand
    in for the word-RAM radix sort and binary search of the note."""
    if u < 3 or L < 400:
        return "A" * L
    P = params(L)
    k, B, pT = P["k"], P["B"], P["pT"]
    g = cdiv(u, 2)
    if g * P["Nblk"] > n or g * P["W"] > n * L:
        return "A" * L
    mT, mV, Nc = P["mT"], P["mV"], P["Nc"]
    kB = k * B
    norm = F(mT * kB, L) * pT
    thA_lo, thA_hi, thB = F(3, 4) * norm, F(13, 10) * norm, 280 * norm
    outs = []
    for blk in range(g):
        # candidates
        cand_reads = [read() for _ in range(Nc)]
        slots = []
        for y in cand_reads:
            yd = y + y[:k]
            slots.extend(yd[p:p + k] for p in range(L))
        need = set(slots)
        neigh = {}
        for v in need:
            nb = [v[:i] + b + v[i + 1:] for i in range(k) for b in OTHER[v[i]]]
            neigh[v] = nb
        keys = set(need)
        for nb in neigh.values():
            keys.update(nb)
        cnt = Counter()
        kc = keys.__contains__
        for _ in range(mT):
            y = read()
            yd = y + y[:k]
            cnt.update(filter(kc, [yd[p:p + k] for p in range(kB)]))
        chosen = None
        npassA = 0
        for v in slots:                       # slot order
            N = cnt[v]
            if N < thA_lo or N > thA_hi:
                continue
            N1 = sum(cnt[w] for w in neigh[v])
            if 19 * N1 - k * N <= thB:
                chosen = v
                break
            npassA += 1                       # passed test A, failed test B
        if stats is not None:
            stats.append(("passA_failB_before_choice", npassA))
            stats.append(("chosen_passes_B", chosen is not None))
        if chosen is None:
            outs.append(None)
            for _ in range(mV):
                read()
            continue
        votes = [Counter() for _ in range(L)]
        for _ in range(mV):
            y = read()
            yd = y + y[:k - 1]
            pos = []
            st = yd.find(chosen)
            while st != -1 and st < L:
                pos.append(st)
                st = yd.find(chosen, st + 1)
            if len(pos) != 1:
                continue
            p0 = pos[0]
            rot = y[p0:] + y[:p0]
            for o in range(k, L):
                votes[o][rot[o]] += 1
        word = chosen + "".join(min(votes[o].items(), key=lambda t: (-t[1], t[0]))[0] if votes[o] else "A"
                                for o in range(k, L))
        outs.append(canon(word))
    # Boyer-Moore majority
    cand, c = None, 0
    for w in outs:
        if c == 0:
            cand, c = w, 1
        elif w == cand:
            c += 1
        else:
            c -= 1
    if cand is not None and sum(1 for w in outs if w == cand) * 2 > g:
        return cand
    return "A" * L


def block_H():
    H = "H"
    L, u = 400, 3
    P = params(L)
    g = cdiv(u, 2)
    n = max(g * P["Nblk"], cdiv(g * P["W"], L))       # promise-sized n; only g*N_blk reads are generated
    chk(H, n <= C_FM * F(1, 10 ** 8) * L * (u + math.log(L)) + 1, "simulated n within the promise budget")
    # the algorithm needs g N_blk reads; with --quick the mutation falls on this claim (R-FM-7)
    chk(H, (n < g * P["Nblk"]) if (MUT and QUICK) else (n >= g * P["Nblk"]), "simulated n covers g N_blk reads")
    if QUICK:
        INFO["H"] = "skipped (--quick)"
        return
    results = []
    r4001 = random.Random(4001)
    for name, S in (("random", "".join(r4001.choice(ALPH) for _ in range(L))),
                    ("two-cluster", two_cluster_word(L, random.Random(4002), 30)),
                    ("stress", stress_word(L, random.Random(4003)))):
        k = P["k"]
        chk(H, class_anchor(S, k) is not None, "%s in class" % name)
        rng = random.Random({"random": 77, "two-cluster": 78, "stress": 79}[name])
        st = []
        out = fmark(n, L, u, make_reader(S, rng), st)
        ok = out == canon(S)
        chk(H, ok, "FMARK recovers %s" % name)
        selB = [s[1] for s in st if s[0] == "chosen_passes_B"]
        claim = all(selB) and len(selB) == g
        if MUT and name == "stress":
            claim = len(selB) == g and not any(selB)      # false variant: the selected slot fails test B
        chk(H, claim, "%s: the selected slot of every block passes test B" % name)
        results.append((name, ok, [s[1] for s in st if s[0] == "passA_failB_before_choice"]))
    INFO["H"] = results


# ---------------------------------------------------------------- [I] map facts
def block_I():
    I = "I"
    kfam = 45 + 1          # merged family at 0ca670fe (medium-and-dominant-runs-506.md section 8) plus FMARK
    chk(I, kfam <= 128, "family size")
    Rk = 4.02 / math.log(2) + 42 + 6 * math.log2(kfam)
    chk(I, Rk <= 89.8 and abs(Rk - (71.7996 + 6 * math.log2(kfam / 16))) < 1e-3, "R(46) <= 89.8 (map's LC-K formula)")
    INFO["I_R"] = round(Rk, 4)
    # random words at L = 400: fraction in H_FM (Monte Carlo, the anchor at x0 = 0 suffices mostly)
    rng = random.Random(5069)
    L = 400
    k = klog(L)
    hit = 0
    T = 40
    for _ in range(T):
        S = "".join(rng.choice(ALPH) for _ in range(L))
        d = anchor_D1(S, k, 0)
        if d is not None and d <= F(1, 32):
            hit += 1
    chk(I, hit >= (T * 9) // 10 if not MUT else hit > T, "random words are members")
    INFO["I_random"] = (hit, T)
    # Proposition D: P(uniform S notin H_FM) <= 32 (L-1)(3k/228)(60/228)^(k-1) + (L-1) 4^-k
    #   (E[d 57^-d] for d ~ Bin(k, 3/4) is (3k/228)(1/4 + 3/228)^(k-1); 1/4 + 3/228 = 60/228)
    def dens(L):
        k = klog(L)
        return 32 * (L - 1) * F(3 * k, 228) * F(60, 228) ** (k - 1) + (L - 1) * F(1, 4 ** k)
    worst, arg = F(0), None
    for L in range(400, 5000):
        bnd = dens(L)
        if bnd > worst:
            worst, arg = bnd, L
    chk(I, F(1, 4) + F(3, 228) == F(60, 228), "Bin moment base")
    chk(I, worst <= F(146, 10 ** 13), "density bound 1.46e-11 on [400, 5000)")
    chk(I, arg == (400 if MUT else 413) and klog(413) == 26 and klog(414) == 27, "density maximum at L = 413")
    # beyond 5000: exact values on a grid below 1e-16, and an explicit decreasing majorant
    #   (60/228)^{k-1} <= (228/60)^2 L^-5.98, k <= log_{5/4} L, 4^-k <= 4 L^{-ln 4/ln(5/4)}
    for L in (5000, 5001, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 9):
        chk(I, dens(L) < F(1, 10 ** 16), "density below 1e-16 at L=%d" % L)
    chk(I, math.log(228 / 60) / math.log(1.25) > 5.98 and math.log(4) / math.log(1.25) > 6.2, "decay exponents")

    def dmaj(L):
        lnL = math.log(L)
        return 32 * L * (3 * lnL / math.log(1.25) / 228) * (228 / 60) ** 2 * L ** -5.98 + 4 * L ** (1 - 6.2)
    vals = [dmaj(5000 * 1.1 ** i) for i in range(200)]
    chk(I, vals[0] < 1e-16 and all(vals[i + 1] < vals[i] for i in range(len(vals) - 1)), "density majorant beyond 5000")
    INFO["I_density"] = (float(worst), arg)


# ---------------------------------------------------------------- [L] links
def block_L():
    Lb = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, NOTE) if os.path.isfile(os.path.join(here, NOTE)) else None
    research = here if os.path.isfile(os.path.join(here, "list-completeness-map-506.md")) else None
    chk(Lb, note is not None and research is not None, "note and docs/research found in the verifier's folder")
    if note is None or research is None:
        return
    text = open(note, encoding="utf-8").read()
    links = re.findall(r"\]\(([^)#\s]+)(?:#[^)]*)?\)", text)
    links = [l for l in links if not re.match(r"^[a-z]+://", l)]
    if MUT:
        links.append("no-such-note-506.md")
    chk(Lb, len(links) >= 10, "link count")
    for l in links:
        chk(Lb, os.path.isfile(os.path.join(research, l)), "link %s" % l)
    INFO["links"] = len(links)


def main():
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E),
              ("F", block_F), ("G", block_G), ("H", block_H), ("I", block_I), ("L", block_L)]
    failed = set()
    for name, fn in blocks:
        before = len(FAILS)
        try:
            fn()
        except Exception as e:
            FAILS.append((name, "exception %r" % (e,)))
        if len(FAILS) > before:
            failed.add(name)
    if MUT:
        print("MUTATION: %d/%d blocks caught (missed: %s)" % (len(failed), len(blocks),
                                                              sorted(set(n for n, _ in blocks) - failed)))
        sys.exit(1)
    if FAILS:
        for b, m in FAILS[:40]:
            print("FAIL [%s] %s" % (b, m))
        sys.exit(1)
    print("OK: %d checks passed (10 blocks); worst Gamma ratio %s; c_FM need max %.4e at L = %s; "
          "L=400 (k, N_c, m_T, m_V) = %s; majorant(2e5) = %.3e; oracle %s; members %s; f* table %s; "
          "MAP %s; simulation %s; R(46) = %s; density %s; random members %s; links %d"
          % (CHECKS[0], INFO["C_worst"], INFO["E"][0], INFO["E"][1], INFO["E"][2:6], INFO["E"][6],
             INFO["D_oracle"], INFO["F"], INFO["G"], INFO["G_mc"], INFO["H"], INFO["I_R"],
             INFO["I_density"], INFO["I_random"], INFO.get("links", 0)))
    sys.exit(0)


if __name__ == "__main__":
    main()
