#!/usr/bin/env python3
"""Independent audit checker for full-length-marker-proposer-506.md (#506, epsilon = 1/20).

Standard library only, no code shared with the note's verifier.  The only shared
inputs are the seeded constructions of Proposition OUT, re-implemented from the
note's words (seed 506, 60-letter clusters, x1 = floor((L-120)/2) - 1000).

Run:  python3 -I verify_506_full_length_marker_proposer_audit.py [--mutate] [--nosim]

Prints "OK: N checks passed (...)" and exits 0 when every check holds.
--mutate replaces one fact per block by a false variant; every block must then
fail; the script prints "MUTATION: b/b blocks caught" and exits 1 (exit 2 if a
block missed its mutation).  It never prints OK under --mutate.
--nosim skips the full-size simulation of block [H] (about a minute).

Blocks
  [A] Lemma W, Corollary W, Lemma Z by exact enumeration; the vote lemma of
      (G_V) by exact enumeration of every noise pattern on a small word.
  [B] Lemma C: (i) on small words for both signs of theta, (ii) monotonicity,
      (iii) closed forms re-derived as lower bounds of the exact compound-Poisson
      Chernoff exponent.
  [C] the event table: each gamma_i recomputed from the generic Lemma C rate,
      against Gamma(k), for 26 <= k <= 3000 in rational arithmetic with
      rigorous exp bounds, plus the k > 3000 tail.
  [D] Lemma SEL margins, the vote gap, Bernstein, block budget, amplification.
  [E] read/work constant: exact integer Need(L) for every 400 <= L <= 2*10^5,
      exact Need on a grid to 10^60, an independent majorant; the read budget
      per block is o(L) (focus 1).
  [F] Proposition OUT members, Proposition NE, outside-row facts; the folding
      bullet's stated reason (q = 1 divides every L).
  [G] Proposition OB: the divergence, and the exact optimal (MAP) placement
      probability for f = 1 against the Fano bound; d_FM and f_place tables.
  [H] an independent FMARK block at L = 400 with the theorem's sample sizes.
  [I] density bound (location of the maximum), R(46) (family count after the
      merge: 45 + 1), Proposition PA variance sum on a near-constant word, the
      summary's repaired threshold d_FM(L).

Updated at merge (repairs applied, R-FM-1..R-FM-7): [I] tests the repaired
claims (R(46) instead of R(45); the summary's threshold is d_FM(L), about
log_57(16 L d_FM), instead of log_57(32 L k)); [F] also checks that the members
are not one-defect words (R-FM-2).
"""
import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
NOSIM = "--nosim" in sys.argv
N = [0]
BAD = []
OUT = {}


def check(blk, cond, msg):
    N[0] += 1
    if not cond:
        BAD.append((blk, msg))


def ceil_div(a, b):
    return -((-a) // b)


def kl(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


# rigorous exp on Fractions -------------------------------------------------
def _up(x, b=320):
    return Fr(ceil_div(x.numerator << b, x.denominator), 1 << b)


def _dn(x, b=320):
    return Fr((x.numerator << b) // x.denominator, 1 << b)


def expU(x):
    """upper bound on e^x for 0 <= x <= 2"""
    x = Fr(x)
    assert 0 <= x <= 2
    y = x / 16
    s, t = Fr(0), Fr(1)
    for i in range(1, 25):
        s += t
        t = _up(t * y / i)
    s = _up(s + 2 * t)  # tail <= 2 * next term since y <= 1/8
    for _ in range(4):
        s = _up(s * s)
    return s


def expL(x):
    x = Fr(x)
    assert 0 <= x <= 2
    y = x / 16
    s, t = Fr(0), Fr(1)
    for i in range(1, 25):
        s += t
        t = _dn(t * y / i)
    s = _dn(s)
    for _ in range(4):
        s = _dn(s * s)
    return s


ALPHA = "ACGT"


LOG95 = math.log(0.95)
OTH = {c: [d for d in ALPHA if d != c] for c in ALPHA}


def noisy(w, rng):
    """each letter replaced w.p. 1/20 by a uniform other letter (geometric gaps)"""
    out = list(w)
    i = int(math.log(1.0 - rng.random()) / LOG95)
    n = len(out)
    while i < n:
        out[i] = rng.choice(OTH[out[i]])
        i += 1 + int(math.log(1.0 - rng.random()) / LOG95)
    return "".join(out)


def hd(a, b):
    return sum(x != y for x, y in zip(a, b))


def cwin(S, k):
    T = S + S[:k]
    return [T[i:i + k] for i in range(len(S))]


# ============================================================== [A]
def blk_A():
    b = "A"
    rng = random.Random(24001)
    # Lemma W: exact enumeration of all noisy copies (weights 57 / 1 over 60)
    for k in range(1, 6):
        for d in range(0, k + 1):
            w = "".join(rng.choice(ALPHA) for _ in range(k))
            pos = rng.sample(range(k), d)
            v = list(w)
            for p in pos:
                v[p] = rng.choice([c for c in ALPHA if c != w[p]])
            v = "".join(v)
            e0 = e1 = 0
            for y in itertools.product(ALPHA, repeat=k):
                wt = 1
                for a, c in zip(w, y):
                    wt *= 57 if a == c else 1
                m = hd(y, v)
                if m == 0:
                    e0 += wt
                elif m == 1:
                    e1 += wt
            p0 = Fr(e0, 60 ** k)
            p1 = Fr(e1, 60 ** k)
            pT = Fr(19, 20) ** k
            check(b, p0 == pT * Fr(1, 57 ** d), "W exact k=%d d=%d" % (k, d))
            claim = pT * Fr(1, 57 ** d) * (Fr(k - d, 19) + 59 * d)
            if MUT and k == 3 and d == 1:
                claim = pT * Fr(1, 57 ** d) * (Fr(k - d, 19) + 60 * d)
            check(b, p1 == claim, "W one-off k=%d d=%d" % (k, d))
    # Corollary W and Lemma Z on random words
    for _ in range(60):
        L = rng.randint(5, 16)
        k = rng.randint(1, min(5, L - 1))
        S = "".join(rng.choice(ALPHA[:rng.randint(1, 4)]) for _ in range(L))
        v = "".join(rng.choice(ALPHA) for _ in range(k))
        ds = [hd(w, v) for w in cwin(S, k)]
        Phi = sum(Fr(1, 57 ** d) for d in ds)
        D1 = sum(Fr(d, 57 ** d) for d in ds)
        lhs = sum(Fr(1, 57 ** d) * (Fr(k - d, 19) + 59 * d) for d in ds)
        check(b, lhs == Fr(k, 19) * Phi + Fr(1120, 19) * D1, "Cor W")
        if 0 not in ds:
            check(b, D1 >= Phi, "Lemma Z")
    # vote lemma (G_V) on a small circular word, every noise pattern, every rotation
    S = "AACAGTAA"  # L = 8
    L = len(S)
    k = 2
    W = cwin(S, k)
    v = "CA"
    assert Counter(W)[v] == 1
    xv = W.index(v)
    Wv = sum(Fr(1, 57 ** hd(w, v)) for i, w in enumerate(W) if i != xv)
    pT = Fr(19, 20) ** k
    tot = 60 ** L * L
    acc = Counter()   # (o, letter) -> weight of single-hit votes
    pF = pTuF = 0
    for R in range(L):
        base = S[R:] + S[:R]
        ptrue = (xv - R) % L
        for y in itertools.product(ALPHA, repeat=L):
            wt = 1
            for a, c in zip(base, y):
                if a == c:
                    wt *= 57
            yy = "".join(y) + "".join(y[:k - 1])
            hits = [p for p in range(L) if yy[p:p + k] == v]
            T = ptrue in hits
            Fv = len(hits) > (1 if T else 0)
            if Fv:
                pF += wt
            if T or Fv:
                pTuF += wt
            if len(hits) == 1:
                h0 = hits[0]
                for o in range(k, L):
                    acc[(o, y[(h0 + o) % L])] += wt
    PF = Fr(pF, tot)
    check(b, PF <= pT * Wv, "P(F) <= pT W(v)")
    gaps = []
    for o in range(k, L):
        truth = S[(xv + o) % L]
        for bw in ALPHA:
            if bw == truth:
                continue
            EZ = Fr(acc[(o, truth)] - acc[(o, bw)], tot)
            claim = pT * Fr(14, 15) - PF
            if MUT and o == k:
                claim = pT
            check(b, EZ >= claim, "E Z >= pT 14/15 - P(F) at o=%d" % o)
            check(b, Fr(acc[(o, truth)] + acc[(o, bw)], tot) <= Fr(pTuF, tot), "Var Z <= P(T u F)")
            gaps.append(float(EZ / pT))
    OUT["A_vote_min_EZ_over_pT"] = round(min(gaps), 4)
    OUT["A_PF_over_pT"] = round(float(PF / pT), 5)


# ============================================================== [B]
def blk_B():
    b = "B"
    rng = random.Random(24002)
    # (i): exact per-read class MGF against 1 + (B/L)(e^{mu x} - 1), many words, both signs
    worst = 0.0
    for trial in range(10):
        L = rng.choice([7, 8, 9, 10])
        k = rng.choice([2, 3])
        Bc = L // k
        S = "".join(rng.choice("AC" if trial % 3 else ALPHA) for _ in range(L))
        A = {"".join(rng.choice(ALPHA) for _ in range(k)) for _ in range(rng.randint(1, 3))}
        T = S + S
        pz = []
        for z in range(L):
            w = T[z:z + k]
            s = 0
            for y in itertools.product(ALPHA, repeat=k):
                if "".join(y) in A:
                    wt = 1
                    for a, c in zip(w, y):
                        wt *= 57 if a == c else 1
                    s += wt
            pz.append(s / 60 ** k)
        mu = sum(pz)
        for rho in range(k):
            for th in (-2.0, -0.5, -0.1, 0.05, 0.4, 1.0, 2.5):
                x = math.expm1(th)
                ex = sum(math.prod(1 + pz[(R + rho + j * k) % L] * x for j in range(Bc)) for R in range(L)) / L
                bd = 1 + Bc / L * math.expm1(mu * x)
                if MUT and trial == 3:
                    bd = 1 + Bc / L * mu * x  # Jensen in the wrong direction
                check(b, ex <= bd * (1 + 1e-12) + 1e-15, "C(i) trial %d th %s" % (trial, th))
                worst = max(worst, ex / bd)
    OUT["B_ratio"] = worst
    # (ii): d/dmu of (e^{mu x} - 1 - theta mu) = x e^{mu x} - theta >= 0
    for i in range(-400, 401):
        th = i / 100
        if th == 0:
            continue
        x = math.expm1(th)
        for m in (0, 0.01, 0.3, 1, 3, 10):
            check(b, x * math.exp(m * x) - th >= -1e-12, "C(ii)")
    # (iii): closed forms are below the exact Chernoff exponent of the compound-Poisson bound
    def grid(extra):
        return [i / 1500 for i in range(1, 6001)] + [e for e in extra if e > 0]

    def sup_up(mu, a, extra=()):
        best = 0.0
        for th in grid(extra):
            best = max(best, th * a - math.expm1(mu * math.expm1(th)))
        return best

    def sup_dn(mu, a, extra=()):
        best = 0.0
        for th in grid(extra):
            th = -th
            best = max(best, th * a - math.expm1(mu * math.expm1(th)))
        return best
    for mu in (0.01, 0.1, 0.2635, 0.42, 1.0, 4.0, 8.0):
        for eps in (0.05, 0.1875, 0.2606, 0.5, 0.9, 1.0):
            rU = mu * eps * eps / (2 * (1 + eps + 2 * mu))
            check(b, rU <= sup_up(mu, (1 + eps) * mu) + 1e-12, "(U) mu=%s eps=%s" % (mu, eps))
            if eps < 1:
                rL = mu * eps * eps / (2 * (1 + mu))
                check(b, rL <= sup_dn(mu, (1 - eps) * mu) + 1e-12, "(L') mu=%s eps=%s" % (mu, eps))
        V = mu * math.exp(0.25) + mu * mu * math.exp(0.5 + mu * math.exp(0.25) / 4)
        for t in (0.001, 0.05, 0.3, 1.0, 4.0, 20.0):
            rA = min(t * t / (2 * V), t / 8)
            ex = (min(0.25, t / V),)
            check(b, rA <= sup_up(mu, mu + t, ex) + 1e-15, "(Abs) up mu=%s t=%s" % (mu, t))
            if t < mu:
                check(b, rA <= sup_dn(mu, mu - t, ex) + 1e-15, "(Abs) down mu=%s t=%s" % (mu, t))
    # the |theta| <= 1/4 quadratic bound used by (Abs)
    for i in range(-250, 251):
        th = i / 1000
        x = math.expm1(th)
        for m in (0.01, 0.5, 1, 2, 6):
            V = m * math.exp(0.25) + m * m * math.exp(0.5 + m * math.exp(0.25) / 4)
            check(b, math.expm1(m * x) - th * m <= th * th * V / 2 + 1e-15, "Abs quad")


# ============================================================== [C]
def rate_U(mu, eps):
    return mu * eps * eps / (2 * (1 + eps + 2 * mu))


def rate_L(mu, eps):
    return mu * eps * eps / (2 * (1 + mu))


def Vup(mu):
    e4 = expU(Fr(1, 4))
    return mu * e4 + mu * mu * expU(Fr(1, 2) + mu * e4 / 4)


def rate_Abs(mustar, t):
    V = Vup(mustar)
    return min(t * t / (2 * V), t / 8)


def gam_all(k, p):
    """gamma_i = pT / (rate per unit nu); computed from the generic forms; p >= pT (upper bound).
    Each gamma is nondecreasing in pT, so using p >= pT gives an upper bound."""
    ea = min(Fr(1, 4), Fr(70, k))
    g = {}
    g[1] = p / rate_U(p / 2, Fr(1, 2))
    g[2] = p / rate_L(Fr(8, 5) * p, Fr(3, 16))
    g[3] = p / rate_U(Fr(33, 32) * p, Fr(13, 10) * Fr(32, 33) - 1)
    g[4] = max(p / rate_L(Ph * p, ea / Ph) for Ph in (Fr(1), Fr(33, 32)))
    g[5] = p / rate_Abs(p * Fr(33 * k + 1120, 608), 4 * p)
    # E6: the event's level is (1 - eps4) nu mu'; per unit nu the rate is rate_L(mu', eps4);
    # normalise by u_T = nu pT: gamma_6 = pT / rate_L(mu', eps4) at the worst Phi = 1/2
    mu6 = p * Fr(k + 1120, 38)
    g[6] = p / rate_L(mu6, Fr(140, k + 1120))
    g[7] = p / rate_Abs(Fr(8, 5) * p, Fr(140, k) * p)
    return g


def blk_C():
    b = "C"
    worst = (0.0, None)
    # E6 rate increases with Phi: check on a few k
    for k in (26, 100, 1000):
        p = Fr(19, 20) ** k
        r = [rate_L(p * Fr(k + 1120, 19) * Ph, Fr(140, k + 1120)) for Ph in (Fr(1, 2), Fr(1), Fr(8, 5))]
        check(b, r[0] <= r[1] <= r[2], "E6 worst at Phi = 1/2")
    # E4 rate decreases in Phi: worst at 33/32
    p = _up(Fr(19, 20) ** 26)
    for k in range(26, 3001):
        if k > 26:
            p = _up(p * Fr(19, 20))
        G = 52 + ceil_div(k * k, 2000)
        if MUT and k == 26:
            G = 51
        for i, val in gam_all(k, p).items():
            check(b, val <= G, "gamma_%d(%d) = %.4f > Gamma = %d" % (i, k, float(val), G))
            r = float(val) / G
            if r > worst[0]:
                worst = (r, (k, i, float(val)))
    OUT["C_worst"] = worst
    # gamma_i nondecreasing in pT (so an upper bound on pT suffices): spot check
    for k in (26, 27, 40, 300):
        pt = Fr(19, 20) ** k
        g1 = gam_all(k, _up(pt))
        g0 = gam_all(k, pt * Fr(999, 1000))
        check(b, all(g0[i] <= g1[i] for i in g1), "monotone in pT k=%d" % k)
    # tail k > 3000: pT <= 0.95^3000; each gamma bounded by the forms with pT -> tiny
    p3 = Fr(19, 20) ** 3000
    check(b, p3 < Fr(1, 10 ** 66), "p(3000)")
    # k * pT and k^2 pT decrease for k >= 40
    check(b, Fr(41, 40) ** 2 * Fr(19, 20) < 1, "k^2 0.95^k decreasing")
    for k in (3000, 3001, 4000, 10 ** 4, 10 ** 5, 10 ** 7, 10 ** 12):
        G = 52 + ceil_div(k * k, 2000)
        pt = p3  # upper bound for every k >= 3000
        e4 = expU(Fr(1, 4))
        # g1..g3 at pt; g4 <= 2 (33/32)(1 + 33pt/32) k^2/4900; g5 <= ((33k+1120)/608)(e4 + tiny)/8 + 2
        g = gam_all(k, pt) if k <= 10 ** 5 else None
        if g is not None:
            for i, val in g.items():
                check(b, val <= G, "tail gamma_%d at k=%d" % (i, k))
        check(b, 2 * Fr(33, 32) * (1 + pt) * Fr(k * k, 4900) <= G, "tail g4 k=%d" % k)
        check(b, Fr(33 * k + 1120, 608) * (e4 + Fr(1, 10 ** 20)) / 8 + 2 <= G, "tail g5")
        check(b, 76 * (1 + Fr(1, 10 ** 20)) * Fr(k + 1120, 19600) <= G, "tail g6")
        check(b, max(2 * Fr(8, 5) * (e4 + Fr(1, 10 ** 20)) * Fr(k * k, 19600), Fr(8 * k, 140)) <= G, "tail g7")


# ============================================================== [D]
def blk_D():
    b = "D"
    # SEL(ii): c = 0 slots; (1 - eps4)(k + 1120) = k + 980 for every k
    for k in (26, 27, 100, 5000):
        eps4 = Fr(140, k + 1120)
        check(b, (1 - eps4) * (k + 1120) == k + 980, "k+980")
        for Ph in (Fr(1, 2) + Fr(1, 10 ** 9), Fr(1), Fr(8, 5)):
            T = (k + 980) * Ph - k * (Ph + Fr(140, k))
            check(b, T == 980 * Ph - 140 and T > 350 - Fr(1, 10 ** 6), "phantom margin")
        # SEL(i): anchor, worst Phi = 33/32, D1 = 1/32
        ea = min(Fr(1, 4), Fr(70, k))
        for Ph in (Fr(1), Fr(33, 32)):
            T = k * Ph + 1120 * Fr(1, 32) + 76 - k * (Ph - ea)
            lim = 181 if not (MUT and k == 5000) else 180
            check(b, T <= lim and T <= 280, "anchor margin k=%d" % k)
        check(b, (Fr(1) - ea) >= Fr(3, 4), "anchor test A lower")
    # vote gap and Bernstein constant from the generic formula exp(-t^2/(2(V + M t/3)))
    EZ = Fr(14, 15) - Fr(3, 5)
    check(b, EZ == Fr(1, 3), "vote gap")
    rate = EZ * EZ / (2 * (Fr(8, 5) + 2 * EZ / 3))
    check(b, 1 / rate == Fr(328, 10), "Bernstein 32.8")
    # m_V: exp(-m_V pT / 32.8) <= 1/(3 L 2^11)
    for L in (400, 414, 10 ** 4, 262147):
        k = kl(L)
        x = 33 * Fr(6932, 10000) * (3 * L * 2 ** 11).bit_length() * Fr(20 ** k, 19 ** k)
        mV = ceil_div(x.numerator, x.denominator)
        check(b, Fr(mV * 19 ** k, 20 ** k) / Fr(328, 10) >= Fr(6932, 10000) * 0 + math.log(3 * L * 2 ** 11), "m_V")
    # candidate miss: 8.32 > 12 ln 2
    check(b, 8.32 > 12 * math.log(2) + 1e-4, "e^-8.32 < 2^-12")
    # amplification, exact
    for u in range(3, 161):
        g = ceil_div(u, 2)
        p = Fr(1, 1024)
        tail = sum(math.comb(g, j) * p ** j * (1 - p) ** (g - j) for j in range(ceil_div(g, 2), g + 1))
        check(b, tail <= Fr(1, 2 ** u), "amp u=%d" % u)
    check(b, max(Fr(ceil_div(u, 2), u) for u in range(3, 1000)) == Fr(2, 3), "g/u <= 2/3")


# ============================================================== [E]
def par(L):
    k = kl(L)
    B = L // k
    num19, den20 = 19 ** k, 20 ** k
    Nc = ceil_div(832 * den20, 100 * num19)
    Y = 4096 * (2 * k * Nc * L + 3 * k)
    bl = Y.bit_length()
    G = 52 + ceil_div(k * k, 2000)
    # m_T = ceil(G * 0.6932 * bl * L * 20^k / (B * 19^k))
    mT = ceil_div(G * 6932 * bl * L * den20, 10000 * B * num19)
    mV = ceil_div(33 * 6932 * (3 * L * 2 ** 11).bit_length() * den20, 10000 * num19)
    Nblk = Nc + mT + mV
    W = k * (mT * k * B + 4) + Nc * L * (3 * k + 1) * 2 * k * ((mT * k * B).bit_length() + 1) \
        + mV * (3 * L + 3 * k) + 10 * L + L * L
    return k, B, Nc, mT, mV, Nblk, W


def need_cmp(L, c):
    """True iff c >= (2/3) 1e8 max(Nblk/L, W/L^2), exactly"""
    k, B, Nc, mT, mV, Nblk, W = par(L)
    return 3 * c * L >= 2 * 10 ** 8 * Nblk and 3 * c * L * L >= 2 * 10 ** 8 * W


def need(L):
    k, B, Nc, mT, mV, Nblk, W = par(L)
    return max(Fr(Nblk, L), Fr(W, L * L)) * Fr(2, 3) * 10 ** 8


def blk_E():
    b = "E"
    c = 125 * 10 ** 10
    if MUT:
        c = 12 * 10 ** 11
    best = (Fr(0), 0)
    bad = 0
    for L in range(400, 200001):
        k, B, Nc, mT, mV, Nblk, W = par(L)
        if not (3 * c * L >= 2 * 10 ** 8 * Nblk and 3 * c * L * L >= 2 * 10 ** 8 * W):
            bad += 1
        if 400 <= L <= 3000 or L % 997 == 0:
            nd = max(Fr(Nblk, L), Fr(W, L * L))
            if nd > best[0]:
                best = (nd, L)
    check(b, bad == 0, "need <= c_FM on [400, 2e5] (%d failures)" % bad)
    mx = float(best[0] * Fr(2, 3) * 10 ** 8)
    OUT["E_max"] = (mx, best[1])
    check(b, best[1] == 414 and 1.2069e12 < mx < 1.2071e12, "max need 1.2070e12 at 414")
    k, B, Nc, mT, mV, Nblk, W = par(400)
    check(b, (k, Nc, mT, mV, Nblk) == (26, 32, 118971, 1910, 120913), "L=400 params")
    check(b, 2.62e9 < W < 2.64e9, "W_blk(400)")
    # exact need on a geometric grid far beyond 2e5, and its limit (2/3) 1e8
    Lg = 200000
    vals = []
    while Lg < 10 ** 60:
        check(b, need_cmp(Lg, c), "need at L=%d" % Lg)
        vals.append(float(need(Lg)))
        Lg = Lg * 13 // 10 + 7
    check(b, vals[-1] < 1.01 * (2 / 3) * 1e8, "need -> (2/3)1e8 (canonical rotation term)")
    # focus 1: per-block reads are o(L): N_blk / L -> 0, and the binding term is the work W/L^2
    frac = [par(L)[5] / L for L in (400, 10 ** 4, 10 ** 6, 10 ** 9, 10 ** 15, 10 ** 30)]
    OUT["E_Nblk_over_L"] = [round(f, 6) for f in frac]
    check(b, frac[-1] < frac[2] < frac[0] and frac[-1] < 1e-15, "N_blk = o(L)")
    # pT * (vote reads) per column is Theta(ln L): enough clean aligned reads (focus 1)
    for L in (400, 10 ** 6, 10 ** 12):
        k, B, Nc, mT, mV, Nblk, W = par(L)
        clean = mV * Fr(19 ** k, 20 ** k)
        check(b, clean >= 33 * 0.6931 * math.log2(3 * L * 2 ** 11), "clean vote reads")
    # R-FM-5: W_blk omits the window extraction, the second LSD sweep per digit and the
    # neighbour construction; with them the steps stay below 3 W_blk (so O(nL), not <= nL)
    for L in list(range(400, 3000, 7)) + [10 ** 4, 10 ** 6, 10 ** 9, 10 ** 20]:
        k, B, Nc, mT, mV, Nblk, W = par(L)
        Wx = W + 2 * k * mT * k * B + Nc * L * 3 * k * k + Nc * L
        check(b, W < Wx <= 3 * W, "full step count within 3 W_blk at L=%d" % L)
    k, B, Nc, mT, mV, Nblk, W = par(414)
    Wx = W + 2 * k * mT * k * B + Nc * 414 * 3 * k * k + Nc * 414
    OUT["E_fullsteps_over_W_414"] = round(Wx / W, 3)
    # independent majorant for L >= 2e5 (own derivation), decreasing on a fine grid
    def maj(L):
        lnL = math.log(L)
        k = lnL / math.log(1.25)
        q = math.exp(k * math.log(20 / 19))     # (20/19)^k with k <= log_{5/4} L
        Nc = 8.32 * q + 1
        bY = math.log2(4096 * (2 * k * Nc * L + 3 * k)) + 1
        G = 53 + k * k / 2000
        mT = G * 0.6932 * bY * (k / (1 - k / L)) * q + 1
        mV = 33 * 0.6932 * (math.log2(3 * L * 2 ** 11) + 1) * q + 1
        bl = math.log2(mT * L) + 2
        W = k * (mT * L + 4) + Nc * L * (3 * k + 1) * 2 * k * bl + mV * (3 * L + 3 * k) + 10 * L + L * L
        return (2 / 3) * 1e8 * max((Nc + mT + mV) / L, W / L ** 2)
    for L in (200000, 262147, 10 ** 6, 10 ** 9, 10 ** 15):
        check(b, maj(L) >= float(need(L)), "majorant dominates at %d" % L)
    prev = maj(2e5)
    check(b, prev <= c, "maj(2e5) <= c_FM")
    L = 2e5
    while L < 1e80:
        L *= 1.01
        cur = maj(L)
        check(b, cur <= prev * (1 + 1e-12), "majorant decreasing at %.3g" % L)
        prev = cur
    OUT["E_maj"] = maj(2e5)


# ============================================================== [F]
def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def D1_bulk(S, k, x0):
    L = len(S)
    T = S + S[:k]
    a = T[x0:x0 + k]
    tot = Fr(0)
    cnt_const = Counter()
    for y in range(L):
        if y == x0:
            continue
        w = T[y:y + k]
        if len(set(w)) == 1:
            cnt_const[w] += 1
            continue
        d = hd(w, a)
        if d == 0:
            return None
        tot += Fr(d, 57 ** d)
    for w, m in cnt_const.items():
        d = hd(w, a)
        if d == 0:
            return None
        tot += m * Fr(d, 57 ** d)
    return tot


def blk_F():
    b = "F"
    L = 262147
    check(b, is_prime(L) and L > 4 ** 9, "L prime > 4^9")
    k = kl(L)
    check(b, k == 55, "k = 55")
    rng = random.Random(506)
    m = 60
    x1 = (L - 2 * m) // 2 - 1000
    x2 = L - 2 * m - x1
    U1 = "".join(rng.choice("CGT") for _ in range(m))
    U2 = "".join(rng.choice("CGT") for _ in range(m))

    def clus():
        u = ["A"] * m
        for p in rng.sample(range(m), 14):
            u[p] = rng.choice("CGT")
        u[0] = rng.choice("CGT")
        return "".join(u)
    V1, V2 = clus(), clus()
    tau0 = math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)
    taus = math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)
    check(b, tau0 == 2901 and taus == 23, "tau_0 = 2901, tau_* = 23")
    res = []
    for name, P1, P2, d1claim, Dclaim, D1claim, fclaim in (
            ("S1", U1, U2, 6.3e-52, 80, 84, 120), ("S2", V1, V2, 1.8e-20, 47, 49, 30)):
        S = "A" * x1 + P1 + "A" * x2 + P2
        check(b, len(S) == L, "length")
        f = sum(c != "A" for c in S)
        check(b, f == fclaim, "%s defects %d" % (name, f))
        d1 = D1_bulk(S, k, x1)
        if MUT and name == "S2":
            d1 = Fr(1, 31)
        check(b, d1 is not None and d1 <= Fr(1, 32), "%s in H_FM" % name)
        check(b, d1 is not None and abs(float(d1) / d1claim - 1) < 0.05, "%s D1 value %s" % (name, d1 and float(d1)))
        # D(S, s) for every s from the non-A positions
        C = [i for i in range(L) if S[i] != "A"]
        M = Counter()
        for i in C:
            for j in C:
                if i != j:
                    M[(j - i) % L] += 1 + (S[i] == S[j])
        DS = 2 * len(C) - max(M.values())
        Ds1 = sum(S[i] != S[(i + 1) % L] for i in range(L))
        check(b, DS == Dclaim and Ds1 == D1claim, "%s D(S)=%d D(S,1)=%d" % (name, DS, Ds1))
        check(b, DS < tau0 and DS >= taus, "%s near-periodic but tau_*-separated" % name)
        # 16-mer spectrum twin and k* >= 16
        S2 = "A" * x2 + P1 + "A" * x1 + P2
        check(b, Counter(cwin(S, 16)) == Counter(cwin(S2, 16)) and S2 not in S + S, "%s E16 twin" % name)
        check(b, Counter(cwin(S, 15))["A" * 15] >= 2, "A^15 repeats")
        # R1mult fails at the vertex A^8
        out = Counter()
        for w, c in Counter(cwin(S, 9)).items():
            if w[:8] != w[1:]:
                out[w[:8]] += c
        check(b, out["A" * 8] >= 2, "%s R1mult fails" % name)
        # (H) fails: W_1 counts x with equal ceil(ln L)-windows at x, x+1 with weight beta^0 = 1
        ka = math.ceil(math.log(L))
        T = S + S[:ka + 2]
        eq = sum(T[x:x + ka] == T[x + 1:x + 1 + ka] for x in range(L))
        check(b, 10 * eq > L, "(H) fails")
        check(b, f >= 2, "%s is not a one-defect word (folding class of q = 1)" % name)
        res.append((name, f, float(d1), DS, Ds1))
    OUT["F"] = res
    # folding bullet: q = 1 divides L and meets 2q <= L, q <= sqrt(L/ln L); the class is a^{L-1}c only
    check(b, L % 1 == 0 and 2 * 1 <= L and 1 <= math.sqrt(L / math.log(L)), "q = 1 is an admissible folding divisor")
    OUT["F_fold"] = "q=1 admissible; class = one-defect words; members have 120 and 30 defects"
    # Proposition NE at several lengths (exact D1)
    for L2 in (400, 413, 414, 999, 4 ** 9 + 3, 200003):
        k2 = kl(L2)
        U = ("CG" * k2)[:k2]
        S = "A" * (L2 - k2) + U
        d1 = D1_bulk(S, k2, L2 - k2)
        check(b, d1 is not None and d1 < Fr(13, 10000), "NE L=%d" % L2)


# ============================================================== [G]
def blk_G():
    b = "G"
    kl57 = Fr(19, 20) * math.log(57) + Fr(1, 60) * (-math.log(57))
    check(b, abs(float(kl57) - (14 / 15) * math.log(57)) < 1e-12, "KL")
    dk = (14 / 15) * math.log(57)
    if MUT:
        dk = dk / 1.2
    check(b, 3.7735 < dk < 3.7736, "3.7735..")
    # exact optimal (MAP) placement probability for S = a^{L-1} c (f = 1):
    # levels: Y = c (ratio 57), Y = other (1), Y = a (1/57); MAP chooses uniformly in the top level.
    for L in (10, 50, 400, 4000, 10 ** 5):
        q = Fr(1, 60)
        pc_true, po_true, pa_true = Fr(19, 20), Fr(2, 60), Fr(1, 60)
        # other positions: P(c) = 1/60, P(other) = 2/60, P(a) = 19/20
        n_ = L - 1
        # success = E[1/(M+1)] * 19/20 (true shows c, M others show c)
        #         + P(true other) * P(no c elsewhere) * E[1/(M'+1) | no c], M' = # other-letters elsewhere
        #         + P(true a) * P(no c, no other elsewhere) * 1/L
        # E[1/(M+1)] for M ~ Bin(n, p) = (1 - (1-p)^{n+1}) / ((n+1) p)
        def e_inv(nn, p):
            return (1 - (1 - p) ** (nn + 1)) / ((nn + 1) * p)
        s = pc_true * e_inv(n_, 1 / 60)
        s += po_true * (59 / 60) ** n_ * e_inv(n_, (2 / 60) / (59 / 60))
        s += pa_true * (19 / 20) ** n_ / L
        bound = (dk + math.log(2)) / math.log(L)
        check(b, s <= bound, "MAP f=1 L=%d: %.4f <= %.4f" % (L, s, bound))
        OUT.setdefault("G_map", []).append((L, round(float(s), 4), round(bound, 4)))
    # d_FM and f_place tables
    def dfm(L):
        d = 1
        while 16 * L * d > 57 ** d:
            d += 1
        return d

    def fpl(L):
        f = 0
        while 3.7736 * (f + 1) + 0.6932 <= 0.5 * math.log(L):
            f += 1
        return f
    tab = [(e, dfm(10 ** e), fpl(10 ** e)) for e in (6, 12, 30, 100)]
    check(b, [t[1] for t in tab] == [5, 9, 19, 59] and [t[2] for t in tab] == [1, 3, 8, 30], "tables")
    check(b, dfm(400) == 3 and dfm(262147) == 5, "d_FM(400), d_FM(262147)")
    OUT["G_tab"] = tab


# ============================================================== [H]
def fmark_block(S, rng):
    """One FMARK block of the note (independent code): returns (word, stats)."""
    L = len(S)
    k, B, Nc, mT, mV, Nblk, W = par(L)
    pT = Fr(19 ** k, 20 ** k)
    norm = Fr(mT * k * B, L) * pT

    def read():
        R = rng.randrange(L)
        return noisy(S[R:] + S[:R], rng)
    slots = []
    for _ in range(Nc):
        y = read()
        yy = y + y[:k - 1]
        slots += [yy[p:p + k] for p in range(L)]
    want = set(slots)
    nb = {v: [v[:i] + c + v[i + 1:] for i in range(k) for c in ALPHA if c != v[i]] for v in want}
    keys = set(want)
    for l in nb.values():
        keys.update(l)
    cnt = Counter()
    for _ in range(mT):
        y = read()
        yy = y + y[:k - 1]
        for p in range(k * B):
            w = yy[p:p + k]
            if w in keys:
                cnt[w] += 1
    W_ = cwin(S, k)
    occ = Counter(W_)
    chosen = None
    stats = {"passA_phantom": 0, "passA_total": 0, "min_phantom_B": None, "anchor_B": None}
    for v in slots:
        Nv = cnt[v]
        if not (Fr(3, 4) * norm <= Nv <= Fr(13, 10) * norm):
            continue
        stats["passA_total"] += 1
        T = Fr(19 * sum(cnt[w] for w in nb[v]) - k * Nv) / norm
        if occ[v] == 0:
            stats["passA_phantom"] += 1
            if stats["min_phantom_B"] is None or T < stats["min_phantom_B"]:
                stats["min_phantom_B"] = float(T)
        if T <= 280:
            chosen = v
            stats["anchor_B"] = float(T)
            break
    if chosen is None:
        return None, stats
    votes = [Counter() for _ in range(L)]
    for _ in range(mV):
        y = read()
        yy = y + y[:k - 1]
        hits = [p for p in range(L) if yy.startswith(chosen, p)]
        if len(hits) != 1:
            continue
        p0 = hits[0]
        for o in range(k, L):
            votes[o][y[(p0 + o) % L]] += 1
    word = chosen + "".join(sorted(votes[o].items(), key=lambda t: (-t[1], t[0]))[0][0] for o in range(k, L))
    stats["chosen_occ"] = occ[chosen]
    return min(word[i:] + word[:i] for i in range(L)), stats


def blk_H():
    b = "H"
    if NOSIM:
        OUT["H"] = "skipped"
        if MUT:
            check(b, False, "mutation")
        return
    L = 400
    rng = random.Random(24008)
    # stress word: period-5 background with one 28-letter random cluster (phantoms near Phi ~ 1)
    V = "".join(rng.choice(ALPHA) for _ in range(5))
    U = "".join(rng.choice(ALPHA) for _ in range(28))
    S = (V * 100)[:L - 28] + U
    k = kl(L)
    # class membership by brute force
    W_ = cwin(S, k)
    occ = Counter(W_)
    mem = None
    for x0 in range(L):
        if occ[W_[x0]] != 1:
            continue
        d1 = sum(Fr(hd(w, W_[x0]), 57 ** hd(w, W_[x0])) for y, w in enumerate(W_) if y != x0)
        if d1 <= Fr(1, 32):
            mem = x0
            break
    check(b, mem is not None, "stress word in H_FM")
    canonS = min(S[i:] + S[:i] for i in range(L))
    word, st = fmark_block(S, random.Random(24009))
    ok = word == canonS
    if MUT:
        ok = ok and st["passA_phantom"] < 0
    check(b, ok, "independent FMARK block recovers the stress word")
    check(b, st.get("chosen_occ") == 1, "chosen slot occurs once")
    if st["min_phantom_B"] is not None:
        check(b, st["min_phantom_B"] > 280, "phantoms fail test B")
    OUT["H"] = st


# ============================================================== [I]
def blk_I():
    b = "I"
    best = (Fr(0), 0)
    for L in range(400, 5000):
        k = kl(L)
        v = 32 * (L - 1) * Fr(3 * k, 228) * Fr(60, 228) ** (k - 1) + (L - 1) * Fr(1, 4 ** k)
        if v > best[0]:
            best = (v, L)
    OUT["I_density"] = (float(best[0]), best[1])
    check(b, best[0] <= Fr(146, 10 ** 13), "density <= 1.46e-11")
    loc = 413 if not MUT else 400
    check(b, best[1] == loc, "density maximum at L = 413 (R-FM-1)")
    # analytic decay beyond 5000: (60/228)^{klog L} <= (228/60) L^{-5.98}
    check(b, math.log(228 / 60) / math.log(1.25) > 5.98, "decay exponent")
    # family count: 45 merged at 0ca670fe (medium-and-dominant-runs-506.md section 8) plus FMARK
    R = 4.02 / math.log(2) + 42 + 6 * math.log2(46)
    check(b, abs(R - (71.7996 + 6 * math.log2(46 / 16))) < 1e-3 and abs(R - 80.9410) < 1e-3 and R <= 89.8, "R(46)")
    OUT["I_R46"] = round(R, 4)
    # Proposition PA(1): the variance sum sum_y 0.017841^{d_y} is Theta(L) for a 2-point
    # marker on a near-constant word (pattern = the two defects), not O(1)
    r2 = Fr(3540, 188160) / Fr(3307, 3136)
    check(b, abs(float(r2) - 0.017841) < 1e-6, "0.017841")
    for L in (10 ** 4, 10 ** 6):
        ssum = (L - 2 * 1) * float(r2) ** 2   # placements over the A-run: both points disagree
        OUT.setdefault("I_PA", []).append((L, round(ssum, 2)))
        check(b, ssum > 1, "PA sum >> 1 at L=%d" % L)
    # summary threshold (R-FM-3): d_FM(L), the least d with 16 L d <= 57^d, is about
    # log_57(16 L d): log_57(16 L d_FM) <= d_FM < log_57(16 L d_FM) + 1; 3 at 400, 5 at 262147.
    # The unaudited summary's log_57(32 L k) (3.145 at L = 400) is not the lemma's threshold.
    for L in (400, 262147):
        k = kl(L)
        thr = math.log(32 * L * k) / math.log(57)
        d = 1
        while 16 * L * d > 57 ** d:
            d += 1
        lg = math.log(16 * L * d) / math.log(57)
        check(b, lg <= d < lg + 1, "d_FM(%d) = %d is about log_57(16 L d) = %.3f" % (L, d, lg))
        OUT.setdefault("I_thr", []).append((L, round(thr, 3), d, round(lg, 3)))
    check(b, [x[2] for x in OUT["I_thr"]] == [3, 5], "summary: fewer than 3 at L=400, fewer than 5 at L=262147")
    check(b, OUT["I_thr"][0][1] > OUT["I_thr"][0][2], "old summary formula differs from d_FM at L=400")


def main():
    blocks = [("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("E", blk_E),
              ("F", blk_F), ("G", blk_G), ("H", blk_H), ("I", blk_I)]
    failed = set()
    for name, fn in blocks:
        before = len(BAD)
        try:
            fn()
        except Exception as e:  # noqa
            BAD.append((name, "exception %r" % (e,)))
        if len(BAD) > before:
            failed.add(name)
    if MUT:
        miss = [n for n, _ in blocks if n not in failed]
        print("MUTATION: %d/%d blocks caught%s" % (len(failed), len(blocks), "" if not miss else " (missed %s)" % miss))
        sys.exit(1 if not miss else 2)
    if BAD:
        for x in BAD[:30]:
            print("FAIL [%s] %s" % x)
        sys.exit(1)
    print("OK: %d checks passed (9 blocks; %s)" % (N[0], "; ".join("%s=%s" % (k, OUT[k]) for k in sorted(OUT))))
    sys.exit(0)


if __name__ == "__main__":
    main()
