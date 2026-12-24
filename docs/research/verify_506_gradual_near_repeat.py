#!/usr/bin/env python3
"""Finite verifier for gradual-near-repeat-506.md (#506, exactly epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_gradual_near_repeat.py [--mutate]

Blocks
  [A] exact channel identities: the inverse channel M (59/56, -1/56), K M = I,
      second moments rho = 3307/3136 and 59/3136; E[X_Q | start] = 1[Q occurs]
      and E[X_Q^2 | start] <= rho^r by full noise enumeration for contiguous
      k-mer patterns plus one extension point on random small words; the
      per-column likelihood-ratio floor 1/57 (so 57^-d on d columns).
  [B] SEEDR parameters and decision margins: k(L), ell(L), the relay step
      Delta = ceil((L+k-1)/8) with 8 Delta >= L + k - 1, 1 <= ell <= L - k,
      relay arcs inside the known part (exhaustive 400 <= L <= 10^6); the
      count-one, relay and reveal margins exactly for every h of the band
      (exhaustive at L = 400..520, scale-free argument); the candidate miss
      bound; Bernstein block sizes; block failure 19/2048 < 1/64; vote tails.
  [C] read constant c_SR = 1.6 x 10^9: exact rationals (with the ceiling
      ceil(W_blk/L) of the guard) for 400 <= L <= 20000; an interval majorant
      on [2 x 10^4, 10^30] (numerators at the right end of each [a, 1.01 a],
      powers of L in the denominators at its left end); an analytic tail of
      seven decreasing terms beyond 10^30 (audit repairs R-GR-1, R-GR-2).
  [D] combinatorics: (K) implies (W1) by brute force (binary h <= 12, every
      k, ell <= L - k); the exact-oracle SEEDR (relays, reappearance) returns
      canon(S) on random words with (K), from every marker start and with
      adversarial estimate errors inside the proved tolerances.
  [E] explicit members at L = 1000: E1 (slowly mutating tandem, chain),
      E3 (gradient tandem, no gap), E4 (repeat with spacer, (W1) but not (K));
      every outside-row fact used in the note, every quoted number asserted
      (markerless runs, maxima, chain, sweeps, d_940 range; R-GR-7).
  [F] Proposition GP: the family A^{L-2} C A^{L-2} G; (W1); exactly 2L - 4
      context competitors at Hamming 2 with next letter A; L >= 1627 from
      2L - 4 > 57^2; every Hamming-threshold test at L = 1000 votes wrong for
      every theta >= 1 [numerical, floating point]; item 5, every context
      length j, in exact rationals (audit repair R-GR-6).
  [G] Proposition AT on E3: the best fixed threshold still errs on some pair
      with probability in [1.146e-3, 1.1465e-3); coin flips >= 0.4463 at every
      integer theta of the gray interval [numerical, floating point exact
      convolution].
  [H] reduced-scale simulation of SEEDR with real noisy reads (not at the
      theorem's block sizes) [numerical].
  [I] census: least marker size and least unique contiguous k-mer over all
      binary (W1) band words, L <= 7, h <= 13 [numerical].
  [J] every relative link of the note resolves in docs/research/ (the
      script's own folder, or docs/research/ of a clone next to it).

--mutate replaces one claim per block by a false variant; every block must
then fail.  The script exits 1 if all 10 blocks catch their mutation and 2
otherwise.
"""
import math
import os
import random
import re
import sys
from fractions import Fraction as F
from itertools import product, combinations

MUTATE = "--mutate" in sys.argv
ALPH = "ACGT"
P0 = F(29, 300)
Q1 = F(871, 900)
LAM = F(14, 15)
LAM2 = LAM * LAM
SIG2 = F(7859, 90000)
CB = F(1, 52500)
KEEP = F(19, 20)
SUB = F(1, 60)
RHO = F(3307, 3136)
RM = F(59, 56)
LN2U = F(6932, 10000)          # ln x < 0.6932 bitlen(x)
LN2_UP = F(6931472, 10 ** 7)   # > ln 2
J = 8
CSR = 16 * 10 ** 8

checks = 0
failures = {}


def ok(block, cond, msg=""):
    global checks
    checks += 1
    if not cond:
        failures.setdefault(block, []).append(msg)


def K(y, x):
    return KEEP if y == x else SUB


def Minv(w, y):
    return F(59, 56) if w == y else F(-1, 56)


def ceilF(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def kL(L):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * L:
        k += 1
    return k


def ellL(L, k=None):
    k = kL(L) if k is None else k
    return L - k + 1 - (-(-(L + k - 1) // J))


def bern(r, eps, X):
    s2 = RHO ** r
    b = RM ** r + 1
    return ceilF((2 * s2 + 2 * b * eps / 3) / (eps * eps) * LN2U * int(X).bit_length())


def seedr_params(L):
    k = kL(L)
    ell = ellL(L, k)
    Nc = ceilF(F(76252, 10000) * 2 * L * F(20, 19) ** k)
    eps = F(1, 8 * L)
    epsE = F(1, 4 * L)
    mT = bern(k, eps, 4096 * Nc)
    mE = bern(k + 1, epsE, 32768 * L)
    mR = bern(k, eps, 4096 * L)
    Nblk = Nc + mT + (J + 1) * mE + J * mR
    W = k * Nc + k * Nc * mT + (J + 1) * mE * (2 * k + 8 * L) + J * k * ell * mR
    return dict(k=k, ell=ell, Nc=Nc, eps=eps, epsE=epsE, mT=mT, mE=mE, mR=mR, Nblk=Nblk, W=W)


# ---------- Theorem WS and Theorem NS thresholds (copied formulas) ----------
def least_delta(L, ell, sig2=SIG2):
    a, bq = sig2.numerator, sig2.denominator

    def good(D):
        return 3 * bq * D * D >= 2 * ell * (3 * a * L + bq * D)
    r = ell / 3.0 + math.sqrt(ell * ell / 9.0 + 2.0 * ell * float(sig2) * L)
    D = max(1, int(r) - 2)
    while D > 1 and good(D - 1):
        D -= 1
    while not good(D):
        D += 1
    return D


def tau_W(L):
    M = 2 * L * 7 * (384 * L * L).bit_length()
    ell = -(-7 * (192 * M * M).bit_length() // 10)
    return -(-450 * least_delta(L, ell) // 196), M


def tau_N(L):
    M = 2 * L * 51 * (4608 * L * L).bit_length()
    ell = -(-7 * (192 * M * M).bit_length() // 10)
    return -(-450 * least_delta(L, ell) // 196)


# ---------- word utilities ----------
def canon(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


def kmer_counts(S, k):
    h = len(S)
    SS = S + S[:k]
    cnt = {}
    for x in range(h):
        t = SS[x:x + k]
        cnt[t] = cnt.get(t, 0) + 1
    return cnt


def marker_starts(S, k):
    h = len(S)
    SS = S + S[:k]
    cnt = kmer_counts(S, k)
    return [x for x in range(h) if cnt[SS[x:x + k]] == 1]


def longest_markerless_run(S, k):
    h = len(S)
    ms = set(marker_starts(S, k))
    if not ms:
        return h
    best = run = 0
    start = next(iter(ms))
    for i in range(1, h + 1):
        x = (start + i) % h
        if x in ms:
            run = 0
        else:
            run += 1
            best = max(best, run)
    return best


def has_K(S, k, ell):
    return longest_markerless_run(S, k) < ell


def W1(S, L):
    h = len(S)
    SS = S + S[:L]
    return len(set(SS[x:x + L - 1] for x in range(h))) == h


def dprofile(S, L):
    """min and max of d_s(.) for every shift s, and the set of all values."""
    h = len(S)
    vals = set()
    mm = {}
    for s in range(1, h):
        a = [1 if S[i] != S[(i + s) % h] else 0 for i in range(h)]
        d = sum(a[:L])
        lo = hi = d
        vals.add(d)
        for x in range(1, h):
            d += a[(x + L - 1) % h] - a[x - 1]
            if d < lo:
                lo = d
            if d > hi:
                hi = d
            vals.add(d)
        mm[s] = (lo, hi)
    return mm, vals


def tandem(h, q, rng, rate):
    U = [rng.choice(ALPH) for _ in range(q)]
    out = []
    for c in range(h // q):
        out.extend(U)
        for _ in range(rate(c)):
            j = rng.randrange(q)
            U[j] = rng.choice([a for a in ALPH if a != U[j]])
    return "".join(out)


def tie_fix(S, allowed=None):
    """Make the two largest letter counts equal by editing allowed positions."""
    S = list(S)
    allowed = list(range(len(S))) if allowed is None else list(allowed)
    for it in range(10000):
        c = {a: S.count(a) for a in ALPH}
        o = sorted(ALPH, key=lambda a: (-c[a], a))
        if c[o[0]] == c[o[1]]:
            return "".join(S)
        tgt = o[1] if c[o[0]] - c[o[1]] >= 2 else o[3]
        idx = [i for i in allowed if S[i] == o[0]]
        S[idx[(it * 7919) % len(idx)]] = tgt
    raise RuntimeError("no tie")


def letter_counts(S):
    return sorted((S.count(a) for a in ALPH), reverse=True)


# ---------- exact-oracle SEEDR (the deterministic part of one block) ----------
def seedr_oracle(S, L, k, ell, x_start, noise=None):
    """One SEEDR block with every estimate replaced by its mean (+ optional
    perturbation inside the proved tolerance).  Returns the block word or None."""
    h = len(S)
    eps = F(1, 8 * L)
    epsE = F(1, 4 * L)
    KC = kmer_counts(S, k)

    def pert(e):
        return F(0) if noise is None else F(noise.randint(-1000, 1000), 1000) * e

    def zk(v):                       # estimate of c(v)/h
        return F(KC.get(v, 0), h) + pert(eps)
    SS = S * 4
    v = SS[x_start:x_start + k]
    zs = zk(v)
    if not (zs > F(1, 4 * L)):
        return None
    V = {}
    # initial reveal: offsets [0, L-1] relative to x_start (forward placement)
    for o in range(0, L):
        if 0 <= o < k:
            V[o] = v[o]
            continue
        sc = {b: F(1 if S[(x_start + o) % h] == b else 0, h) + pert(epsE) for b in ALPH}
        V[o] = max(ALPH, key=lambda b: (sc[b], b))
    hi = L - 1
    for rnd in range(J + 1):
        for o in range(1, hi - k + 2):
            if "".join(V[o + i] for i in range(k)) == v:
                hh = o
                if not (L < hh < 2 * L):
                    return None
                return canon("".join(V[i] for i in range(hh)))
        if rnd == J:
            return None
        cands = range(hi - k + 2 - ell, hi - k + 2)
        usable = []
        for y in cands:
            w = "".join(V[y + i] for i in range(k))
            zy = zk(w)
            if abs(zy - zs) <= 2 * eps:
                usable.append(y)
        if not usable:
            return None
        y = max(usable)
        # real occurrence used by the oracle: the relay is assumed unique on
        # the good event; the oracle reads its letters off the unrolled truth
        wy = "".join(V[y + i] for i in range(k))
        occ = [x for x in range(h) if SS[x:x + k] == wy]
        for o in range(hi + 1, y + L):
            sc = {}
            for b in ALPH:
                c = sum(1 for x in occ if S[(x + o - y) % h] == b)
                sc[b] = F(c, h) + pert(epsE)
            V[o] = max(ALPH, key=lambda b: (sc[b], b))
        hi = y + L - 1
    return None


MUTATE_D = [False]


# ---------------------------------------------------------------- [A]
def block_A():
    b = "A"
    for a in ALPH:
        for c in ALPH:
            ok(b, sum(K(y, c) * Minv(a, y) for y in ALPH) == (1 if a == c else 0), "K M = I")
    m2s = sum(K(y, "A") * Minv("A", y) ** 2 for y in ALPH)
    m2d = sum(K(y, "C") * Minv("A", y) ** 2 for y in ALPH)
    rho_claim = F(3307, 3135) if MUTATE else RHO
    ok(b, m2s == rho_claim and m2d == F(59, 3136), "second moments")
    ok(b, P0 == 1 - (KEEP ** 2 + 3 * SUB ** 2) and Q1 == P0 + LAM2, "p0, q1")
    # likelihood-ratio floor per differing column: min_y K(y|b)/K(y|a) = 1/57
    for a in ALPH:
        for c in ALPH:
            if a != c:
                ok(b, min(K(y, c) / K(y, a) for y in ALPH) == F(1, 57), "LR floor")
    # E[X | start] = 1[pattern occurs] and E[X^2 | start] <= rho^r, by full
    # enumeration of the noise on the r pattern columns
    rng = random.Random(5061)
    n_inst = 0
    for trial in range(40):
        L = rng.randint(6, 9)
        h = rng.randint(L + 1, 2 * L - 1)
        S = "".join(rng.choice("AC" if trial % 2 else ALPH) for _ in range(h))
        k = rng.randint(1, 3)
        x = rng.randrange(h)
        SS = S * 3
        v = SS[x:x + k] if trial % 3 else "".join(rng.choice(ALPH) for _ in range(k))
        o = rng.choice([oo for oo in range(k - L, L) if not 0 <= oo < k])
        bl = rng.choice(ALPH)
        if o >= k:
            cols = list(range(k)) + [o]
        else:
            cols = [L - k + i for i in range(k)] + [L - k + o]
        pat = list(v) + [bl]
        # columns of the read; the read starts at s, column c is S[s + c]
        for s in range(h):
            truth = [SS[s + c] for c in cols]
            e1 = F(0)
            e2 = F(0)
            for ys in product(ALPH, repeat=len(cols)):
                pr = F(1)
                xx = F(1)
                for yy, tt, ww in zip(ys, truth, pat):
                    pr *= K(yy, tt)
                    xx *= Minv(ww, yy)
                e1 += pr * xx
                e2 += pr * xx * xx
            occ = 1 if truth == pat else 0
            ok(b, e1 == occ, "E[X|s] = 1[occurs]")
            ok(b, e2 <= RHO ** len(cols), "E[X^2|s] <= rho^r")
            n_inst += 1
    return n_inst


# ---------------------------------------------------------------- [B]
def block_B():
    b = "B"
    # k(L), ell(L), Delta, exhaustive 400 .. 10^6 (integer arithmetic)
    k = kL(400)
    p5, p4 = 5 ** (k + 1), 4 ** (k + 1)
    worst = None
    for L in range(400, 10 ** 6 + 1):
        while p5 <= p4 * L:
            k += 1
            p5 *= 5
            p4 *= 4
        Delta = -(-(L + k - 1) // J)
        ell = L - k + 1 - Delta
        if L in (400, 1000, 10 ** 6):
            ok(b, k == kL(L), "k incremental")
        ok(b, J * Delta >= L + k - 1, "8 Delta >= L + k - 1 L=%d" % L)
        ok(b, 1 <= ell <= L - k, "1 <= ell <= L - k L=%d" % L)
        # relay arc of round 1 starts inside the known part [0, L - 1]
        ok(b, (L - 1) - k + 2 - ell >= 0, "relay arc inside known part")
        ok(b, 5 * k <= L, "5k <= L")
        if worst is None or ell * worst[1] < worst[0] * L:
            worst = (ell, L)
    claim = {400: (26, 321), 1000: (30, 842), 2000: (34, 1712), 10 ** 6: (61, 874932)}
    if MUTATE:
        claim[1000] = (30, 843)
    for L, (kk, ll) in claim.items():
        ok(b, (kL(L), ellL(L)) == (kk, ll), "k, ell table L=%d" % L)
    # decision margins for every h in the band, exactly
    for L in list(range(400, 521)) + [1000, 4000, 10 ** 6]:
        eps = F(1, 8 * L)
        epsE = F(1, 4 * L)
        hs = range(L + 1, 2 * L) if L <= 520 else (L + 1, 2 * L - 1)
        for h in hs:
            ok(b, eps < F(1, 4 * L) < F(1, h) - eps, "count-0 vs count-1")
            ok(b, F(1, h) + 3 * eps < F(2, h) - eps, "count-1 vs count-2")
            ok(b, F(1, h) - 2 * eps > 2 * eps, "relay test")
            ok(b, F(1, h) - epsE > epsE, "reveal argmax")
    # candidate miss: N_c 0.95^k/(2L) >= 11 ln 2, via 76252/10000 >= 11 * LN2_UP
    ok(b, F(76252, 10000) >= 11 * LN2_UP, "7.6252 >= 11 ln 2")
    ok(b, LN2_UP > F(69314718, 10 ** 8), "LN2_UP above ln 2 (8 digits)")
    for L in (400, 401, 999, 1000, 4096, 10 ** 5):
        p = seedr_params(L)
        kk = p["k"]
        ok(b, p["Nc"] * F(19, 20) ** kk / (2 * L) >= 11 * LN2_UP, "N_c miss bound")
        # Bernstein: m eps^2/(2 s2 + 2 b eps/3) >= ln(arg)
        for (m, r, e, X) in ((p["mT"], kk, p["eps"], 4096 * p["Nc"]),
                             (p["mE"], kk + 1, p["epsE"], 32768 * L),
                             (p["mR"], kk, p["eps"], 4096 * L)):
            expo = m * e * e / (2 * RHO ** r + 2 * (RM ** r + 1) * e / 3)
            ok(b, expo >= LN2U * X.bit_length() and LN2U * X.bit_length() >= F(math.log(X)), "Bernstein size")
        # queries per reveal <= 8L, relay candidates <= ell <= L
        ok(b, 4 * (L - kk) <= 8 * L and p["ell"] <= L, "query counts")
    # block failure: 3 + 2J terms of 2^-11
    pblk = F(3 + 2 * J, 2048)
    ok(b, pblk == F(19, 2048) and pblk < F(1, 64), "block failure 19/2048 < 1/64")
    # vote: exact binomial tail and 2^g p^(g/2) <= 4^-g <= 2^-u
    for u in range(3, 201):
        g = -(-u // 2)
        ok(b, 4 ** g * pblk ** g <= F(1, 16 ** g), "(2^g p^(g/2))^2 <= 4^(-2g)")
        ok(b, F(1, 4 ** g) <= F(1, 2 ** u), "4^-g <= 2^-u")
        if u <= 60:
            tail = sum(math.comb(g, j) * pblk ** j * (1 - pblk) ** (g - j) for j in range(-(-g // 2), g + 1))
            ok(b, tail <= F(1, 2 ** u), "exact vote tail u=%d" % u)
    return worst[0] / worst[1], worst[1]


# ---------------------------------------------------------------- [C]
def block_C():
    b = "C"
    best = (F(0), 0)
    rbest = F(0)
    for L in range(400, 20001):
        p = seedr_params(L)
        need = F(2, 3) * max(F(p["Nblk"]), F(-(-p["W"] // L))) / (CB * F(L) ** 3)
        rneed = F(2, 3) * p["Nblk"] / (CB * F(L) ** 3)
        if need > best[0]:
            best = (need, L)
        if rneed > rbest:
            rbest = rneed
    ok(b, rbest <= 8 * 10 ** 6, "read term alone <= 8e6: %.4g" % float(rbest))
    p1000 = seedr_params(1000)
    ok(b, 11 * 10 ** 10 <= p1000["Nblk"] <= 12 * 10 ** 10, "N_blk at 1000")
    target = CSR if not MUTATE else 15 * 10 ** 8
    ok(b, best[0] <= target, "c_SR exhaustive: %.4g at L=%d" % (float(best[0]), best[1]))
    ok(b, best[1] == 414 and F(15264, 10) * 10 ** 6 <= best[0] <= F(15265, 10) * 10 ** 6,
       "largest need 1.52646e9 at L = 414")
    # majorant for L > 20000: k <= kap = ln L/ln 1.25; ceil(x) <= x + 1;
    # bitlen(x) <= log2 x + 1; ell <= L.  Every piece increases with L.
    a20 = math.log(20 / 19)
    lr = math.log(float(RHO))
    lR = math.log(59 / 56)
    l125 = math.log(1.25)

    def maj_parts(L):
        kap = math.log(L) / l125
        Nc = 7.6252 * 2 * L * math.exp(a20 * kap) + 1
        bl = lambda X: math.log2(X) + 1

        def bm(r, e, X):
            return (2 * math.exp(lr * r) + 2 * (math.exp(lR * r) + 1) * e / 3) / (e * e) * 0.6932 * bl(X) + 1
        eps = 1 / (8 * L)
        mT = bm(kap, eps, 4096 * Nc)
        mE = bm(kap + 1, 1 / (4 * L), 32768 * L)
        mR = bm(kap, eps, 4096 * L)
        ell = L
        Nblk = Nc + mT + (J + 1) * mE + J * mR
        W = kap * Nc + kap * Nc * mT + (J + 1) * mE * (2 * kap + 8 * L) + J * kap * ell * mR
        return Nblk, W
    # the majorant dominates the exact pieces where both are computed
    for L in (400, 414, 1000, 20000, 20001, 30000, 99991, 10 ** 5, 777777):
        p = seedr_params(L)
        Nb, W = maj_parts(L)
        ok(b, Nb >= p["Nblk"] and W >= p["W"], "majorant dominates N_blk, W_blk at L=%d" % L)
    # interval majorant on [2e4, 1e30]: on [a, 1.01 a] the need is at most
    # (2/3) 52500 max(N_blk(1.01 a), W_blk(1.01 a)/a + 1)/a^3
    a = 20000.0
    steps = 0
    worst = 0.0
    while a < 1e30:
        c = a * 1.01
        Nb, W = maj_parts(c)
        val = (2 / 3) * 52500 * max(Nb, W / a + 1) / a ** 3 * (1 + 1e-9)
        worst = max(worst, val)
        a = c
        steps += 1
    ok(b, worst <= target, "interval majorant on [2e4, 1e30]: %.4g" % worst)
    ok(b, worst < 4.05e8, "interval majorant below 4.05e8")
    # analytic tail L >= 1e30: need <= (2/3) 52500 sum_i c_i lam^p_i L^e_i with
    # lam = ln L, seven terms, every e_i < 0, each decreasing once lam > p_i/|e_i|
    L1 = 1e30
    lam1 = math.log(L1)
    al = a20 / l125
    be = lr / l125
    ga = lR / l125
    rho = float(RHO)
    n1 = 15.2504 + L1 ** -(1 + al)
    cT = (13 + math.log2(n1)) / lam1 + (1 + al) / math.log(2)
    cR = 13 / lam1 + 1 / math.log(2)
    cE = 16 / lam1 + 1 / math.log(2)
    slack = 1 + 1e-6
    tT = 0.6932 * cT * (128 + (16 / 3) * (L1 ** (ga - 1 - be) + L1 ** (-1 - be))) * slack
    tR = 0.6932 * cR * (128 + (16 / 3) * (L1 ** (ga - 1 - be) + L1 ** (-1 - be))) * slack
    tE = 0.6932 * cE * (32 * rho + (8 / 3) * (59 / 56 * L1 ** (ga - 1 - be) + L1 ** (-1 - be))) * slack
    terms = [(n1, 0, al - 2), (tT + 9 * tE + 8 * tR, 1, be - 1),
             (n1 / l125, 1, al - 3), (n1 * tT / l125, 2, al + be - 1),
             (18 * tE / l125, 2, be - 2), (72 * tE, 1, be - 1), (8 * tR / l125, 2, be - 1)]
    ok(b, len(terms) == 7 and all(pp <= 2 and e <= al + be - 1 < -0.53 for _, pp, e in terms),
       "tail exponents e_i <= a + b - 1 < -0.53, p_i <= 2")
    ok(b, all(e < 0 and lam1 > pp / -e for _, pp, e in terms) and lam1 > 2 / 0.532, "tail terms decreasing beyond 1e30")
    # the tail bound dominates the interval majorant near 1e30
    for Lx in (1e30, 1e31, 1e40):
        lam = math.log(Lx)
        Nb, W = maj_parts(Lx)
        mval = (2 / 3) * 52500 * max(Nb, W / Lx + 1) / Lx ** 3
        tval = (2 / 3) * 52500 * sum(cc * lam ** pp * math.exp(e * lam) for cc, pp, e in terms)
        ok(b, mval <= tval, "tail bound dominates the majorant at %.0e" % Lx)
    tail = (2 / 3) * 52500 * sum(cc * lam1 ** pp * math.exp(e * lam1) for cc, pp, e in terms)
    ok(b, tail <= 1e-3 and tail <= target, "tail at 1e30: %.3g" % tail)
    ok(b, (a20 + lr) / l125 - 1 < -0.53, "exponent")
    return float(best[0]), best[1], steps, float(rbest), p1000["Nblk"], worst, tail


# ---------------------------------------------------------------- [D]
def block_D():
    b = "D"
    # (K) => (W1), brute force on binary words
    n_cases = 0
    for h in range(3, 13):
        seen = set()
        for bits in product("AC", repeat=h):
            S = "".join(bits)
            c = canon(S)
            if c in seen:
                continue
            seen.add(c)
            for L in range(h // 2 + 1, h):
                if not L < h < 2 * L:
                    continue
                w1 = W1(S, L)
                for k in range(1, L):
                    run = longest_markerless_run(S, k)
                    for ell in range(1, L - k + 1 + (1 if MUTATE else 0)):
                        if run < ell:          # (K) at (k, ell)
                            n_cases += 1
                            ok(b, w1, "(K) => (W1) %s L=%d k=%d ell=%d" % (S, L, k, ell))
    # exact-oracle SEEDR on random words satisfying (K)
    rng = random.Random(50616)
    n_runs = 0
    n_k = 0
    for trial in range(60):
        L = rng.randint(24, 48)
        h = rng.randint(L + 1, 2 * L - 1)
        k = rng.randint(5, 8)
        ell = L - k + 1 - (-(-(L + k - 1) // J))
        if ell < 1:
            continue
        alph = "AC" if trial % 4 == 0 else ALPH
        S = "".join(rng.choice(alph) for _ in range(h))
        if trial % 5 == 1:      # plant a near repeat to make it structured
            q = rng.randint(3, 6)
            S = tandem(h - h % q, q, rng, lambda c: 1) + S[:h % q]
        if not has_K(S, k, ell):
            continue
        n_k += 1
        cs = canon(S)
        for x in marker_starts(S, k):
            for nz in (None, random.Random(trial * 1000 + x)):
                out = seedr_oracle(S, L, k, ell, x, noise=nz)
                ok(b, out == cs, "oracle SEEDR L=%d h=%d k=%d x=%d" % (L, h, k, x))
                n_runs += 1
    ok(b, n_k >= 20, "enough (K) words")
    # the count-one selection rule with estimates perturbed inside +-eps picks a marker
    for trial in range(300):
        L = rng.randint(400, 2000)
        h = rng.randint(L + 1, 2 * L - 1)
        eps = F(1, 8 * L)
        counts = [rng.choice([0, 0, 1, 2, 3, 7]) for _ in range(rng.randint(1, 30))]
        if 1 not in counts:
            counts.append(1)
        z = [F(c, h) + F(rng.randint(-999, 999), 1000) * eps for c in counts]
        A = [i for i in range(len(z)) if z[i] > F(1, 4 * L)]
        zmin = min(z[i] for i in A)
        i0 = min(i for i in A if z[i] <= zmin + 2 * eps)
        ok(b, counts[i0] == 1, "selection picks a count-1 candidate")
        # relay test against z* = z[i0]
        for c in (1, 2, 3):
            zy = F(c, h) + F(rng.randint(-999, 999), 1000) * eps
            ok(b, (abs(zy - z[i0]) <= 2 * eps) == (c == 1), "relay test exact")
    return n_cases, n_k, n_runs


# ---------------------------------------------------------------- [E]
def build_E1():
    return tie_fix(tandem(1500, 10, random.Random(506), lambda c: 1))


def build_E3():
    return tie_fix(tandem(1500, 25, random.Random(506), lambda c: 1 if c < 40 else 4))


def build_E4():
    rng = random.Random(506)
    R = "".join(rng.choice(ALPH) for _ in range(900))
    X = "".join(rng.choice(ALPH) for _ in range(40))
    Y = "".join(rng.choice(ALPH) for _ in range(60))
    S = R + X + R + Y
    allowed = list(range(900, 940)) + list(range(1840, 1900))
    return tie_fix(S, allowed)


def block_E():
    b = "E"
    L = 1000
    tW, _ = tau_W(L)
    tN = tau_N(L)
    ok(b, (tW, tN) == (200, 214), "tau_W, tau_N at 1000")
    k, ell = kL(L), ellL(L)
    ok(b, (k, ell) == (30, 842), "k, ell at 1000")
    info = {}
    for name, S, inK, exp in (("E1", build_E1(), True, dict(dmin=102, full=False)),
                              ("E3", build_E3(), True, dict(dmin=65, full=True)),
                              ("E4", build_E4(), False, dict(dmin=61, full=True))):
        h = len(S)
        mm, vals = dprofile(S, L)
        dmin = min(vals)
        dmax = max(vals)
        full = all(v in vals for v in range(dmin, dmax + 1))
        run = longest_markerless_run(S, k)
        lc = letter_counts(S)
        claimK = inK if not (MUTATE and name == "E4") else True
        ok(b, (run < ell) == claimK, "%s (K) status, run %d" % (name, run))
        ok(b, W1(S, L), "%s (W1)" % name)
        ok(b, L < h < 2 * L and 3 * h >= 4 * L and 5 * h >= 6 * L, "%s band, R2, outside marker band" % name)
        ok(b, dmin == exp["dmin"] and dmin < tW, "%s dmin %d < tau_W" % (name, dmin))
        ok(b, dmin < 13 * L // 50 - 1 and dmin < 2 * L // 5 - 1, "%s below W_band and H_gamma3 tiers" % name)
        ok(b, full == exp["full"], "%s gap-free spectrum %s" % (name, full))
        ok(b, any(2 * tN <= v < 3 * tN for v in vals), "%s has a pair in [2 tau_N, 3 tau_N): (G) fails" % name)
        ok(b, lc[0] == lc[1], "%s top two letter counts tie: (H1) fails" % name)
        ok(b, sorted(set(S)) == list(ALPH), "%s not a^(h-1) c" % name)
        idx = ("E1", "E3", "E4").index(name)
        ok(b, run == (0, 13, 875)[idx], "%s longest markerless run %d" % (name, run))
        ok(b, dmax == (866, 864, 801)[idx], "%s largest distance %d" % (name, dmax))
        ok(b, h == (1500, 1500, 1900)[idx], "%s length" % name)
        info[name] = (h, dmin, dmax, run, lc[0])
        if name == "E1":
            # non-transitive chain at threshold 150: d_10 < 150 everywhere, d_20 > 150 everywhere
            ok(b, mm[10][1] < 150 < mm[20][0], "E1 chain W_x ~ W_x+10 ~ W_x+20, W_x far from W_x+20")
            info["E1chain"] = (mm[10], mm[20])
            ok(b, mm[10] == (102, 117) and mm[20] == (189, 211), "E1 chain ranges d_10, d_20")
            ok(b, not full, "E1 has gaps")
        if name == "E3":
            sw = [s for s in mm if mm[s][0] < tW <= mm[s][1]]
            sw2 = [s for s in mm if mm[s][0] < 2 * tN <= mm[s][1]]
            ok(b, sw and sw2, "E3: single shifts sweep across tau_W and across 2 tau_N")
            info["E3sweep"] = (min(sw), mm[min(sw)], min(sw2), mm[min(sw2)]) if sw and sw2 else None
            ok(b, mm[50] == (106, 214) and mm[150] == (258, 450), "E3 sweeps d_50, d_150")
        if name == "E4":
            ok(b, mm[940][0] < tW and mm[940][1] >= 3 * tN, "E4 d_940 sweeps the gray band")
            ok(b, mm[940] == (61, 747), "E4 d_940 range")
    return info


# ---------------------------------------------------------------- [F]
def gp_word(L):
    h = 2 * L - 2
    S = ["A"] * h
    S[L - 2] = "C"
    S[2 * L - 3] = "G"
    return "".join(S)


def gp_competitors(L, side="left"):
    S = gp_word(L)
    if side == "right":          # right context of C = left context in the reversed word
        S = S[::-1]
    h = len(S)
    pc = S.index("C")
    x0 = (pc - (L - 1)) % h      # read start whose column L-1 is the C
    SS = S * 3
    w = SS[x0:x0 + L - 1]
    groups = {}
    # Hamming of contexts by the defect positions (only two non-A letters)
    defects = [i for i in range(h) if S[i] != "A"]
    for x in range(h):
        diff = 0
        for j in set([(p - x) % h for p in defects] + [(p - x0) % h for p in defects]):
            if j < L - 1 and SS[x + j] != w[j]:
                diff += 1
        key = (diff, SS[x + L - 1])
        groups[key] = groups.get(key, 0) + 1
    return groups


def binpmf(n, p):
    lg = math.lgamma
    lp, lq = math.log(p), math.log1p(-p)
    return [math.exp(lg(n + 1) - lg(i + 1) - lg(n - i + 1) + i * lp + (n - i) * lq) for i in range(n + 1)]


def conv(a, bb, cut=1e-300):
    out = [0.0] * (len(a) + len(bb) - 1)
    bnz = [(j, y) for j, y in enumerate(bb) if y > cut]
    for i, x in enumerate(a):
        if x <= cut:
            continue
        for j, y in bnz:
            out[i + j] += x * y
    return out


def cum(v):
    s = 0.0
    out = []
    for x in v:
        s += x
        out.append(s)
    return out


def block_F():
    b = "F"
    for L in (6, 9, 20, 57, 300, 1000, 1627):
        S = gp_word(L)
        ok(b, len(S) == 2 * L - 2 and L < len(S) < 2 * L, "band")
        if L <= 1000:
            ok(b, W1(S, L), "(W1) L=%d" % L)
        for side in ("left", "right"):
            g = gp_competitors(L, side)
            m = g.get((2, "A"), 0)
            ok(b, m == 2 * L - 4, "2L-4 competitors at Hamming 2, next A L=%d %s (%d)" % (L, side, m))
            ok(b, g.get((0, "C"), 0) == 1 and sum(v for (d, c), v in g.items() if c == "C") == 1,
               "only x0 has next letter C")
            # every window with next letter G has K(A|G) - K(C|G) = 0; windows at d <= 1 other than x0
            ok(b, all(c == "G" for (d, c), v in g.items() if d == 1), "d=1 windows have next letter G")
    # W1 at L = 1627 by direct check of the (L-1)-windows
    ok(b, W1(gp_word(1627), 1627), "(W1) L=1627")
    # the general bound: margin > 0 for every nonnegative weighting iff (2L-4) 57^-2 > 1
    Lstar = next(L for L in range(2, 10 ** 5) if (2 * L - 4) > 57 ** 2)
    ok(b, Lstar == (1627 if not MUTATE else 1626), "first L with 2L-4 > 3249")
    # (K) fails for the family (it is listed by MR's two-defect class instead)
    Lk = 1627
    ok(b, not has_K(gp_word(Lk), kL(Lk), ellL(Lk)), "(K) fails at L=1627")
    # Hamming-threshold tests at L = 1000: plurality wrong for every theta >= 1
    L = 1000
    g = gp_competitors(L)
    cdfs = {}
    for (d, c) in g:
        cdfs[d] = cum(conv(binpmf(L - 1 - d, 1 / 20), binpmf(d, 59 / 60)))
    wrong = []
    for th in range(0, L - 1):
        marg = 0.0
        for (d, c), cnt in g.items():
            p = cdfs[d][min(th, len(cdfs[d]) - 1)]
            if c == "A":
                marg += cnt * p
            elif c == "C":
                marg -= cnt * p
        wrong.append(marg > 0)
    ok(b, not wrong[0] and all(wrong[1:]), "Hamming tests wrong for every theta >= 1")
    # item 5: a weighting of the first j columns voting on column j, every j.
    # For the defect letter at p, the read x_j = p - j has context w; the
    # windows with A in column j each keep >= 57^-d of alpha (Lemma LR), so
    # the expected vote is wrong once sum 57^-d > 1.
    least = {}
    for L in (6, 31, 57, 300, 1627):
        S = gp_word(L)
        h = len(S)
        SS = S * 3
        defects = [i for i in range(h) if S[i] != "A"]
        lo = None
        for letter in "CG":
            pc = S.index(letter)
            for j in range(1, L):
                x0 = (pc - j) % h
                wd = set((q - x0) % h for q in defects if (q - x0) % h < j)
                hist = {}
                for x in range(h):
                    if SS[x + j] != "A":
                        continue
                    cols = wd | set((q - x) % h for q in defects if (q - x) % h < j)
                    d = sum(1 for i in cols if SS[x + i] != SS[x0 + i])
                    hist[d] = hist.get(d, 0) + 1
                tot = sum(F(c, 57 ** d) for d, c in hist.items())
                lo = tot if lo is None else min(lo, tot)
                if j <= L - 3:
                    ok(b, hist.get(0, 0) == 2 * (L - 2 - j), "Hamming-0 windows j=%d L=%d" % (j, L))
                    ok(b, tot > 1, "wrong vote j=%d L=%d" % (j, L))
                elif j == L - 2:
                    ok(b, hist.get(0, 0) == 0 and hist.get(1, 0) == 2 * L - 4, "Hamming-1 windows j=L-2, L=%d" % L)
                    if L >= 31:
                        ok(b, tot > 1, "wrong vote j=L-2 L=%d" % L)
                else:
                    ok(b, min(hist) == 2 and hist[2] == 2 * L - 4, "Hamming-2 windows j=L-1, L=%d" % L)
                    ok(b, (tot > 1) == (L >= 1627), "j=L-1 wrong exactly from 1627, L=%d" % L)
        least[L] = lo
    ok(b, least[1627] == F(3250, 3249), "least sum at L=1627 is 3250/3249")
    return Lstar, sum(wrong)


# ---------------------------------------------------------------- [G]
def block_G():
    b = "G"
    L = 1000
    S = build_E3()
    mm, vals = dprofile(S, L)
    dmin, dmax = min(vals), max(vals)
    p0, q1 = float(P0), float(Q1)
    cache = {}

    def cdf(d):
        if d not in cache:
            cache[d] = cum(conv(binpmf(L - d, p0), binpmf(d, q1), 1e-30))
        return cache[d]
    c0, cmin = cdf(0), cdf(dmin)
    best = (9.0, None)
    for th in range(0, 400):
        e = max(1 - c0[th], cmin[th])
        if e < best[0]:
            best = (e, th)
    pin = 1.146e-3 if not MUTATE else 2.0e-3
    ok(b, pin <= best[0] < 1.1465e-3 and best[1] == 126, "best fixed-threshold error %.7g at theta=%s" % best)
    lam2 = float(LAM2)
    worst = 1.0
    for th in range(int(p0 * L + lam2 * dmin) + 1, int(p0 * L + lam2 * dmax)):
        ds = round((th - p0 * L) / lam2)
        ok(b, ds in vals, "nearest distance attained")
        jj = cdf(ds)[th]
        worst = min(worst, jj, 1 - jj)
    ok(b, worst >= 0.4463, "coin flips in the gray interval: %.5f" % worst)
    _, M = tau_W(L)
    ok(b, best[0] > 1e6 / (192 * M * M), "far above the WS per-pair budget")
    return best[0], best[1], worst


# ---------------------------------------------------------------- [H]
LQ = math.log(0.95)


def noisy_read(SS, s, L, rng):
    """each column kept w.p. 19/20, else one of the 3 other letters uniformly"""
    out = list(SS[s:s + L])
    pos = int(math.log(1.0 - rng.random()) / LQ)     # geometric skip to the next error
    while pos < L:
        a = out[pos]
        out[pos] = [x for x in ALPH if x != a][rng.randrange(3)]
        pos += 1 + int(math.log(1.0 - rng.random()) / LQ)
    return "".join(out)


def seedr_sim(S, L, k, rng, Nc, mT, mE, mR):
    """SEEDR block logic with real reads (reduced sizes)."""
    h = len(S)
    SS = S * 4
    ell = L - k + 1 - (-(-(L + k - 1) // J))
    eps = 1 / (8 * L)

    def X(mmc, r):         # product of r inverse-channel factors with mmc mismatches
        return (59 / 56) ** (r - mmc) * (-1 / 56) ** mmc

    def reads(m):
        return [noisy_read(SS, rng.randrange(h), L, rng) for _ in range(m)]

    def ham(a, bb):
        return sum(1 for x, y in zip(a, bb) if x != y)

    def zest(cands, rs):    # mean of X_v over reads, column 0 placement
        hist = {}
        for r in rs:
            t = r[:k]
            hist[t] = hist.get(t, 0) + 1
        out = []
        for v in cands:
            out.append(sum(cnt * X(ham(v, t), k) for t, cnt in hist.items()) / len(rs))
        return out

    def reveal(v, offsets, rs):
        acc = {o: {a: 0.0 for a in ALPH} for o in offsets}
        for r in rs:
            pf = X(ham(v, r[:k]), k)
            pb = X(ham(v, r[L - k:]), k)
            for o in offsets:
                if o >= k:
                    acc[o][r[o]] += pf
                else:
                    acc[o][r[L - k + o]] += pb
        res = {}
        for o in offsets:
            tot = sum(acc[o].values())
            sc = {a: (60 / 56 * acc[o][a] - tot / 56) / len(rs) for a in ALPH}
            res[o] = max(ALPH, key=lambda a: (sc[a], a))
        return res
    cands = [r[:k] for r in reads(Nc)]
    uniq = sorted(set(cands))
    zs = dict(zip(uniq, zest(uniq, reads(mT))))
    A = [i for i, v in enumerate(cands) if zs[v] > 1 / (4 * L)]
    if not A:
        return None
    zmin = min(zs[cands[i]] for i in A)
    i0 = min(i for i in A if zs[cands[i]] <= zmin + 2 * eps)
    v = cands[i0]
    zst = zs[v]
    V = {o: v[o] for o in range(k)}
    V.update(reveal(v, list(range(k, L)), reads(mE)))
    hi = L - 1
    for rnd in range(J + 1):
        for o in range(1, hi - k + 2):
            if "".join(V[o + i] for i in range(k)) == v:
                return canon("".join(V[i] for i in range(o))) if L < o < 2 * L else None
        if rnd == J:
            return None
        ys = list(range(hi - k + 2 - ell, hi - k + 2))
        ws = ["".join(V[y + i] for i in range(k)) for y in ys]
        zy = zest(ws, reads(mR))
        us = [y for y, z in zip(ys, zy) if abs(z - zst) <= 2 * eps]
        if not us:
            return None
        y = max(us)
        wy = "".join(V[y + i] for i in range(k))
        new = reveal(wy, list(range(hi + 1 - y, L)), reads(mE))
        for o, a in new.items():
            V[y + o] = a
        hi = y + L - 1
    return None


def block_H():
    b = "H"
    res = []
    for seed, L, h, k in ((7, 20, 23, 4), (11, 20, 27, 4)):
        rng = random.Random(seed)
        while True:
            S = "".join(rng.choice(ALPH) for _ in range(h))
            ell = L - k + 1 - (-(-(L + k - 1) // J))
            if has_K(S, k, ell) and W1(S, L):
                break
        out = seedr_sim(S, L, k, random.Random(seed + 100), Nc=300, mT=50000, mE=50000, mR=50000)
        expect = canon(S) if not MUTATE else canon(S)[1:] + canon(S)[0]
        ok(b, out == expect, "simulation L=%d h=%d" % (L, h))
        res.append(out == canon(S))
    return sum(res), len(res)


# ---------------------------------------------------------------- [I]
def block_I():
    b = "I"

    def mu(S, L):
        h = len(S)
        SS = S + S[:L]
        for r in range(1, L + 1):
            for Jc in combinations(range(1, L), r - 1):
                Jc = (0,) + Jc
                cnt = {}
                for x in range(h):
                    t = tuple(SS[x + j] for j in Jc)
                    cnt[t] = cnt.get(t, 0) + 1
                if 1 in cnt.values():
                    return r
        return None

    def contig(S):
        for k in range(1, len(S) + 1):
            if 1 in kmer_counts(S, k).values():
                return k
    table = {}
    for L in range(4, 8):
        bm = bc = 0
        for h in range(L + 1, min(2 * L, 14)):
            seen = set()
            for bits in product("AC", repeat=h):
                S = "".join(bits)
                c = canon(S)
                if c in seen:
                    continue
                seen.add(c)
                if not W1(S, L):
                    continue
                bm = max(bm, mu(S, L))
                bc = max(bc, contig(S))
        table[L] = (bm, bc)
    claim = {4: (2, 2), 5: (2, 3), 6: (3, 3), 7: (3, 4)}
    if MUTATE:
        claim[7] = (2, 4)
    ok(b, table == claim, "census %s" % table)
    return table


# ---------------------------------------------------------------- [J]
def block_J():
    b = "J"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "gradual-near-repeat-506.md")
    cands = [here, os.path.join(here, "repo", "docs", "research")]
    root = next((c for c in cands if os.path.exists(os.path.join(c, "sepgen-506.md"))), None)
    ok(b, root is not None and os.path.exists(note), "docs/research and the note found")
    if root is None or not os.path.exists(note):
        return 0
    text = open(note, encoding="utf-8").read()
    links = set(re.findall(r"\]\(([^)#:\s]+\.(?:md|py))(?:#[^)]*)?\)", text))
    own = {"gradual-near-repeat-506.md", "verify_506_gradual_near_repeat.py"}
    dropped = "list-completeness-map-506.md" if MUTATE else None
    ok(b, "list-completeness-map-506.md" in links, "links the map")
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
                     ("I", block_I), ("J", block_J)]:
        info[name] = fn()
    blocks = "ABCDEFGHIJ"
    if MUTATE:
        caught = [x for x in blocks if x in failures]
        print("MUTATION: %d/%d blocks caught (%s)" % (len(caught), len(blocks), "".join(caught)))
        sys.exit(1 if len(caught) == len(blocks) else 2)
    if failures:
        for kk, v in sorted(failures.items()):
            print("FAIL [%s]: %d failures, e.g. %s" % (kk, len(v), v[0]))
        sys.exit(1)
    e = info["E"]
    print("OK: %d checks passed (10 blocks; moment instances %d; min ell/L %.4f at L=%d; "
          "c_SR need %.6g at L=%d, majorant intervals %d, read term %.4g, N_blk(1000) %.3g, interval max %.4g, tail %.3g; (K)=>(W1) cases %d, oracle words %d runs %d; "
          "E1 %s chain %s; E3 %s sweep %s; E4 %s; GP first L %d, wrong thetas %d; "
          "AT best error %.7g at theta %s, gray coin >= %.5f; sims %d/%d; census %s; links %d)"
          % (checks, info["A"], info["B"][0], info["B"][1], info["C"][0], info["C"][1], info["C"][2], info["C"][3], info["C"][4], info["C"][5], info["C"][6],
             info["D"][0], info["D"][1], info["D"][2], e["E1"], e["E1chain"], e["E3"], e["E3sweep"],
             e["E4"], info["F"][0], info["F"][1], info["G"][0], info["G"][1], info["G"][2],
             info["H"][0], info["H"][1], info["I"], info["J"]))


if __name__ == "__main__":
    main()
