#!/usr/bin/env python3
"""Verifier for long-genome-marker-proposer-506.md (#506, exactly epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_long_genome_marker_proposer.py [--mutate]

Prints "OK: ..." and exits 0 when every check passes; prints the failing
blocks and exits 1 otherwise.  With --mutate one claim per block is replaced
by a false variant; every block must then fail, and the script exits 1.

Blocks
  [A] channel identities: inverse channel M, K M = I, second moments
      rho = 3307/3136 and 59/3136; E[X_P | start] = 1[P occurs at start] and
      E[X_P^2 | start] <= rho^r by full noise enumeration for contiguous
      prefix patterns and prefix-plus-one-point patterns on small words.
  [B] LMARK parameters and decision margins at every h <= H (scale-free,
      exact), candidate miss bound, Bernstein sizes, block failure 2^-9,
      vote bound against exact binomial tails, monotonicity of the
      affordability test in the scale, the relay cap J.
  [C] read constant c_LM = 10^10: exact for every (L, j) with H = 2^j L
      < 6400 and, beyond, 400 <= L <= 20000, j <= 3; for H >= 6400 the
      explicit majorant of the note (coefficient inequalities, exact values
      at k = 39..400, monotone decrease, ratio bound for the tail).
  [D] combinatorics: (K-reach) implies (W1) by brute force; the two-step
      relay lemma; the two-loop lemma (one (L-1)-mer repeated exactly twice
      gives a singleton spectrum fibre) by brute force; the exact-oracle
      LMARK (estimates = means + adversarial errors inside the proved
      tolerances, the theorem's own k(H), eps, eps_E; one fixed estimate per
      (pattern, sample), as with a real shared sample) returns canon(S) on
      random members and on every explicit member of [E]; a work counter
      stays within W_blk (with the reappearance term (k+1)(H+3L)) on members
      and on a member longer than the scale (review R-LM-1, R-LM-8).
  [E] explicit members at L = 1000 (h >= 2L, h < K): planted exact repeat,
      planted sparse near-repeat, counter word (near square), coded
      near-constant word; and the band word E4 of the seed-relay note.
      (W1), (K-reach), an explicit close window pair (dmin upper bound),
      tau_LW, tier, K; every outside-row fact used in the note.
  [F] the R3 member at L = 400: the counter word C_20 of length 22 * 2^20:
      structural facts, K(400) <= h < K4(400), not (D), close pair.
  [G] obstruction witnesses: O1 (exact repeat of length L - 1: in C_506,
      not (W1)) and O2 (mosaic plus repeat: (W1) but not (K-reach)),
      both with dmin < tau_LW; the one-sided reach obstruction for O1.
  [H] reduced-scale LMARK with real noisy reads at L = 10 (theorem's
      thresholds and decision rules, sample sizes reduced) [numerical].
  [I] map facts: H_SR contained in H_LM in the band (400 <= L <= 10^6);
      random-word bound; pigeonhole emptiness; read-start numbers.
  [L] every relative link of the note resolves in docs/research/.
"""
import math
import os
import random
import re
import sys
import itertools
from collections import Counter, deque
from fractions import Fraction as F

MUT = "--mutate" in sys.argv
FAILS = []
CHECKS = [0]
INFO = {}


def chk(block, cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        FAILS.append((block, msg))


# ---------------------------------------------------------------- channel
ALPH = b"ACGT"
KEEP = F(19, 20)
SUB = F(1, 60)
RHO = F(3307, 3136)
RM = F(59, 56)
LN2U = F(6932, 10000)          # ln x < 0.6932 bitlen(x)
Q20 = F(20, 19)
C_B_INV = 52500                # c_B >= 1/52500 (X5(2))
C_LM = 10 ** 10


def ceilF(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def ceil_div(a, b):
    return -(-a // b)


def bern(r, e, X):
    """Bernstein sample size: failure <= 2/X for one estimate (note §2)."""
    return ceilF((2 * RHO ** r + 2 * (RM ** r + 1) * e / 3) / (e * e) * LN2U * int(X).bit_length())


def klog(H):
    """largest k >= 0 with 5^k <= 4^k H."""
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * H:
        k += 1
    return k


def kH(H, L):
    return min(klog(H), L // 2)


kS = kH          # the class parameter k_S(h) = min(floor(log_{5/4} h), floor(L/2))

_pc = {}


def params(L, j):
    key = (L, j)
    if key in _pc:
        return _pc[key]
    H = (1 << j) * L
    k = kH(H, L)
    Nc = ceilF(F(76252, 10000) * 2 * L * Q20 ** k)
    eps = F(1, 8 * H)
    epsE = F(1, 4 * H)
    mT = bern(k, eps, 4096 * Nc)
    mR = bern(k, eps, 4096 * H * k)
    mE = bern(k + 1, epsE, 16384 * H * k * L)
    J = 2 * ceil_div(H + k - L, L - k)
    Nblk = Nc + mT + mR + mE
    W = (k * Nc + k * Nc * mT + 2 * k * J * L * mR + (J + 1) * mE * (k + 2 * L)
         + (k + 1) ** 2 * Nc + (k + 1) ** 3 * J * L + 8 * (k + 2) ** 2 * L * (J + 1)
         + (k + 1) * (H + 3 * L) + (H + 2 * L) ** 2)
    r = dict(H=H, k=k, Nc=Nc, eps=eps, epsE=epsE, mT=mT, mR=mR, mE=mE, J=J, Nblk=Nblk, W=W)
    _pc[key] = r
    return r


def need(L, j):
    """(2/3) 52500 max(N_blk, ceil(W/L)) L / h_min^4: the read constant needed at scale j."""
    p = params(L, j)
    hmin = L + 1 if j == 1 else (1 << (j - 1)) * L + 1
    return F(2, 3) * C_B_INV * max(p["Nblk"], ceil_div(p["W"], L)) * L / F(hmin) ** 4


# ---------------------------------------------------------------- LWSEP / map thresholds (formulas of the LWSEP note and the map)
S2N, S2D = 7859, 90000


def ok_delta(D, ell, L):
    return 3 * S2D * D * D >= 2 * ell * (3 * S2N * L + S2D * D)


def delta_of(ell, L):
    hi = 2 * ell + L
    lo = 1
    while lo < hi:
        mid = (lo + hi) // 2
        if ok_delta(mid, ell, L):
            hi = mid
        else:
            lo = mid + 1
    return lo


def tau_LW(L, h):
    j = 1
    while (1 << j) * L < h:
        j += 1
    H = (1 << j) * L
    X = (1 << 11) * j * (j + 1) * H * L
    m = 6 * X.bit_length()
    M = H * m
    Z = (1 << 9) * j * (j + 1) * M * M
    ell = ceil_div(7 * Z.bit_length(), 10)
    D = delta_of(ell, L)
    return ceil_div(450 * D, 196)


def tier(L):
    if L < 1000:
        return F(8 * L, 25) - 1
    if L < 4000:
        return F(29 * L, 100) - 1
    return F(13 * L, 50) - 1


def K_of(L):
    a = L * L * 3307 ** L
    b = 3136 ** L
    k = max(L, math.isqrt(a // b))
    while k * k * b < a:
        k += 1
    while k > L and (k - 1) * (k - 1) * b >= a:
        k -= 1
    return k


# ---------------------------------------------------------------- word combinatorics
def cyc(S, x, j):
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    return S[x:] + S[:x + j - h]


def counts_upto(S, kmax):
    h = len(S)
    Sd = S + S[:kmax]
    return [None] + [Counter(Sd[x:x + j] for x in range(h)) for j in range(1, kmax + 1)]


def mu_array(S, kmax, C=None):
    """mu(x): least j <= kmax with S[x, x+j) occurring once (cyclically); None if none."""
    h = len(S)
    Sd = S + S[:kmax]
    C = C or counts_upto(S, kmax)
    mu = [None] * h
    for x in range(h):
        for j in range(1, kmax + 1):
            if C[j][Sd[x:x + j]] == 1:
                mu[x] = j
                break
    return mu


def reach_violation(S, L, k):
    """(K-reach) at cap k: every x has y in (x, x+L-1] and j <= k with S[y,y+j) unique and y+j-1 <= x+L-1.
    Returns None if it holds, else a violating x."""
    h = len(S)
    mu = mu_array(S, k)
    INF = 10 ** 18
    end = [(y + mu[y] - 1) if mu[y] is not None else INF for y in range(h)]
    ext = [end[y % h] + (y // h) * h if end[y % h] < INF else INF for y in range(2 * h + L)]
    dq = deque()
    # sliding minimum of ext over y in [x+1, x+L-1]
    for y in range(1, L):
        while dq and ext[dq[-1]] >= ext[y]:
            dq.pop()
        dq.append(y)
    for x in range(h):
        if x > 0:
            y = x + L - 1
            while dq and ext[dq[-1]] >= ext[y]:
                dq.pop()
            dq.append(y)
            while dq[0] <= x:
                dq.popleft()
        if ext[dq[0]] > x + L - 1:
            return x
    return None


def longest_markerless(S, k):
    """longest cyclic run of positions whose k-mer is not unique."""
    h = len(S)
    C = Counter(cyc(S, x, k) for x in range(h))
    bad = [C[cyc(S, x, k)] > 1 for x in range(h)]
    if all(bad):
        return h
    best = run = 0
    for b in bad + bad:
        run = run + 1 if b else 0
        best = max(best, run)
    return min(best, h)


def w1(S, L):
    h = len(S)
    Sd = S + S[:L]
    return len(set(Sd[x:x + L - 1] for x in range(h))) == h


def repeated_lm1(S, L):
    h = len(S)
    Sd = S + S[:L]
    c = Counter(Sd[x:x + L - 1] for x in range(h))
    return sorted(v for v in c.values() if v > 1)


def ham(a, b):
    return sum(1 for p, q in zip(a, b) if p != q)


def window(S, x, L):
    return cyc(S, x, L)


def dprof(S, L, s):
    """d_s(x) = Hamming(W_x, W_{x+s}) for every x, O(h)."""
    h = len(S)
    diff = [1 if S[x] != S[(x + s) % h] else 0 for x in range(h)]
    cur = sum(diff[x % h] for x in range(L))
    out = []
    for x in range(h):
        out.append(cur)
        cur += diff[(x + L) % h] - diff[x]
    return out


def booth(S):
    """least rotation (Booth)."""
    s = S + S
    n = len(S)
    f = [-1] * (2 * n)
    k = 0
    for j in range(1, 2 * n):
        sj = s[j]
        i = f[j - k - 1]
        while i != -1 and sj != s[k + i + 1]:
            if sj < s[k + i + 1]:
                k = j - i - 1
            i = f[i]
        if sj != s[k + i + 1]:
            if sj < s[k]:
                k = j
            f[j - k] = -1
        else:
            f[j - k] = i + 1
    return s[k:k + n]


def primitive(S):
    h = len(S)
    return all(not (h % p == 0 and S == S[p:] + S[:p]) for p in range(1, h))


# ---------------------------------------------------------------- LMARK block (decision logic shared by oracle and sample runs)
class OracleEst:
    """Every estimate = exact mean + perturbation inside the proved tolerance."""

    def __init__(self, S, kmax, H, rng, mode):
        self.S = S
        self.h = len(S)
        self.kmax = kmax
        self.C = counts_upto(S, kmax + 1)
        Sd = S + S[:kmax + 1]
        self.first = [None] + [dict() for _ in range(kmax + 1)]
        for j in range(1, kmax + 2):
            d = self.first[j]
            for x in range(self.h):
                d.setdefault(Sd[x:x + j], x)
        self.eps = F(1, 8 * H)
        self.epsE = F(1, 4 * H)
        self.rng = rng
        self.mode = mode
        self.queries = 0
        self.memo = {}            # one estimate per (sample, pattern), as with a real sample

    def pert(self, e):
        if self.mode == "zero":
            return F(0)
        r = self.rng.random()
        if r < 0.4:
            return e
        if r < 0.8:
            return -e
        return e * F(self.rng.randrange(-1000, 1001), 1000)

    def count(self, P):
        j = len(P)
        if j <= self.kmax + 1:
            return self.C[j][P]
        Sd = self.S + self.S[:j]
        return sum(1 for x in range(self.h) if Sd[x:x + j] == P)

    def z(self, P, sample):
        self.queries += 1
        key = (sample, P)
        if key not in self.memo:
            self.memo[key] = F(self.count(P), self.h) + self.pert(self.eps)
        return self.memo[key]

    def reveal(self, P, offs):
        """for each offset o (>= len P) and letter b: estimate of c(P u {(o,b)})/h."""
        j = len(P)
        occ = []
        if self.count(P) == 1:
            occ = [self.first[j][P]]
        else:
            Sd = self.S + self.S[:j]
            occ = [x for x in range(self.h) if Sd[x:x + j] == P]
        out = {}
        for o in offs:
            row = {}
            for b in ALPH:
                key = ("E", P, o, b)
                if key not in self.memo:
                    c = sum(1 for x in occ if self.S[(x + o) % self.h] == b)
                    self.memo[key] = F(c, self.h) + self.pert(self.epsE)
                row[b] = self.memo[key]
            out[o] = row
        return out


def lmark_block(est, cands, L, H, k, work=None):
    """One LMARK block on given candidates; returns (word or None, info).
    If work is a dict, the read-independent loop counters are recorded in it:
    reappearance letter comparisons, relay positions y, reveal rounds,
    revealed letters, the largest hi and the rotation length."""
    if work is None:
        work = {}
    for key in ("reapp", "ypos", "rounds", "letters", "maxhi", "rot"):
        work[key] = 0
    eps = F(1, 8 * H)
    zs = [est.z(v, "T") for v in cands]
    A = [i for i in range(len(cands)) if zs[i] > 2 * eps]
    if not A:
        return None, "empty A"
    zmin = min(zs[i] for i in A)
    istar = min(i for i in A if zs[i] <= zmin + 2 * eps)
    v = cands[istar]
    zst = zs[istar]
    V = bytearray(v)
    rv = est.reveal(v, range(k, L))
    for o in range(k, L):
        row = rv[o]
        V.append(max(ALPH, key=lambda b: (row[b], -ALPH.index(b))))
    work["rounds"] += 1
    work["letters"] += L - k
    hi = L - 1
    ycur = 0
    J = 2 * ceil_div(H + k - L, L - k)
    checked = 0          # reappearance checked for o <= checked
    relays = 0
    ys = [0]
    while True:
        top = hi - k + 1
        work["maxhi"] = max(work["maxhi"], hi)
        for o in range(max(1, checked + 1), top + 1):
            work["reapp"] += k + 1
            if bytes(V[o:o + k]) == v:
                hh = o
                if L < hh <= H:
                    work["rot"] = hh
                    return booth(bytes(V[:hh])), dict(relays=relays, ys=ys, h=hh)
                return None, "bad length"
        checked = max(checked, top)
        if relays >= J or hi > H + 2 * L:
            return None, "relay cap"
        found = None
        for y in range(hi, ycur, -1):
            work["ypos"] += 1
            for jj in range(1, min(k, hi - y + 1) + 1):
                if abs(est.z(bytes(V[y:y + jj]), "R") - zst) <= 2 * eps:
                    found = (y, jj)
                    break
            if found:
                break
        if not found:
            return None, "no usable relay"
        y, jj = found
        P = bytes(V[y:y + jj])
        newo = range(hi + 1, y + L)
        rv = est.reveal(P, [o - y for o in newo])
        for o in newo:
            row = rv[o - y]
            V.append(max(ALPH, key=lambda b: (row[b], -ALPH.index(b))))
        work["rounds"] += 1
        work["letters"] += len(newo)
        hi = y + L - 1
        ycur = y
        ys.append(y)
        relays += 1


def oracle_candidates(S, k, rng, nmark=3, nerr=8, nrep=3):
    """true k-mers at marker starts, true k-mers with count >= 2 if any, and noisy copies."""
    h = len(S)
    C = Counter(cyc(S, x, k) for x in range(h))
    marks = [x for x in range(h) if C[cyc(S, x, k)] == 1]
    reps = [x for x in range(h) if C[cyc(S, x, k)] > 1]
    out = []
    for _ in range(nerr):
        x = rng.randrange(h)
        w = bytearray(cyc(S, x, k))
        for _ in range(1 + rng.randrange(3)):
            p = rng.randrange(k)
            w[p] = rng.choice([c for c in ALPH if c != w[p]])
        out.append(bytes(w))
    for _ in range(nrep):
        if reps:
            out.append(cyc(S, rng.choice(reps), k))
    for _ in range(nmark):
        out.append(cyc(S, rng.choice(marks), k))
    rng.shuffle(out)
    return out


def oracle_run(S, L, H, rng, mode="adv", work=None):
    k = kH(H, L)
    est = OracleEst(S, k, H, rng, mode)
    cands = oracle_candidates(S, k, rng)
    return lmark_block(est, cands, L, H, k, work)


def run_work(work, L, j, ncand):
    """The work of a real block whose read-independent loops ran as recorded in `work`
    (each term as in the note's §3, Work (B3)); the caller checks it against W_blk."""
    p = params(L, j)
    k, Nc, mT, mR, mE = p["k"], p["Nc"], p["mT"], p["mR"], p["mE"]
    return (k * Nc + k * Nc * mT + 2 * k * mR * work["ypos"]
            + mE * (k * work["rounds"] + 2 * work["letters"])
            + (k + 1) ** 2 * Nc + (k + 1) ** 3 * work["ypos"] + 8 * (k + 2) ** 2 * work["letters"]
            + work["reapp"] + work["rot"] ** 2)


def work_ok(work, L, j):
    """the loop counters against the bounds behind W_blk (with (k+1)(H+3L))."""
    p = params(L, j)
    H, k, J = p["H"], p["k"], p["J"]
    return (work["ypos"] <= J * (L - 1) and work["rounds"] <= J + 1 and work["letters"] <= (J + 1) * L
            and work["reapp"] <= (k + 1) * (H + 3 * L) and work["maxhi"] < H + 3 * L
            and work["rot"] <= H and run_work(work, L, j, p["Nc"]) <= p["W"])


def scale_of(L, h):
    j = 1
    while (1 << j) * L < h:
        j += 1
    return j, (1 << j) * L


# ---------------------------------------------------------------- block A
def M_inv(w, y):
    return F(59, 56) if w == y else F(-1, 56)


def Kch(y, x):
    return KEEP if y == x else SUB


def block_A():
    B = "A"
    # K M = I and the two second moments
    for a in ALPH:
        for b in ALPH:
            s = sum(Kch(y, a) * M_inv(b, y) for y in ALPH)
            chk(B, s == (1 if a == b else 0), "KM=I")
        s2 = [sum(Kch(y, a) * M_inv(b, y) ** 2 for y in ALPH) for b in ALPH]
        for b in ALPH:
            want = RHO if a == b else F(59, 3136)
            chk(B, s2[ALPH.index(b)] == want, "second moment")
    chk(B, RM < RHO and F(59, 3136) < RHO, "R < rho")
    rng = random.Random(11)
    for trial in range(40):
        h = rng.randrange(3, 7)
        S = bytes(rng.choice(ALPH) for _ in range(h))
        r = rng.randrange(1, 4)
        P = bytes(rng.choice(ALPH) for _ in range(r))
        cols = list(range(r))
        if rng.random() < 0.5:
            cols.append(r + rng.randrange(2))      # prefix plus one point
            P = P + bytes([rng.choice(ALPH)])
        tot = F(0)
        for s in range(h):
            m1 = F(0)
            m2 = F(0)
            for ys in itertools.product(ALPH, repeat=len(cols)):
                pr = F(1)
                X = F(1)
                for c, w, y in zip(cols, P, ys):
                    pr *= Kch(y, S[(s + c) % h])
                    X *= M_inv(w, y)
                m1 += pr * X
                m2 += pr * X * X
            occ = all(S[(s + c) % h] == w for c, w in zip(cols, P))
            chk(B, m1 == (1 if occ else 0), "E[X|s]")
            chk(B, m2 <= RHO ** len(cols), "E[X^2|s]")
            tot += m1
        cnt = sum(1 for s in range(h) if all(S[(s + c) % h] == w for c, w in zip(cols, P)))
        chk(B, tot / h == F(cnt, h), "E X = c/h")
    # |X| <= R^r and the closed form (-1)^mm 59^(r-mm)/56^r
    for r in range(1, 6):
        for mm in range(r + 1):
            X = F((-1) ** mm * 59 ** (r - mm), 56 ** r)
            chk(B, abs(X) <= RM ** r, "|X| <= R^r")
    if MUT:
        chk(B, sum(Kch(y, 65) * M_inv(65, y) ** 2 for y in ALPH) == F(59, 3136), "mutant")


# ---------------------------------------------------------------- block B
def binom_tail_ge(g, p, t):
    return sum(math.comb(g, i) * p ** i * (1 - p) ** (g - i) for i in range(t, g + 1))


def block_B():
    B = "B"
    # decision margins at every h <= H (exact); the margins are scale-free in 1/h >= 1/H
    for H in (20, 40, 800, 1600, 6400):
        eps = F(1, 8 * H)
        epsE = F(1, 4 * H)
        for h in range(2, H + 1):
            ih = F(1, h)
            chk(B, eps < 2 * eps < ih - eps, "count 0 vs >= 1")
            chk(B, ih + 3 * eps < 2 * ih - eps, "selection forces count 1")
            chk(B, ih - 2 * eps > 2 * eps, "relay: count >= 2 rejected")
            chk(B, ih - epsE > epsE, "reveal argmax")
    # candidate miss: exp(-7.6252) < 2^-11 (ln 2 < 0.693148)
    chk(B, F(76252, 10000) > 11 * F(693148, 10 ** 6), "7.6252 > 11 ln 2")
    chk(B, F(693148, 10 ** 6) > F(6931471805, 10 ** 10) and F(6932, 10000) > F(693148, 10 ** 6), "ln2 brackets")
    # block failure 4 * 2^-11 = 2^-9 and the vote
    p = F(4, 2048)
    chk(B, p == F(1, 512), "block failure 2^-9")
    for u in range(3, 61):
        g = ceil_div(u, 2)
        bound = 2.0 ** g * (1 / 512.0) ** (g / 2.0)
        chk(B, bound <= 2.0 ** (-u), "2^g p^(g/2) <= 2^-u")
        chk(B, float(binom_tail_ge(g, p, ceil_div(g, 2))) <= bound * (1 + 1e-12), "exact tail <= bound")
        chk(B, g <= F(2 * u, 3), "g <= 2u/3")
    # monotonicity of the affordability test in the scale; J and the relay count
    for L in (400, 401, 404, 1000, 4096, 10 ** 5):
        prev = None
        for j in range(1, 26):
            q = params(L, j)
            if prev:
                chk(B, q["Nblk"] >= prev["Nblk"] and q["W"] >= prev["W"] and q["k"] >= prev["k"], "monotone")
            chk(B, 2 * q["k"] <= L and q["k"] >= 1, "k <= L/2")
            chk(B, q["Nblk"] * L <= q["W"], "N_blk L <= W")
            chk(B, q["W"] >= q["H"] ** 3, "W >= H^3 (parameter sizes)")
            for h in (L + 1, q["H"] // 2 + 1, q["H"]):
                if h <= q["H"]:
                    chk(B, q["J"] >= 2 * ceil_div(h + q["k"] - L, L - q["k"]), "J suffices")
            prev = q
    # k(H): 5^k <= 4^k H < 5^(k+1); values used in the note
    for H, kk in ((800, 29), (808, 30), (2000, 34), (8000, 40), (16000, 43), (6400, 39)):
        chk(B, klog(H) == kk, "klog %d" % H)
    if MUT:
        chk(B, F(1, 4096) * 5 <= F(1, 1024), "mutant: 5 * 2^-12 <= 2^-10 false")
        chk(B, klog(808) == 29, "mutant")


# ---------------------------------------------------------------- block C
L2_125 = F(321929, 10 ** 6)        # > log2(5/4) = 0.3219280...
L2_6400 = F(126439, 10 ** 4)       # > log2(6400) = 12.64385...
L2_Q = F(74001, 10 ** 6)           # > log2(20/19) = 0.0740005...


def log2_up(x):
    """rational upper bound on log2 x for a positive rational or int (via bit lengths of a power)."""
    x = F(x)
    # log2 x <= (bitlen(ceil(x^64)))/64
    y = ceilF(x ** 64)
    return F(y.bit_length(), 64)


def majorant(k, H, lam):
    """560000 (W_maj + H/2)/H^4, the note's majorant at fixed k, H >= 6400, with lam >= log2 H."""
    q, rho, R = Q20, RHO, RM
    a = LN2U
    nc = F(76252, 10000) * H * q ** k + 1
    bT = lam + L2_Q * k + F(1594, 100)
    bR = 13 + lam + log2_up(k)
    bE = 14 + 2 * lam + log2_up(k)
    cTR = 128 * rho ** k * H * H + F(16, 3) * (R ** k + 1) * H
    mT = cTR * a * bT + 1
    mR = cTR * a * bR + 1
    mE = (32 * rho ** (k + 1) * H * H + F(8, 3) * (R ** (k + 1) + 1) * H) * a * bE + 1
    W = (k * nc + k * nc * mT + 2 * k * 6 * H * mR + F(1625, 100) * H * mE
         + (k + 1) ** 2 * nc + (k + 1) ** 3 * 6 * H + 8 * (k + 2) ** 2 * F(13, 2) * H
         + (k + 1) * F(5, 2) * H + 4 * H * H)
    return 560000 * (W + H / 2) / H ** 4


def block_C():
    B = "C"
    best = (F(0), None)
    for L in range(400, 20001):
        for j in (1, 2, 3):
            v = need(L, j)
            if v > best[0]:
                best = (v, (L, j))
    # every scale H = 2^j L < 6400 with L >= 400 has j <= 3, so the loop above covers it
    chk(B, (1 << 4) * 400 >= 6400, "H < 6400 implies j <= 3")
    INFO["cmax"] = (float(best[0]), best[1])
    chk(B, best[0] <= C_LM, "exhaustive max <= 1e10")
    chk(B, best[1] == (404, 1) and F(96, 10) * 10 ** 9 < best[0] < F(961, 100) * 10 ** 9, "max 9.60e9 at (404, 1)")
    # majorant region H >= 6400: coefficient facts
    chk(B, log2_up(F(5, 4)) >= F(3219, 10000), "log2 bound sane")
    chk(B, F(5, 4) ** 1000 < 2 ** (L2_125 * 1000), "log2(5/4) < 0.321929")
    chk(B, 6400 < 2 ** L2_6400, "log2 6400 < 12.6439")
    chk(B, F(20, 19) ** 10 ** 3 < 2 ** (L2_Q * 1000), "log2(20/19) < 0.074001")
    chk(B, 7.6252 * 6400 > 10 ** 4 and log2_up(F(76253, 10000)) <= F(29309, 10000) + F(1, 64), "n_c log term")
    G = {}
    G[39] = majorant(39, F(6400), L2_6400)
    for k in range(40, 401):
        H = F(5, 4) ** k
        G[k] = majorant(k, H, L2_125 * k)
    chk(B, all(G[k] <= C_LM for k in G), "majorant <= 1e10 on 39..400")
    chk(B, all(G[k + 1] < G[k] for k in range(40, 400)), "majorant decreasing on 40..400")
    INFO["G39"] = float(G[39])
    INFO["G40"] = float(G[40])
    # every (L, j) with H >= 6400 has k >= 39 and H >= max(6400, (5/4)^k)
    for L in (400, 401, 1000, 3200, 20001, 10 ** 6):
        for j in range(1, 40):
            H = (1 << j) * L
            if H < 6400:
                continue
            k = kH(H, L)
            chk(B, k >= 39 and F(5, 4) ** k <= H, "k >= 39 in the majorant region")
            if j <= 12 and L <= 20001:
                chk(B, need(L, j) <= (majorant(k, F(H), log2_up(H))), "majorant dominates exact need")
    # tail k > 400: theta_max = q rho / (5/4) < 0.888 and (401/400)^4 theta < 1
    theta = Q20 * RHO / F(5, 4)
    chk(B, theta < F(8881, 10000) and F(401, 400) ** 4 * F(1001, 1000) * theta < 1, "tail ratio")
    chk(B, F(76253, 10000) ** 1000 < 2 ** 2931 and 13 + F(2931, 1000) + F(3, 10 ** 5) < F(1594, 100), "bitlen(4096 N_c) <= lam + 0.074001 k + 15.94")
    for kk in (400, 1000, 10 ** 4):
        chk(B, (log2_up(kk + 1) + 13) / (log2_up(kk) + 13) < F(1001, 1000), "log factor ratio")
    for th in (RHO / F(5, 4), Q20 * RM / F(25, 16), Q20 / F(25, 16), F(4, 5), RM / F(25, 16)):
        chk(B, th < theta, "other ratios below theta")
    if MUT:
        chk(B, best[0] <= 9 * 10 ** 9, "mutant: c = 9e9")


# ---------------------------------------------------------------- block D
def spectrum_key(S, L):
    h = len(S)
    Sd = S + S[:L]
    return tuple(sorted(Sd[x:x + L] for x in range(h)))


def block_D():
    B = "D"
    # (K-reach) at any cap k <= L-1 implies (W1)
    n_reach = 0
    for h in range(3, 11):
        words = [bytes(w) for w in itertools.product(b"AC", repeat=h)]
        for L in range(2, h):
            for S in words:
                for k in range(1, L):
                    if reach_violation(S, L, k) is None:
                        n_reach += 1
                        chk(B, w1(S, L), "reach => W1")
    INFO["reach_bf"] = n_reach
    # the two-loop lemma: exactly one (L-1)-mer repeated, exactly twice, primitive => singleton fibre
    n_two = 0
    bad_mut = 0
    for h in range(5, 13):
        words = [bytes(w) for w in itertools.product(b"AC", repeat=h)]
        for L in range(3, h):
            groups = {}
            for S in words:
                groups.setdefault(spectrum_key(S, L), []).append(S)
            for S in words:
                rep = repeated_lm1(S, L)
                if not primitive(S):
                    continue
                rots = set(S[i:] + S[:i] for i in range(h))
                fib = set(groups[spectrum_key(S, L)])
                if rep == [2]:
                    n_two += 1
                    chk(B, fib == rots, "two-loop lemma")
                elif rep == [2, 2] and fib != rots:
                    bad_mut += 1
    INFO["two_loop"] = (n_two, bad_mut)
    chk(B, bad_mut > 0, "two repeated (L-1)-mers can give a non-singleton fibre")
    if MUT:
        chk(B, bad_mut == 0, "mutant: two repeats always singleton")
    # exact-oracle LMARK on random members, with the two-step relay lemma
    rng = random.Random(2024)
    runs = 0
    for L in (12, 16, 24, 40, 60):
        for trial in range(25):
            h = rng.randrange(L + 1, 8 * L)
            S = bytearray(rng.choice(ALPH) for _ in range(h))
            if rng.random() < 0.5 and h > 3 * L:          # planted exact repeat of length <= L - 2
                r = rng.randrange(L // 2, L - 1)
                a, b = 0, rng.randrange(r + 2, h - r)
                S[b:b + r] = S[a:a + r]
            S = bytes(S)
            j, H = scale_of(L, h)
            for extra in (0, 2):                            # H >= h: also H four times larger than needed
                HH = H << extra
                k = kH(HH, L)
                if reach_violation(S, L, kS(h, L)) is not None:
                    continue
                wk = {}
                w, info = oracle_run(S, L, HH, rng, work=wk)
                runs += 1
                chk(B, w == booth(S), "oracle LMARK returns canon(S) at L=%d h=%d" % (L, h))
                chk(B, work_ok(wk, L, j + extra), "work within W_blk at L=%d h=%d" % (L, h))
                if isinstance(info, dict):
                    ys = info["ys"]
                    chk(B, all(ys[i + 2] > ys[i] + L - k for i in range(len(ys) - 2)), "two-step lemma")
                    chk(B, len(ys) - 1 <= 2 * ceil_div(h + k - L, L - k), "relay count")
                    if MUT:
                        chk(B, len(ys) - 1 <= 1, "mutant: at most one relay")
    INFO["oracle_runs"] = runs
    chk(B, runs >= 150, "enough oracle runs")
    # a member longer than the scale (any input counts for (B3)): the block relays to the cap
    # hi > H + 2L, and the reappearance checks pass (k+1)(H+2L) but stay within (k+1)(H+3L)
    L = 48
    while True:
        S = bytes(rng.choice(ALPH) for _ in range(12 * L))
        if reach_violation(S, L, kS(len(S), L)) is None:
            break
    wk = {}
    w, info = oracle_run(S, L, 2 * L, rng, work=wk)
    k = kH(2 * L, L)
    INFO["long_work"] = (wk["reapp"], (k + 1) * (2 * L + 2 * L), (k + 1) * (2 * L + 3 * L))
    chk(B, w is None and wk["reapp"] > (k + 1) * (2 * L + 2 * L) and work_ok(wk, L, 1),
        "member longer than H: refused, reappearance work above (k+1)(H+2L), within W_blk")


# ---------------------------------------------------------------- explicit words
def rand_word(rng, n):
    return bytearray(rng.choice(ALPH) for _ in range(n))


def build_M1():
    rng = random.Random(5061)
    S = rand_word(rng, 5000)
    S[2500:3400] = S[0:900]
    return bytes(S)


def build_M2():
    rng = random.Random(5062)
    S = rand_word(rng, 6000)
    S[3000:5000] = S[0:2000]
    for t in range(5):
        p = 3200 + 400 * t
        S[p] = ALPH[(ALPH.index(S[p]) + 1) % 4]
    return bytes(S)


def counter_word(w):
    tr = bytes.maketrans(b"01", b"AC")
    return b"".join(b"GG" + format(i, "0%db" % w).encode().translate(tr) for i in range(1 << w))


def build_M4():
    codes = [bytes(c) for c in itertools.product(b"CGT", repeat=4)][:13]
    return b"".join(b"A" * 300 + c for c in codes)


def tie_fix(S, allowed=None):
    """the seed-relay note's edit (copied): make the two largest letter counts equal."""
    S = list(S)
    allowed = list(range(len(S))) if allowed is None else list(allowed)
    A = "ACGT"
    for it in range(10000):
        c = {a: S.count(a) for a in A}
        o = sorted(A, key=lambda a: (-c[a], a))
        if c[o[0]] == c[o[1]]:
            return "".join(S)
        tgt = o[1] if c[o[0]] - c[o[1]] >= 2 else o[3]
        idx = [i for i in allowed if S[i] == o[0]]
        S[idx[(it * 7919) % len(idx)]] = tgt
    raise RuntimeError("no tie")


def build_E4():
    """the seed-relay note's E4 (copied construction, random.Random(506))."""
    A = "ACGT"
    rng = random.Random(506)
    R = "".join(rng.choice(A) for _ in range(900))
    X = "".join(rng.choice(A) for _ in range(40))
    Y = "".join(rng.choice(A) for _ in range(60))
    S = R + X + R + Y
    allowed = list(range(900, 940)) + list(range(1840, 1900))
    return tie_fix(S, allowed).encode()


def outside_rows_h2L(S, L, pair):
    """facts used for 'outside every merged row' at 2L <= h < K."""
    h = len(S)
    x, y = pair
    d = ham(window(S, x, L), window(S, y, L))
    c = sorted(S.count(a) for a in ALPH)
    return dict(h2L=(2 * L <= h < K_of(L)), d=d, tauLW=tau_LW(L, h), tier=tier(L),
                not_onedef=(c[-2] > 1), L400=(L >= 400))


def block_E():
    B = "E"
    L = 1000
    rng = random.Random(77)
    wits = [("M1 planted exact repeat 900", build_M1(), (0, 2500)),
            ("M2 planted sparse near-repeat", build_M2(), (0, 3000)),
            ("M3 counter word C_10 (near square)", counter_word(10), (0, 6144)),
            ("M4 coded near-constant", build_M4(), (0, 304))]
    rows = []
    for name, S, pair in wits:
        h = len(S)
        k = kS(h, L)
        chk(B, w1(S, L), name + " W1")
        chk(B, reach_violation(S, L, k) is None, name + " (K-reach)")
        f = outside_rows_h2L(S, L, pair)
        chk(B, f["h2L"] and f["not_onedef"] and f["L400"], name + " range")
        chk(B, f["d"] < f["tauLW"] and f["d"] < f["tier"] and f["d"] < F(2 * L, 5) - 1, name + " close pair")
        j, H = scale_of(L, h)
        wk = {}
        w, info = oracle_run(S, L, H, rng, work=wk)
        chk(B, w == booth(S), name + " oracle LMARK")
        chk(B, work_ok(wk, L, j), name + " work within W_blk")
        rows.append((name, h, k, f["d"], f["tauLW"], longest_markerless(S, k),
                     info["relays"] if isinstance(info, dict) else None))
    INFO["E_rows"] = rows
    # gray profiles
    pM1 = dprof(wits[0][1], L, 2500)
    pM2 = dprof(wits[1][1], L, 3000)
    pM3 = dprof(wits[2][1], L, 6144)
    INFO["gray"] = ((min(pM1), max(pM1)), (min(pM2), max(pM2)), (min(pM3), max(pM3)))
    chk(B, (min(pM1), max(pM1)) == (73, 745) and set(range(73, 746)) <= set(pM1), "M1 gray along s=2500")
    chk(B, (min(pM2), max(pM2)) == (2, 755) and set(range(2, 756)) <= set(pM2), "M2 gray along s=3000: [2, 755]")
    chk(B, (min(pM3), max(pM3)) == (83, 84), "M3 near square: d_{h/2} in {83, 84}")
    # E4 of the seed-relay note: band, (W1), outside SEEDR's (K), inside H_LM
    E4 = build_E4()
    h = len(E4)
    chk(B, h == 1900 and w1(E4, L), "E4 W1")
    chk(B, longest_markerless(E4, 30) >= 842, "E4 fails SEEDR (K) (k=30, ell=842)")
    chk(B, reach_violation(E4, L, kS(h, L)) is None, "E4 in H_LM")
    j, H = scale_of(L, h)
    w, info = oracle_run(E4, L, H, rng)
    chk(B, w == booth(E4), "E4 oracle LMARK")
    INFO["E4"] = (h, kS(h, L), longest_markerless(E4, 30), longest_markerless(E4, kS(h, L)))
    if MUT:
        chk(B, reach_violation(wits[0][1], 880, kS(5000, 880)) is None, "mutant: M1 in the class at read length 880")


# ---------------------------------------------------------------- block F
def block_F():
    B = "F"
    L = 400
    w = 20
    S = counter_word(w)
    h = len(S)
    N = 1 << w
    chk(B, h == 22 * N == 23068672, "h")
    chk(B, S[0::22] == b"G" * N and S[1::22] == b"G" * N and S.count(b"G") == 2 * N, "G only in separators")
    chk(B, S.count(b"GG") == N, "GG occurs once per block")
    k = kS(h, L)
    chk(B, k == 75 and 43 <= k, "k_S = 75 >= 2*22 - 1")
    # every 43 consecutive letters contain a full block GG code(i); such a block occurs once,
    # so every pattern of length 43 is unique and (K-reach) holds with y = x+1, j = 43
    chk(B, 43 + 1 <= L, "reach with j = 43")
    K = K_of(L)
    chk(B, K == 16356417 and K <= h, "K(400) <= h")
    chk(B, 64 * K > h, "h < 64K <= K4")
    chk(B, h ** 4 < L * 4 ** L, "not (D): h^4 < L 4^L")
    s = 22 * (N // 2)
    d = ham(S[0:L], S[s:s + L])
    t = tau_LW(L, h)
    INFO["F"] = (h, k, d, t, K)
    chk(B, d == 19 and t == 200 and d < t and d < tier(L), "close pair")
    # a scaled-down counter word through the oracle (C_8, h = 2560 >= 2L at L = 400)
    S8 = counter_word(8)
    chk(B, reach_violation(S8, L, kS(len(S8), L)) is None and w1(S8, L), "C_8 member")
    j, H = scale_of(L, len(S8))
    ww, info = oracle_run(S8, L, H, random.Random(8))
    chk(B, ww == booth(S8), "C_8 oracle")
    if MUT:
        chk(B, h ** 4 >= L * 4 ** L, "mutant: (D) holds")


# ---------------------------------------------------------------- block G
def build_O1():
    rng = random.Random(5071)
    S = rand_word(rng, 5000)
    S[2500:3499] = S[0:999]
    for p, q in ((3499, 999), (2499, 4999)):          # make the flanks differ
        if S[p] == S[q]:
            S[p] = ALPH[(ALPH.index(S[p]) + 1) % 4]
    return bytes(S)


def build_O2():
    rng = random.Random(5072)
    S = rand_word(rng, 7000)
    Z = S[0:1200]
    S[1500:2100] = Z[0:600]
    S[2500:3100] = Z[300:900]
    S[3500:4100] = Z[600:1200]
    S[5800:6700] = S[4500:5400]
    return bytes(S)


def block_G():
    B = "G"
    L = 1000
    O1 = build_O1()
    h = len(O1)
    chk(B, repeated_lm1(O1, L) == [2] and primitive(O1), "O1: one (L-1)-mer twice (two-loop lemma => C_506)")
    chk(B, not w1(O1, L) and reach_violation(O1, L, kS(h, L)) is not None, "O1 outside H_LM")
    f = outside_rows_h2L(O1, L, (0, 2500))
    chk(B, f["h2L"] and f["d"] == 1 and f["d"] < f["tauLW"] and f["not_onedef"], "O1 outside rows")
    # one-sided reach: positions 2499 (left flank) and 3499 (right flank) are L apart
    chk(B, 3499 - 2499 + 1 > L, "no read sees both flanks")
    p1 = dprof(O1, L, 2500)
    O2 = build_O2()
    h2 = len(O2)
    k2 = kS(h2, L)
    viol = reach_violation(O2, L, k2)
    chk(B, w1(O2, L) and primitive(O2), "O2 in C_506 via (W1)")
    chk(B, viol == 0, "O2 fails (K-reach) at x = 0")
    f2 = outside_rows_h2L(O2, L, (4450, 5750))
    chk(B, f2["h2L"] and f2["d"] < f2["tauLW"] and f2["d"] < f2["tier"] and f2["not_onedef"], "O2 outside rows")
    lm = longest_markerless(O2, k2)
    chk(B, lm >= L - k2, "O2 markerless run")
    p2 = dprof(O2, L, 1300)
    INFO["G"] = (f["d"], (min(p1), max(p1)), viol, k2, lm, f2["d"], f2["tauLW"], (min(p2), max(p2)))
    chk(B, max(p1) >= 600 and max(p2) >= 600, "gray profiles")
    if MUT:
        chk(B, w1(O1, L), "mutant: O1 has (W1)")


# ---------------------------------------------------------------- block H
class SampleEst:
    """Estimates from real noisy reads (exact rational arithmetic on integer counters)."""

    def __init__(self, reads_T, reads_R, reads_E, kmax):
        self.kmax = kmax
        self.T = Counter(r[:kmax] for r in reads_T)
        self.mT = len(reads_T)
        self.R = Counter(r[:kmax] for r in reads_R)
        self.mR = len(reads_R)
        self.E = Counter(reads_E)
        self.mE = len(reads_E)

    @staticmethod
    def xnum(P, w):
        mm = sum(1 for a, b in zip(P, w) if a != b)
        return (-1) ** mm * 59 ** (len(P) - mm)

    def z(self, P, sample):
        C, m = (self.T, self.mT) if sample == "T" else (self.R, self.mR)
        j = len(P)
        num = sum(n * self.xnum(P, w[:j]) for w, n in C.items())
        return F(num, m * 56 ** j)

    def reveal(self, P, offs):
        j = len(P)
        acc = {o: Counter() for o in offs}
        for y, n in self.E.items():
            x = n * self.xnum(P, y[:j])
            for o in offs:
                acc[o][y[o]] += x
        out = {}
        den = self.mE * 56 ** (j + 1)
        for o in offs:
            out[o] = {b: F(sum(v * (59 if a == b else -1) for a, v in acc[o].items()), den) for b in ALPH}
        return out


def noisy_reads(rng, S, L, m):
    h = len(S)
    out = []
    others = {a: [b for b in ALPH if b != a] for a in ALPH}
    for _ in range(m):
        x = rng.randrange(h)
        r = bytearray(cyc(S, x, L))
        for i in range(L):
            if rng.random() < 0.05:
                r[i] = rng.choice(others[r[i]])
        out.append(bytes(r))
    return out


def sample_run(S, L, H, rng, Nc, mT, mR, mE):
    k = kH(H, L)
    cands = [r[:k] for r in noisy_reads(rng, S, L, Nc)]
    est = SampleEst(noisy_reads(rng, S, L, mT), noisy_reads(rng, S, L, mR), noisy_reads(rng, S, L, mE), k)
    return lmark_block(est, cands, L, H, k)


def block_H():
    B = "H"
    L = 10
    rng = random.Random(10)
    res = []
    cases = [(20, None, 20), (27, (0, 14, 6), 40)]
    for h, plant, H in cases:
        while True:
            S = bytearray(rng.choice(ALPH) for _ in range(h))
            if plant:
                a, b, r = plant
                S[b:b + r] = S[a:a + r]
            S = bytes(S)
            if reach_violation(S, L, kS(h, L)) is None and primitive(S):
                break
        m = 40000 if H == 20 else 120000
        w, info = sample_run(S, L, H, rng, Nc=60, mT=m, mR=m, mE=m // 2)
        res.append((h, H, w == booth(S), info if not isinstance(info, dict) else info["relays"]))
        chk(B, w == booth(S), "real-noise LMARK at h=%d" % h)
    INFO["H"] = res
    if MUT:
        chk(B, res[0][2] is False, "mutant")


# ---------------------------------------------------------------- block I
def K4_log2(L):
    K = K_of(L)
    return max(math.log2(64 * K), (2 * L + math.log2(K) + math.log2(L)) / 4)


def block_I():
    B = "I"
    # H_SR is contained in H_LM in the band: k_SR <= L/2 and ell_SR + k_SR <= L, and k_S(h) >= k_SR(L)
    k = 0
    for L in range(400, 100001):
        while 5 ** (k + 1) <= 4 ** (k + 1) * L:
            k += 1
        ell = L - k + 1 - ceil_div(L + k - 1, 8)
        if not (2 * k <= L and ell + k <= L and ell >= 1):
            chk(B, False, "band containment at L=%d" % L)
    chk(B, True, "")
    for L in (400, 1000, 10 ** 4):
        for h in (L + 1, 2 * L - 1):
            chk(B, kS(h, L) >= klog(L), "k_S(h) >= k_SR(L)")
    # random words: all k_S-mers distinct with probability >= 1 - h^2 4^-k_S / 2, and 4^(k+1) > h^6.21 uncapped
    for h in list(range(401, 3000, 37)) + [10 ** 4, 10 ** 5, 10 ** 6, 10 ** 9, 10 ** 12]:
        kk = klog(h)
        chk(B, (kk + 1) * math.log(4) > 6.21 * math.log(h), "4^(k+1) > h^6.21")
    chk(B, round(math.log(4) / math.log(1.25), 4) == 6.2126 and math.log(4) / math.log(1.25) > 6.21, "ln 4 / ln(5/4) = 6.2126 (rounded)")
    # typical membership in R3 and the emptiness bound (pigeonhole)
    out = []
    for L in (400, 1000, 4000):
        kc = L // 2
        htyp_log2 = kc + 0.5 * math.log2(L) - 1
        K = K_of(L)
        k4 = K4_log2(L)
        chk(B, math.log2(K) < htyp_log2 < k4, "K < h_typ < K4 at L=%d" % L)
        empty_log2 = math.log2(L - 1) + 2 * (kc + 1) - math.log2(3)
        chk(B, empty_log2 > k4, "class nonempty range reaches past K4 at L=%d" % L)
        # the cap binds below h_typ: (5/4)^(L/2) < h_typ
        chk(B, (L // 2) * math.log2(1.25) < htyp_log2, "cap binds below h_typ")
        out.append((L, round(math.log2(K), 1), round(htyp_log2, 1), round(k4, 1), round(empty_log2, 1)))
    INFO["I"] = out
    # read-start numbers at L = 1000 (one block of LMARK at the least scale for h)
    rs = []
    for h in (2000, 5000, 10 ** 5):
        j, H = scale_of(1000, h)
        p = params(1000, j)
        rs.append((h, p["k"], p["Nc"], p["mT"], p["mR"], p["mE"], p["mE"] // h,
                   int(p["mE"] * 0.95 ** p["k"] / h)))
    INFO["starts"] = rs
    if MUT:
        chk(B, 2 ** 1000 < K_of(1000), "mutant")


# ---------------------------------------------------------------- block L
NOTE = "long-genome-marker-proposer-506.md"


def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    research = None
    for c in (os.path.join(here, "repo", "docs", "research"), here):
        if os.path.isfile(os.path.join(c, "list-completeness-map-506.md")):
            research = c
            break
    note = None
    for c in (here, research):
        if c and os.path.isfile(os.path.join(c, NOTE)):
            note = os.path.join(c, NOTE)
            break
    chk(B, research is not None and note is not None, "files found")
    if research is None or note is None:
        return
    text = open(note, encoding="utf-8").read()
    links = re.findall(r"\]\(([^)#\s]+)(?:#[^)]*)?\)", text)
    links = [l for l in links if not re.match(r"^[a-z]+://", l)]
    if MUT:
        links.append("no-such-note-506.md")
    chk(B, len(links) >= 10, "link count")
    for l in links:
        t1 = os.path.join(research, l)
        t2 = os.path.join(here, l)
        chk(B, os.path.isfile(t1) or (os.path.basename(l) in (NOTE, os.path.basename(__file__)) and os.path.isfile(t2)),
            "link %s" % l)
    INFO["links"] = len(links)


def main():
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E),
              ("F", block_F), ("G", block_G), ("H", block_H), ("I", block_I), ("L", block_L)]
    failed = set()
    for name, fn in blocks:
        before = len(FAILS)
        try:
            fn()
        except Exception as e:          # a crash counts as a failure of that block
            FAILS.append((name, "exception %r" % (e,)))
        if len(FAILS) > before:
            failed.add(name)
    if MUT:
        print("MUTATION: %d/%d blocks caught (missed: %s)" % (len(failed), len(blocks), sorted(set(n for n, _ in blocks) - failed)))
        sys.exit(1)
    if FAILS:
        for b, m in FAILS[:40]:
            print("FAIL [%s] %s" % (b, m))
        sys.exit(1)
    print("OK: %d checks passed (10 blocks); c_LM max need %.4e at (L, j) = %s; majorant %.3e at k = 39; "
          "oracle runs %d; long-input reappearance work %s; E rows %s; R3 counter word %s; obstructions %s; real-noise %s; links %d"
          % (CHECKS[0], INFO["cmax"][0], INFO["cmax"][1], INFO["G39"], INFO["oracle_runs"], INFO["long_work"],
             [(r[0].split()[0], r[1], r[3], r[4]) for r in INFO["E_rows"]], INFO["F"], INFO["G"],
             INFO["H"], INFO.get("links", 0)))
    sys.exit(0)


if __name__ == "__main__":
    main()
