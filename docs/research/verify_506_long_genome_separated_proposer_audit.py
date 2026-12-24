#!/usr/bin/env python3
"""Independent audit checker for long-genome-separated-proposer-506.md
(#506, exactly epsilon = 1/20).  Standard library only; run with python3 -I.

Written for the audit, sharing no code with the note's own verifier.
Prints "OK: N checks passed" and exits 0, or lists failures and exits 1.
--mutate perturbs one expected value in every block, so every block fails.

Blocks
  [A] scale parameters: Delta_j by the quadratic formula (not a search),
      tau_j, the note's tau table, monotonicity, ratio 4, cross margin,
      Delta_j <= 2 ell_j + L, ln 2 < 0.6932, tau_1 >= tau_W directly.
  [B] error budget exactly (squared forms), subset bound for odd and even g.
  [C] read constant c_LW: exhaustive j <= 4, L <= 2e5; j >= 5 envelope for
      every L >= 2; L > 2e5 envelope.
  [D] Bernstein / Hoeffding / Chernoff against exact tails (other L, j).
  [E] Lemma LW-B: exhaustive assembly on every subset of windows; random
      planted near-repeats; the block at the theorem's own theta_j with
      adversarial start positions (arc below the cap, full set over the cap).
  [F] work: scales stop, total sample <= 4n/3, largest scale <= log4 n + 1.
  [G] explicit members: exact dmin 246 and 245 by an independent profile.
  [H] regime numbers: least L 451 / 494 and the L where the gap closes
      again (452..456, 497..500); jmax; emptiness; j*(K); limit 0.267.
  [I] Proposition ST-L and GB by brute force at h >= 2L; a word that is in
      neither half of the note's R2-gap / R2-gray split.
  [J] repository facts: merged family count 40 (so k = 41), R(41), R(42);
      the map's rows that reach R2 at h >= 2L; TWIN retired.  Merge change
      (recorded in the note's Audit section): the files are read from
      docs/research/ (the checker's own folder once merged, else a clone
      next to it); with the seed-relay note merged the family before this
      note is 41, so k = 42, and the repaired note is checked to say so and
      to cite the near-power and seed-relay notes as merged.
"""
import sys, os, re, math, random, itertools
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
NCHK = [0]
FAIL = []


def check(blk, ok, msg):
    NCHK[0] += 1
    if not ok:
        FAIL.append("[%s] %s" % (blk, msg))


def cdiv(a, b):
    return -(-a // b)


# channel: p0 = 29/300, q1 = 871/900, lambda^2 = 196/225, sigma2 = 7859/90000
P0, Q1, LAM2, SIG2 = Fr(29, 300), Fr(871, 900), Fr(196, 225), Fr(7859, 90000)


def delta_quadratic(ell, L):
    """least integer D >= 1 with D^2 >= 2 ell (sigma2 L + D/3), i.e.
    270000 D^2 - 180000 ell D - 47154 ell L >= 0."""
    a, b, c = 270000, -180000 * ell, -47154 * ell * L
    disc = b * b - 4 * a * c
    D = max(1, (-b + math.isqrt(disc)) // (2 * a) - 1)
    while a * D * D + b * D + c < 0:
        D += 1
    while D > 1 and a * (D - 1) ** 2 + b * (D - 1) + c >= 0:
        D -= 1
    return D


def bern_ok(D, ell, L):
    return Fr(D * D) >= 2 * ell * (SIG2 * L + Fr(D, 3))


_P = {}


def par(L, j):
    if (L, j) in _P:
        return _P[(L, j)]
    H = 2 ** j * L
    X = 2 ** 11 * j * (j + 1) * H * L
    m = 6 * X.bit_length()
    M = H * m
    Z = 2 ** 9 * j * (j + 1) * M * M
    ell = cdiv(7 * Z.bit_length(), 10)
    D = delta_quadratic(ell, L)
    tau = cdiv(450 * D, 196)
    r = (H, X, m, M, Z, ell, D, tau, cdiv(m, 2))
    _P[(L, j)] = r
    return r


def tau_j(L, j):
    return par(L, j)[7]


def jstar(L, h):
    j = 1
    while 2 ** j * L < h:
        j += 1
    return j


def tier(L):
    if L < 1000:
        return Fr(8 * L, 25) - 1
    if L < 4000:
        return Fr(29 * L, 100) - 1
    return Fr(13 * L, 50) - 1


def Kof(L):
    # least k with k^2 3136^L >= L^2 3307^L
    num, den = L * L * 3307 ** L, 3136 ** L
    k = math.isqrt(num // den)
    while k * k * den < num:
        k += 1
    while (k - 1) * (k - 1) * den >= num:
        k -= 1
    return k


def tau_W(L):
    m1 = 7 * (384 * L * L).bit_length()
    M = 2 * L * m1
    ell = cdiv(7 * (192 * M * M).bit_length(), 10)
    return cdiv(450 * delta_quadratic(ell, L), 196)


# ------------------------------------------------------------------ [A]
def blk_A():
    b = "A"
    # ln 2 < 0.6932  <=>  e^0.6932 > 2 ; lower bound of exp by Taylor terms
    x = Fr(6932, 10000)
    s, t = Fr(0), Fr(1)
    for k in range(0, 30):
        s += t
        t = t * x / (k + 1)
    check(b, s > 2, "e^0.6932 > 2")
    check(b, Fr(7, 10) > x and Fr(6, 8) > x and Fr(2025, 10000) * 6 > x,
          "0.7, 0.75, 1.215 above ln 2 bound")
    table = {494: (150, 157, 164, 173, 193), 1000: (207, 216, 223, 232, 265),
             2000: (283, 297, 306, 322, 356), 4000: (400, 418, 428, 444, 492),
             10 ** 4: (632, 657, 673, 696, 763)}
    if MUT:
        table[2000] = (283, 297, 307, 322, 356)
    for L, row in table.items():
        got = tuple(tau_j(L, j) for j in (1, 2, 3, 5, 10))
        check(b, got == row, "tau row L=%d got %s" % (L, got))
    for L in (2, 7, 64, 400, 451, 999, 1000, 3999, 4000, 10 ** 4, 10 ** 6):
        prev = None
        for j in range(1, 160 if L <= 10 ** 4 else 30):
            H, X, m, M, Z, ell, D, tau, s = par(L, j)
            check(b, bern_ok(D, ell, L) and (D == 1 or not bern_ok(D - 1, ell, L)),
                  "Delta minimal L=%d j=%d" % (L, j))
            check(b, bern_ok(2 * ell + L, ell, L) and D <= 2 * ell + L, "Delta upper end")
            check(b, LAM2 * tau >= 2 * D, "lambda^2 tau >= 2 Delta")
            # ln Z < 0.6932 bitlen(Z) <= ell ; ln X <= 0.2025 m ; ln X <= m/8
            check(b, Fr(6932, 10000) * Z.bit_length() <= ell, "ell >= ln Z")
            check(b, Fr(6932, 10000) * X.bit_length() <= Fr(2025, 10000) * m
                  and Fr(6932, 10000) * X.bit_length() <= Fr(m, 8), "m vs ln X")
            # E1: M^2/(2Z) = beta ; E3': 2 H L / X = beta ; E2: H / X <= beta
            beta = Fr(1, 2 ** 10 * j * (j + 1))
            check(b, Fr(M * M, 2 * Z) == beta and Fr(2 * H * L, X) == beta
                  and Fr(H, X) <= beta, "per-event budgets")
            check(b, 2 * s >= m and M <= 2 * H * s, "size floor, <= 2H heavy windows")
            if prev:
                check(b, m >= prev[2] and ell >= prev[5] and D >= prev[6] and tau >= prev[7],
                      "monotone in j")
                check(b, M * H >= 4 * prev[3] * prev[0], "work ratio 4")
            prev = (H, X, m, M, Z, ell, D, tau, s)
    tw = {400: 131, 1000: 200, 4000: 389, 10 ** 4: 623, 10 ** 6: 6615}
    for L, v in tw.items():
        check(b, tau_W(L) == v, "tau_W(%d) = map table" % L)
    bad = [L for L in range(2, 20001) if tau_j(L, 1) < tau_W(L)]
    check(b, not bad, "tau_1 >= tau_W on 2..20000 (bad %s)" % bad[:3])


# ------------------------------------------------------------------ [B]
def blk_B():
    b = "B"
    for u in range(3, 1001):
        g = cdiv(u, 2)
        check(b, g >= 2 and 3 * g <= 2 * u, "2 <= g <= 2u/3")
        # wrong acceptance: sum_j 2^g (2 beta_j)^(g/2) <= 2^g 2^(-9g/2) = 2^(-7g/2)
        # need 2^(-7g/2) <= 2^(-u-1)  <=>  7g >= 2u + 2
        ok1 = 7 * g >= 2 * u + 2
        # failure at j*: 2^g (3 beta_1)^(g/2) = 2^g (3/2048)^(g/2) <= 2^(-u-1)
        # squared: 4^g 3^g / 2048^g <= 4^(-u-1)
        lhs = Fr(4 * 3, 2048) ** g
        rhs = Fr(1, 4 ** (u + 1))
        if MUT and u == 11:
            rhs = rhs / 2 ** 60
        check(b, ok1 and lhs <= rhs, "budget u=%d" % u)
    # (j(j+1))^(-g/2) <= 1/(j(j+1)) for g >= 2, and sum 1/(j(j+1)) < 1
    check(b, sum(Fr(1, j * (j + 1)) for j in range(1, 500)) < 1, "telescoping")
    # P(#bad >= g/2) <= 2^g p^(g/2), exact, odd and even g, at the used p
    for g in range(2, 41):
        k0 = cdiv(g, 2)
        for p in (Fr(2, 2 ** 11), Fr(3, 2 ** 11), Fr(1, 100), Fr(1, 4)):
            tail = sum(math.comb(g, k) * p ** k * (1 - p) ** (g - k) for k in range(k0, g + 1))
            check(b, tail * tail <= Fr(4) ** g * p ** g, "subset bound g=%d" % g)
    # beta budgets: bad block (E1 or E3') <= 2 beta_j ; fail at j* <= 3 beta_j
    check(b, 3 * Fr(1, 2 ** 11) == Fr(3, 2048), "3 beta_1")


# ------------------------------------------------------------------ [C]
def Fnum(L, j):
    H = 2 ** j * L
    m = 6 * (2 ** 11 * j * (j + 1) * H * L).bit_length()
    h = L + 1 if j == 1 else 2 ** (j - 1) * L + 1
    return 35000 * m * H * H * L, h ** 4


def blk_C():
    b = "C"
    call, c400 = 1600000, 65000
    if MUT:
        c400 = 64000
    worst, worst400 = (0, None), (0, None)
    nbad = 0
    for L in range(2, 200001):
        for j in (1, 2, 3, 4):
            n, d = Fnum(L, j)
            if n > call * d or (L >= 400 and n > c400 * d):
                nbad += 1
            if L <= 2000:
                f = n / d
                if f > worst[0]:
                    worst = (f, (L, j))
                if L >= 400 and f > worst400[0]:
                    worst400 = (f, (L, j))
    check(b, nbad == 0, "exhaustive j<=4, L<=2e5 (%d bad)" % nbad)
    check(b, worst[1] == (4, 1) and 1.548e6 < worst[0] < 1.549e6, "max %s" % (worst,))
    check(b, worst400[1] == (400, 1) and 6.44e4 < worst400[0] < 6.46e4, "max400 %s" % (worst400,))
    # envelope for j >= 5 and every L >= 2:
    # m <= 6 (12 + j + 2 log2(j+1) + 2 log2 L), H^2/h^4 < 16/(16^j L^2) * 4^j
    # so F < 3.36e6 (14 + j + 2 log2(j+1) + 2 log2 L)/(4^j L), decreasing in j, L
    env = lambda L, j: 3.36e6 * (14 + j + 2 * math.log2(j + 1) + 2 * math.log2(L)) / (4 ** j * L)
    check(b, env(2, 5) < 5e4 and env(400, 5) < 400, "envelope j>=5 corner")
    for L in (2, 3, 5, 50, 399, 400, 10 ** 4, 10 ** 7):
        for j in range(5, 120):
            n, d = Fnum(L, j)
            check(b, n / d <= env(L, j) and env(L, j + 1) <= env(L, j), "envelope dominates")
    for j in (1, 2, 3, 4):
        e = (840000 * (14 + 2 * math.log2(2e5)) / 2e5) if j == 1 else env(2e5, j)
        check(b, e < 300, "L > 2e5 envelope j=%d" % j)


# ------------------------------------------------------------------ [D]
def blk_D():
    b = "D"
    for L in (80, 150):
        for j in (1, 2, 3):
            H, X, m, M, Z, ell, D, tau, s = par(L, j)
            theta = P0 * L + D
            bound = Fr(1, Z)                      # e^-ell <= 1/Z
            # same window: P(Bin(L, 29/300) > theta)
            k0 = math.floor(theta) + 1
            same = Fr(sum(math.comb(L, k) * 29 ** k * 271 ** (L - k) for k in range(k0, L + 1)),
                      300 ** L)
            if MUT and L == 150 and j == 3:
                bound = bound / 10 ** 40
            check(b, same <= bound, "same-window tail L=%d j=%d" % (L, j))
            d = tau
            if d <= L:
                A = [math.comb(L - d, k) * 29 ** k * 271 ** (L - d - k) for k in range(L - d + 1)]
                Bc = [math.comb(d, k) * 871 ** k * 29 ** (d - k) for k in range(d + 1)]
                cum = list(itertools.accumulate(Bc))
                tmax = math.floor(theta)
                tot = sum(a * cum[min(d, tmax - i)] for i, a in enumerate(A) if i <= tmax)
                check(b, Fr(tot, 300 ** (L - d) * 900 ** d) <= bound, "cross tail L=%d j=%d" % (L, j))
    check(b, Q1 - P0 == LAM2 and Q1 * (1 - Q1) <= SIG2 == P0 * (1 - P0), "channel")
    check(b, P0 == 1 - Fr(19, 20) ** 2 - 3 * Fr(1, 60) ** 2, "p0")
    check(b, Q1 == 1 - 2 * Fr(19, 20) * Fr(1, 60) - 2 * Fr(1, 60) ** 2, "q1")
    for G in range(1, 220):
        wrong = Fr(sum(math.comb(G, k) * 19 ** k for k in range(0, G // 2 + 1)), 20 ** G)
        check(b, float(wrong) <= math.exp(-0.405 * G) * (1 + 1e-12), "plurality G=%d" % G)
    for M, h in ((300, 25), (800, 64), (1200, 40)):
        mu = Fr(M, h)
        lo = Fr(sum(math.comb(M, k) * (h - 1) ** (M - k) for k in range(M + 1) if k < mu / 2), h ** M)
        check(b, float(lo) <= math.exp(-float(mu) / 8), "Chernoff M=%d" % M)


# ------------------------------------------------------------------ [E]
def wins(S, L):
    h = len(S)
    T = list(S) + list(S[:L])
    return [tuple(T[x:x + L]) for x in range(h)]


def assemble(words, L):
    """Step (d) of LWSEP on a list of words; returns canonical word or None."""
    r = len(words)
    if r <= L or len(set(words)) < r:
        return None
    by_pref = {}
    for i, w in enumerate(words):
        by_pref.setdefault(w[:-1], []).append(i)
    nxt = []
    for w in words:
        c = by_pref.get(w[1:], [])
        if len(c) != 1:
            return None
        nxt.append(c[0])
    i, seen, out = 0, set(), []
    while i not in seen:
        seen.add(i)
        out.append(words[i][0])
        i = nxt[i]
    if len(seen) != r or i != 0:
        return None
    return min(tuple(out[k:] + out[:k]) for k in range(r))


def canon(S):
    S = list(S)
    return min(tuple(S[k:] + S[:k]) for k in range(len(S)))


def hm(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def dmin_brute(S, L):
    W = wins(S, L)
    return min(hm(W[x], W[y]) for x in range(len(W)) for y in range(x + 1, len(W)))


ENC = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (1, 1)}


def bits(word):
    a = c = 0
    for i, ch in enumerate(word):
        lo, hi = ENC[ch]
        a |= lo << i
        c |= hi << i
    return a, c


def bham(p, q):
    return bin((p[0] ^ q[0]) | (p[1] ^ q[1])).count("1")


def lwsep_block(reads, L, cap, D, sfloor):
    """One block of LWSEP at threshold 300 Ham <= 29 L + 300 D and cap."""
    seeds, groups = [], []
    for R in reads:
        pr = bits(R)
        best = None
        for k, sp in enumerate(seeds):
            dd = bham(pr, sp)
            if 300 * dd <= 29 * L + 300 * D and (best is None or dd < best[0]):
                best = (dd, k)
        if best is None:
            if len(seeds) >= cap:
                return None
            seeds.append(pr)
            groups.append([R])
        else:
            groups[best[1]].append(R)
    if any(len(g) < sfloor for g in groups):
        return None
    words = []
    for g in groups:
        w = []
        for i in range(L):
            cnt = [0, 0, 0, 0]
            for R in g:
                cnt[R[i]] += 1
            top = max(cnt)
            w.append(cnt.index(top))          # least letter among maxima
        words.append(tuple(w))
    return assemble(words, L)


def read_at(rng, S, x, L):
    h = len(S)
    out = []
    for i in range(L):
        c = S[(x + i) % h]
        if rng.random() < 0.05:
            c = rng.choice([e for e in range(4) if e != c])
        out.append(c)
    return out


def planted(rng, h, L, span, pos, rate):
    R = [rng.randrange(4) for _ in range(h)]
    for i in range(span):
        c = R[i]
        if rng.random() < rate:
            c = rng.choice([e for e in range(4) if e != c])
        R[(pos + i) % h] = c
    return R


def blk_E():
    b = "E"
    # (i) exhaustive: every subset of windows of a word with dmin >= 2
    n_cases = 0
    for alph, hmax in ((2, 8), (3, 6), (4, 5)):
        for h in range(3, hmax + 1):
            for S in itertools.product(range(alph), repeat=h):
                for L in range(2, h):
                    if dmin_brute(S, L) < 2:
                        continue
                    W = wins(S, L)
                    for mask in range(1, 1 << h):
                        sub = [W[x] for x in range(h) if mask >> x & 1]
                        out = assemble(sub, L)
                        n_cases += 1
                        if mask == (1 << h) - 1:
                            ok = out == canon(S)
                        else:
                            ok = out is None
                        if not ok:
                            check(b, False, "assembly S=%s L=%d mask=%d" % (S, L, mask))
    check(b, n_cases > 100000, "exhaustive cases %d" % n_cases)
    # (ii) random planted near-repeats, L = 30: every co-singleton and every arc
    rng = random.Random(19506)
    for trial in range(30):
        L = 30
        h = rng.randrange(2 * L + 2, 7 * L)
        S = planted(rng, h, L, rng.randrange(L, h // 2 + 1), rng.randrange(L, h - L + 1), rng.choice((0.05, 0.1, 0.2)))
        W = wins(S, L)
        if len(set(wins(S, L - 1))) < h:
            continue
        for x in range(h):
            check(b, assemble(W[:x] + W[x + 1:], L) is None, "co-singleton")
        for _ in range(20):
            a, ln = rng.randrange(h), rng.randrange(L + 1, h)
            check(b, assemble([W[(a + i) % h] for i in range(ln)], L) is None, "arc")
        check(b, assemble(W, L) == canon(S), "full set spells S")
    # (iii) the block at the theorem's theta_1 / theta_2, L = 200, h = 500 > H_1
    L = 200
    rng = random.Random(5060)
    for rate in (0.62, 0.66):
        while True:
            S = planted(rng, 500, L, 260, 230, rate)
            dm = dmin_brute_fast(S, L)
            if tau_j(L, 2) <= dm:
                break
        H1, D1, H2, D2 = par(L, 1)[0], par(L, 1)[6], par(L, 2)[0], par(L, 2)[6]
        reps = 20
        # arc of H_1 windows covering the planted copy: below the cap, chain open
        start = 100
        reads = [read_at(rng, S, (start + i) % 500, L) for i in range(H1) for _ in range(reps)]
        rng.shuffle(reads)
        check(b, lwsep_block(reads, L, H1, D1, reps // 2) is None, "arc below cap refuses")
        # every window, scale 1 (cap 400 < 500): cap refusal
        reads = [read_at(rng, S, x, L) for x in range(500) for _ in range(reps)]
        rng.shuffle(reads)
        check(b, lwsep_block(reads, L, H1, D1, reps // 2) is None, "cap refusal")
        # every window, scale 2: the truth
        target = canon(S)
        if MUT:
            target = canon(S[::-1])
        check(b, lwsep_block(reads, L, H2, D2, reps // 2) == target, "scale 2 spells S (dmin %d)" % dm)


def profile(S, L, s):
    h = len(S)
    mm = [1 if S[i] != S[(i + s) % h] else 0 for i in range(h)]
    cur = sum(mm[:L])
    out = [cur]
    for x in range(1, h):
        cur += mm[(x + L - 1) % h] - mm[x - 1]
        out.append(cur)
    return out


def dmin_brute_fast(S, L):
    return min(min(profile(S, L, s)) for s in range(1, len(S) // 2 + 1))


# ------------------------------------------------------------------ [F]
def blk_F():
    b = "F"
    for L in (2, 400, 1000, 10 ** 4):
        for u in (3, 4, 9, 40):
            g = cdiv(u, 2)
            for n in [10 ** e for e in range(3, 41, 3)] + [2 ** 100 + 7]:
                run, j, tot = [], 1, 0
                while True:
                    H, X, m, M = par(L, j)[:4]
                    if g * M * H > n:
                        break
                    run.append(j)
                    tot += g * M * H
                    j += 1
                    if j > 200:
                        break
                check(b, j <= 200, "loop stops")
                lim = Fr(4, 3) * n
                if MUT and L == 1000 and u == 9 and n == 10 ** 30:
                    lim = Fr(n, 2)
                check(b, tot <= lim, "total sample <= 4n/3")
                if run:
                    check(b, 4 ** (run[-1] - 1) * g * par(L, 1)[3] * par(L, 1)[0] <= n
                          and run[-1] <= math.log(n, 4) + 1, "largest scale")
                    # reads used per block fit: g M_j <= n / H_j
                    check(b, all(g * par(L, i)[3] * par(L, i)[0] <= n for i in run), "sample fits")


# ------------------------------------------------------------------ [G]
def mutate_seq(rng, V, r):
    V = list(V)
    for i in range(len(V)):
        if rng.random() < r:
            V[i] = rng.choice([c for c in range(4) if c != V[i]])
    return V


def blk_G():
    b = "G"
    L = 1000
    rng = random.Random(506)
    V = [rng.randrange(4) for _ in range(1250)]
    S1 = V + mutate_seq(rng, V, 0.27)
    rng = random.Random(506)
    R = [rng.randrange(4) for _ in range(5000)]
    R[2500:4000] = mutate_seq(rng, R[0:1500], 0.27)
    S2 = R
    exp = {2500: 246, 5000: 245}
    if MUT:
        exp[5000] = 244
    K = Kof(L)
    for S in (S1, S2):
        h = len(S)
        dm = dmin_brute_fast(S, L)
        check(b, dm == exp[h], "dmin h=%d got %d" % (h, dm))
        check(b, 2 * L <= h < K, "2L <= h < K")
        check(b, tau_j(L, jstar(L, h)) <= dm, "in H_LW (tau %d)" % tau_j(L, jstar(L, h)))
        check(b, dm < tier(L) and dm < Fr(2 * L, 5) - 1, "outside H_gamma3, W_band")
        cnt = sorted(S.count(a) for a in range(4))
        check(b, cnt[-2] >= 2, "not a^{h-1}c")
    check(b, tau_j(1000, jstar(1000, 2500)) == 216 and tau_j(1000, jstar(1000, 5000)) == 223, "216, 223")
    p = profile(S2, L, 2500)
    check(b, min(p) == 245 and max(p) == 744 and set(range(245, 745)) <= set(p), "gray profile")


# ------------------------------------------------------------------ [H]
def blk_H():
    b = "H"
    open1 = [L for L in range(400, 4001) if tau_j(L, 1) < tier(L)]
    open2 = [L for L in range(400, 4001) if tau_j(L, 2) < tier(L)]
    check(b, open1[0] == 451 and open2[0] == 494, "least L 451 / 494")
    closed1 = [L for L in range(451, 4001) if L not in set(open1)]
    closed2 = [L for L in range(494, 4001) if L not in set(open2)]
    e1, e2 = list(range(452, 457)), list(range(497, 501))
    if MUT:
        e2 = []
    check(b, closed1 == e1 and closed2 == e2, "gap closes again: %s %s" % (closed1, closed2))
    # admissible dmin at the least L is a single integer
    check(b, tier(451) - tau_j(451, 1) < 1 and tier(494) - tau_j(494, 2) < 1, "width < 1")
    # jmax and j*(K)
    rows = {494: (2, 19, 228), 1000: (15, 39, 382), 2000: (55, 77, 659),
            4000: (112, 154, 1210), 10 ** 4: (327, 383, 2827)}
    for L, (jm, jk, tk) in rows.items():
        j = 1
        while tau_j(L, j) < tier(L):
            j += 1
        K = Kof(L)
        check(b, j - 1 == jm and jstar(L, K) == jk and tau_j(L, jk) == tk,
              "L=%d jmax %d jK %d tauK %d" % (L, j - 1, jstar(L, K), tau_j(L, jstar(L, K))))
    check(b, jstar(400, Kof(400)) == 16, "j*(K) at 400")
    for L, fj in ((400, 49), (1000, 162)):
        j = 1
        while True:
            h = L + 1 if j == 1 else 2 ** (j - 1) * L + 1
            if 4 * (h - 1) * tau_j(L, j) > 3 * L * h:
                break
            j += 1
        check(b, j == fj, "emptiness L=%d at j=%d" % (L, j))
    e = 0.7 * math.log2(3307 / 3136)
    x = e / 3 + math.sqrt(e * e / 9 + 2 * e * 7859 / 90000)
    check(b, 0.266 < 450 / 196 * x < 0.268 and 450 / 196 * x > 13 / 50, "limit 0.267")


# ------------------------------------------------------------------ [I]
def blk_I():
    b = "I"
    n = 0
    for alph, hmax in ((2, 11), (3, 8)):
        for h in range(4, hmax + 1):
            for S in itertools.product(range(alph), repeat=h):
                for L in range(2, h // 2 + 1):          # h >= 2L
                    W = wins(S, L)
                    prof = {s: [hm(W[x], W[(x + s) % h]) for x in range(h)] for s in range(1, h)}
                    for s, p in prof.items():           # Lemma C and GB
                        if not all(abs(p[(x + 1) % h] - p[x]) <= 1 for x in range(h)) or \
                                not set(range(min(p), max(p) + 1)) <= set(p):
                            check(b, False, "Lemma C / GB")
                    vals = set(v for p in prof.values() for v in p)
                    for k in range(1, L + 1):
                        N = [s for s in prof if min(prof[s]) < k]
                        for w in range(1, L + 1):
                            if any(k <= v < k + w for v in vals):
                                continue
                            n += 1
                            ok1 = all(max(prof[s]) < k for s in N)
                            ok2 = True
                            if w >= k:
                                G = set(N) | {0}
                                ok2 = all((a + c) % h in G for a in G for c in G)
                                q = min([s for s in N] + [h])
                                ok2 = ok2 and G == set(range(0, h, q)) and h % q == 0
                                Dq = sum(1 for i in range(h) if S[i] != S[(i + q) % h])
                                ok2 = ok2 and Dq <= cdiv(h, L) * (k - 1)
                            ok3 = True
                            if all(sum(1 for y in range(h) if y != x and hm(W[x], W[y]) < k) <= 1
                                   for x in range(h)):
                                ok3 = all(2 * s == h for s in N)
                            if not (ok1 and ok2 and ok3):
                                check(b, False, "ST-L S=%s L=%d k=%d w=%d" % (S, L, k, w))
    check(b, n > 10000, "ST-L cases %d" % n)
    # the split of the remainder is not exhaustive: S = 0001011101, L = 5,
    # kappa = 3, w = kappa: near shifts {2,4,6,8} are near everywhere (max 2),
    # but shifts 1,3,7,9 sit at 3 in [kappa, 2 kappa): no clean gap of width
    # kappa (ST-L(2) unusable) and no near shift reaching kappa + w.
    S, L, k = (0, 0, 0, 1, 0, 1, 1, 1, 0, 1), 5, 3
    h = len(S)
    W = wins(S, L)
    prof = {s: [hm(W[x], W[(x + s) % h]) for x in range(h)] for s in range(1, h)}
    N = [s for s in prof if min(prof[s]) < k]
    gap_clean = not any(k <= v < 2 * k for p in prof.values() for v in p)
    gray = any(max(prof[s]) >= 2 * k for s in N)
    exp_neither = True
    if MUT:
        exp_neither = False
    check(b, (bool(N) and not gap_clean and not gray) == exp_neither and dmin_brute(S, L) == 2,
          "split counterexample")


# ------------------------------------------------------------------ [J]
def blk_J():
    b = "J"
    here = os.path.dirname(os.path.abspath(__file__))
    cands = [here, os.path.join(here, "repo", "docs", "research")]
    rd = next((c for c in cands if os.path.isfile(os.path.join(c, "near-power-proposer-506.md"))), cands[-1])
    np_ = open(os.path.join(rd, "near-power-proposer-506.md"), encoding="utf-8").read()
    mp = open(os.path.join(rd, "list-completeness-map-506.md"), encoding="utf-8").read()
    sr = open(os.path.join(rd, "gradual-near-repeat-506.md"), encoding="utf-8").read()
    nd = here if os.path.isfile(os.path.join(here, "long-genome-separated-proposer-506.md")) else rd
    note = open(os.path.join(nd, "long-genome-separated-proposer-506.md"), encoding="utf-8").read()
    check(b, "the fast family then has 40 branches" in np_ and "41 + 2 - 3 = 40" in np_,
          "merged family count 40")
    check(b, re.search(r"retires only the separated generator and `TWIN0`.*`TWIN` in the band", np_) is not None,
          "TWIN retired")
    check(b, "which gives `k = 41 <= 128`" in sr and "PASS with repairs R-GR-1..R-GR-7" in sr,
          "seed-relay note merged, family 41")
    kk = 40 + 1 + 1
    if MUT:
        kk = 43
    check(b, kk == 42 and "`k = 41 + 1 = 42 <= 128`" in note and "`k = 41`: the near-power note's `40`" in note,
          "repaired note's count: 41 + 1 = 42")
    R = lambda k: 71.7996 + 6 * math.log2(k / 16)
    check(b, 79.94 < R(41) < 79.95 and 80.15 < R(42) < 80.2, "R(41), R(42)")
    rows = [l for l in mp.splitlines() if l.startswith("| `R2`") or l.startswith("| every `h > L`")]
    names = " ".join(rows)
    check(b, len(rows) == 4 and "W_band" in names and "H_gamma3" in names and "ONEDEF" in names
          and "**none**" in names, "map rows reaching R2 at h >= 2L")
    check(b, "| `L < h < 2L`, `dmin(S) >= tau_W(L)`" in mp and "`h < 4L/3`" in mp, "WSEP / markers ranges")
    check(b, "re-checked at `cb7f6336`" in note and "unmerged near-power note" not in note
          and "the merged and audited [near-power-proposer-506.md]" in note
          and "the merged and audited [gradual-near-repeat-506.md]" in note
          and "`TWIN` is retired by the near-power note" in note, "repaired note cites the merged notes")


def main():
    blocks = [("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("E", blk_E),
              ("F", blk_F), ("G", blk_G), ("H", blk_H), ("I", blk_I), ("J", blk_J)]
    failed = []
    for name, fn in blocks:
        before = len(FAIL)
        try:
            fn()
        except Exception as e:
            FAIL.append("[%s] exception %r" % (name, e))
        if len(FAIL) > before:
            failed.append(name)
    if FAIL:
        print("FAIL: %d checks failed; blocks %s (%d/%d)" % (len(FAIL), ",".join(failed),
                                                             len(failed), len(blocks)))
        for f in FAIL[:25]:
            print("  " + f)
        sys.exit(1)
    print("OK: %d checks passed (audit blocks A-J)" % NCHK[0])


if __name__ == "__main__":
    main()
