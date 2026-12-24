#!/usr/bin/env python3
"""Finite verifier for list-completeness-map-506.md (#506, exactly epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_list_completeness_map.py [--mutate]

Blocks
  [A] tau_W(L) (Theorem WS threshold): exact integer computation, Bernstein
      condition, crossover with 2L/5 - 1 (W_R1 / W_band scale), comparison
      with sepgen's tau_0 and the analytic large-L chain.
  [B] Theorem WS failure budget and amplification constants.
  [C] Theorem WS read-count constant c_WS = 6e6 (and 7e4 at L >= 400).
  [D] Bernstein tail bound used in Theorem WS against exact binomial /
      Poisson-binomial tails (floating point in log space; numerical).
  [E] combinatorics: dmin >= 2 => primitive, singleton L-spectrum fibre,
      unique successor (brute force); dmin_W >= D - (h - L).
  [F] pipeline sanity simulation of WSEP's deterministic steps (numerical).
  [G] explicit member of H_WS outside W_R1 and outside class (A); emptiness
      of class (A), of the bounded-ambiguity classes (Q <= 6) and of the
      full-length bounded-rotation-ambiguity classes (2 <= Q <= 6) by the
      averaging identity sum_{s != 0} D_s = h^2 - sum_a c_a^2 <= 3h^2/4.
  [H] Proposition LO-CP constant R(k) = sup_t R_k(t) for every 2 <= k <= 128
      (exact, rational brackets of ln), and the length range C/89.8.
  [I] Theorem LO-P second-half constant for larger candidate families
      (exact suprema 52 + 4 log2 k per integer interval, not attained).
  [J] Proposition D1: Bernstein constant and the rounding lemma (exact).
  [K] tau_0(L) >= tau_*(L) (sepgen thresholds): exhaustive below 10^5,
      analytic beyond (repair R-LC-9).
  [L] every relative link of the note resolves in docs/research (if the clone
      repo/docs/research sits next to this script, or the script is placed there).
  [M] Proposition LC-K (repair R-LC-1): Theorem LO-F at family size k <= 128 in
      exact arithmetic: error budget, cheap-phase requirement a_c(k) and the
      near-twin constant, per-candidate Guard M, SEP guard, table and exact
      constants, step-3b abort exponent and constant R_3b(k), the moved
      one-marginal range, the menu thresholds at k = 128 (R-LK-2), the
      Corollary CF1 range, the list-size limits k = 211 / 386 (R-LK-4), the
      branch count k = 35 computed from the regime table (one extended R3
      branch at any fixed Q7, R-LK-1; 37 with TWIN, TWIN0), and K(L) above
      the range.

--mutate replaces one claim per block by a false variant; every block must
then fail and the script exits 1.
"""
import math
import random
import sys
from fractions import Fraction as F

MUTATE = "--mutate" in sys.argv

LN2_UP = F(6932, 10000)          # ln 2 < 0.6932
LN2_LO = F(6931, 10000)          # ln 2 > 0.6931
P0 = F(29, 300)                  # mismatch prob, two reads of the same letter
Q1 = F(871, 900)                 # mismatch prob, two reads of different letters
LAM = F(14, 15)
LAM2 = LAM * LAM                 # 196/225
SIG2 = F(7859, 90000)            # p0 (1 - p0) >= q1 (1 - q1)
CB = F(1, 52500)                 # X5(2) constant (c_B >= 1/52500)

checks = 0
failures = {}


def ok(block, cond, msg=""):
    global checks
    checks += 1
    if not cond:
        failures.setdefault(block, []).append(msg)


# ---------------------------------------------------------------- params
def ws_params(L, sig2=SIG2):
    """Exact parameters of WSEP as defined in the note (integers).

    Delta is the least integer D >= 1 with D^2 >= 2 ell (sig2 L + D/3),
    evaluated in exact integer arithmetic (sig2 = a/b)."""
    H = 2 * L
    m1 = 7 * (384 * L * L).bit_length()
    M = H * m1
    ell = -(-7 * (192 * M * M).bit_length() // 10)      # ceil(7 bitlen / 10)
    a, bq = sig2.numerator, sig2.denominator
    def good(D):   # 3 bq D^2 >= 2 ell (3 a L + bq D)
        return 3 * bq * D * D >= 2 * ell * (3 * a * L + bq * D)
    r = ell / 3.0 + math.sqrt(ell * ell / 9.0 + 2.0 * ell * float(sig2) * L)
    D = max(1, int(r) - 2)
    while D > 1 and good(D - 1):
        D -= 1
    while not good(D):
        D += 1
    Delta = D
    tau = -(-450 * Delta // 196)                         # ceil(2 Delta / lambda^2)
    return dict(H=H, m1=m1, M=M, ell=ell, Delta=Delta, tau=tau)


def tau0(L):   # sepgen-506.md section 1
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


def taustar(L):
    return math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)


# ---------------------------------------------------------------- [A]
def block_A():
    b = "A"
    # Bernstein condition holds at Delta and fails at Delta - 1 (minimality).
    for L in list(range(2, 3000)) + [10 ** e for e in range(4, 16)]:
        p = ws_params(L)
        D, ell = p["Delta"], p["ell"]
        ok(b, F(D * D) >= 2 * ell * (SIG2 * L + F(D, 3)), "Bernstein cond L=%d" % L)
        if D > 1:
            ok(b, not (F((D - 1) ** 2) >= 2 * ell * (SIG2 * L + F(D - 1, 3))), "minimal L=%d" % L)
        # tau_W lambda^2 >= 2 Delta (cross margin)
        ok(b, LAM2 * p["tau"] >= 2 * D, "cross margin L=%d" % L)
        # ell >= ln(192 M^2): ln x < bitlen(x) ln2 < 0.7 bitlen(x)
        x = 192 * p["M"] ** 2
        ok(b, F(x.bit_length()) * LN2_UP <= F(7, 10) * x.bit_length() <= p["ell"], "ell L=%d" % L)
    # crossover: tau_W(L) <= 2L/5 - 1 for every 303 <= L <= LMAX (exhaustive), and it
    # fails at L = 302 (first success at 285; non-monotone between 285 and 302)
    LMAX = 1000000
    last_bad = None
    first = None
    for L in range(2, LMAX + 1):
        t = ws_params(L)["tau"]
        good = 5 * t <= 2 * L - 5
        if good and first is None:
            first = L
        if not good:
            last_bad = L
    claim = 302 if not MUTATE else 200
    ok(b, last_bad == claim, "last failure L=%s claimed %d" % (last_bad, claim))
    ok(b, first == 285, "first success L=%s" % first)
    # analytic chain for L >= 10^6: tau_W <= 2.296 (8/3 log2 L + sqrt(0.6987 L log2 L) + 1) + 1 <= 2L/5 - 1
    def chain(L):
        lg = math.log2(L)
        return 2.296 * ((8.0 / 3.0) * lg + math.sqrt(2 * 4 * lg * 0.08733 * L) + 1) + 1
    for e in range(6, 40):
        L = 10 ** e
        ok(b, chain(L) <= 0.4 * L - 1, "chain L=1e%d" % e)
        if e <= 15:
            ok(b, ws_params(L)["tau"] <= chain(L), "chain dominates exact L=1e%d" % e)
    # chain ingredients at L >= 1e6: M <= L^2, 192 M^2 <= L^5, ell <= 4 log2 L
    for L in [10 ** 6, 10 ** 7, 10 ** 9, 10 ** 12]:
        p = ws_params(L)
        ok(b, p["M"] <= L * L and 192 * p["M"] ** 2 <= L ** 5, "M bounds L=%d" % L)
        ok(b, p["ell"] <= 4 * math.log2(L), "ell bound L=%d" % L)
    # comparison with tau_0 (sepgen): ratio in [1, 1.6] for L >= 100 on grid
    for L in [400, 1000, 10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12]:
        r = ws_params(L)["tau"] / tau0(L)
        ok(b, 0.95 <= r <= 1.5, "tau_W/tau_0 L=%d r=%.3f" % (L, r))
    # H_gamma3 tiers (long-read-branches-shared-verify): tau_W <= tier for every 1000 <= L <= 10^6
    for L in range(1000, 1000001):
        t = ws_params(L)["tau"]
        tier = (29 * L - 100) / 100.0 if L < 4000 else (13 * L - 50) / 50.0
        ok(b, t <= tier, "H_gamma3 tier L=%d" % L)
    ok(b, ws_params(400)["tau"] == 131 and 8 * 400 // 25 - 1 == 127, "L=400 tier below tau_W")
    # tier A (8L/25 - 1, 400 <= L <= 999): tau_W fails it exactly on 400..443 except 435
    badA = [L for L in range(400, 1000) if 25 * ws_params(L)["tau"] > 8 * L - 25]
    wantA = [L for L in range(400, 444) if L != 435] if not MUTATE else [400]
    ok(b, badA == wantA, "H_gamma3 tier A failures %s" % badA[-3:])
    # filtered-spectrum (C) at Q=1: dmin >= 24 ceil(sqrt(33 L b)) >= tau_W(L)
    for L in list(range(2, 20000)) + [10 ** e for e in range(5, 16)]:
        bL = (L - 1).bit_length()
        a = math.isqrt(33 * L * bL)
        a += (a * a < 33 * L * bL)
        ok(b, 24 * a >= ws_params(L)["tau"], "filtered (C) Q=1 L=%d" % L)
    # recorded table values
    table = {400: 131, 1000: 200, 4000: 389, 10000: 623, 10 ** 6: 6615}
    for L, v in table.items():
        ok(b, ws_params(L)["tau"] == v, "table L=%d" % L)


# ---------------------------------------------------------------- [B]
def block_B():
    b = "B"
    for L in list(range(2, 5000)) + [10 ** e for e in range(4, 16)]:
        p = ws_params(L)
        H, m1 = p["H"], p["m1"]
        # m1 >= 10 ln(192 H L) and m1 >= 8 ln(192 H)   (192 H L = 384 L^2)
        ok(b, m1 >= 10 * math.log(384 * L * L) and m1 >= 8 * math.log(384 * L), "m1 L=%d" % L)
        # E2: H exp(-m1/8) <= 1/192 ; E3: H L exp(-0.2025 m1) <= 1/192
        ok(b, math.log(H) - m1 / 8 <= -math.log(192), "E2 L=%d" % L)
        ok(b, math.log(H * L) - 0.2025 * m1 <= -math.log(192), "E3 L=%d" % L)
    # plurality exponent: 2 (19/20 - 1/2)^2 = 81/200 = 0.405
    ok(b, 2 * (F(19, 20) - F(1, 2)) ** 2 == F(81, 200), "plurality exponent")
    # E1': (M^2/2) / (192 M^2) = 1/384
    pblock = F(1, 384) + F(1, 192) + F(1, 192)
    ok(b, pblock == F(5, 384), "block budget value")
    bound = F(1, 64) if not MUTATE else F(1, 100)
    ok(b, pblock <= bound, "block failure <= 1/64")
    # amplification: (2 sqrt p)^g <= 4^-g <= 2^-u with g = ceil(u/2): needs 4 p <= 1/16
    ok(b, 4 * pblock <= F(1, 16), "2 sqrt(p) <= 1/4")
    for u in range(3, 400):
        g = -(-u // 2)
        ok(b, 2 * g >= u, "g u=%d" % u)
        # exact: sum_{j >= g/2} C(g,j) p^j <= 2^-u
        tail = sum(math.comb(g, j) * float(pblock) ** j * (1 - float(pblock)) ** (g - j)
                   for j in range(-(-g // 2), g + 1))
        ok(b, tail <= 2.0 ** (-u) or tail == 0.0, "binomial tail u=%d" % u)
    # Chernoff lower tail P(Bin < mu/2) <= exp(-mu/8): spot check exactly
    for (Mr, h) in [(400, 10), (2000, 25), (3000, 60)]:
        mu = Mr / h
        pr = 1.0 / h
        tail = sum(math.comb(Mr, j) * pr ** j * (1 - pr) ** (Mr - j) for j in range(0, math.ceil(mu / 2)))
        ok(b, tail <= math.exp(-mu / 8), "Chernoff M=%d h=%d" % (Mr, h))


# ---------------------------------------------------------------- [C]
def block_C():
    b = "C"
    # n >= g M H with g = ceil(u/2) is implied by n >= c N*(B,L,2^-u) >= c c_B L^3 u
    # whenever c >= 4 m1 ceil(u/2) / (c_B L u); ceil(u/2)/u <= 2/3 for u >= 3.
    for u in range(3, 200):
        ok(b, F(-(-u // 2), u) <= F(2, 3), "ceil(u/2)/u u=%d" % u)
    cws = F(6 * 10 ** 6) if not MUTATE else F(10 ** 5)
    c400 = F(7 * 10 ** 4)
    worst = F(0)
    for L in list(range(2, 100001)) + [10 ** e for e in range(6, 16)]:
        need = F(8, 3) * (7 * (384 * L * L).bit_length()) / (CB * L)
        worst = max(worst, need)
        ok(b, need <= cws, "c_WS L=%d need=%s" % (L, float(need)))
        if L >= 400:
            ok(b, need <= c400, "c_WS(L>=400) L=%d" % L)
    ok(b, worst == F(8, 3) * 77 * 52500 / 2, "worst at L=2")
    # envelope: c_WS within the merged envelope 1.4e13
    ok(b, cws <= F(14 * 10 ** 12), "envelope")


# ---------------------------------------------------------------- [D]
def logsumexp(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def pb_logpmf(ps):
    """pmf of a Poisson-binomial with success probs ps (list of floats)."""
    dist = [1.0]
    for p in ps:
        new = [0.0] * (len(dist) + 1)
        for i, v in enumerate(dist):
            new[i] += v * (1 - p)
            new[i + 1] += v * p
        dist = new
    return dist


def block_D():
    b = "D"
    sig = float(SIG2) if not MUTATE else float(SIG2) / 50
    for L in [40, 80, 160, 320]:
        for Delta in [3, 6, 10, 15, 25]:
            # same-window upper tail: Bin(L, p0) > p0 L + Delta
            dist = pb_logpmf([float(P0)] * L)
            ok(b, abs(sum(dist) - 1.0) < 1e-9, "pmf sums to 1")
            thr = float(P0) * L + Delta
            tail = sum(v for i, v in enumerate(dist) if i > thr)
            bound = math.exp(-Delta ** 2 / (2 * (sig * L + (Delta / 3.0 if not MUTATE else 0.0))))
            ok(b, tail <= bound, "same L=%d D=%d" % (L, Delta))
            # cross-window lower tail, d differing positions at the margin 2 Delta / lambda^2
            d = min(L, math.ceil(2 * Delta / float(LAM2)))
            ps = [float(P0)] * (L - d) + [float(Q1)] * d
            dist = pb_logpmf(ps)
            mean = float(P0) * L + float(LAM2) * d
            thr = mean - Delta
            tail = sum(v for i, v in enumerate(dist) if i <= thr)
            ok(b, tail <= bound, "cross L=%d D=%d" % (L, Delta))
    # variance proxy: q1(1-q1) <= p0(1-p0) = SIG2
    ok(b, Q1 * (1 - Q1) <= P0 * (1 - P0) == SIG2, "variance proxy")
    ok(b, Q1 - P0 == LAM2, "cross mean gap lambda^2")
    ok(b, (F(19, 20)) ** 2 + 3 * F(1, 60) ** 2 == 1 - P0, "p0 value")
    ok(b, 2 * F(19, 20) * F(1, 60) + 2 * F(1, 60) ** 2 == 1 - Q1, "q1 value")


# ---------------------------------------------------------------- [E]
def windows(S, L):
    h = len(S)
    return [tuple(S[(x + j) % h] for j in range(L)) for x in range(h)]


def dmin_W(S, L):
    W = windows(S, L)
    h = len(S)
    return min(sum(a != c for a, c in zip(W[x], W[y])) for x in range(h) for y in range(x + 1, h))


def canon(S):
    h = len(S)
    return min(tuple(S[i:] + S[:i]) for i in range(h))


def block_E():
    b = "E"
    import itertools
    counter_ex = 0
    cases = 0
    for alph, hmax in [("AC", 11), ("ACGT", 7)]:
        for L in range(2, 6):
            for h in range(L + 1, hmax + 1):
                spec = {}
                words = {}
                for w in itertools.product(alph, repeat=h):
                    w = list(w)
                    c = canon(w)
                    if c in words:
                        continue
                    words[c] = w
                    key = tuple(sorted(windows(w, L)))
                    spec.setdefault(key, set()).add(c)
                for c, w in words.items():
                    dm = dmin_W(w, L)
                    thr = 2 if not MUTATE else 1
                    if dm >= thr:
                        cases += 1
                        prim = len({tuple(w[i:] + w[:i]) for i in range(h)}) == h
                        fib = spec[tuple(sorted(windows(w, L)))]
                        # unique successor and assembly
                        W = windows(w, L)
                        succ_ok = True
                        for x in range(h):
                            s = [y for y in range(h) if W[y][:-1] == W[x][1:]]
                            if s != [(x + 1) % h]:
                                succ_ok = False
                        if not (prim and len(fib) == 1 and succ_ok):
                            counter_ex += 1
    ok(b, cases > 1000, "cases %d" % cases)
    ok(b, counter_ex == 0, "dmin>=thr counterexamples %d" % counter_ex)
    # dmin_W >= D(S) - (h - L) on random words
    rng = random.Random(5061)
    for _ in range(300):
        L = rng.randint(3, 12)
        h = rng.randint(L, 2 * L)
        S = [rng.choice("ACGT") for _ in range(h)]
        D = min(sum(S[i] != S[(i + s) % h] for i in range(h)) for s in range(1, h))
        ok(b, dmin_W(S, L) >= D - (h - L), "dmin vs D")


# ---------------------------------------------------------------- [F]
CODE = {"A": 0, "C": 1, "G": 2, "T": 3}


def enc(word):
    v = 0
    for i, ch in enumerate(word):
        v |= CODE[ch] << (2 * i)
    return v


def ham(a, b, mask01):
    x = a ^ b
    return ((x | (x >> 1)) & mask01).bit_count()


def noisy(word, rng):
    out = []
    for ch in word:
        if rng.random() < 0.05:
            out.append(rng.choice([c for c in "ACGT" if c != ch]))
        else:
            out.append(ch)
    return out


def wsep_block(reads, L, theta, cap, mutate=False):
    mask01 = int("01" * L, 2)
    seeds, members = [], []
    for r in reads:
        e = enc(r)
        best, bi = None, -1
        for i, s in enumerate(seeds):
            d = ham(e, s, mask01)
            if d <= theta and (best is None or d < best):
                best, bi = d, i
        if bi < 0:
            if len(seeds) >= cap:
                return None
            seeds.append(e)
            members.append([r])
        else:
            members[bi].append(r)
    maj = []
    for mem in members:
        w = []
        for j in range(L):
            cnt = {c: 0 for c in "ACGT"}
            for r in mem:
                cnt[r[j]] += 1
            w.append(max("ACGT", key=lambda c: (cnt[c], -"ACGT".index(c))))
        maj.append(tuple(w))
    if len(set(maj)) != len(maj) or len(maj) <= L:
        return None
    ov = L - 1 if not mutate else L - 2
    pref = {}
    for i, w in enumerate(maj):
        pref.setdefault(w[:ov], []).append(i)
    succ = []
    for w in maj:
        s = pref.get(w[L - ov:], [])
        if len(s) != 1:
            return None
        succ.append(s[0])
    cur, out, seen = 0, [], set()
    for _ in range(len(maj)):
        if cur in seen:
            return None
        seen.add(cur)
        out.append(maj[cur][0])
        cur = succ[cur]
    if cur != 0:
        return None
    return canon(out)


def block_F():
    b = "F"
    rng = random.Random(20261224)
    L = 60
    wins = 0
    trials = 6
    for trial in range(trials):
        h = rng.randint(L + 1, 2 * L - 1)
        S = [rng.choice("ACGT") for _ in range(h)]
        dm = dmin_W(S, L)
        theta = float(P0) * L + float(LAM2) * dm / 2.0
        Mr = h * 30
        reads = []
        for _ in range(Mr):
            x = rng.randrange(h)
            reads.append(noisy([S[(x + j) % h] for j in range(L)], rng))
        out = wsep_block(reads, L, theta, 2 * L, mutate=MUTATE)
        if out == canon(S):
            wins += 1
    ok(b, wins == trials, "pipeline recovered %d/%d" % (wins, trials))


# ---------------------------------------------------------------- [G]
def dmin_fast(S, L):
    h = len(S)
    best = None
    for s in range(1, h):
        diff = [1 if S[i] != S[(i + s) % h] else 0 for i in range(h)]
        ext = diff + diff[:L]
        cur = sum(ext[:L])
        m = cur
        for x in range(1, h):
            cur += ext[x + L - 1] - ext[x - 1]
            if cur < m:
                m = cur
        best = m if best is None else min(best, m)
    return best


def block_G():
    b = "G"
    L, h, p, rho = 1000, 1100, 275, 0.2
    rng = random.Random(506)
    u = [rng.choice("ACGT") for _ in range(p)]
    S = [u[i % p] for i in range(h)]
    for i in range(h):
        if rng.random() < rho:
            S[i] = rng.choice([c for c in "ACGT" if c != S[i]])
    dm = dmin_fast(S, L)
    tw = ws_params(L)["tau"]
    upper = 2 * L / 5 - 1 if not MUTATE else tw
    ok(b, tw == 200, "tau_W(1000)")
    ok(b, tw <= dm < upper, "witness dmin=%d tau=%d" % (dm, tw))
    ok(b, L < h < 6 * L // 5, "witness in R1")
    # class (A) of separated-length-certificate is empty at (L, h): 2k + 5 a_h > h
    k = h - L
    bh = (h - 1).bit_length()            # ceil(log2 h) for h not a power of 2
    ah = math.isqrt(16 * h * bh)
    if ah * ah < 16 * h * bh:
        ah += 1
    ok(b, 2 * k + 5 * ah > h, "(A) empty at (L,h)")
    # Emptiness by averaging (repair R-LC-7): for a circular word of length h,
    # sum_{s != 0} D_s(S) = h^2 - sum_a c_a^2 <= 3 h^2/4 (c_a the letter counts).
    def isqrt_up(x):
        r = math.isqrt(x)
        return r + (r * r < x)

    def a_of(hh, A):                      # ceil(sqrt(A h ceil(log2 h)))
        return isqrt_up(A * hh * (hh - 1).bit_length())
    rng2 = random.Random(5062)
    for _ in range(60):
        hh = rng2.randint(3, 40)
        w = [rng2.choice("ACGT") for _ in range(hh)]
        tot = sum(sum(w[i] != w[(i + s) % hh] for i in range(hh)) for s in range(1, hh))
        ok(b, tot == hh * hh - sum(w.count(c) ** 2 for c in "ACGT") and 4 * tot <= 3 * hh * hh,
           "averaging identity h=%d" % hh)
    # class (A): D_s >= 2(h - L) + 5 a_h >= 2 + 5 a_h for all s != 0 needs (h-1)(2 + 5 a_h) <= 3h^2/4
    firstA = next(hh for hh in range(3, 50000) if 4 * (hh - 1) * (2 + 5 * a_of(hh, 16)) <= 3 * hh * hh)
    ok(b, firstA == (9962 if not MUTATE else 5200), "(A) empty for h < %d" % firstA)
    # bounded-ambiguity near-full classes (A_Q = 47, 51, 53, 56, 56, 57; Q <= 6):
    # D_s >= 2(h - L) + 12(Q+1) a_h off a subgroup of order <= Q
    AQ = {1: 47, 2: 51, 3: 53, 4: 56, 5: 56, 6: 57}
    # Q = 1 exhaustively; for Q >= 2 the left side dominates Q = 1's for h >= 17
    # (A_Q >= 47, 12(Q+1) >= 36, so the difference is >= a_h(48h - 768) - 40 >= 0), and h <= 16 directly.
    hh = 3
    while 4 * (hh - 1) * (2 + 24 * a_of(hh, 47)) > 3 * hh * hh:
        hh += 1
    firstAQ = hh
    for Q, A in AQ.items():
        ok(b, A >= 47, "A_Q >= 47")
        for hh in range(Q + 2, 17):
            ok(b, 4 * (hh - Q) * (2 + 12 * (Q + 1) * a_of(hh, A)) > 3 * hh * hh, "(A_Q) small h Q=%d" % Q)
    lowAQ = 960000 if not MUTATE else 10 ** 7
    ok(b, firstAQ >= lowAQ, "(A_Q) empty below 9.6e5: first possible h = %d" % firstAQ)
    # full-length bounded-rotation ambiguity (bounded-rotation-ambiguity-506.md section 1):
    # R_Q = 2^(Q^2), C_Q = 8 Q^2 R_Q^2 (Q + 10 + ceil(log2(128 Q^2 4^(Q^2)))), A_Q = 16 + ceil(log2(C_Q + 1));
    # (A): D_s >= 5a, a = ceil(sqrt(A_Q L b)), b = ceil(log2 L), for s outside a subgroup H0, |H0| = d <= Q, d | L
    def bra(Q):
        RQ = 2 ** (Q * Q)
        x = 128 * Q * Q * 4 ** (Q * Q)
        lg = (x - 1).bit_length()          # ceil(log2 x)
        CQ = 8 * Q * Q * RQ * RQ * (Q + 10 + lg)
        return CQ, 16 + CQ.bit_length()   # ceil(log2(C_Q + 1)) = bitlen(C_Q)
    ok(b, bra(2) == (237568, 34), "BRA Q=2 constants %s" % (bra(2),))
    firsts = {}
    for Q in range(2, 7):
        CQ, A = bra(Q)
        first = None
        for LL in range(Q + 1, 100000):
            d = max(dd for dd in range(1, Q + 1) if LL % dd == 0)
            if 4 * (LL - d) * 5 * a_of(LL, A) <= 3 * LL * LL:
                first = LL
                break
        firsts[Q] = first
    want = {2: 22666, 3: 30666, 4: 43376, 5: 56884, 6: 77814} if not MUTATE else {2: 22665}
    ok(b, all(firsts[Q] == v for Q, v in want.items()), "BRA first possible L %s" % firsts)
    ok(b, min(firsts.values()) == 22666, "BRA classes (2 <= Q <= 6) empty for L < 22666")
    # Q = 1 of that generator lies in sepgen's row: 5 a_1 >= tau_0(L)
    A1 = bra(1)[1]
    ok(b, A1 == 26, "A_1 = 26")
    for LL in list(range(2, 200001)) + [10 ** e for e in range(6, 19)]:
        if 5 * a_of(LL, A1) < tau0(LL):
            ok(b, False, "5 a_1 < tau_0 at L=%d" % LL)
    ok(b, True, "Q=1 inside sepgen")
    print("  [G] witness: L=%d h=%d dmin_W=%d tau_W=%d; (A) empty for h < %d; (A_Q) first h %s; "
          "BRA first L %s" % (L, h, dm, tw, firstA, firstAQ, firsts))


# ---------------------------------------------------------------- exact ln brackets
def _atanh2(z, nterms=60):
    """Rational bracket of 2 atanh(z) for 0 <= z <= 1/3 (series, rigorous remainder)."""
    lo = F(0)
    zp = z
    for j in range(nterms):
        lo += 2 * zp / (2 * j + 1)
        zp *= z * z
    hi = lo + 2 * zp / ((2 * nterms + 1) * (1 - z * z))
    return lo, hi


LN2B = _atanh2(F(1, 3))                  # ln 2 = 2 atanh(1/3)


def ln_br(x):
    """Rational bracket (lo, hi) of ln x for a positive rational x."""
    x = F(x)
    m = 0
    while x >= 2:
        x /= 2
        m += 1
    while x < 1:
        x *= 2
        m -= 1
    lo, hi = _atanh2((x - 1) / (x + 1))
    if m >= 0:
        return m * LN2B[0] + lo, m * LN2B[1] + hi
    return m * LN2B[1] + lo, m * LN2B[0] + hi


def R_k(k):
    """Bracket of R(k) = sup_{t >= 3} 4((eta_c + 1.01)/2 + ln(8k) + t ln 2)/((t - 2) ln 2),
    eta_c = 1 + ln(64k) + t ln 2: the sup is at t = 3, R(k) = 4(c_k + 4.5 ln 2)/ln 2,
    c_k = 1.005 + (1/2) ln(64k) + ln(8k) > 0 (the t-derivative has the sign of -(c_k + 3 ln 2))."""
    l64, l8 = ln_br(64 * k), ln_br(8 * k)
    clo = F(201, 200) + l64[0] / 2 + l8[0]
    chi = F(201, 200) + l64[1] / 2 + l8[1]
    return (4 * (clo + F(9, 2) * LN2B[0]) / LN2B[1], 4 * (chi + F(9, 2) * LN2B[1]) / LN2B[0]), clo


# ---------------------------------------------------------------- [H]
def block_H():
    b = "H"
    ok(b, LN2B[1] - LN2B[0] < F(1, 10 ** 50) and LN2_LO < LN2B[0] < LN2B[1] < LN2_UP, "ln 2 bracket")
    # numerical sanity at k = 16: R decreasing on a grid, sup 71.7996
    k = 16
    sup = 0.0
    t = 3.0
    while t <= 400:
        eta_c = 1 + math.log(64 * k) + t * math.log(2)
        R = 4 * ((eta_c + 1.01) / 2 + math.log(8 * k) + t * math.log(2)) / ((t - 2) * math.log(2))
        sup = max(sup, R)
        t += 0.01
    # exact, every 2 <= k <= 128: R(k) = 4.02/ln 2 + 42 + 6 log2 k <= 89.8
    claim = F(898, 10) if not MUTATE else F(897, 10)
    Rmax = F(0)
    for k in range(2, 129):
        (lo, hi), clo = R_k(k)
        ok(b, clo > 0, "c_k > 0, k=%d" % k)
        # closed form bracket: 4.02/ln2 + 42 + 6 ln k/ln 2
        lk = ln_br(k)
        flo = F(402, 100) / LN2B[1] + 42 + 6 * lk[0] / LN2B[1]
        fhi = F(402, 100) / LN2B[0] + 42 + 6 * lk[1] / LN2B[0]
        ok(b, flo <= hi and lo <= fhi and hi - lo < F(1, 10 ** 40), "closed form k=%d" % k)
        ok(b, hi <= claim, "R(%d) <= 89.8" % k)
        Rmax = max(Rmax, hi)
    vals = {16: 71.7996, 32: 77.7996, 64: 83.7996, 128: 89.7996}
    for k, v in vals.items():
        (lo, hi), _ = R_k(k)
        ok(b, abs(float(lo) - v) < 1e-4, "R(%d) = %.4f" % (k, float(lo)))
    ok(b, R_k(16)[0][1] <= F(718, 10), "R(16) <= 71.8")
    ok(b, abs(sup - float(R_k(16)[0][0])) < 1e-6, "grid sup = exact R(16)")
    # ranges (1 - 10^-6)(1 - 1/C) C / R: 4.178e12 at k <= 16, C = 3e14 (merged);
    # 2.494e13 at k <= 128, C = C_LO(128) = 17500 * 128 * 10^9 (K_M = 10^9)
    C = F(3 * 10 ** 14)
    h16 = (1 - F(1, 10 ** 6)) * (1 - 1 / C) * C / F(718, 10)
    ok(b, F(417, 100) * 10 ** 12 <= h16 <= F(418, 100) * 10 ** 12, "hmax16=%.4e" % float(h16))
    C128 = F(17500 * 128 * 10 ** 9)
    h128 = (1 - F(1, 10 ** 6)) * (1 - 1 / C128) * C128 / F(898, 10)
    ok(b, h128 >= F(249, 10) * 10 ** 12, "hmax128=%.4e" % float(h128))
    # slack |S|/n_2 <= 1e-6 at |S| > L (X5(2)) and at |S| = L (X5(4)); C = 3e14 is the least C used
    for L in [2, 3, 10, 1000]:
        Bv = L + 1
        ok(b, Bv / (float(C) * float(CB) * Bv ** 4 * 3 / (2 * L)) <= 1e-6, "slack B>L")
        ok(b, L / (float(C) * 1e-8 * L * (3 + math.log(L)) / 2) <= 1e-6, "slack B=L")
    global SUP_R16, SUP_RMAX
    SUP_R16, SUP_RMAX = float(R_k(16)[0][0]), float(Rmax)
    print("  [H] R(16) = %.4f, R(128) = %.4f; ranges %.4e (k<=16, C=3e14), %.4e (k<=128, C=2.24e15)"
          % (SUP_R16, float(R_k(128)[0][0]), float(h16), float(h128)))


SUP_R16 = SUP_RMAX = None


# ---------------------------------------------------------------- [I]
def block_I():
    b = "I"
    # LO-P exact-phase constant: (s+10) ln2/2 + ln(8k) + t ln2 <= C2 (t-2) ln2/4, s = ceil(t).
    # On t in (i, i+1] (s = i+1) the ratio 4((i+11)/2 + log2(8k) + t)/(t-2) decreases in t, so
    # its sup is the limit t -> i+, 4((i+11)/2 + log2(8k) + i)/(i-2) (not attained); at t = 3
    # exactly (s = 3) the value is 4(13/2 + log2(8k) + 3).  For k = 2^j everything is rational.
    sups = {}
    for j in range(1, 8):
        k = 2 ** j
        lg = 3 + j
        sup = max(F(4) * (F(i + 11, 2) + lg + i) / (i - 2) for i in range(3, 2000))
        at3 = F(4) * (F(13, 2) + lg + 3)
        want = 52 + 4 * j if not (MUTATE and j == 6) else 72
        ok(b, sup == want and at3 < want, "LO-P sup k=%d = %s" % (k, sup))
        sups[k] = sup
    # every 2 <= k <= 128: the sup is 52 + 4 log2 k <= 80 (i = 3 dominates: rational brackets)
    for k in range(2, 129):
        l8 = ln_br(8 * k)
        lg_hi = l8[1] / LN2B[0]
        best = max(F(4) * (F(i + 11, 2) + lg_hi + i) / (i - 2) for i in range(3, 60))
        ok(b, best <= 80 + F(1, 10 ** 30), "LO-P sup k=%d <= 80" % k)
    # soundness+completeness union (k-1)(1/1024 + 1/(8k)) < 1/4 for k <= 128 (fails from k = 130)
    for k in range(2, 129):
        ok(b, (k - 1) * (F(1, 1024) + F(1, 8 * k)) < F(1, 4), "LO-P budget k=%d" % k)
    ok(b, 129 * (F(1, 1024) + F(1, 8 * 130)) > F(1, 4), "LO-P budget fails at k=130")
    print("  [I] LO-P second-half suprema (not attained): %s" %
          ", ".join("k=%d %s" % (k, v) for k, v in sorted(sups.items())))


# ---------------------------------------------------------------- [J]
def block_J():
    b = "J"
    # Bernstein constant: c_D1 c_B lambda^2 / 7.68 >= ln 2 + ln(8)/3
    cD1 = F(10 ** 6) if not MUTATE else F(5 * 10 ** 5)
    lhs = cD1 * CB * LAM2 / F(768, 100)
    ok(b, float(lhs) >= math.log(2) + math.log(8) / 3, "D1 constant %.3f" % float(lhs))
    # per-read variance proxy 0.0475 L + lambda^2/4 <= 0.2 L for L >= 2
    for L in range(2, 1000):
        ok(b, F(19, 400) * L + LAM2 / 4 <= F(1, 5) * L, "var L=%d" % L)
    # eps = lambda L/(4h^2) < 0.117 and 0.2 L + L eps/3 <= 0.24 L
    for L in [2, 3, 10, 400]:
        h = L + 1
        eps = LAM * L / (4 * h * h)
        ok(b, F(1, 5) * L + L * eps / 3 <= F(24, 100) * L, "denominator L=%d" % L)
    # rounding lemma (exact): |e| < lambda L/(4h^2)  =>  round(lambda L / (lambda L/h + e)) = h
    frac = F(1, 4) if not MUTATE else F(1, 2)
    for L in [2, 5, 40, 400]:
        for h in [L + 1, L + 2, 2 * L, 10 * L, 1000 * L]:
            for sgn in (1, -1):
                e = sgn * frac * LAM * L / (h * h) * F(999999, 1000000)
                x = LAM * L / h + e
                val = LAM * L / x
                r = math.floor(val + F(1, 2))
                ok(b, r == h, "rounding L=%d h=%d sgn=%d -> %d" % (L, h, sgn, r))
    # mean counts: E N_c = L/60 + lambda L/h exactly (P(Y=c) = 1/60 + lambda 1[S=c])
    ok(b, F(1, 60) + LAM == F(19, 20), "channel identity")


# ---------------------------------------------------------------- [K]
def block_K():
    b = "K"
    # exhaustive below 10^5 (repair R-LC-9) ...
    for L in range(2, 100001):
        a = tau0(L)
        c = taustar(L) if not MUTATE else 10 * taustar(L)
        if a < c:
            ok(b, False, "tau0 >= tau* L=%d" % L)
    ok(b, True, "exhaustive 2..1e5")
    # ... and analytic beyond: tau_0 >= sqrt(L ln L/0.4355) =: f(L) and
    # tau_* <= (ln 2.5L + ln 8.7L)/1.255 + 1 <= 2 ln(8.7 L)/1.255 + 1 =: g(L); f - g is increasing
    # for L >= 10^5 because f'(L) >= sqrt(ln L/(0.4355 L))/2 > 2/(1.255 L) = g'(L) there
    # (L f'(L)/(L g'(L)) = 0.6275 sqrt(L ln L/0.4355)/2 is increasing), and f >= g at 10^5.
    L = 10 ** 5
    f = math.sqrt(L * math.log(L) / 0.4355)
    g = 2 * math.log(8.7 * L) / 1.255 + 1
    ok(b, f - g > 400, "f - g at 1e5: %.1f" % (f - g))
    ok(b, math.sqrt(math.log(L) / (0.4355 * L)) / 2 > 2 / (1.255 * L), "f' > g' at 1e5")
    for e in range(5, 13):
        LL = 10 ** e
        ok(b, tau0(LL) >= taustar(LL), "grid L=1e%d" % e)


# ---------------------------------------------------------------- [M]
# Fast branches of the regime table (section 2.1, family count of section 3.6), row by row.
# The R3 rows contribute one extended branch out_7^(Q7) with its four arms, at one fixed
# design value Q7: H7^Q is nondecreasing in Q ((C_Q) implies (C_{Q+1}), x7-q3-506.md Sec. 2)
# and the arms are added inside the same branch (x7-residual Thm 2.5, x7-tail Sec. 1).  The
# arms are counted as separate branches (an over-count).  Repair R-LK-1 of the LC-K audit.
R3_EXTENDED = ["out_7^(Q7)", "span-p arm (Q7)", "strip arm (Q7)", "single-cycle arm (Q7)",
               "multi-cycle arm (Q7)"]
FAMILY_TABLE = [
    ("any h < K4, L < 400", ["SHORT tag 10"]),
    ("R4, all truths", ["G*"]),
    ("R0, D(S) >= tau_0(L)", ["sepgen"]),
    ("R0, bounded rotation ambiguity, 2 <= Q <= 6", ["BRA Q=%d" % q for q in range(2, 7)]),
    ("R0, H_V u H_ACAG^bal u A_dag u H_R1", ["V", "ACAG", "ANCHOR", "out12"]),
    ("R0, {k* <= 15} and E_16", ["out_inv16", "out_eu16"]),
    ("R0, 9-mer-rigid", ["k-mer decoder"]),
    ("R0, one-defect near-periodic (folding)", ["folding"]),
    ("R1, W_R1", ["B_R1*"]),
    ("R1, class (A)", ["separated length certificate"]),
    ("R1, bounded rotation ambiguity, Q <= 6",
     ["bounded-ambiguity length certificate Q=%d" % q for q in range(1, 7)]),
    ("R1 and R2 with h < 4L/3, unique <= 3-point marker", ["gap-elimination markers"]),
    ("L < h < 2L, dmin >= tau_W(L)", ["WSEP"]),
    ("R2, W_band", ["B* (W_band)"]),
    ("R2, H_gamma3", ["B_gamma3"]),
    ("every h > L, a^{h-1} c", ["ONEDEF"]),
    ("R3, H7^Q for every Q <= Q7, and the arms", None),      # the extended branch
    ("R3, (D)+(A)-(E)", ["monotone lap"]),
]
# Branches of notes merged after the map (section 3.6, last sentence of the family count).
LATER_BRANCHES = [("near-repeat-bootstrap-506.md", ["TWIN", "TWIN0"])]


def family(Q7):
    out = []
    for _row, br in FAMILY_TABLE:
        out += [x.replace("Q7", str(Q7)) for x in R3_EXTENDED] if br is None else br
    return out


def x7_CQ(P, Q, L):
    """(C_Q) of x7-q3-506.md Sec. 2: |P| <= Q and every period p in P has 4p + 2 <= L."""
    return len(P) <= Q and all(4 * p + 2 <= L for p in P)


def lof_budget(k):
    """Theorem LO-F's error budget at family size k (in units of delta): first half 1/2;
    per rival soundness: cheap, table, step 3b 1/(64k) each, menu 1/(8k), exact 1/Q <= 1/1024
    (Q = 2^(s+10) does not depend on k; 1/1024 <= 1/(64k) only for k <= 16); completeness
    1/(8k) per rival; the deciding item's abort 1/(16k^2) per rival."""
    return (F(1, 2) + (k - 1) * (F(3, 64 * k) + F(1, 1024) + F(1, 8 * k))
            + F(k - 1, 8 * k) + F(k - 1, 16 * k * k))


def a_cheap_lo(k):
    """Lower bracket of a_c(k)."""
    return (F(201, 200) + ln_br(64 * k)[0] / 2 + ln_br(8 * k)[0]) / 3 + F(3, 2) * LN2B[0]


def a_cheap(k):
    """Upper bracket of a_c(k) = sup_{t >= 3} (1.005 + (1/2) ln(64k/delta) + ln(8k/delta))/t
    = (1.005 + (1/2) ln(64k) + ln(8k))/3 + (3/2) ln 2 (numerator constant > 0, so sup at t = 3)."""
    return (F(201, 200) + ln_br(64 * k)[1] / 2 + ln_br(8 * k)[1]) / 3 + F(3, 2) * LN2B[1]


def block_M():
    b = "M"
    # (1) error budget, exact
    prev = F(0)
    for k in range(2, 129):
        B5 = lof_budget(k)
        ok(b, B5 > prev, "budget increasing k=%d" % k)
        prev = B5
        ok(b, B5 <= F(9191, 10000), "budget k=%d %s" % (k, float(B5)))
        ok(b, B5 - F(k - 1, 64 * k) <= F(9036, 10000), "budget without step 3b k=%d" % k)
    ok(b, lof_budget(16) <= F(797, 1000), "budget k=16 is the merged 0.797")
    kmax = max(k for k in range(2, 400) if lof_budget(k) <= 1)
    ok(b, kmax == (210 if not MUTATE else 256), "budget <= 1 exactly up to k=%d" % kmax)
    ok(b, all((F(1, 1024) <= F(1, 64 * k)) == (k <= 16) for k in range(2, 129)),
       "exact-phase soundness 1/Q <= delta/(64k) only for k <= 16")
    # (2) cheap phase: a_c(k) <= 4.52 exactly for k <= 33; a*(k) = max(4.52, a_c(k)) <= 5.188
    small = [k for k in range(2, 129) if a_cheap(k) <= F(452, 100)]
    ok(b, small == list(range(2, 34)), "a_c(k) <= 4.52 for k <= 33 (%s)" % small[-1:])
    # "only if": lower brackets exceed 4.52 for every 34 <= k <= 128 (R-LK-6 item 2)
    big = [k for k in range(2, 129) if a_cheap_lo(k) > F(452, 100)]
    ok(b, big == list(range(34, 129)), "a_c(k) > 4.52 for 34 <= k <= 128 (lower bracket)")
    ok(b, a_cheap_lo(34) > F(4524, 1000), "a_c(34) > 4.524")
    ok(b, a_cheap(16) <= F(4148, 1000) and a_cheap(128) <= F(5188, 1000), "a_c(16), a_c(128)")
    # requirement holds for every t >= 3: a* t - (1.005 + (1/2) ln 64k + ln 8k + 1.5 t ln 2) is
    # increasing in t (a* > 1.5 ln 2) and >= 0 at t = 3
    for k in (2, 16, 33, 34, 64, 125, 128):
        ast = max(F(452, 100), a_cheap(k))
        ok(b, ast > F(3, 2) * LN2B[1], "a* > 1.5 ln 2")
        for t in (3, F(7, 2), 4, 10, 100):
            need = F(201, 200) + ln_br(64 * k)[1] / 2 + ln_br(8 * k)[1] + F(3, 2) * t * LN2B[1]
            ok(b, ast * t >= need, "cheap requirement k=%d t=%s" % (k, t))
    # near-twin constant kappa_k = 4 a*(k)/(C c_B); with C >= 3e14 a*(k)/4.52 it is at most the
    # merged 18.08/(3e14 c_B) <= 18.08 * 52500/3e14 < 3.2e-9 (step 3b needs <= 1.0204e-8;
    # Corollary 1 of near-twin-narrow needs < 98/225)
    # (c_B >= 1/52500, so kappa_k <= 18.08 * 52500/3e14 =: kap at every admissible C).  Check the
    # merged numerical uses of kappa, each an upper bound (R-LK-6 item 3):
    kap = F(1808, 100) * 52500 / (3 * 10 ** 14)
    ok(b, kap < F(32, 10 ** 10), "kappa_k < 3.2e-9")
    ok(b, kap < F(98, 225), "Corollary 1 of near-twin-narrow: kappa < 98/225")
    ok(b, 98 * 10 ** 6 * kap <= 1, "step-3b / M-ELL abort: 7 sqrt(2 kappa) <= 1e-3")
    ok(b, F(256, 9) * 2 * kap <= F(425, 10 ** 6) ** 2, "Theorem A: (16/3) sqrt(2 kappa) <= 4.25e-4")
    # DP abort: (log2(2B) + 1) sqrt(2 kappa)/B <= 9.6e-5 for B >= 3 (decreasing), log2 6 < 2.585
    ok(b, F(3585, 1000) ** 2 * 2 * kap / 9 <= F(96, 10 ** 6) ** 2, "DP abort factor at B = 3")
    ok(b, ln_br(6)[1] / LN2B[0] < F(2585, 1000), "log2 6 < 2.585")
    # exact c_B = ln 2/(684 v5), v5 = 45472/855: c_B >= 1/52500, and B L > (98/225)/kappa >= 1.377e8
    V5 = F(45472, 855)
    cB = (LN2B[0] / (684 * V5), LN2B[1] / (684 * V5))
    ok(b, cB[0] >= CB and cB[1] < F(19055, 10 ** 9), "c_B in [1/52500, 1.9055e-5)")
    ok(b, F(98, 225) / (F(1808, 100) / (3 * 10 ** 14 * cB[0])) >= F(1377, 10) * 10 ** 6, "B L > 1.377e8 valid")
    # (3) per-candidate Guard M: C c_B t >= K_M k at t >= 3 if C >= K_M k/(3 c_B); c_B >= 1/52500
    ok(b, 3 * CB * 17500 == 1, "17500 K_M k = K_M k/(3/52500)")
    for k in (2, 16, 18, 35, 37, 128):
        ok(b, 3 * F(17500 * k * 10 ** 9) * cB[0] >= 10 ** 9 * k, "Guard M at exact c_B, k=%d" % k)
    CG = {k: 17500 * k * 10 ** 9 for k in (16, 18, 125, 128)}
    ok(b, CG[16] == 28 * 10 ** 13 and CG[125] == 21875 * 10 ** 11 and CG[128] == 224 * 10 ** 13,
       "guard terms")
    # (4) SEP guard: 2 m_1 L <= C 10^-8 L t, m_1 = ceil((ln 8k + t ln 2)/0.0162) <= g(t) + 1;
    # sup_t 2(g(t) + 1)/(1e-8 t) is at t = 3 (decreasing): <= 2.9e10 (k <= 16), 3.72e10 (k <= 128)
    for k in (16, 128):
        g3 = (ln_br(8 * k)[1] + 3 * LN2B[1]) / F(162, 10000)
        sep = 2 * (g3 + 1) / (F(1, 10 ** 8) * 3)
        ok(b, sep <= (F(29, 10) * 10 ** 10 if k == 16 else F(372, 100) * 10 ** 10),
           "SEP guard k=%d %.4g" % (k, float(sep)))
    # lower side at k = 128, t = 3: m_1 = ceil(g(3)) gives C_SEP(128) >= 3.71e10 (tight)
    g3lo = (ln_br(8 * 128)[0] + 3 * LN2B[0]) / F(162, 10000)
    m1 = -((-g3lo.numerator) // g3lo.denominator)
    ok(b, 2 * F(m1) / F(3, 10 ** 8) >= F(371, 100) * 10 ** 10, "C_SEP(128) >= 3.71e10 (m_1 = %d)" % m1)
    # (5) C_LO(k) = max(3e14 a*(k)/4.52, 17500 k K_M, C_SEP, R, 52 + 4 log2 k, R_3b(k)): at
    # K_M = 10^9 the guard dominates for 18 <= k <= 128, the first term for k <= 17.
    # Step 3b's constant (R-LK-3): R_3b(k) = 4(ln 64k + 1 + 2 ln 8k)/ln 2 + 36 (sup over t >= 3).
    def R3b(k):
        lo = 4 * (ln_br(64 * k)[0] + 1 + 2 * ln_br(8 * k)[0]) / LN2B[1] + 36
        hi = 4 * (ln_br(64 * k)[1] + 1 + 2 * ln_br(8 * k)[1]) / LN2B[0] + 36
        return lo, hi
    for k in range(2, 129):
        r3 = R3b(k)
        ok(b, r3[1] <= 174, "R_3b(%d) <= 174" % k)
        ok(b, r3[0] > R_k(k)[0][1] and r3[0] > 80, "R_3b(%d) above R(k) and 52 + 4 log2 k" % k)
    ok(b, F(1377, 10) < R3b(16)[0] and R3b(16)[1] < F(1379, 10), "R_3b(16) = 137.8")
    ok(b, F(1737, 10) < R3b(128)[0] and R3b(128)[1] < F(1739, 10), "R_3b(128) = 173.8")

    def CLO(k, KM=10 ** 9):
        ast = max(F(452, 100), a_cheap(k))
        return max(F(3 * 10 ** 14) * ast / F(452, 100), F(17500 * k * KM), F(372, 100) * 10 ** 10, F(174))
    ok(b, all(CLO(k) == 3 * 10 ** 14 for k in range(2, 18)), "C_LO = 3e14 for k <= 17")
    ok(b, all(CLO(k) == 17500 * k * 10 ** 9 for k in range(18, 129)), "C_LO = 1.75e13 k for 18 <= k <= 128")
    ok(b, F(3 * 10 ** 14) * a_cheap(128) / F(452, 100) <= F(3443, 1000) * 10 ** 14, "cheap term at k=128")
    # (6) step-3b and DP aborts: exp(-0.11 * 1e9 t) is far below delta/(16 k^2)
    for k in (16, 128):
        for t in (3, 10, 100):
            ok(b, F(11, 100) * 10 ** 9 * t >= t * LN2B[1] + ln_br(16 * k * k)[1], "abort k=%d t=%d" % (k, t))
    # (7) one-marginal automatic range L1'(k) = (49/225) C c_B/(a8(k) + 0.004),
    # a8(k) = sup_t (ln(8k/delta) + 1/2)/t = (ln 8k + 1/2)/3 + ln 2
    a8 = lambda k: (ln_br(8 * k)[1] + F(1, 2)) / 3 + LN2B[1]
    ok(b, a8(16) <= F(2478, 1000) and a8(128) <= F(3171, 1000), "a8(16), a8(128)")
    L1_16 = F(49, 225) * F(3 * 10 ** 14) * CB / (F(2478, 1000) + F(4, 1000))
    L1_128 = F(49, 225) * F(17500 * 128 * 10 ** 9) * CB / (F(3171, 1000) + F(4, 1000))
    ok(b, L1_16 >= 5 * 10 ** 8 and L1_128 >= F(29, 10) * 10 ** 9,
       "L1' %.4g (k<=16, C=3e14, c_B=1/52500), %.4g (k<=128)" % (float(L1_16), float(L1_128)))
    # (8) R3 lies above the LO-CP range 2.494e13 once L >= 906: K(L) = least k >= L with
    # k^2 3136^L >= L^2 3307^L (V = 3307/3136), increasing in L
    def Kof(L):
        # exact upper end: (isqrt(floor(L^2 V^L)) + 1)^2 > L^2 V^L (R-LK-6 item 5)
        lo, hi = L, max(L, math.isqrt(L * L * 3307 ** L // 3136 ** L) + 1)
        while lo < hi:
            mid = (lo + hi) // 2
            if mid * mid * 3136 ** L >= L * L * 3307 ** L:
                hi = mid
            else:
                lo = mid + 1
        return lo
    hm = F(2494, 100) * 10 ** 12
    above = [L for L in range(850, 1001) if Kof(L) > hm]
    ok(b, above and above[0] == 906 and above == list(range(906, 1001)), "K(L) > 2.494e13 from L=%s" % above[:1])
    # (9) family count from the table (R-LK-1): one extended R3 branch at any fixed Q7
    ok(b, CLO(35) == F(6125, 10) * 10 ** 12, "C_LO(35) = 6.125e14")
    k_map = len(family(19))
    ok(b, len(set(family(19))) == k_map, "family entries distinct")
    ok(b, k_map == 35 and (k_map <= 128 if not MUTATE else k_map <= 16), "family size %d <= 128" % k_map)
    ok(b, all(len(family(Q7)) == 35 for Q7 in (1, 2, 19, 20, 100, 1021, 10 ** 6)),
       "k = 35 for every fixed Q7")
    k_later = k_map + sum(len(x[1]) for x in LATER_BRANCHES)
    ok(b, k_later == 37 and k_later <= 128, "with TWIN and TWIN0: k = %d <= 128" % k_later)
    # (C_Q) implies (C_{Q+1}), exhaustively on small cases: H7^Q is nondecreasing in Q
    import itertools
    for L in range(6, 30):
        for size in range(0, 5):
            for P in itertools.combinations(range(1, 9), size):
                for Q in range(1, 6):
                    ok(b, (not x7_CQ(P, Q, L)) or x7_CQ(P, Q + 1, L), "(C_Q) => (C_Q+1)")
    # (10) menu thresholds at target delta/(8k) (R-LK-2), worst at t = 3, monotone in k
    CA = (2 * LAM * LAM) ** 5 / 1040
    terms = [(2 * LAM * LAM) ** m / (8 * m * (1 + m * m)) for m in range(1, 200)]
    ok(b, min(terms) == terms[4] == CA and F(15434, 10 ** 6) < CA < F(15435, 10 ** 6), "c_A = 0.015434 at m = 5")
    def G0(k):      # Theorem G floor / C
        X = (3 * LN2B[0] + ln_br(8 * k)[0] + F(1, 2), 3 * LN2B[1] + ln_br(8 * k)[1] + F(1, 2))
        return (LN2B[0] / (4 * F(225, 98) * X[1] + F(1, 2)), LN2B[1] / (4 * F(225, 98) * X[0] + F(1, 2)))
    def QLC(k):     # Corollary A two-point threshold / C
        return (CA * LN2B[0] / (4 * (3 * LN2B[1] + ln_br(8 * k)[1])),
                CA * LN2B[1] / (4 * (3 * LN2B[0] + ln_br(8 * k)[0])))
    def rho(k):     # Lemma TP threshold * C
        return (4 * (3 * LN2B[0] + ln_br(8 * k)[0] + F(1, 1000)) / LN2B[1],
                4 * (3 * LN2B[1] + ln_br(8 * k)[1] + F(1, 1000)) / LN2B[0])
    ok(b, G0(16)[0] >= F(100, 10000) and F(789, 100000) <= G0(128)[0] and G0(128)[1] < F(790, 100000),
       "G0'(16) >= 0.0100 C, G0'(128) = 0.00789 C")
    ok(b, QLC(16)[0] >= F(385, 10 ** 6) and QLC(16)[1] < F(386, 10 ** 6), "Q_LC'(16) = 3.85e-4 C (not 3.86)")
    ok(b, F(296, 10 ** 6) <= QLC(128)[0] and QLC(128)[1] < F(297, 10 ** 6), "Q_LC'(128) = 2.96e-4 C")
    ok(b, rho(16)[1] <= F(4001, 100) and F(5200, 100) < rho(128)[0] and rho(128)[1] <= F(5201, 100),
       "rho_LC' = 40.01/C, 52.01/C")
    ok(b, all(G0(k)[0] >= G0(128)[1] and QLC(k)[0] >= QLC(128)[1] and rho(k)[1] <= rho(128)[0] + F(1, 10 ** 20)
              for k in range(2, 128)), "menu thresholds monotone in k")
    aA = LN2B[1] + ln_br(8 * 128)[1] / 3
    QB = F(3 * 10 ** 14) * CB * CA / (2 * aA)
    ok(b, F(146, 10) * 10 ** 6 <= QB < F(19, 10) * 10 ** 7, "Q_B'(128) >= 1.46e7 at C = 3e14")
    # Corollary CF1: 0.25 (1 - 5.4e-6)^m >= rho'(k)/C for m <= 5.2e6 at C = 3e14 a*(k)/4.52 (in logs)
    x = F(54, 10 ** 7)
    worst = max(rho(k)[1] / (F(3 * 10 ** 14) * max(F(452, 100), a_cheap_lo(k)) / F(452, 100))
                for k in range(2, 129))
    ok(b, ln_br(F(1, 4))[0] + 52 * 10 ** 5 * ln_br(1 - x)[0] >= ln_br(worst)[1],
       "CF1 range m <= 5.2e6 valid for k <= 128")
    # (11) list-size limits at every C (R-LK-4): LO-F budget > 1 from k = 211, LO-P total from 386
    ok(b, all(lof_budget(k) > 1 for k in range(211, 1000)), "LO-F budget > 1 for 211 <= k < 1000")
    lop_total = max(k for k in range(2, 2000) if F(1, 2) + (k - 1) * (F(1, 1024) + F(1, 8 * k)) <= 1)
    ok(b, lop_total == 385, "LO-P total budget <= 1 exactly up to k = %d" % lop_total)
    ok(b, [k for k in range(2, 400) if (k - 1) * (F(1, 1024) + F(1, 8 * k)) >= F(1, 4)][:1] == [130],
       "LO-P split < 1/4 fails from k = 130")
    global M_INFO
    M_INFO = (k_map, k_later, float(lof_budget(128)), kmax, float(a_cheap(128)), float(L1_128),
              float(R3b(128)[0]))
    print("  [M] k_map = %d (%d with TWIN, TWIN0); budget(128) = %.4f (<= 1 up to k = %d); "
          "a_c(128) <= %.4f; C_LO(128) = 2.24e15 at K_M = 1e9; L1'(128) = %.4g; R_3b(128) = %.2f" % M_INFO)


M_INFO = None


# ---------------------------------------------------------------- [L]
def block_L():
    import os
    import re
    b = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "list-completeness-map-506.md")
    cands = [os.path.join(here, "repo", "docs", "research"), here]
    rdir = None
    for c in cands:
        if os.path.isfile(os.path.join(c, "m2-gap-map-506.md")):
            rdir = c
            break
    if rdir is None or not os.path.isfile(note):
        print("  [L] skipped: repository docs/research or the note not found next to the script")
        if MUTATE:
            ok(b, False, "mutation placeholder (skip)")
        return
    text = open(note, encoding="utf-8").read()
    if MUTATE:
        text += " [x](no-such-note-506.md)"
    links = re.findall(r"\]\(([^)#\s]+)\)", text)
    own = {"list-completeness-map-506.md", "verify_506_list_completeness_map.py",
           "list-completeness-map-506-review.md", "verify_506_list_completeness_map_audit.py"}
    n = 0
    for target in links:
        if "://" in target:
            continue
        n += 1
        ok(b, target in own or os.path.isfile(os.path.join(rdir, target)), "link %s" % target)
    ok(b, n >= 60, "link count %d" % n)
    print("  [L] %d relative links resolved in %s" % (n, os.path.relpath(rdir, here)))


def main():
    for name, fn in [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
                     ("E", block_E), ("F", block_F), ("G", block_G), ("H", block_H),
                     ("I", block_I), ("J", block_J), ("K", block_K), ("L", block_L),
                     ("M", block_M)]:
        fn()
    if MUTATE:
        blocks = "ABCDEFGHIJKLM"
        caught = [x for x in blocks if x in failures]
        print("mutations caught in blocks: %s (%d/%d)" % ("".join(caught), len(caught), len(blocks)))
        if len(caught) == len(blocks):
            print("FAIL (as intended under --mutate): every block detects its mutation")
        else:
            print("ERROR: some mutation not detected: %s" % [x for x in blocks if x not in failures])
        sys.exit(1)
    if failures:
        for k, v in sorted(failures.items()):
            print("FAIL [%s] %d: %s" % (k, len(v), v[:3]))
        sys.exit(1)
    print("OK: %d checks passed (blocks A-M; tau_W(400)=131, tau_W(1000)=200, "
          "crossover for all L>=303, c_WS=6e6, R(16)=%.4f<=71.8, max_{k<=128} R(k)=%.4f<=89.8, "
          "k_map=%d (%d with TWIN, TWIN0), LO-F budget(128)=%.4f)" % (checks, SUP_R16, SUP_RMAX, M_INFO[0],
                                                              M_INFO[1], M_INFO[2]))


if __name__ == "__main__":
    main()
