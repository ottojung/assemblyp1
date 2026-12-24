#!/usr/bin/env python3
"""Verifier for long-genome-separated-proposer-506.md (#506, epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints "OK: ..." and exits 0
on success; prints the failing blocks and exits 1 otherwise.  `--mutate`
perturbs one claimed constant or decision in every block, so every block must
fail (exit 1).

Blocks:
  [A] scale parameters LWSEP: exact definitions, minimality of Delta_j,
      monotonicity in j, the cross margin, the logarithm inequalities.
  [B] error budget: beta_j, the vote bounds, total <= 2^-u.
  [C] read constant c_LW (exhaustive to L = 2*10^5, then envelope).
  [D] Bernstein / Hoeffding / Chernoff bounds against exact tails.
  [E] combinatorics by brute force: membership facts, successor closure,
      averaging identity, step-one continuity, the gray-band lemma.
  [F] pipeline simulation of LWSEP at the theorem's own thresholds
      theta_j, tau_j (reduced coverage), including the scale-1 refusal.
  [G] explicit members outside every merged row (exact dmin).
  [H] regime numbers: table, least L, emptiness, tier comparison, K(L).
  [L] relative links of the note resolve in docs/research/.
"""
import sys, os, re, math, random, itertools, operator
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
FAILS = []
CHECKS = [0]


def chk(block, cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        FAILS.append((block, msg))


# ---------------------------------------------------------------- channel
P0 = Fr(29, 300)
Q1 = Fr(871, 900)
LAM = Fr(14, 15)
S2N, S2D = 7859, 90000          # sigma2 = p0 (1 - p0)
SIG2 = Fr(S2N, S2D)
LN2_UP = Fr(6932, 10000)        # ln 2 < 0.6932
C_B_INV = 52500                 # c_B >= 1/52500 (X5(2))


def ok_delta(D, ell, L):
    # D^2 >= 2 ell (sigma2 L + D/3), exact integers
    return 3 * S2D * D * D >= 2 * ell * (3 * S2N * L + S2D * D)


def delta_of(ell, L):
    hi = 2 * ell + L               # always satisfies the condition (block A)
    lo = 1
    while lo < hi:
        mid = (lo + hi) // 2
        if ok_delta(mid, ell, L):
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_div(a, b):
    return -(-a // b)


_cache = {}


def scale(L, j):
    """LWSEP parameters at scale j."""
    key = (L, j)
    if key in _cache:
        return _cache[key]
    H = (1 << j) * L
    X = (1 << 11) * j * (j + 1) * H * L
    m = 6 * X.bit_length()
    M = H * m
    Z = (1 << 9) * j * (j + 1) * M * M
    ell = ceil_div(7 * Z.bit_length(), 10)
    D = delta_of(ell, L)
    tau = ceil_div(450 * D, 196)
    s = ceil_div(m, 2)
    r = dict(H=H, X=X, m=m, M=M, Z=Z, ell=ell, D=D, tau=tau, s=s)
    _cache[key] = r
    return r


def jstar(L, h):
    j = 1
    while (1 << j) * L < h:
        j += 1
    return j


def tau_LW(L, h):
    return scale(L, jstar(L, h))["tau"]


def tier_num(L):
    """H_gamma3 threshold as an exact fraction: dmin >= tier."""
    if L < 1000:
        return Fr(8 * L, 25) - 1
    if L < 4000:
        return Fr(29 * L, 100) - 1
    return Fr(13 * L, 50) - 1


def K_of(L):
    """K = min{k >= L : k^2 3136^L >= L^2 3307^L}."""
    a = L * L * 3307 ** L
    b = 3136 ** L
    k = max(L, math.isqrt(a // b))
    while k * k * b < a:
        k += 1
    while k > L and (k - 1) * (k - 1) * b >= a:
        k -= 1
    return k


# --------------------------------------------------------------- block A
def block_A():
    B = "A"
    # ln 2 < 0.6932 : ln 2 = sum_{k>=1} 1/(k 2^k); partial sum + tail bound
    s = sum(Fr(1, k * 2 ** k) for k in range(1, 60))
    tail = Fr(1, 60 * 2 ** 59)       # sum_{k>=60} 1/(k 2^k) <= 2/(60 2^60)
    chk(B, s + tail < LN2_UP, "ln2 bound")
    # m_j and ell_j inequalities are symbolic in bitlen:
    #  0.2025 m >= ln X  <= 0.2025*6 = 1.215 >= 0.6932 ;  m/8 >= ln X <= 0.75 >= 0.6932
    #  ell >= ln Z  <= 0.7 >= 0.6932
    chk(B, Fr(2025, 10000) * 6 >= LN2_UP, "E3 m")
    chk(B, Fr(6, 8) >= LN2_UP, "E2 m")
    chk(B, Fr(7, 10) >= LN2_UP, "E1 ell")
    # E2's X_j dominates 2^10 j(j+1) H_j  (X = 2^11 j(j+1) H L, L >= 1)
    Ls = [2, 3, 5, 17, 100, 400, 401, 1000, 2000, 4000, 10 ** 4, 10 ** 6]
    for L in Ls:
        prev = None
        for j in range(1, 120 if L <= 10 ** 4 else 40):
            p = scale(L, j)
            D, ell = p["D"], p["ell"]
            chk(B, ok_delta(D, ell, L) and (D == 1 or not ok_delta(D - 1, ell, L)),
                "Delta minimal L=%d j=%d" % (L, j))
            chk(B, ok_delta(2 * ell + L, ell, L), "Delta upper")
            # cross margin lambda^2 tau >= 2 Delta
            chk(B, Fr(196, 225) * p["tau"] >= 2 * D, "cross margin")
            # sizes
            chk(B, p["X"] >= (1 << 10) * j * (j + 1) * p["H"] * 2, "X dominance")
            chk(B, p["s"] * 2 >= p["m"], "size floor")
            if prev is not None:
                chk(B, p["m"] >= prev["m"] and p["ell"] >= prev["ell"]
                    and p["D"] >= prev["D"] and p["tau"] >= prev["tau"],
                    "monotone in j")
                chk(B, p["M"] * p["H"] >= 4 * prev["M"] * prev["H"], "ratio 4")
            prev = p
    # the WS comparison: tau_1(L) >= tau_W(L) (informational, both directions recorded)
    # tau_W table of the map: 131,200,389,623,6615 at 400,1000,4000,1e4,1e6
    tw = {400: 131, 1000: 200, 4000: 389, 10 ** 4: 623, 10 ** 6: 6615}
    for L, t in tw.items():
        chk(B, scale(L, 1)["tau"] >= t and tau_W(L) == t, "tau_1 >= tau_W")
    for L in range(2, 20001):
        chk(B, scale(L, 1)["ell"] >= ell_W(L), "ell_1 >= ell_W L=%d" % L)
    claimed = {(400, 1): 138, (400, 2): 145, (1000, 1): 207, (1000, 2): 216,
               (1000, 3): 223, (2000, 2): 297, (4000, 2): 418, (10 ** 4, 2): 657,
               (10 ** 6, 2): 6959, (1000, 10): 265, (1000, 20): 306}
    if MUT:
        claimed[(1000, 2)] = 215
    for (L, j), t in claimed.items():
        chk(B, scale(L, j)["tau"] == t, "tau table L=%d j=%d" % (L, j))


def ell_W(L):
    m1 = 7 * (384 * L * L).bit_length()
    M = 2 * L * m1
    return ceil_div(7 * (192 * M * M).bit_length(), 10)


def tau_W(L):
    return ceil_div(450 * delta_of(ell_W(L), L), 196)


# --------------------------------------------------------------- block B
def block_B():
    B = "B"
    # beta_j = 2^-10/(j(j+1)); sum_j 1/(j(j+1)) = 1 (telescoping, checked to 10^4)
    tot = sum(Fr(1, j * (j + 1)) for j in range(1, 2001))
    chk(B, tot == 1 - Fr(1, 2001), "telescoping")
    for u in range(3, 401):
        g = ceil_div(u, 2)
        chk(B, g >= 2, "g>=2")
        # wrong-acceptance total <= 2^g (2^-9)^(g/2) * sum (j(j+1))^{-g/2} <= 2^{-3.5 g}
        # need 2^{-3.5g} <= 2^{-u-1}  <=> 7g >= 2u + 2
        cond1 = 7 * g >= 2 * u + 2
        # failure at j*: 2^g (3 * 2^-11)^{g/2} <= 2^{-u-1} <=> 3^g <= 2^{9g - 2u - 2}
        e = 9 * g - 2 * u - 2
        cond2 = e >= 0 and 3 ** g <= 2 ** e
        if MUT and u == 7:
            cond2 = cond2 and (3 ** g <= 2 ** (e - 40))
        chk(B, cond1 and cond2, "total budget u=%d" % u)
        chk(B, 3 * g <= 2 * u or u < 3, "ceil(u/2) <= 2u/3")
    # the subset bound P(#bad >= g/2) <= 2^g p^{g/2}, exact for small g and p
    for g in range(2, 30):
        for p in (Fr(1, 512), Fr(3, 2048), Fr(1, 64), Fr(1, 5)):
            k0 = ceil_div(g, 2)
            exact = sum(math.comb(g, k) * p ** k * (1 - p) ** (g - k) for k in range(k0, g + 1))
            # compare exact^2 <= 4^g p^g  (avoids the square root)
            chk(B, exact * exact <= Fr(4) ** g * p ** g, "subset bound g=%d" % g)
    # per-block budgets: wrong <= 2 beta, fail <= 3 beta <= 3*2^-11
    chk(B, 3 * Fr(1, 2 ** 10 * 2) <= Fr(3, 2 ** 11), "beta_1")


# --------------------------------------------------------------- block C
def block_C():
    B = "C"
    claim_all = 1600000
    claim_400 = 65000
    if MUT:
        claim_all = 1500000
    worst = (Fr(0), None)
    worst400 = (Fr(0), None)
    for L in range(2, 200001):
        for j in (1, 2, 3, 4):
            p = scale_m(L, j)
            H, m = p
            hmin = L + 1 if j == 1 else (1 << (j - 1)) * L + 1
            num = 35000 * m * H * H * L
            den = hmin ** 4
            chk_fast = num <= claim_all * den
            if not chk_fast:
                chk(B, False, "c_LW L=%d j=%d" % (L, j))
            if L >= 400 and num > claim_400 * den:
                chk(B, False, "c_LW400 L=%d j=%d" % (L, j))
            if L <= 3000:
                f = Fr(num, den)
                if f > worst[0]:
                    worst = (f, (L, j))
                if L >= 400 and f > worst400[0]:
                    worst400 = (f, (L, j))
    CHECKS[0] += 4 * 199999
    chk(B, worst[1] == (4, 1), "worst at L=4, j=1")
    chk(B, 1548000 < worst[0] < 1549000, "worst value")
    chk(B, 64400 < worst400[0] < 64500 and worst400[1] == (400, 1), "worst >= 400")
    # envelope for L > 2*10^5: j=1: F <= 140000*6*(14 + 2 log2 L)/L, decreasing,
    # value at 2e5 below 300; j >= 2: F <= 560000*6*(14 + j + 2 log2(j+1) + 2 log2 L)/(4^j L)
    L = 200000
    lg = math.log2(L)
    chk(B, 840000 * (14 + 2 * lg) / L < 300, "envelope j=1")
    for j in range(2, 200):
        chk(B, 3360000 * (14 + j + 2 * math.log2(j + 1) + 2 * lg) / (4 ** j * L) < 300,
            "envelope j>=2")
    # j >= 5 below the exhaustive j-range, for 2 <= L <= 2e5 (crude envelope)
    for L in (2, 3, 4, 10, 100, 400, 1000, 10 ** 5, 2 * 10 ** 5):
        for j in range(5, 200):
            H, m = scale_m(L, j)
            hmin = (1 << (j - 1)) * L + 1
            chk(B, 35000 * m * H * H * L <= claim_all * hmin ** 4, "j>=5")


def scale_m(L, j):
    H = (1 << j) * L
    X = (1 << 11) * j * (j + 1) * H * L
    return H, 6 * X.bit_length()


# --------------------------------------------------------------- block D
def binom_upper_tail_gt(n, num, den, t):
    """P(Bin(n, num/den) > t) exactly."""
    tot = 0
    k0 = math.floor(t) + 1
    for k in range(max(k0, 0), n + 1):
        tot += math.comb(n, k) * num ** k * (den - num) ** (n - k)
    return Fr(tot, den ** n)


def cross_lower_tail_le(L, d, t):
    """P(Bin(L-d, p0) + Bin(d, q1) <= t) exactly."""
    a = [math.comb(L - d, k) * 29 ** k * 271 ** (L - d - k) for k in range(L - d + 1)]
    b = [math.comb(d, k) * 871 ** k * 29 ** (d - k) for k in range(d + 1)]
    den = 300 ** (L - d) * 900 ** d
    tmax = math.floor(t)
    tot = 0
    for i, ai in enumerate(a):
        if i > tmax:
            break
        lim = min(d, tmax - i)
        tot += ai * sum(b[: lim + 1])
    return Fr(tot, den)


def block_D():
    B = "D"
    for L in (60, 120, 200):
        for j in (1, 2):
            p = scale(L, j)
            D, ell = p["D"], p["ell"]
            theta = P0 * L + D
            same = binom_upper_tail_gt(L, 29, 300, theta)
            bound = math.exp(-ell)
            if MUT and L == 120:
                bound = bound * 1e-30
            chk(B, float(same) <= bound, "same tail L=%d j=%d" % (L, j))
            d = p["tau"]
            if d <= L:
                cross = cross_lower_tail_le(L, d, theta)
                chk(B, float(cross) <= bound, "cross tail")
            # Bernstein expression itself <= e^-ell
            chk(B, D * D >= 2 * ell * (SIG2 * L + Fr(D, 3)), "bernstein")
    # q1(1-q1) <= sigma2, q1 - p0 = lambda^2, p0 = 2(19/20)(1/20) + ... exact identity
    chk(B, Q1 * (1 - Q1) <= SIG2 and Q1 - P0 == LAM ** 2, "channel")
    chk(B, P0 == 1 - (Fr(19, 20) ** 2 + 3 * Fr(1, 60) ** 2), "p0")
    chk(B, Q1 == 1 - (2 * Fr(19, 20) * Fr(1, 60) + 2 * Fr(1, 60) ** 2), "q1")
    # plurality: P(Bin(J, 19/20) <= J/2) <= exp(-0.405 J)
    for J in range(1, 160):
        tot = sum(math.comb(J, k) * 19 ** k for k in range(0, J // 2 + 1))
        val = Fr(tot, 20 ** J)
        chk(B, float(val) <= math.exp(-0.405 * J) * (1 + 1e-12), "hoeffding J=%d" % J)
    # multiplicative Chernoff lower tail: P(Bin(M,1/h) < mu/2) <= exp(-mu/8)
    for (M, h) in ((200, 20), (400, 50), (600, 30), (1000, 100)):
        mu = Fr(M, h)
        tot = sum(math.comb(M, k) * (h - 1) ** (M - k) for k in range(0, M + 1) if k < mu / 2)
        chk(B, float(Fr(tot, h ** M)) <= math.exp(-float(mu) / 8), "chernoff")


# --------------------------------------------------------------- block E
def windows(S, L):
    h = len(S)
    T = S + S[:L]
    return [tuple(T[x:x + L]) for x in range(h)]


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def dmin_small(S, L):
    W = windows(S, L)
    h = len(S)
    return min(ham(W[x], W[y]) for x in range(h) for y in range(h) if x != y)


def primitive(S):
    h = len(S)
    return all(S != S[p:] + S[:p] for p in range(1, h))


def block_E():
    B = "E"
    cnt = 0
    for alph, hmax in ((2, 9), (3, 7), (4, 6)):
        for h in range(3, hmax + 1):
            for S in itertools.product(range(alph), repeat=h):
                S = list(S)
                for L in range(2, h):
                    if dmin_small(S, L) < 2:
                        continue
                    cnt += 1
                    W1 = windows(S, L - 1)
                    chk(B, len(set(W1)) == h, "distinct (L-1)-windows")
                    chk(B, primitive(S), "primitive")
                    # successor closure: a subset P of windows in which every word
                    # has a successor among P (by (L-1)-overlap) is all of Z_h.
                    W = windows(S, L)
                    if h > 7:
                        continue
                    for mask in range(1, 1 << h):
                        P = [x for x in range(h) if mask >> x & 1]
                        words = [W[x] for x in P]
                        allsucc = all(any(w2[:-1] == w[1:] for w2 in words) for w in words)
                        if allsucc:
                            chk(B, len(P) == (h - 1 if MUT else h), "closure")
    chk(B, cnt > 0, "count")
    rng = random.Random(5061)
    for _ in range(200):
        h = rng.randrange(5, 40)
        L = rng.randrange(2, h)
        S = [rng.randrange(4) for _ in range(h)]
        W = windows(S, L)
        tot = sum(ham(W[x], W[y]) for x in range(h) for y in range(h) if x != y)
        c = [S.count(a) for a in range(4)]
        chk(B, tot == L * (h * h - sum(v * v for v in c)), "averaging")
        chk(B, 4 * (h - 1) * dmin_small(S, L) <= 3 * L * h, "dmin <= 3Lh/(4(h-1))")
        for s in range(1, h):
            prof = [ham(W[x], W[(x + s) % h]) for x in range(h)]
            chk(B, all(abs(prof[(x + 1) % h] - prof[x]) <= 1 for x in range(h)), "Lemma C")
            lo, hi = min(prof), max(prof)
            chk(B, set(range(lo, hi + 1)) <= set(prof), "gray band (IVT)")


# --------------------------------------------------------------- block F
CODE = {0: (0, 0), 1: (0, 1), 2: (1, 0), 3: (1, 1)}


def planes(word):
    a = b = 0
    for i, c in enumerate(word):
        x, y = CODE[c]
        a |= x << i
        b |= y << i
    return a, b


def hamp(p, q):
    return ((p[0] ^ q[0]) | (p[1] ^ q[1])).bit_count()


def noisy_read(rng, S, L):
    h = len(S)
    x = rng.randrange(h)
    out = []
    for i in range(L):
        c = S[(x + i) % h]
        r = rng.random()
        if r < 0.95:
            out.append(c)
        else:
            out.append(rng.choice([d for d in range(4) if d != c]))
    return out


def canon(word):
    h = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(h))


def block_run(reads, L, H, theta_num, theta_den, sfloor, why=None):
    """One LWSEP block: leader pass, size check, plurality, assembly.
    If why is a list, the reason for a refusal is appended to it."""
    def refuse(reason):
        if why is not None:
            why.append(reason)
        return None
    seeds = []          # (planes, index)
    members = []
    for R in reads:
        pr = planes(R)
        best = None
        for k, (sp, _) in enumerate(seeds):
            dd = hamp(pr, sp)
            if theta_den * dd <= theta_num and (best is None or dd < best[0]):
                best = (dd, k)
        if best is None:
            if len(seeds) >= H:
                return refuse("cap")
            seeds.append((pr, len(seeds)))
            members.append([R])
        else:
            members[best[1]].append(R)
    if any(len(g) < sfloor for g in members):
        return refuse("size")
    words = []
    for g in members:
        w = []
        for i in range(L):
            cnt = [0, 0, 0, 0]
            for R in g:
                cnt[R[i]] += 1
            w.append(max(range(4), key=lambda a: (cnt[a], -a)))
        words.append(tuple(w))
    r = len(words)
    if r <= L or len(set(words)) < r:
        return refuse("count")
    pref = {}
    for k, w in enumerate(words):
        pref.setdefault(w[:-1], []).append(k)
    succ = []
    for w in words:
        c = pref.get(w[1:], [])
        if len(c) != 1:
            return refuse("chain")
        succ.append(c[0])
    seen, k, out = set(), 0, []
    while k not in seen:
        seen.add(k)
        out.append(words[k][0])
        k = succ[k]
    if len(seen) != r or k != 0:
        return refuse("cycle")
    return canon(out)


def lwsep_sim(rng, S, L, cov, jmax, g=1):
    """Run the scale loop with the theorem's theta_j, cap H_j, reduced block
    size M'_j = H_j * cov and size floor ceil(cov/2)."""
    trace = []
    for j in range(1, jmax + 1):
        p = scale(L, j)
        H = p["H"]
        Mj = H * cov
        theta_num = 29 * L + 300 * p["D"]     # 300 Ham <= 29 L + 300 Delta
        outs = []
        for _ in range(g):
            reads = [noisy_read(rng, S, L) for _ in range(Mj)]
            outs.append(block_run(reads, L, H, theta_num, 300, ceil_div(cov, 2)))
        best = None
        for v in set(outs):
            if v is not None and 2 * outs.count(v) > g:
                best = v
        trace.append(best)
        if best is not None:
            return best, trace
    return None, trace


def block_F():
    B = "F"
    L = 200
    for seed in (506, 507):
        rng = random.Random(seed)
        S = [rng.randrange(4) for _ in range(2 * L + 1)]     # h = 401 > H_1 = 400
        dm = dmin_small_fast(S, L)
        chk(B, dm >= scale(L, 2)["tau"], "member at L=200 (dmin=%d)" % dm)
        out, trace = lwsep_sim(rng, S, L, cov=10, jmax=3)
        chk(B, trace[0] is None, "scale 1 refuses (h > H_1)")
        target = canon(S)
        if MUT:
            target = canon(S[1:] + [S[0] ^ 1])
        chk(B, out == target and len(trace) == 2, "scale 2 outputs canon(S)")
    # a non-member (near square, 3 defects, dmin = 2): refused at scales 1-2
    rng = random.Random(1)
    U = [rng.randrange(4) for _ in range(201)]
    U2 = list(U)
    for i in rng.sample(range(201), 3):
        U2[i] = (U2[i] + 1) % 4
    out, trace = lwsep_sim(rng, U + U2, L, cov=10, jmax=2)
    chk(B, out is None and trace == [None, None], "non-member refused")
    # a truth with h <= H_1 is accepted at scale 1
    rng = random.Random(508)
    S = [rng.randrange(4) for _ in range(300)]
    out, trace = lwsep_sim(rng, S, L, cov=10, jmax=2)
    chk(B, out == canon(S) and len(trace) == 1, "h=300 at scale 1")
    # refusal below the true length through the chain test and the size check:
    # one block at scale 1 (theta_1, cap H_1 = 400) on a member with h = 401,
    # reads only from the arc of windows 0..399 (window 400 absent)
    rng = random.Random(509)
    S = [rng.randrange(4) for _ in range(2 * L + 1)]
    h = len(S)
    chk(B, dmin_small_fast(S, L) >= scale(L, 2)["tau"], "refusal test word is a member")
    p1 = scale(L, 1)
    th = 29 * L + 300 * p1["D"]

    def read_from(x):
        out = []
        for i in range(L):
            c = S[(x + i) % h]
            out.append(c if rng.random() < 0.95 else rng.choice([d for d in range(4) if d != c]))
        return out
    arc = [x for x in range(400) for _ in range(6)]
    rng.shuffle(arc)
    why = []
    res = block_run([read_from(x) for x in arc], L, p1["H"], th, 300, 3, why)
    exp = "chain" if not MUT else "cap"
    chk(B, res is None and why == [exp], "arc of 400 windows refused by the chain test (%s)" % why)
    thin = [x for x in arc if x != 123] + [123]
    why = []
    res = block_run([read_from(x) for x in thin], L, p1["H"], th, 300, 3, why)
    chk(B, res is None and why == ["size"], "a window read once is refused by the size check (%s)" % why)


def dmin_small_fast(S, L):
    return dmin_fast(S, L)


# --------------------------------------------------------------- block G
TR = bytes([0] + [1] * 255)


def dprofile(S, L, s):
    h = len(S)
    A = bytes(S)
    Bb = bytes(S[s:] + S[:s])
    x = (int.from_bytes(A, "big") ^ int.from_bytes(Bb, "big")).to_bytes(h, "big").translate(TR)
    x = x + x[:L]
    P = list(itertools.accumulate(x, initial=0))
    return list(map(operator.sub, P[L:L + h], P[:h]))


def dmin_fast(S, L):
    h = len(S)
    return min(min(dprofile(S, L, s)) for s in range(1, h))


def mutate_word(rng, V, r):
    V = list(V)
    for i in range(len(V)):
        if rng.random() < r:
            V[i] = rng.choice([c for c in range(4) if c != V[i]])
    return V


def near_square_word(h, r, seed):
    rng = random.Random(seed)
    V = [rng.randrange(4) for _ in range(h // 2)]
    return V + mutate_word(rng, V, r)


def planted_word(h, ell, pos, r, seed):
    rng = random.Random(seed)
    R = [rng.randrange(4) for _ in range(h)]
    R[pos:pos + ell] = mutate_word(rng, R[0:ell], r)
    return R


def block_G():
    B = "G"
    L = 1000
    K = K_of(L)
    wits = [("near square", near_square_word(2500, 0.27, 506), 246),
            ("planted repeat", planted_word(5000, 1500, 2500, 0.27, 506), 245)]
    for name, S, claimed in wits:
        h = len(S)
        dm = dmin_fast(S, L)
        if MUT:
            claimed += 1
        chk(B, dm == claimed, "%s dmin=%d" % (name, dm))
        chk(B, h >= 2 * L and h < K, "h range")
        chk(B, dm >= tau_LW(L, h), "in H_LW")
        chk(B, dm < tier_num(L) and dm < Fr(2 * L, 5) - 1, "outside H_gamma3, W_band")
        c = [S.count(a) for a in range(4)]
        chk(B, sorted(c)[-2] > 1, "not a^{h-1}c")
        chk(B, dm >= 2, "membership via dmin >= 2")
    S = wits[1][1]
    prof = dprofile(S, L, 2500)
    lo, hi = min(prof), max(prof)
    chk(B, lo == 245 and hi >= 700 and set(range(lo, hi + 1)) <= set(prof),
        "planted repeat: no gap on s = 2500")


# --------------------------------------------------------------- block H
def block_H():
    B = "H"
    # least L >= 400 with tau_2(L) < 8L/25 - 1
    least = None
    for L in range(400, 1001):
        if scale(L, 2)["tau"] < tier_num(L):
            least = L
            break
    exp = 494
    if MUT:
        exp = 493
    chk(B, least == exp, "least L for new members at h > 2L: %s" % least)
    least1 = None
    for L in range(400, 1001):
        if scale(L, 1)["tau"] < tier_num(L):
            least1 = L
            break
    chk(B, least1 == 451, "least L for new members at h = 2L: %s" % least1)
    # the window [tau_j, tier) is not monotone in L: empty set for 400 <= L <= 4000
    empty1 = [L for L in range(400, 4001) if not scale(L, 1)["tau"] < tier_num(L)]
    empty2 = [L for L in range(400, 4001) if not scale(L, 2)["tau"] < tier_num(L)]
    chk(B, empty1 == list(range(400, 451)) + list(range(452, 457)), "scale-1 window empty exactly at 400..450, 452..456")
    chk(B, empty2 == list(range(400, 494)) + list(range(497, 501)), "scale-2 window empty exactly at 400..493, 497..500")
    chk(B, [t for t in range(scale(451, 1)["tau"], 1000) if t < tier_num(451)] == [143]
        and [t for t in range(scale(494, 2)["tau"], 1000) if t < tier_num(494)] == [157],
        "single integers 143 (L=451) and 157 (L=494)")
    # no new member at h > 2L for L < 494: tau_j >= tau_2 >= tier
    for L in range(400, 494):
        chk(B, scale(L, 2)["tau"] >= tier_num(L), "L<494")
    # j*(K) and jmax(tau < tier) table
    table = {1000: (39, 382, 15), 2000: (77, 659, 55), 4000: (154, 1210, 112),
             10 ** 4: (383, 2827, 327)}
    for L, (jk, tk, jm) in table.items():
        K = K_of(L)
        j = jstar(L, K)
        chk(B, j == jk and scale(L, j)["tau"] == tk, "K row L=%d" % L)
        last = 0
        jj = 1
        while scale(L, jj)["tau"] < tier_num(L):
            last = jj
            jj += 1
        chk(B, last == jm, "jmax L=%d (%d)" % (L, last))
    # emptiness: first j with tau_j > 3 L hmin/(4 (hmin - 1)), hmin = 2^{j-1} L + 1
    first = {400: 49, 1000: 162}
    for L, fj in first.items():
        j = 1
        while True:
            hmin = L + 1 if j == 1 else (1 << (j - 1)) * L + 1
            if 4 * (hmin - 1) * scale(L, j)["tau"] > 3 * L * hmin:
                break
            j += 1
        chk(B, j == fj, "emptiness L=%d j=%d" % (L, j))
    # asymptotic ratio of the Bernstein threshold at the top of R2 (numerical)
    lnV = math.log(3307 / 3136)
    ell = (7 / 10) * (lnV * 1.0) / math.log(2) * 1.0  # per unit L: 0.7 * log2(Z)/L ~ 0.7*L*log2 V / L
    ell = 0.7 * math.log2(3307 / 3136)          # ell/L as L -> infinity
    s2 = 7859 / 90000
    x = (2 * ell / 3 + math.sqrt((2 * ell / 3) ** 2 + 8 * ell * s2)) / 2
    lim = 450 / 196 * x
    chk(B, 0.266 < lim < 0.268, "limit tau(K)/L ~ 0.267 (%.4f)" % lim)
    chk(B, scale(20000, jstar(20000, K_of(20000)))["tau"] > tier_num(20000), "L=2e4 top")


# --------------------------------------------------------------- block L
def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    cands = [os.path.join(here, "repo", "docs", "research"), here]
    research = None
    for c in cands:
        if os.path.isfile(os.path.join(c, "list-completeness-map-506.md")):
            research = c
            break
    note = None
    for c in (here, research):
        if c and os.path.isfile(os.path.join(c, "long-genome-separated-proposer-506.md")):
            note = os.path.join(c, "long-genome-separated-proposer-506.md")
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
        target = os.path.join(research, l)
        if os.path.basename(l) == os.path.basename(__file__) or \
                os.path.basename(l) == "long-genome-separated-proposer-506.md":
            target = os.path.join(here if os.path.isfile(os.path.join(here, l)) else research, l)
        chk(B, os.path.isfile(target), "link %s" % l)
    LINKS[0] = len(links)


LINKS = [0]


def main():
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
              ("E", block_E), ("F", block_F), ("G", block_G), ("H", block_H),
              ("L", block_L)]
    failed_blocks = set()
    for name, fn in blocks:
        before = len(FAILS)
        try:
            fn()
        except Exception as e:  # a crash is a failure of that block
            FAILS.append((name, "exception %r" % (e,)))
        if len(FAILS) > before:
            failed_blocks.add(name)
    if FAILS:
        print("FAIL: %d checks failed in blocks %s (%d/%d blocks)" % (
            len(FAILS), ",".join(sorted(failed_blocks)), len(failed_blocks), len(blocks)))
        for b, m in FAILS[:20]:
            print("  [%s] %s" % (b, m))
        sys.exit(1)
    print("OK: %d checks passed (blocks A-H, L; tau_LW(1000, 2500) = %d, "
          "c_LW <= 1.6e6 (6.5e4 at L >= 400), %d links)" % (
              CHECKS[0], tau_LW(1000, 2500), LINKS[0]))


if __name__ == "__main__":
    main()
