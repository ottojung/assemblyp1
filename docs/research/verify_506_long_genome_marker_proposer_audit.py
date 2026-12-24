#!/usr/bin/env python3
"""Independent audit checker for long-genome-marker-proposer-506.md (LMARK, Theorem LM; #506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_long_genome_marker_proposer_audit.py [--mutate]

Written from the note's text, without the note's verifier's code.  Prints
"OK: N checks passed" and exits 0 when every check passes.  With --mutate,
one false claim is injected in every block; every block must then fail,
the script prints "MUTATION: b/b blocks caught" and exits 1 (exit 2 if some
block missed its mutation).  It never prints OK under --mutate.

Blocks
  [A] channel: the inverse M of K solved from scratch; second moments; Lemma S by
      full noise enumeration for arbitrary (non-contiguous) column sets.
  [B] constants: 7.6252 > 11 ln 2; the four events 2^-11 each; vote bound and exact
      binomial tails; decision margins as inequalities in 1/h and 1/H.
  [C] read constant: exact Need(L, j) for 400 <= L <= 20000, j <= 3 (covers all H < 6400);
      an own majorant for H >= 6400 (k = 39..400 exactly), an own crude tail bound
      for k > 400; JL <= 4H, (J+1)(k+2L) <= 11.25 H, L(J+1) <= 4.5 H by exhaustion
      on a range and by the proof's inequalities.
  [D] combinatorics: Lemma KR1 (binary h <= 10, ternary h <= 7), Lemma TL (binary
      h <= 12, ternary h <= 8), with an own (KR) test (suffix-order LCP + interval cover).
  [E] own exact-oracle LMARK: adversarial worst-case and random perturbations inside
      the proved tolerances, H / H_0 in {1, 4, 64}; Lemma TS, relay cap, hi bound,
      work counters; non-members terminate within the loop bounds.
  [F] explicit words M1-M4, E4, O1, O2 at L = 1000: (W1), (KR), close pairs,
      tau_LW (from the LWSEP formulas), tier, K, gray profiles, markerless runs.
  [G] C_20 at L = 400 (built in full) and C_8, C_10: Proposition R3M.
  [H] tables and numbers of §4.1, §4.2, §5.1 and Proposition CT.
  [I] small real-noise run (numerical, reduced samples).

Merge change (recorded in the note's Audit section): finding R-LM-1 is
applied in the note, so W_blk's reappearance term is (k+1)(H+3L).  The
parameter function par, the own majorant ((k+1)(H+3L) <= (k+1) 5H/2) and
the R-LM-1 check of [C] (which now compares the repaired maximum with the
note's original term) follow the repaired text; [E] also checks the
reappearance work against (k+1)(H+3L).  The other blocks check mathematics
that the repairs leave unchanged.
"""
import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LET = b"ACGT"
P_KEEP = Fr(19, 20)
P_SUB = Fr(1, 60)


def ceil_fr(x):
    return -((-x.numerator) // x.denominator)


def cdiv(a, b):
    return -(-a // b)


# --------------------------------------------------------------------------- block A
def block_A():
    B = "A"
    # solve K M = I for the symmetric form M = alpha on the diagonal, beta off it
    # rows: alpha * 19/20 + 3 * beta * 1/60 = 1 ; alpha * 1/60 + beta * (19/20 + 2/60) = 0
    a11, a12, a21, a22 = P_KEEP, 3 * P_SUB, P_SUB, P_KEEP + 2 * P_SUB
    det = a11 * a22 - a12 * a21
    alpha = a22 / det
    beta = -a21 / det
    ok(B, alpha == Fr(59, 56) and beta == Fr(-1, 56), "inverse channel 59/56, -1/56")

    def Kp(y, a):
        return P_KEEP if y == a else P_SUB

    def Mi(w, y):
        return alpha if w == y else beta
    for a in LET:
        for w in LET:
            ok(B, sum(Kp(y, a) * Mi(w, y) for y in LET) == (1 if a == w else 0), "KM = I")
    rho = sum(Kp(y, 65) * Mi(65, y) ** 2 for y in LET)
    other = sum(Kp(y, 65) * Mi(67, y) ** 2 for y in LET)
    ok(B, rho == Fr(3307, 3136) and other == Fr(59, 3136), "second moments")
    ok(B, Fr(59, 56) < rho, "R < rho")
    rng = random.Random(9061)
    for _ in range(60):
        h = rng.randrange(3, 8)
        S = bytes(rng.choice(LET) for _ in range(h))
        r = rng.randrange(1, 4)
        cols = sorted(rng.sample(range(0, 6), r))     # arbitrary column sets
        pat = bytes(rng.choice(LET) for _ in range(r))
        tot = Fr(0)
        for s in range(h):
            e1 = e2 = Fr(0)
            for ys in itertools.product(LET, repeat=r):
                p = Fr(1)
                x = Fr(1)
                for c, w, y in zip(cols, pat, ys):
                    p *= Kp(y, S[(s + c) % h])
                    x *= Mi(w, y)
                e1 += p * x
                e2 += p * x * x
            occ = all(S[(s + c) % h] == w for c, w in zip(cols, pat))
            ok(B, e1 == (1 if occ else 0), "E[X|s] indicator")
            ok(B, e2 <= rho ** r, "E[X^2|s] <= rho^r")
            tot += e1
        cnt = sum(all(S[(s + c) % h] == w for c, w in zip(cols, pat)) for s in range(h))
        ok(B, tot / h == Fr(cnt, h), "E X = c/h")
    if MUT:
        ok(B, rho == Fr(3307, 3136) * Fr(20, 19), "mutant: variance is (20/19) rho per column")


# --------------------------------------------------------------------------- parameters (from the note's §2 text)
RHO = Fr(3307, 3136)
R59 = Fr(59, 56)
QQ = Fr(20, 19)
LNB = Fr(6932, 10000)


def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def kcap(x, L):
    return min(klog(x), L // 2)


_rk = {}


def rpow(base, k):
    key = (base, k)
    if key not in _rk:
        _rk[key] = base ** k
    return _rk[key]


def bsize(r, e, X):
    return ceil_fr((2 * rpow(RHO, r) + 2 * (rpow(R59, r) + 1) * e / 3) / (e * e) * LNB * X.bit_length())


_par = {}


def par(L, j):
    if (L, j) in _par:
        return _par[(L, j)]
    H = L << j
    k = kcap(H, L)
    Nc = ceil_fr(Fr(76252, 10000) * 2 * L * rpow(QQ, k))
    e = Fr(1, 8 * H)
    eE = Fr(1, 4 * H)
    mT = bsize(k, e, 4096 * Nc)
    mR = bsize(k, e, 4096 * H * k)
    mE = bsize(k + 1, eE, 16384 * H * k * L)
    J = 2 * cdiv(H + k - L, L - k)
    N = Nc + mT + mR + mE
    W = (k * Nc + k * Nc * mT + 2 * k * J * L * mR + (J + 1) * mE * (k + 2 * L)
         + (k + 1) ** 2 * Nc + (k + 1) ** 3 * J * L + 8 * (k + 2) ** 2 * L * (J + 1)
         + (k + 1) * (H + 3 * L) + (H + 2 * L) ** 2)        # repaired term (R-LM-1)
    d = dict(H=H, k=k, Nc=Nc, mT=mT, mR=mR, mE=mE, J=J, N=N, W=W)
    _par[(L, j)] = d
    return d


def need_exact(L, j):
    p = par(L, j)
    hmin = L + 1 if j == 1 else (L << (j - 1)) + 1
    return Fr(2, 3) * 52500 * max(p["N"], cdiv(p["W"], L)) * L / Fr(hmin) ** 4


# --------------------------------------------------------------------------- block B
def block_B():
    B = "B"
    ln2_hi = Fr(693148, 10 ** 6)   # ln 2 = 0.6931471...
    ok(B, Fr(76252, 10000) > 11 * ln2_hi, "7.6252 > 11 ln 2")
    ok(B, Fr(6932, 10000) > ln2_hi, "0.6932 > ln 2")
    # each event 2^-11: G_c exp(-7.6252); G_T N_c * 2/(4096 N_c); G_R h k * 2/(4096 H k) <= 2^-11 at h <= H;
    # G_E 4 h k L * 2 / (16384 H k L) <= 2^-11
    ok(B, Fr(2, 4096) == Fr(1, 2048) and Fr(4 * 2, 16384) == Fr(1, 2048), "event budgets")
    ok(B, math.exp(-7.6252) < 2.0 ** -11, "G_c")
    p = Fr(4, 2048)
    ok(B, p == Fr(1, 512), "block 2^-9")
    for u in range(3, 81):
        g = cdiv(u, 2)
        tail = sum(math.comb(g, i) * p ** i * (1 - p) ** (g - i) for i in range(cdiv(g, 2), g + 1))
        # vote fails iff the true word occurs at most g/2 times, i.e. at least g/2 failures
        ok(B, tail <= Fr(1, 2 ** u), "exact tail <= 2^-u at u=%d" % u)
        ok(B, 2 ** g * Fr(1, 512) ** cdiv(g, 2) <= Fr(1, 2 ** u) or g % 2 == 1, "2^g p^(g/2) (even g)")
        ok(B, 3 * g <= 2 * u, "g <= 2u/3")
    # decision margins: with 1/h >= 1/H = 8 eps = 2 eps_E (pure inequalities in t = 1/h, e = 1/(8H))
    for num in range(8, 200):        # t = num * e, num >= 8
        t = Fr(num)
        e = Fr(1)
        ok(B, t - e > 2 * e and e < 2 * e, "count 0 / >= 1")
        ok(B, 2 * t - e > t + e + 2 * e, "selection forces count 1")
        ok(B, (2 * t - e) - (t + e) > 2 * e and (t + e) - (t - e) <= 2 * e, "relay usable iff unique")
        eE = 2 * e
        ok(B, t - eE > eE, "reveal argmax")
    # cases h = H exactly (t = 8e) are on the margin list above; t = 7e would break selection
    t = Fr(4)
    ok(B, not (2 * t - 1 > t + 3), "selection margin needs 1/h > 4 eps (tight at h = 2H)")
    if MUT:
        ok(B, 2 ** 3 * Fr(1, 512) ** 2 <= Fr(1, 2 ** 40), "mutant: vote exponent 2^-40 at g = 3")


# --------------------------------------------------------------------------- block C
L2_54 = Fr(321929, 10 ** 6)       # > log2(5/4)
L2_Q = Fr(740006, 10 ** 7)        # > log2(20/19) = 0.07400058...


def lg_up(x):
    """rational upper bound of log2 x (x > 0 rational)."""
    x = Fr(x)
    y = ceil_fr(x ** 32)
    return Fr(y.bit_length(), 32)


def own_majorant(k, H, lam):
    """my own upper bound of Need at fixed k, for every L with 2k <= L <= H/2, H >= 6400, lam >= log2 H.
    Need <= (2/3) 52500 (W + L) 16 / H^4 <= 560000 (W + H/2)/H^4 with:
    N_c <= 7.6252 H q^k + 1;  bitlen(X) <= log2 X + 1;  J L <= 4H;  (J+1)(k+2L) <= 11.25 H;  L (J+1) <= 4.5 H;
    H + 3L <= 5H/2 (the repaired reappearance term of R-LM-1)."""
    q = rpow(QQ, k)
    rk = rpow(RHO, k)
    Rk = rpow(R59, k)
    nc = Fr(76252, 10000) * H * q + 1
    # log2(4096 N_c) + 1 <= 13 + log2(7.6252 H q^k + 1) <= 13 + lam + k log2 q + log2(7.6253)
    # (7.6252 H q^k + 1 <= 7.6253 H q^k since H q^k >= 10^4 on the region; log2 7.6253 < 2.931)
    bT = 13 + lam + L2_Q * k + Fr(2931, 1000)
    bR = 13 + lam + lg_up(k)
    bE = 14 + 2 * lam + lg_up(k)                   # log2(16384 H k L) + 1 with L <= H/2
    base = 128 * rk * H * H + Fr(16, 3) * (Rk + 1) * H
    mT = base * LNB * bT + 1
    mR = base * LNB * bR + 1
    mE = (32 * rk * RHO * H * H + Fr(8, 3) * (Rk * R59 + 1) * H) * LNB * bE + 1
    W = (k * nc + k * nc * mT + 2 * k * 4 * H * mR + Fr(1125, 100) * H * mE
         + (k + 1) ** 2 * nc + (k + 1) ** 3 * 4 * H + 8 * (k + 2) ** 2 * Fr(9, 2) * H
         + (k + 1) * Fr(5, 2) * H + 4 * H * H)
    return 560000 * (W + H / 2) / H ** 4


def block_C():
    B = "C"
    best = (Fr(0), None)
    for L in range(400, 20001):
        for j in (1, 2, 3):
            v = need_exact(L, j)
            if v > best[0]:
                best = (v, (L, j))
    ok(B, best[0] < 10 ** 10, "exact Need < 1e10 (L <= 20000, j <= 3)")
    ok(B, best[1] == (404, 1) and Fr(96026, 10 ** 4) * 10 ** 9 < best[0] < Fr(96028, 10 ** 4) * 10 ** 9,
       "max 9.6027e9 at (404, 1): got %s %s" % (float(best[0]), best[1]))
    C_INFO["best"] = (float(best[0]), best[1])
    # repair R-LM-1 (applied in par): against the note's original (k+1)(H+2L) the maximum moves by less than 1e-9 relative
    Lb, jb = best[1]
    pb = par(Lb, jb)
    W2 = pb["W"] - (pb["k"] + 1) * Lb
    need2 = Fr(2, 3) * 52500 * max(pb["N"], cdiv(W2, Lb)) * Lb / Fr(Lb + 1) ** 4
    ok(B, 0 <= best[0] / need2 - 1 < Fr(1, 10 ** 9) and best[0] < 10 ** 10, "R-LM-1 repair leaves c_LM")
    # every (L, j) with L >= 400 and H < 6400 has j <= 3
    ok(B, all((L << j) >= 6400 for L in range(400, 401) for j in range(4, 6)), "H < 6400 implies j <= 3")
    # loose inequalities of the majorant, exhaustively on a range of (L, j)
    for L in list(range(400, 1300, 7)) + [3200, 4096, 10 ** 4, 10 ** 5, 10 ** 6]:
        for j in range(1, 30):
            p = par(L, j)
            H, k, J = p["H"], p["k"], p["J"]
            ok(B, 2 * k <= L and J * L <= 4 * H and (J + 1) * (k + 2 * L) <= Fr(1125, 100) * H
               and L * (J + 1) <= Fr(9, 2) * H, "JL, (J+1)(k+2L), L(J+1) bounds")
            ok(B, p["N"] * L <= p["W"], "N_blk L <= W_blk")
            ok(B, p["W"] >= H ** 3, "W_blk >= H^3")
            ok(B, p["Nc"] <= Fr(76252, 10000) * H * rpow(QQ, k) + 1, "N_c bound")
            if H >= 6400 and L <= 20000 and j <= 8:
                ok(B, need_exact(L, j) <= own_majorant(k, Fr(H), lg_up(H)), "own majorant dominates at (%d,%d)" % (L, j))
    # region H >= 6400: k >= 39 and H >= (5/4)^k
    for L in (400, 401, 799, 3200, 10 ** 5, 10 ** 7):
        for j in range(1, 60):
            H = L << j
            if H >= 6400:
                k = kcap(H, L)
                ok(B, k >= 39 and Fr(5, 4) ** k <= H, "majorant region facts")
    # own majorant evaluated at H0 = max(6400, (5/4)^k), k = 39..400 (decreasing in H at fixed k)
    G = {}
    G[39] = own_majorant(39, Fr(6400), lg_up(6400))
    for k in range(40, 401):
        H = Fr(5, 4) ** k
        G[k] = own_majorant(k, H, L2_54 * k)
    ok(B, max(G.values()) < 10 ** 10, "own majorant < 1e10 on 39..400, max %.4e" % float(max(G.values())))
    C_INFO["G"] = (float(G[39]), float(G[40]), float(max(G.values())))
    # monotone decrease in H at fixed k: each term a H^-e (b + c log2 H) with e >= 1 and log2 H >= 12.6 > 1/ln 2
    ok(B, Fr(126, 10) > Fr(14427, 10000), "log2 H > 1/ln 2 on H >= 6400")
    # analytic tail for k > 400 (H = (5/4)^k, lam = 0.321929 k; the review, finding-free "what holds" item):
    # coefficient inequalities, each monotone in k, checked at k = 400:
    theta = Fr(4, 5) * QQ * RHO
    ok(B, theta < Fr(8881, 10000) and RHO * Fr(4, 5) < theta and QQ * Fr(64, 125) < theta, "theta = 0.8 q rho < 0.8881 dominates")
    k0 = 400
    ok(B, L2_54 * k0 + L2_Q * k0 + Fr(1594, 100) <= Fr(436, 1000) * k0 and L2_54 + L2_Q < Fr(436, 1000), "bT <= 0.436 k")
    ok(B, 13 + L2_54 * k0 + lg_up(k0) <= Fr(377, 1000) * k0, "bR <= 0.377 k")
    ok(B, 14 + 2 * L2_54 * k0 + lg_up(k0) <= Fr(71, 100) * k0, "bE <= 0.71 k")
    base_c = 128 + Fr(32, 3)
    ok(B, base_c * LNB * Fr(436, 1000) + Fr(1, 10 ** 6) <= 42, "mT <= 42 k rho^k H^2")
    ok(B, base_c * LNB * Fr(377, 1000) + Fr(1, 10 ** 6) <= Fr(363, 10), "mR <= 36.3 k rho^k H^2")
    ok(B, (32 * RHO + Fr(16, 3) * R59) * LNB * Fr(71, 100) + Fr(1, 10 ** 6) <= Fr(194, 10), "mE <= 19.4 k rho^k H^2")
    coeff = 8 + Fr(76253, 10000) * 42 + 8 * Fr(363, 10) + Fr(1125, 100) * Fr(194, 10) / 400 + 9 + 3
    ok(B, coeff <= 1000, "sum of coefficients %.1f <= 1000" % float(coeff))
    ok(B, 560000 * 1000 * k0 ** 2 * Fr(8881, 10000) ** k0 < 1, "tail bound < 1 at k = 400")
    ok(B, (k0 + 1) ** 2 * Fr(8881, 10000) < k0 ** 2, "k^2 0.8881^k decreasing from 400")
    for k in (401, 450, 700, 1500):
        H = Fr(5, 4) ** k
        ok(B, own_majorant(k, H, L2_54 * k) <= 560000 * 1000 * k * k * theta ** k, "tail sanity at k=%d" % k)
    if MUT:
        ok(B, best[0] < 9 * 10 ** 9, "mutant: c_LM = 9e9 suffices")


C_INFO = {}


# --------------------------------------------------------------------------- word tools (own implementations)
def cyc_sub(S, x, j):
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    return S[x:] + S[:(x + j) - h]


def min_unique_len(S, cap):
    """mu[y] = least j <= cap with S[y, y+j) occurring once cyclically, else 0.  Suffix-order LCP method."""
    h = len(S)
    m = min(cap + 1, h)
    D = S + S[:m]
    keys = sorted(range(h), key=lambda y: D[y:y + m])
    mu = [0] * h

    def lcp(a, b):
        sa, sb = D[a:a + m], D[b:b + m]
        i = 0
        while i < m and sa[i] == sb[i]:
            i += 1
        return i
    lc = [0] * h
    for i in range(1, h):
        lc[i] = lcp(keys[i - 1], keys[i])
    for i, y in enumerate(keys):
        best = max(lc[i] if i > 0 else 0, lc[i + 1] if i + 1 < h else 0)
        if best + 1 <= cap and best + 1 <= h:
            mu[y] = best + 1
    return mu


def kr_holds(S, L, cap):
    """(KR) at cap: every x has y in (x, x+L-1] with S[y, y+j) unique, j <= cap, y + j - 1 <= x + L - 1.
    Interval cover: start y with mu covers x in [y + mu - L, y - 1]."""
    h = len(S)
    mu = min_unique_len(S, cap)
    diff = [0] * (h + 1)
    for y in range(h):
        if mu[y] == 0:
            continue
        lo = y + mu[y] - L
        hi = y - 1
        if lo > hi:
            continue
        if hi - lo + 1 >= h:
            diff[0] += 1
            diff[h] -= 1
            continue
        lo %= h
        hi %= h
        if lo <= hi:
            diff[lo] += 1
            diff[hi + 1] -= 1
        else:
            diff[lo] += 1
            diff[h] -= 1
            diff[0] += 1
            diff[hi + 1] -= 1
    c = 0
    for x in range(h):
        c += diff[x]
        if c <= 0:
            return False, x
    return True, None


def has_w1(S, L):
    h = len(S)
    return len(set(cyc_sub(S, x, L - 1) for x in range(h))) == h


def lm1_repeats(S, L):
    h = len(S)
    c = Counter(cyc_sub(S, x, L - 1) for x in range(h))
    return sorted(v for v in c.values() if v > 1)


def lspec(S, L):
    h = len(S)
    return tuple(sorted(cyc_sub(S, x, L) for x in range(h)))


def is_primitive(S):
    h = len(S)
    for p in range(1, h):
        if h % p == 0 and S[:h - p] == S[p:] and S[h - p:] == S[:p]:
            return False
    return True


def least_rot(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def dprofile(S, L, s):
    h = len(S)
    eq = [S[x] != S[(x + s) % h] for x in range(h)]
    pre = [0]
    for v in eq + eq[:L]:
        pre.append(pre[-1] + v)
    return [pre[x + L] - pre[x] for x in range(h)]


def nonunique_run(S, k):
    h = len(S)
    c = Counter(cyc_sub(S, x, k) for x in range(h))
    bad = [c[cyc_sub(S, x, k)] > 1 for x in range(h)]
    if all(bad):
        return h
    i0 = bad.index(False)
    best = run = 0
    for t in range(h):
        if bad[(i0 + t) % h]:
            run += 1
            best = max(best, run)
        else:
            run = 0
    return best


# --------------------------------------------------------------------------- block D
def block_D():
    B = "D"
    n_kr = 0
    for alph, hmax in ((b"AC", 10), (b"ACG", 7)):
        for h in range(3, hmax + 1):
            for t in itertools.product(alph, repeat=h):
                S = bytes(t)
                for L in range(2, h):
                    for cap in range(1, L):
                        if kr_holds(S, L, cap)[0]:
                            if alph == b"AC":
                                n_kr += 1
                            ok(B, has_w1(S, L), "KR1: (KR) => (W1)")
                    # (W1) <=> (KR) at cap L - 1
                    ok(B, has_w1(S, L) == kr_holds(S, L, L - 1)[0], "(W1) iff (KR) at cap L-1")
    D_INFO["kr_binary"] = n_kr
    n_tl = 0
    n_two = 0
    for alph, hmax in ((b"AC", 12), (b"ACG", 8)):
        for h in range(4, hmax + 1):
            words = [bytes(t) for t in itertools.product(alph, repeat=h)]
            for L in range(3, h):
                fib = {}
                for S in words:
                    fib.setdefault(lspec(S, L), set()).add(least_rot(S))
                for S in words:
                    if not is_primitive(S):
                        continue
                    rp = lm1_repeats(S, L)
                    if rp == [2]:
                        if alph == b"AC" and h >= 5:
                            n_tl += 1
                        ok(B, len(fib[lspec(S, L)]) == 1, "TL: singleton fibre")
                    elif rp == [2, 2] and len(fib[lspec(S, L)]) > 1 and alph == b"AC" and h >= 5:
                        n_two += 1
    D_INFO["tl"] = (n_tl, n_two)
    ok(B, n_two > 0, "two repeated windows can give a larger fibre")
    if MUT:
        ok(B, n_two == 0, "mutant: TL extends to two repeated windows")


D_INFO = {}


# --------------------------------------------------------------------------- block E: own exact-oracle LMARK
class Oracle:
    def __init__(self, S, H, mode, rng):
        self.S = S
        self.h = len(S)
        self.e = Fr(1, 8 * H)
        self.eE = Fr(1, 4 * H)
        self.mode = mode
        self.rng = rng
        self.memo = {}

    def occ(self, P):
        S, h, j = self.S, self.h, len(P)
        D = S + S[:j]
        out = []
        start = D.find(P)
        while start != -1 and start < h:
            out.append(start)
            start = D.find(P, start + 1)
        return out

    def z(self, P, role):
        # deterministic per (pattern, sample): the relay sample gives one value per pattern
        key = (P, role)
        if key in self.memo:
            return self.memo[key]
        c = len(self.occ(P))
        t = Fr(c, self.h)
        e = self.e
        if self.mode == "adv":
            # worst case for each decision: unique patterns pushed one way, repeats the other
            if role == "T":
                v = t + e if c == 1 else (t - e if c >= 2 else t + e)
            else:
                v = t - e if c == 1 else t - e
        else:
            v = t + e * Fr(self.rng.randrange(-999, 1000), 1000)
        self.memo[key] = v
        return v

    def letter(self, P, off):
        oc = self.occ(P)
        vals = {}
        for b in LET:
            c = sum(1 for x in oc if self.S[(x + off) % self.h] == b)
            t = Fr(c, self.h)
            if self.mode == "adv":
                v = t - self.eE if c else t + self.eE
            else:
                v = t + self.eE * Fr(self.rng.randrange(-999, 1000), 1000)
            vals[b] = v
        top = max(vals.values())
        return min(b for b in LET if vals[b] == top)


class FastOracle(Oracle):
    """same decisions as Oracle, with precomputed occurrence lists for lengths <= kmax (long words)."""

    def __init__(self, S, H, mode, rng, kmax):
        Oracle.__init__(self, S, H, mode, rng)
        h = len(S)
        D = S + S[:kmax]
        self.tab = {}
        for j in range(1, kmax + 1):
            t = {}
            for x in range(h):
                t.setdefault(D[x:x + j], []).append(x)
            self.tab[j] = t

    def occ(self, P):
        t = self.tab.get(len(P))
        if t is None:
            return Oracle.occ(self, P)
        return t.get(P, [])


def run_block(orc, cands, L, H):
    k = kcap(H, L)
    e = Fr(1, 8 * H)
    work = Counter()
    zs = [orc.z(v, "T") for v in cands]
    A = [i for i, z in enumerate(zs) if z > 2 * e]
    if not A:
        return None, dict(why="A empty", work=work)
    zmin = min(zs[i] for i in A)
    ist = min(i for i in A if zs[i] <= zmin + 2 * e)
    v = cands[ist]
    zst = zs[ist]
    V = bytearray(v)
    for o in range(k, L):
        V.append(orc.letter(v, o))
    work["reveal"] += L - k
    hi = L - 1
    ys = [0]
    J = 2 * cdiv(H + k - L, L - k)
    done_o = 0
    i = 0
    while True:
        for o in range(done_o + 1, hi - k + 2):
            work["reapp"] += k
            if bytes(V[o:o + k]) == v:
                if L < o <= H:
                    return least_rot(bytes(V[:o])), dict(ys=ys, h=o, J=J, work=work, maxhi=hi)
                return None, dict(why="length", work=work)
        done_o = max(done_o, hi - k + 1)
        if i == J or hi > H + 2 * L:
            return None, dict(why="cap", work=work, ys=ys, J=J, maxhi=hi)
        pick = None
        for y in range(hi, ys[-1], -1):
            work["ypos"] += 1
            for j in range(1, min(k, hi - y + 1) + 1):
                if abs(orc.z(bytes(V[y:y + j]), "R") - zst) <= 2 * e:
                    pick = (y, j)
                    break
            if pick:
                break
        if pick is None:
            return None, dict(why="no relay", work=work, ys=ys)
        y, j = pick
        P = bytes(V[y:y + j])
        for o in range(hi + 1, y + L):
            V.append(orc.letter(P, o - y))
        work["reveal"] += y + L - 1 - hi
        hi = y + L - 1
        ys.append(y)
        i += 1


def scale0(L, h):
    j = 1
    while (L << j) < h:
        j += 1
    return j


def make_cands(S, k, rng):
    h = len(S)
    c = Counter(cyc_sub(S, x, k) for x in range(h))
    uniq = [x for x in range(h) if c[cyc_sub(S, x, k)] == 1]
    rep = [x for x in range(h) if c[cyc_sub(S, x, k)] > 1]
    out = []
    for _ in range(6):
        w = bytearray(cyc_sub(S, rng.randrange(h), k))
        w[rng.randrange(k)] = rng.choice(LET)
        out.append(bytes(w))
    out += [cyc_sub(S, rng.choice(rep), k) for _ in range(3) if rep]
    out += [cyc_sub(S, rng.choice(uniq), k) for _ in range(2) if uniq]
    rng.shuffle(out)
    return out


def block_E():
    B = "E"
    rng = random.Random(20261224)
    runs = 0
    for L in (10, 14, 20, 32, 48):
        for trial in range(18):
            h = rng.randrange(L + 1, 7 * L)
            S = bytearray(rng.choice(LET) for _ in range(h))
            if h > 3 * L and rng.random() < 0.6:
                r = rng.randrange(L // 2, L - 1)
                b = rng.randrange(r + 1, h - r)
                S[b:b + r] = S[0:r]
            S = bytes(S)
            kS = kcap(h, L)
            member = kr_holds(S, L, kS)[0]
            j0 = scale0(L, h)
            for mult in (0, 2, 6):
                H = L << (j0 + mult)
                k = kcap(H, L)
                for mode in ("adv", "rand"):
                    orc = Oracle(S, H, mode, rng)
                    w, info = run_block(orc, make_cands(S, k, rng), L, H)
                    J = 2 * cdiv(H + k - L, L - k)
                    if member:
                        runs += 1
                        ok(B, w == least_rot(S), "oracle LMARK canon(S) L=%d h=%d H=%d %s" % (L, h, H, mode))
                        ys = info.get("ys", [0])
                        ok(B, all(ys[t + 2] > ys[t] + L - k for t in range(len(ys) - 2)), "Lemma TS")
                        ok(B, len(ys) - 1 <= 2 * cdiv(h + k - L, L - k) <= J, "relay count")
                        ok(B, len(ys) - 1 <= 4 * h / L + 2, "<= 4h/L + 2 relays")
                    else:
                        # non-member: the block must stop within the loop bounds
                        ys = info.get("ys", [0])
                        ok(B, len(ys) - 1 <= J and info.get("maxhi", 0) <= H + 3 * L, "loop bounds on non-members")
                    wk = info["work"]
                    ok(B, wk["ypos"] <= J * (L - 1) and wk["reveal"] <= (J + 1) * L, "work counters")
                    # reappearance work can exceed (k+1)(H+2L) only by kL (finding R-LM-1): check k(H+3L) bound,
                    # and the repaired W_blk term (k+1)(H+3L)
                    ok(B, wk["reapp"] <= k * (H + 3 * L) <= (k + 1) * (H + 3 * L), "reappearance work <= k(H + 3L)")
                    E_INFO["reapp_excess"] = max(E_INFO.get("reapp_excess", 0), wk["reapp"] - (k + 1) * (H + 2 * L))
    E_INFO["runs"] = runs
    # reappearance work on a member longer than the scale (promise violated for it; any input counts for (B3)):
    # the block relays until hi > H + 2L and the reappearance checks reach o = H + 3L - k, beyond (k+1)(H+2L)
    L = 48
    S = bytes(rng.choice(LET) for _ in range(12 * L))
    while not kr_holds(S, L, kcap(len(S), L))[0]:
        S = bytes(rng.choice(LET) for _ in range(12 * L))
    H = 2 * L
    k = kcap(H, L)
    w, info = run_block(Oracle(S, H, "adv", rng), make_cands(S, k, rng), L, H)
    ex = info["work"]["reapp"] - (k + 1) * (H + 2 * L)
    E_INFO["reapp_long"] = (w is None, info.get("why"), info["work"]["reapp"], (k + 1) * (H + 2 * L))
    ok(B, w is None and ex > 0 and info["work"]["reapp"] <= k * (H + 3 * L), "reappearance work exceeds (k+1)(H+2L) on some input")
    ok(B, info["work"]["reapp"] <= (k + 1) * (H + 3 * L) and info.get("maxhi", 0) < H + 3 * L,
       "and stays within the repaired term (k+1)(H+3L)")
    ok(B, runs >= 300, "enough member runs (%d)" % runs)
    if MUT:
        S = bytes(rng.choice(LET) for _ in range(40))
        orc = Oracle(S, 80, "adv", rng)
        # mutant: with H < h (H = 20 < 40) the block still returns canon(S)
        w, _ = run_block(orc, make_cands(S, kcap(20, 10), rng), 10, 20)
        ok(B, w == least_rot(S), "mutant: H below h still works")


E_INFO = {}


# --------------------------------------------------------------------------- thresholds (own implementations from the LWSEP note and the map)
def tau_lw(L, h):
    j = 1
    while (L << j) < h:
        j += 1
    H = L << j
    X = 2 ** 11 * j * (j + 1) * H * L
    m = 6 * X.bit_length()
    M = H * m
    Z = 2 ** 9 * j * (j + 1) * M * M
    ell = cdiv(7 * Z.bit_length(), 10)
    sig = Fr(7859, 90000)
    D = 1
    while Fr(D * D) < 2 * ell * (sig * L + Fr(D, 3)):
        D += 1
    return cdiv(450 * D, 196)


def tier_of(L):
    if L < 1000:
        return Fr(8 * L, 25) - 1
    if L < 4000:
        return Fr(29 * L, 100) - 1
    return Fr(13 * L, 50) - 1


def Kedge(L):
    # K = ceil(L sqrt(V^L)), V = 3307/3136: least K with K^2 3136^L >= L^2 3307^L
    num = L * L * 3307 ** L
    den = 3136 ** L
    K = math.isqrt(num // den)
    while K * K * den < num:
        K += 1
    while (K - 1) * (K - 1) * den >= num:
        K -= 1
    return K


def K4edge(L):
    K = Kedge(L)
    x = 4 ** L * K * L
    r = math.isqrt(math.isqrt(x))
    while r ** 4 < x:
        r += 1
    return max(64 * K, r)


# --------------------------------------------------------------------------- explicit words (constructions as described in the note)
def rword(seed, n):
    g = random.Random(seed)
    return bytearray(g.choice(LET) for _ in range(n))


def M1():
    S = rword(5061, 5000)
    S[2500:3400] = S[0:900]
    return bytes(S)


def M2():
    S = rword(5062, 6000)
    S[3000:5000] = S[0:2000]
    for t in range(5):
        p = 3200 + 400 * t
        S[p] = LET[(LET.index(S[p]) + 1) % 4]
    return bytes(S)


def counter(w):
    return b"".join(b"GG" + bytes(b"AC"[(i >> (w - 1 - t)) & 1] for t in range(w)) for i in range(1 << w))


def M4():
    codes = [bytes(c) for c in itertools.product(b"CGT", repeat=4)][:13]
    return b"".join(b"A" * 300 + c for c in codes)


def O1():
    S = rword(5071, 5000)
    S[2500:3499] = S[0:999]
    for p, q in ((3499, 999), (2499, 4999)):
        if S[p] == S[q]:
            S[p] = LET[(LET.index(S[p]) + 1) % 4]
    return bytes(S)


def O2():
    S = rword(5072, 7000)
    Z = bytes(S[0:1200])
    S[1500:2100] = Z[0:600]
    S[2500:3100] = Z[300:900]
    S[3500:4100] = Z[600:1200]
    S[5800:6700] = S[4500:5400]
    return bytes(S)


def E4():
    A = "ACGT"
    g = random.Random(506)
    R = "".join(g.choice(A) for _ in range(900))
    X = "".join(g.choice(A) for _ in range(40))
    Y = "".join(g.choice(A) for _ in range(60))
    S = list(R + X + R + Y)
    allowed = list(range(900, 940)) + list(range(1840, 1900))
    for it in range(10000):        # the seed-relay note's tie edit
        c = {a: S.count(a) for a in A}
        o = sorted(A, key=lambda a: (-c[a], a))
        if c[o[0]] == c[o[1]]:
            break
        tgt = o[1] if c[o[0]] - c[o[1]] >= 2 else o[3]
        idx = [i for i in allowed if S[i] == o[0]]
        S[idx[(it * 7919) % len(idx)]] = tgt
    return "".join(S).encode()


def block_F():
    B = "F"
    L = 1000
    K = Kedge(L)
    ok(B, K == 338119681065086, "K(1000)")
    ok(B, tier_of(L) == 289, "tier(1000)")
    rows = []
    for name, S, pair, want in (("M1", M1(), (0, 2500), (5000, 38, 863, 74, 223)),
                                ("M2", M2(), (0, 3000), (6000, 38, 362, 2, 223)),
                                ("M3", counter(10), (0, 6144), (12288, 42, 0, 84, 230)),
                                ("M4", M4(), (0, 304), (3952, 37, 269, 4, 216))):
        h = len(S)
        k = kcap(h, L)
        d = hamming(cyc_sub(S, pair[0], L), cyc_sub(S, pair[1], L))
        tl = tau_lw(L, h)
        run = nonunique_run(S, k)
        got = (h, k, run, d, tl)
        rows.append((name,) + got)
        ok(B, got == want, "%s numbers %s vs note %s" % (name, got, want))
        ok(B, has_w1(S, L) and kr_holds(S, L, k)[0], name + " (W1) and (KR)")
        ok(B, 2 * L <= h < K and d < min(tl, tier_of(L), Fr(2 * L, 5) - 1), name + " outside rows")
        cnt = sorted(S.count(bytes([a])) for a in LET)
        ok(B, cnt[-2] > 1, name + " not a^{h-1}c")
    F_INFO["rows"] = rows
    rng = random.Random(1000)
    orc_rel = []
    for name, S in (("M1", M1()), ("M2", M2()), ("M3", counter(10)), ("M4", M4()), ("E4", E4())):
        h = len(S)
        for mult in (0, 2):
            H = L << (scale0(L, h) + mult)
            k = kcap(H, L)
            orc = FastOracle(S, H, "adv", rng, k)
            w, info = run_block(orc, make_cands(S, k, rng), L, H)
            ok(B, w == least_rot(S), "%s oracle LMARK at H = %d" % (name, H))
            ys = info.get("ys", [0])
            ok(B, all(ys[t + 2] > ys[t] + L - k for t in range(len(ys) - 2)), name + " Lemma TS")
            if mult == 0:
                orc_rel.append((name, len(ys) - 1))
    F_INFO["oracle_relays"] = orc_rel
    p1 = dprofile(M1(), L, 2500)
    ok(B, (min(p1), max(p1)) == (73, 745) and set(range(73, 746)) <= set(p1), "M1 gray [73,745]")
    p2 = dprofile(M2(), L, 3000)
    ok(B, (min(p2), max(p2)) == (2, 755) and set(range(2, 756)) <= set(p2), "M2 gray [2,755]: got %s" % ((min(p2), max(p2)),))
    p3 = dprofile(counter(10), L, 6144)
    ok(B, set(p3) == {83, 84}, "M3 d in {83,84}")
    m4 = M4()
    ok(B, abs(m4.count(b"A") / len(m4) - 0.987) < 0.0005, "M4 98.7% A")
    # E4
    e4 = E4()
    ok(B, len(e4) == 1900 and has_w1(e4, L), "E4 (W1)")
    ok(B, nonunique_run(e4, 30) == 875 and nonunique_run(e4, 33) == 872, "E4 runs 875 / 872")
    ok(B, kcap(1900, L) == 33 and kr_holds(e4, L, 33)[0], "E4 in H_LM")
    # O1
    o1 = O1()
    ok(B, lm1_repeats(o1, L) == [2] and is_primitive(o1) and not has_w1(o1, L), "O1 one (L-1)-window twice")
    ok(B, not kr_holds(o1, L, kcap(5000, L))[0], "O1 fails (KR)")
    ok(B, hamming(o1[0:L], o1[2500:2500 + L]) == 1, "O1 close pair 1")
    q1 = dprofile(o1, L, 2500)
    ok(B, (min(q1), max(q1)) == (1, 743), "O1 d_2500 [1, 743]")
    ok(B, sorted(o1.count(bytes([a])) for a in LET)[-2] > 1 and 2 * L <= 5000 < K, "O1 range")
    # O2
    o2 = O2()
    k2 = kcap(7000, L)
    holds, viol = kr_holds(o2, L, k2)
    ok(B, k2 == 39 and has_w1(o2, L) and is_primitive(o2) and not holds, "O2 (W1), fails (KR)")
    # (KR) fails exactly at x = 0 as stated (every short pattern inside Z repeats)
    mu = min_unique_len(o2, k2)
    ok(B, all(mu[y] == 0 or y + mu[y] - 1 > L - 1 for y in range(1, L)), "O2 (KR) fails at x = 0")
    ok(B, nonunique_run(o2, k2) == 1164 and 1164 >= L - k2, "O2 run 1164")
    ok(B, hamming(cyc_sub(o2, 4450, L), cyc_sub(o2, 5750, L)) == 81 and tau_lw(L, 7000) == 223, "O2 close pair 81 < 223")
    q2 = dprofile(o2, L, 1300)
    ok(B, (min(q2), max(q2)) == (72, 764), "O2 d_1300 [72, 764]")
    if MUT:
        ok(B, kr_holds(M1(), 870, kcap(5000, 870))[0], "mutant: M1 in H_LM at L = 870")


F_INFO = {}


# --------------------------------------------------------------------------- block G: C_20 and small counter words
def block_G():
    B = "G"
    L = 400
    w = 20
    S = counter(w)
    N = 1 << w
    h = len(S)
    ok(B, h == 23068672 == 22 * N, "h = 22 * 2^20")
    ok(B, S[0::22] == b"G" * N and S[1::22] == b"G" * N and S.count(b"G") == 2 * N, "G only in separators")
    ok(B, S.count(b"GG") == N and (S + S[:1]).count(b"GG") == N, "GG once per block (cyclic too)")
    ok(B, kcap(h, L) == 75, "k_S = 75")
    # every 43 consecutive positions contain a whole block [22b, 22b + 22)
    ok(B, all(((x + 21) // 22) * 22 + 22 <= x + 43 for x in range(22)), "43-window contains a block")
    K = Kedge(L)
    ok(B, K == 16356417 and K <= h < 64 * K <= K4edge(L), "R3 range")
    ok(B, h ** 4 < L * 4 ** L, "not (D)")
    d = hamming(S[0:L], S[h // 2:h // 2 + L])
    ok(B, d == 19 and tau_lw(L, h) == 200 and tier_of(L) == 127 and d < 127, "close pair 19 < 127 <= 200")
    for ww in (6, 8, 10):
        Sw = counter(ww)
        hw = len(Sw)
        ok(B, kr_holds(Sw, L, kcap(hw, L))[0] and has_w1(Sw, L) if hw > L else True, "C_%d member" % ww)
    S8 = counter(8)
    H8 = L << scale0(L, len(S8))
    k8 = kcap(H8, L)
    rr = random.Random(8)
    w8, _ = run_block(FastOracle(S8, H8, "adv", rr, k8), make_cands(S8, k8, rr), L, H8)
    ok(B, w8 == least_rot(S8), "C_8 oracle LMARK")
    if MUT:
        ok(B, h ** 4 >= L * 4 ** L, "mutant: (D) holds")


# --------------------------------------------------------------------------- block H: tables, CT, §4.1
def block_H():
    B = "H"
    want = {2000: (34, 87233, 6.26e10, 6.26e10, 2.33e10, 1.17e7, 2.0e6),
            5000: (40, 118669, 1.38e12, 1.47e12, 5.38e11, 1.08e8, 1.4e7),
            10 ** 5: (52, 219611, 6.90e14, 8.05e14, 2.85e14, 2.85e9, 2.0e8)}
    tab = []
    for h, wv in want.items():
        p = par(1000, scale0(1000, h))
        row = (p["k"], p["Nc"], p["mT"], p["mR"], p["mE"], p["mE"] / h, p["mE"] / h * 0.95 ** p["k"])
        tab.append((h,) + tuple(float(x) for x in row))
        ok(B, row[0] == wv[0] and row[1] == wv[1], "table k, N_c at h=%d: %s" % (h, row[:2]))
        for idx, (a, b) in enumerate(zip(row[2:], wv[2:])):
            tol = 0.051 if idx == 4 else 0.006        # the last column is given to two digits
            ok(B, abs(float(a) / b - 1) < tol, "table entry at h=%d: %.4g vs %.4g" % (h, float(a), b))
    H_INFO["tab"] = tab
    # Proposition CT: ell_SR + k_SR <= L, k_SR <= L/2, k_SR <= k_S(h) in the band
    for L in range(400, 100001, 1 if MUT is False else 1):
        if L > 20000 and L % 97:
            continue
        k = klog(L)
        Dl = cdiv(L + k - 1, 8)
        ell = L - k + 1 - Dl
        ok(B, 2 * k <= L and ell + k - 1 <= L - 1 and ell >= 1 and kcap(L + 1, L) >= k, "CT at L=%d" % L)
    # §5.1: 4^(k+1) > h^6.21 for k = klog(h)
    for h in list(range(401, 5000, 13)) + [10 ** 5, 10 ** 7, 10 ** 12]:
        k = klog(h)
        ok(B, (k + 1) * math.log(4) > 6.21 * math.log(h), "4^(k+1) > h^6.21 at h=%d" % h)
    # §4.1 item 5 numbers
    nums = {}
    for L in (400, 1000):
        K = Kedge(L)
        K4 = K4edge(L)
        kc = L // 2
        htyp = kc + 0.5 * math.log2(L) - 1
        empty = math.log2(L - 1) + math.log2((4 ** (kc + 1) - 1) / 3 + 1)
        nums[L] = (round(math.log2(K), 1), round(htyp, 1), round(math.log2(K4), 1), round(empty, 1))
    H_INFO["nums"] = nums
    ok(B, nums[400] == (24.0, 203.3, 208.2, 409.1), "§4.1 L=400 %s" % (nums[400],))
    ok(B, nums[1000][:3] == (48.3, 504.0, 514.6), "§4.1 L=1000 %s" % (nums[1000],))
    # Markov step: with k_S = floor(L/2), 2 h^2 4^-k / L <= 1/2 iff h <= 2^k sqrt(L)/2
    for L in (400, 1000):
        kc = L // 2
        hmax = math.isqrt((L * 4 ** kc) // 4)
        ok(B, 4 * hmax * hmax <= L * 4 ** kc < 4 * (hmax + 1) ** 2, "h_typ arithmetic")
    # relay bound 2 ceil((h + k - L)/(L - k)) <= 4h/L (+2)
    for L in (400, 1000):
        for h in (L + 1, 3 * L, 10 ** 6):
            k = kcap(h, L)
            ok(B, 2 * cdiv(h + k - L, L - k) <= 4 * h / L + 2, "relay bound")
    # family size and R(43)
    ok(B, 71.7996 + 6 * math.log2(43 / 16) <= 80.36, "R(43)")
    if MUT:
        ok(B, nums[400][1] > nums[400][2], "mutant: h_typ above K4")


H_INFO = {}


# --------------------------------------------------------------------------- block I: small real-noise run
def noisy(rng, S, L, m):
    h = len(S)
    out = []
    oth = {a: bytes(b for b in LET if b != a) for a in LET}
    for _ in range(m):
        x = rng.randrange(h)
        r = bytearray(cyc_sub(S, x, L))
        for i in range(L):
            if rng.random() < 0.05:
                r[i] = rng.choice(oth[r[i]])
        out.append(bytes(r))
    return out


class SampleOracle:
    """estimates from real reads, exact integer counters (count test T, relay sample R, reveal sample E)."""

    def __init__(self, T, R, E):
        self.T = Counter(T)
        self.R = Counter(R)
        self.E = Counter(E)
        self.nT, self.nR, self.nE = len(T), len(R), len(E)
        self.memo = {}

    @staticmethod
    def sx(P, y):
        mm = sum(a != b for a, b in zip(P, y))
        return (-1) ** mm * 59 ** (len(P) - mm)

    def z(self, P, role):
        key = (P, role)
        if key not in self.memo:
            C, n = (self.T, self.nT) if role == "T" else (self.R, self.nR)
            self.memo[key] = Fr(sum(c * self.sx(P, y[:len(P)]) for y, c in C.items()), n * 56 ** len(P))
        return self.memo[key]

    def letter(self, P, off):
        acc = Counter()
        for y, c in self.E.items():
            acc[y[off]] += c * self.sx(P, y[:len(P)])
        vals = {b: sum(v * (59 if a == b else -1) for a, v in acc.items()) for b in LET}
        top = max(vals.values())
        return min(b for b in LET if vals[b] == top)


def block_I():
    B = "I"
    rng = random.Random(77)
    L = 10
    good = 0
    tries = 0
    for h, H in ((20, 20), (17, 20)):
        while True:
            S = bytes(rng.choice(LET) for _ in range(h))
            if is_primitive(S) and kr_holds(S, L, kcap(h, L))[0]:
                break
        k = kcap(H, L)
        cands = [r[:k] for r in noisy(rng, S, L, 60)]
        orc = SampleOracle([r[:k] for r in noisy(rng, S, L, 40000)], [r[:k] for r in noisy(rng, S, L, 40000)],
                           noisy(rng, S, L, 30000))
        w, info = run_block(orc, cands, L, H)
        tries += 1
        good += (w == least_rot(S))
    I_INFO["real"] = (good, tries)
    ok(B, good == tries, "real-noise reduced-sample runs return canon(S)")
    if MUT:
        ok(B, good == 0, "mutant: real-noise runs fail")


I_INFO = {}


def main():
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E),
              ("F", block_F), ("G", block_G), ("H", block_H), ("I", block_I)]
    caught = set()
    for name, fn in blocks:
        n0 = len(BAD)
        try:
            fn()
        except Exception as ex:
            BAD.append((name, "exception %r" % (ex,)))
        if len(BAD) > n0:
            caught.add(name)
    if MUT:
        print("MUTATION: %d/%d blocks caught (missed: %s)" % (len(caught), len(blocks),
                                                              sorted(n for n, _ in blocks if n not in caught)))
        sys.exit(1 if len(caught) == len(blocks) else 2)
    if BAD:
        for b, m in BAD[:60]:
            print("FAIL [%s] %s" % (b, m))
        print("FAILED: %d of %d checks" % (len(BAD), N_OK[0]))
        sys.exit(1)
    print("OK: %d checks passed (9 blocks); Need max %s; own majorant (G39, G40, max) %s; KR1 binary triples %s; "
          "TL (one window twice, two windows larger fibre) %s; oracle member runs %s, reappearance excess over "
          "(k+1)(H+2L) %s, long input %s; rows %s; oracle relays %s; table %s; numbers %s; real-noise %s"
          % (N_OK[0], C_INFO["best"], C_INFO["G"], D_INFO["kr_binary"], D_INFO["tl"], E_INFO["runs"],
             E_INFO.get("reapp_excess"), E_INFO["reapp_long"], F_INFO["rows"], F_INFO["oracle_relays"], [tuple(round(v, 4) if isinstance(v, float) and v < 100 else v for v in r) for r in H_INFO["tab"]],
             H_INFO["nums"], I_INFO["real"]))
    sys.exit(0)


if __name__ == "__main__":
    main()
