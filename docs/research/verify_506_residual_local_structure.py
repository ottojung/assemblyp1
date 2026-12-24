#!/usr/bin/env python3
"""Verifier for residual-local-structure-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting
"OK:" on success and exits 1 on any failure.  `--mutate` replaces five
claims by false stronger variants (Lemma A1 with 1 for 2; MK distances
<= 2(t+2); SH at most 3 C per window; NET for every D >= 1 instead of
D >= D*; NET-DN's Lipschitz step without the factor D = max f - min f);
the run must then end with FAILED, exit status 1.

Sections (see the note, section 7):
  [A] constants: beta, the NET radius coefficients, the Robbins bound on
      binomial windows (against floating-point lgamma pmfs), the NET-DN
      table and its range 5.5e8 <= L <= min(B, 2e21) (repairs R-RLS-1,
      R-RLS-2), the NET-DN2 site counts (R-RLS-3), the SH
      constants (c_w, Gamma coefficient, (R1) threshold), and the cost
      thresholds quoted in MK(4) and SH(3).
  [B] Lemma U and Lemma A1, exhaustively on small alphabets: every
      primitive word with distinct cyclic (L-1)-windows is a member; in
      every member each (L-1)-mer is the prefix (suffix) of at most two
      distinct L-windows.
  [C] Proposition MK (marker members): distinct (L-1)-windows, BEST
      membership and a brute-force fibre on small cases, all pairwise
      window distances <= 4(t+2), the all-A block collision count, and the
      per-read ELL lower bound ops >= W on an implementation of Theorem ELL.
  [D] Proposition SH (sparse homopolymer pairs): construction, BEST
      membership of both words, c_g - c_S = delta_{A^L}, n_d and its lower
      bound, at most 4 C per window, DP gate fails; exact D_B, chi, T3 on
      compressed read space against the bounds used; near-twin at the
      threshold; spread bound; per-read ELL lower bound ops >= n_d.
  [E] Lemma NET (1)-(3): every inequality of the proofs of (1) and (3), and
      the heavy-window radius of (2) (repair R-RLS-10), checked exactly (Fractions,
      60-digit Decimal) on random small pairs and on homopolymer pairs with
      long runs, and the final count bound for every D >= D*.
  [F] Corollary NET-DN's deterministic chain (Lemma PC + Popoviciu) on the
      k = 1 pairs of [E], and Corollary NET-BG's spread bound.
"""
import itertools
import math
import random
import sys
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 60
MUTATE = "--mutate" in sys.argv[1:]
CHECKS = 0
FAILS = []
SECTION = ["-"]


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append((SECTION[0], msg))


BETA = (1 + math.sqrt(57)) / 30
LNB = math.log(1 / BETA)
KAPPA_LO, KAPPA_HI = 3.162e-9, 3.164e-9
M2 = 46327 / 855
M3 = (1 / 3249 + 185195) / 60


# ------------------------------------------------------------ word utilities
def cw(w, n):
    h = len(w)
    ww = w * (1 + n // h + 1)
    return [ww[i:i + n] for i in range(h)]


def cnt(w, n):
    return Counter(cw(w, n))


def ham(a, b):
    return sum(x != y for x, y in zip(a, b))


def prim(w):
    h = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, h) if h % d == 0)


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


CODE = {"A": 0, "C": 1, "G": 2, "T": 3}


def pack(s):
    v = 0
    for ch in s:
        v = (v << 2) | CODE[ch]
    return v


def mask01(n):
    return int("01" * n, 2) if n else 0


def hamp(x, y, m):
    z = x ^ y
    return bin((z | (z >> 1)) & m).count("1")


def det_int(M):
    n = len(M)
    if n == 0:
        return 1
    A = [r[:] for r in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def member(w, L):
    """BEST singleton criterion (Lemma A of nstar8): primitive and
    T_r prod (outdeg - 1)! = prod m_e!."""
    if len(w) < L or not prim(w):
        return False
    c = cnt(w, L)
    verts = sorted({x[:-1] for x in c} | {x[1:] for x in c})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    out = [0] * n
    A = [[0] * n for _ in range(n)]
    for x, m in c.items():
        u, v = idx[x[:-1]], idx[x[1:]]
        out[u] += m
        A[u][v] += m
    lap = [[(out[i] if i == j else 0) - A[i][j] for j in range(n)]
           for i in range(n)]
    ec = det_int([r[1:] for r in lap[1:]])
    for d in out:
        ec *= math.factorial(d - 1)
    pr = 1
    for m in c.values():
        pr *= math.factorial(m)
    return ec == pr


# --------------------------------------------- Theorem ELL (as implemented)
class ELL:
    """Operation count of Theorem ELL of fast-pair-likelihood-506.md, with
    the lists found by brute force (equivalent to the dictionary)."""

    def __init__(self, c, L, l, e, Rcl, eta):
        self.L, self.l, self.e, self.s = L, l, e, L // l
        self.h = sum(c.values())
        X = sorted(c, key=lambda z: (-c[z], z))
        self.W = len(X)
        self.mL, self.ml = mask01(L), mask01(l)
        P = {z: pack(z) for z in X}
        self.P = P
        un = set(X)
        self.cl = []
        for z in X:
            if z not in un:
                continue
            mem = [u for u in X if u in un and hamp(P[u], P[z], self.mL) <= Rcl]
            for u in mem:
                un.discard(u)
            self.cl.append((z, mem))
        self.mu = [sum(1 + hamp(P[z], P[u], self.mL) for u in mem)
                   for z, mem in self.cl]
        self.pat = [[{pack(u[b * l:(b + 1) * l]) for u in mem}
                     for b in range(self.s)] for _, mem in self.cl]
        self.Rcert = self.s * (e + 1) - 1
        D = 0
        while self.h * 57.0 ** (-(D + 1)) > eta:
            D += 1
        self.Delta = D

    def query(self, y):
        L, l, e, s = self.L, self.l, self.e, self.s
        lst, F = 0, set()
        for b in range(s):
            yb = pack(y[b * l:(b + 1) * l])
            for i, pt in enumerate(self.pat):
                for u in pt[b]:
                    if hamp(u, yb, self.ml) <= e:
                        lst += 1
                        F.add(i)
                        break
        ops = L + s + lst + sum(L + self.mu[i] for i in F)
        py = pack(y)
        dmin = min((hamp(self.P[u], py, self.mL) for i in F
                    for u in self.cl[i][1]), default=None)
        fb = (not F) or dmin + self.Delta > self.Rcert
        if fb:
            ops += self.W * L
        return ops, F, fb


def channel(x, rng):
    return "".join(rng.choice([a for a in "ACGT" if a != ch])
                   if rng.random() < 1 / 20 else ch for ch in x)


def plant(x, d, rng):
    pos = rng.sample(range(len(x)), d)
    y = list(x)
    for p in pos:
        y[p] = rng.choice([a for a in "ACGT" if a != y[p]])
    return "".join(y)


# ------------------------------------------------------------------- [A]
def robbins_window(L, w):
    p = 1 / 20
    v = L * p * (1 - p)
    return w * math.exp(1 / (12 * L)) / math.sqrt(2 * math.pi * (v - 1))


def binom_pmf_max(L):
    p = Fr(1, 20)
    best = 0.0
    k = (L + 1) // 20
    for j in range(max(0, k - 3), min(L, k + 3) + 1):
        lv = (math.lgamma(L + 1) - math.lgamma(j + 1) - math.lgamma(L - j + 1)
              + j * math.log(1 / 20) + (L - j) * math.log(19 / 20))
        best = max(best, math.exp(lv))
    return best


def D0_bound(B):
    return math.ceil((math.log(2) + 0.5 * math.log(8) + 1.5 * math.log(B)) / LNB)


def zlevels(L, B, beta=2.09e7):
    th = 64 * KAPPA_HI * L
    return (math.sqrt(beta * L) - 1 - th / 2) / (2 * D0_bound(B) + 1)


def block_A():
    # beta and the radius coefficients
    check(abs(BETA - 0.2849942) < 1e-6, "beta")
    check(1.2552 < LNB < 1.2553, "ln(1/beta)")
    c1 = 1.5 / LNB
    c0 = (math.log(2) + 0.5 * math.log(8)) / LNB
    check(c1 < 1.19495 and c0 < 1.38047, "D* coefficients")
    # Robbins bound on the largest binomial pmf (mode argument), exact pmf
    for L in (60, 200, 1000, 5000, 20000):
        mx = binom_pmf_max(L)
        check(mx <= robbins_window(L, 1), "Robbins pmf bound L=%d" % L)
    check(robbins_window(5.5e8, 8) < 6.3e-4, "omega(8) at 5.5e8")
    # NET(3) radius coefficients (repair R-RLS-5: 1/ln(1/beta) = 0.796631...)
    check(1 / LNB <= 0.7967 and (math.log(2) + 0.5 * math.log(16)) / LNB <= 1.66,
          "D1* coefficients 0.7967, 1.66")
    # NET-DN table (k = 1, beta = 2.09e7, Delta h >= 1); repairs R-RLS-1, R-RLS-2
    table = {1e20: (932301, 1864602, 3.97e8), 1e30: (634405, 1268812, 2.70e8),
             1e100: (193179, 386359, 8.23e7)}
    for B, (v1, v2, v3) in table.items():
        z = zlevels(5.5e8, B)
        check(z >= v1, "NET-DN at L=5.5e8, B=%g" % B)
        check(zlevels(2.2e9, B) >= v2, "NET-DN at L=2.2e9, B=%g" % B)
        check(zlevels(1e14, B) >= v3, "NET-DN at L=1e14, B=%g" % B)
        # (2 D_0 + 1) zlevels = sqrt(beta L) - 1 - 32 kappa L is concave in
        # sqrt(L), so on [5.5e8, Lmax] its minimum is at an endpoint
        Lmax = min(B, 2e21)
        check(zlevels(Lmax, B) >= v1, "NET-DN at the upper end L=%g, B=%g" % (Lmax, B))
        if B > 1e22:
            # beyond about 2.04e21 the bound is vacuous (the range is needed)
            check(zlevels(1e22, B) < 0, "NET-DN vacuous at L=1e22, B=%g" % B)
    # NET-DN2 example and short units (repair R-RLS-3)
    d0 = D0_bound(1e20)
    r = zlevels(1e9, 1e20) * (2 * d0 + 1) / (999 + 2 * d0 + 1)
    check(129773 < r < 1.3e5, "NET-DN2 example: more than 1.29e5 sites")
    for B in table:
        d0 = D0_bound(B)
        for L in (5.5e8, min(B, 2e21)):
            r = zlevels(L, B) * (2 * d0 + 1) / (99 + 2 * d0 + 1)
            check(r > 1.6e5, "units <= 100: more than 1.6e5 sites, B=%g" % B)
    for B, lo in ((1e20, 9.6e4), (1e100, 6.8e4)):
        d0 = D0_bound(B)
        r = zlevels(5.5e8, B) * (2 * d0 + 1) / (999 + 2 * d0 + 1)
        check(lo < r < 1e5, "units <= 1000 at L = 5.5e8: only about %g sites" % lo)
    # D* is not within 1e-6 of an integer for the tabulated B (ceil safe)
    for B in table:
        x = (math.log(2) + 0.5 * math.log(8) + 1.5 * math.log(B)) / LNB
        check(abs(x - round(x)) > 1e-6, "ceil margin")
    # SH constants
    cw_max = 2 * (1 + math.sqrt(1 + 0.01)) ** 2
    check(cw_max < 8.04, "c_w <= 8.04")
    coef = (M2 - 1) / (2 * 8.04)
    check(coef > 3.307, "Gamma coefficient")
    G0 = 0.0111 * 3e14
    Lr1 = 3.4e6
    nd = (Lr1 - 7) * (3 * Lr1 - 11) / 32 + Lr1
    check(3.307 * nd > G0, "(R1) threshold for SH")
    check(abs(M2 - 54.18362) < 1e-4 and abs(M3 - 3086.583) < 1e-2, "M2, M3")
    # thresholds quoted for MK(4) and SH(3)
    def ndf(L):
        G = -(-L // 4)
        n = (L - 1) // 2 - G
        return n * G + n * (n - 1) // 2 + L
    for L in list(range(580, 3000, 7)) + [10 ** 4, 10 ** 5, 10 ** 6]:
        check((1 - robbins_window(L, 8)) * 0.99 * ndf(L) > 20 * L, "SH tau > 20L")
    for L in list(range(32000, 200000, 997)) + [10 ** 6, 10 ** 9]:
        check((1 - robbins_window(L, 64)) * 64 * (L - 8) > 20 * L, "MK t=6 cheapness")
    check(robbins_window(5.5e8, 8 * 302) < 0.19, "omega for t = 300")
    for t in (5, 50, 300):
        L = 5.5e8
        check((1 - 0.19) * 2 ** t * (L - t - 2) > 20 * L, "MK residual range")
    check(0.989 * (1 / 32) * 3 > 0.092 and 1 - 6.3e-4 - 0.01 > 0.989, "SH 0.092")


# ------------------------------------------------------------------- [B]
def block_B():
    from collections import defaultdict
    ub = 1 if MUTATE else 2
    for alpha, hmax in (("AC", 12), ("ACG", 7), ("ACGT", 6)):
        for h in range(3, hmax + 1):
            words = ["".join(t) for t in itertools.product(alpha, repeat=h)]
            for L in range(2, min(h, 6) + 1):
                groups = defaultdict(set)
                for w in words:
                    groups[tuple(sorted(cnt(w, L).items()))].add(canon(w))
                for cl in groups.values():
                    single = len(cl) == 1 and prim(next(iter(cl)))
                    for c in cl:
                        if prim(c) and len(set(cw(c, L - 1))) == h:
                            check(single, "Lemma U %s L=%d" % (c, L))
                    if single:
                        c = next(iter(cl))
                        ws = set(cw(c, L))
                        pre = Counter(x[:-1] for x in ws)
                        suf = Counter(x[1:] for x in ws)
                        check(max(pre.values()) <= ub and max(suf.values()) <= 2,
                              "Lemma A1 %s L=%d" % (c, L))


# ------------------------------------------------------------------- [C]
def MK(t, L, r=None):
    codes = ["".join(p) for p in itertools.product("CG", repeat=t)]
    if r:
        codes = codes[:r]
    M = L - 2 * t - 4
    return "".join("A" * M + "T" + c + "T" for c in codes)


def block_C():
    # brute-force fibre of the smallest instance (t = 1, L = 7, h = 8)
    S = MK(1, 7)
    c = cnt(S, 7)
    rot = {S[i:] + S[:i] for i in range(len(S))}
    others = 0
    for tup in itertools.product("ACGT", repeat=len(S)):
        u = "".join(tup)
        if u not in rot and cnt(u, 7) == c:
            others += 1
    check(others == 0, "MK brute fibre")
    for t, L in ((1, 7), (1, 10), (2, 13), (2, 16), (3, 17)):
        S = MK(t, L)
        check(len(set(cw(S, L - 1))) == len(S), "MK distinct (L-1)-windows")
        check(member(S, L), "MK BEST member t=%d L=%d" % (t, L))
    rng = random.Random(7)
    dbound_fac = 2 if MUTATE else 4
    for t, L in ((2, 40), (2, 120), (3, 60), (3, 160), (4, 100)):
        S = MK(t, L)
        h = len(S)
        check(len(set(cw(S, L - 1))) == h, "MK distinct (L-1)-windows")
        ws = cw(S, L)
        X = sorted(set(ws))
        check(len(X) == h, "MK W = h")
        mL = mask01(L)
        PX = [pack(x) for x in X]
        maxd = max(hamp(a, b, mL) for a in PX for b in PX)
        check(maxd <= dbound_fac * (t + 2), "MK distance bound t=%d L=%d" % (t, L))
        check(max(sum(ch != "A" for ch in x) for x in X) <= 2 * (t + 2),
              "MK non-A count")
        P = L - t - 2
        M = L - 2 * t - 4
        for l in (2, 4, 6):
            if l > M:
                continue
            for b in range(L // l):
                n_all_A = sum(1 for x in X if x[b * l:(b + 1) * l] == "A" * l)
                check(n_all_A >= h * (M - l + 1) / P - 1e-9, "MK block collisions")
        if L >= 100:
            for (l, e, Rcl) in ((4, 1, 0), (8, 2, 4), (12, 3, 16)):
                E = ELL(Counter(ws), L, l, e, Rcl, (49 / 225) * h ** -4)
                w = 4 * (t + 2)
                for k in range(12):
                    x = ws[rng.randrange(h)]
                    y = channel(x, rng) if k < 8 else plant(x, max(0, E.Rcert - w - rng.randrange(3)), rng)
                    d = ham(x, y)
                    ops, F, fb = E.query(y)
                    if d <= E.Rcert - w or d > E.Rcert + w:
                        check(fb or len(F) == len(E.cl), "MK all clusters found")
                        check(ops >= E.W, "MK ops >= W")


# ------------------------------------------------------------------- [D]
def SH_defect(L):
    G = -(-L // 4)
    n = (L - 1) // 2 - G
    gaps = [G + i for i in range(n)]
    return "C" + "".join("A" * (g - 1) + "C" for g in gaps), gaps


def SH_counts(L, R):
    """Window counts of A^R w (R >= L) without building the word."""
    w, _ = SH_defect(L)
    s = "A" * L + w + "A" * L
    c = Counter(s[i:i + L] for i in range(len(s) - L + 1) if "C" in s[i:i + L])
    c["A" * L] += R - L + 1
    return c


def compressed_reads(L):
    """Reads over {A, C, O} (O = G or T, weight 2 each)."""
    return list(itertools.product((0, 1, 2), repeat=L))


def sh_laws(L, h, cS):
    """q_A and Q (law of the n_d defect windows) on compressed reads."""
    kk = {(0, "A"): 57, (1, "A"): 1, (2, "A"): 1,
          (0, "C"): 1, (1, "C"): 57, (2, "C"): 1}
    defect = [x for x in cS if "C" in x]
    nd = len(defect)
    out = []
    for y in compressed_reads(L):
        mult = 2 ** y.count(2)
        qa = 1.0
        for yi in y:
            qa *= kk[(yi, "A")] / 60
        Q = 0.0
        for x in defect:
            v = 1.0
            for yi, xi in zip(y, x):
                v *= kk[(yi, xi)] / 60
            Q += v
        out.append((mult, qa, Q / nd))
    return out, nd


def block_D():
    cmax_claim = 3 if MUTATE else 4
    for L in (13, 15, 17, 20, 24, 28, 40, 60, 101):
        w, gaps = SH_defect(L)
        check(len(gaps) >= 1 and len(set(gaps)) == len(gaps)
              and 2 * max(gaps) <= L - 3, "SH gaps")
        nd = len(w) - 1 + L
        check(nd >= (L - 7) * (3 * L - 11) / 32 + L, "SH n_d lower bound")
        check(len(w) > L / 2, "SH: DP gate fails (span > L/2)")
        for R in ((L, L + 1, L + 4) if L <= 28 else (L, 3 * L)):
            S = "A" * R + w
            g = "A" * (R + 1) + w
            cS, cg = cnt(S, L), cnt(g, L)
            diff = {k: cg[k] - cS.get(k, 0) for k in set(cg) | set(cS)
                    if cg[k] != cS.get(k, 0)}
            check(diff == {"A" * L: 1}, "SH c_g - c_S")
            check(sum(1 for x in cS if "C" in x) == nd, "SH n_d")
            check(max(x.count("C") for x in cS) <= cmax_claim, "SH c_max")
            check(math.gcd(len(S), len(g)) == 1, "SH gcd")
            if L <= 28:
                check(member(S, L) and member(g, L), "SH BEST member L=%d R=%d" % (L, R))
    # exact D_B, chi, T3 on compressed reads; bounds of Proposition SH
    for L in (9, 10):
        cS = SH_counts(L, L)
        laws, nd = sh_laws(L, None, cS)
        chi = sum(m * Q * Q / qa for m, qa, Q in laws) - 1
        T3 = sum(m * Q ** 3 / qa ** 2 for m, qa, Q in laws)
        cmx = max(x.count("C") for x in cS)
        check(chi >= (M2 - 1) / nd * (1 - 1e-12), "chi lower bound")
        check(chi <= M2 ** cmx - 1 + 1e-9, "chi upper bound")
        check(T3 <= M3 ** cmx * (1 + 1e-12), "T3 bound")
        hSH = max(2 * nd * nd * M2 ** 4 / (KAPPA_LO * L),
                  nd * nd * M3 ** 4 / (M2 - 1), 2 * nd)
        for h in (10 ** 4, 10 ** 8, int(hSH) + 1, 10 * int(hSH)):
            a, b, wgt = 1 - nd / h, nd / h, 1 / (h + 1)
            H2 = 0.0
            for m, qa, Q in laws:
                qs = a * qa + b * Q
                dq = wgt * b * (qa - Q)
                qg = qs + dq
                H2 += 0.5 * m * dq * dq / (math.sqrt(qg) + math.sqrt(qs)) ** 2
            DB = -math.log1p(-H2)
            check(DB <= b * b * chi / (2 * a * (h + 1) ** 2) * (1 + 1e-9), "SH D_B upper")
            cwv = 2 * (1 + math.sqrt(1 + wgt / a)) ** 2
            Gam = DB * (h * (h + 1)) ** 2
            check(Gam >= nd * nd * chi * chi / (cwv * (chi + b * T3)) * (1 - 1e-9),
                  "SH Gamma lower")
            if h > hSH:
                check(DB < KAPPA_LO * L / (h + 1) ** 3, "SH near-twin")
                check(Gam >= (M2 - 1) * nd / (2 * cwv) * (1 - 1e-9), "SH Gamma >= 3.3 n_d")
        # spread: exact beta_T for both truths at h = hSH (count formulas)
        h = int(hSH) + 1
        mC = sum(1 for ch in SH_defect(L)[0] if ch == "C")
        defect = [x for x in cS if "C" in x]
        for hT in (h, h + 1):
            ex = sum(x.count("C") for x in defect) / hT
            ex2 = sum(x.count("C") ** 2 for x in defect) / hT
            varC = ex2 - ex * ex
            betaT = 4 * mC * mC * varC / (L * 2 * mC * mC)
            check(betaT <= 32 * nd / (h * L) * (1 + 1e-12), "SH spread bound")
            check((1 + betaT) * (h / (h + 1)) ** 2 < 2.1e7, "SH Corollary A")
    # per-read ELL lower bound ops >= n_d
    rng = random.Random(11)
    for L, R in ((40, 160), (60, 240)):
        c = SH_counts(L, R)
        nd = sum(1 for x in c if "C" in x)
        h = sum(c.values())
        defect = [x for x in c if "C" in x]
        for (l, e, Rcl) in ((4, 1, 0), (6, 1, 4), (10, 2, 8)):
            E = ELL(c, L, l, e, Rcl, (49 / 225) * h ** -4)
            for k in range(14):
                x = "A" * L if k < 10 else rng.choice(defect)
                if k < 6:
                    y = channel(x, rng)
                else:
                    y = plant("A" * L, max(0, E.Rcert - 4 - rng.randrange(4)), rng) if k < 10 else channel(x, rng)
                d = ham("A" * L, y)
                ops, F, fb = E.query(y)
                if d <= E.Rcert - 4 or d > E.Rcert + 4:
                    check(ops >= nd, "SH ops >= n_d")


# ------------------------------------------------------------------- [E]
def all_reads(L):
    return ["".join(t) for t in itertools.product("ACGT", repeat=L)]


def Qint(c, L, Rd):
    p = [57 ** (L - d) for d in range(L + 1)]
    return [sum(m * p[ham(x, y)] for x, m in c.items()) for y in Rd]


def exact_DB(cS, h, cg, hg, L, Rd):
    QS, Qg = Qint(cS, L, Rd), Qint(cg, L, Rd)
    den = Decimal(60) ** L
    hd, hgd = Decimal(h), Decimal(hg)
    H2 = sum(((Decimal(a) / hd).sqrt() - (Decimal(b) / hgd).sqrt()) ** 2
             for a, b in zip(QS, Qg)) / (2 * den)
    return float(-(1 - H2).ln()), QS


NET_RECORDS = []
NET3 = [0, 0.0]


def net_check(cS, h, cg, hg, L, Rd, tag):
    dh = hg - h
    Ep = {z: cg[z] - cS.get(z, 0) for z in cg if cg[z] > cS.get(z, 0)}
    N = list(Ep)
    Em = sum(Ep.values())
    db, QS = exact_DB(cS, h, cg, hg, L, Rd)
    Dstar = (math.log(2) + 0.5 * math.log(8 * h * len(N) * Em / dh)) / LNB
    bound = 64 * h * hg * hg * db / dh ** 2
    dist = {x: min(ham(x, z) for z in N) for x in cS}
    p = [57 ** (L - d) for d in range(L + 1)]
    Nu = [sum(m * p[ham(z, y)] for z, m in Ep.items()) for y in Rd]
    den = 60 ** L
    for D in range(1, L + 1):
        X = {x: m for x, m in cS.items() if dist[x] >= D}
        cX = sum(X.values())
        if cX == 0:
            continue
        Mu = [sum(m * p[ham(x, y)] for x, m in X.items()) for y in Rd]
        tau = Fr(dh * cX, 8 * h)
        inA = [cX * nu <= tau * mu for nu, mu in zip(Nu, Mu)]
        KEA = Fr(sum(nu for nu, a in zip(Nu, inA) if a), den)
        muAc = Fr(sum(mu for mu, a in zip(Mu, inA) if not a), den * cX)
        qSA = Fr(sum(q for q, a in zip(QS, inA) if a), den * h)
        check(KEA <= tau, "NET: K E+(A) <= tau")
        mk = float(tau) ** -0.5 * BETA ** D * math.sqrt(len(N) * Em * len(X))
        check(float(muAc) <= mk * (1 + 1e-12) + 1e-300, "NET: Markov step")
        check(qSA >= Fr(cX, h) * (1 - muAc), "NET: q_S(A) >= (c_X/h) mu_X(A)")
        dl2 = max(2 * float(KEA) / dh, 32 * hg * hg * db / dh ** 2)
        check(float(qSA) <= dl2 * (1 + 1e-9), "NET: Lemma DL(2)")
        if D == 1:
            # part (2), heavy windows (repair R-RLS-10)
            for x, m in cS.items():
                if m > bound:
                    Dx = (math.log(2) + 0.5 * math.log(8 * h * len(N) * Em / (dh * m))) / LNB
                    check(dist[x] < Dx, "NET(2): heavy window near N")
        applic = D >= Dstar or MUTATE
        NET_RECORDS.append((tag, D, Dstar, cX / bound))
        if applic:
            check(cX <= bound * (1 + 1e-9), "NET count bound %s D=%d" % (tag, D))
    # part (3), mutual net: windows of one word far from all windows of the
    # other have total count <= 9.572 |word| D_B, for D >= D1*
    for cU, hU, cV, hV in ((cg, hg, cS, h), (cS, h, cg, hg)):
        Qv = [sum(m * p[ham(x, y)] for x, m in cV.items()) for y in Rd]
        D1 = (math.log(2) + 0.5 * math.log(16 * hU * len(cV))) / LNB
        dV = {x: min(ham(x, z) for z in cV) for x in cU}
        for D in range(1, L + 1):
            X = {x: m for x, m in cU.items() if dV[x] >= D}
            cX = sum(X.values())
            if cX == 0:
                continue
            Mu = [sum(m * p[ham(x, y)] for x, m in X.items()) for y in Rd]
            tau = Fr(cX * hV, 16 * hU)
            inA = [cX * qv <= tau * mu for qv, mu in zip(Qv, Mu)]
            qVA = Fr(sum(q for q, a in zip(Qv, inA) if a), den * hV)
            muAc = Fr(sum(mu for mu, a in zip(Mu, inA) if not a), den * cX)
            check(qVA <= tau / hV, "NET(3): q_V(A) <= tau/|V|")
            mk = float(tau) ** -0.5 * BETA ** D * math.sqrt(len(cV) * hV * len(X))
            check(float(muAc) <= mk * (1 + 1e-12) + 1e-300, "NET(3): Markov step")
            if D >= D1 and not MUTATE:
                NET3[0] += 1
                NET3[1] = max(NET3[1], cX / (9.572 * hU * db))
                check(cX <= 9.572 * hU * db * (1 + 1e-9), "NET(3) count bound")
    return Ep, Dstar


def homo_counts(u, R, L):
    s = "A" * L + u + "A" * L
    c = Counter(s[i:i + L] for i in range(len(s) - L + 1) if s[i:i + L] != "A" * L)
    c["A" * L] += R - L + 1
    return c


PAIRS_F = []


def block_E():
    rng = random.Random(1)
    for L in (4, 5, 6):
        Rd = all_reads(L)
        for trial in range(36 if L < 6 else 14):
            mode = rng.random()
            if mode < 0.7:
                h = rng.randint(L, 10)
                S = "".join(rng.choice("ACGT") for _ in range(h))
                if mode < 0.4:
                    ins = "".join(rng.choice("ACGT") for _ in range(rng.randint(1, 3)))
                else:
                    k = rng.randint(1, 3)
                    i = rng.randrange(h)
                    ins = (S + S)[i:i + k]
                pos = rng.randrange(h)
                g = S[:pos] + ins + S[pos:]
            else:
                S = "A" * rng.randint(L, 12) + "".join(rng.choice("CGT") for _ in range(rng.randint(1, 3)))
                g = "A" + S
            Ep, Dstar = net_check(cnt(S, L), len(S), cnt(g, L), len(g), L, Rd, "rand")
            PAIRS_F.append((S, g, L, Ep, Dstar))
    for L in (5, 6):
        Rd = all_reads(L)
        for trial in range(10):
            h = rng.randint(L, 9)
            S = "".join(rng.choice("ACGT") for _ in range(h))
            g = "".join(rng.choice("ACGT") for _ in range(h + rng.randint(1, 3)))
            net_check(cnt(S, L), len(S), cnt(g, L), len(g), L, Rd, "unrelated")
        for u in ("C", "CC", "CAC", "CGT", "CACC"):
            for Rr in (20, 2000, 200000, 20000000):
                net_check(homo_counts(u, Rr, L), Rr + len(u),
                          homo_counts(u, Rr + 1, L), Rr + len(u) + 1, L, Rd, "homo")
    app = [r for r in NET_RECORDS if r[1] >= r[2]]
    check(len(app) >= 25, "NET: enough applicable cases")
    check(MUTATE or NET3[0] >= 15, "NET(3): enough applicable cases")


# ------------------------------------------------------------------- [F]
def block_F():
    used = 0
    for S, g, L, Ep, Dstar in PAIRS_F:
        h, hg = len(S), len(g)
        c1S, c1g = Counter(S), Counter(g)
        g0 = math.gcd(h, hg)
        a, b = h // g0, hg // g0
        f = {x: b * c1S.get(x, 0) - a * c1g.get(x, 0) for x in "ACGT"}
        if all(v == 0 for v in f.values()):
            continue  # letter laws equal: k >= 2, not the k = 1 corollary
        D = max(f.values()) - min(f.values())
        Phi = sum(v * v for v in f.values())
        N = list(Ep)
        Z = {sum(f[ch] for ch in z) for z in N}
        D0 = math.ceil(Dstar)
        for T in (S, g):
            ws = cw(T, L)
            Wv = [sum(f[ch] for ch in x) for x in ws]
            mean = sum(Wv) / len(Wv)
            var = sum((v - mean) ** 2 for v in Wv) / len(Wv)
            far = sum(1 for x in ws if min(ham(x, z) for z in N) >= D0)
            lip = 1 if MUTATE else D
            near_lvl = all(min(abs(v - zz) for zz in Z) <= lip * (D0 - 1)
                           for x, v in zip(ws, Wv)
                           if min(ham(x, z) for z in N) < D0)
            check(near_lvl, "NET-DN: Lipschitz step")
            rhs = (2 * math.sqrt(var) - D * (1 + far / 2)) / (2 * D * D0 + D)
            check(len(Z) >= rhs - 1e-9, "NET-DN chain")
            # NET-BG spread bound with x0 = any gained window
            z0 = N[0]
            r = max(ham(z0, z) for z in N)
            eps = sum(1 for x in ws if min(ham(x, z) for z in N) >= D0) / len(ws)
            betaT = var / (L * Phi)
            check(betaT <= 4 * ((r + D0 - 1) ** 2 + eps * L * L) / L + 1e-12,
                  "NET-BG spread bound")
            used += 1
    check(used >= 40, "NET-DN: enough k = 1 cases")


def main():
    for tag, fn in (("A", block_A), ("B", block_B), ("C", block_C),
                    ("D", block_D), ("E", block_E), ("F", block_F)):
        SECTION[0] = tag
        fn()
    if FAILS:
        per = Counter(t for t, _ in FAILS)
        print("FAILED: %d of %d checks (%s)" % (len(FAILS), CHECKS, ", ".join(
            "[%s] %d" % (t, per[t]) for t in sorted(per))))
        seen = set()
        for t, m in FAILS:
            key = (t, m.split(" ")[0] + " " + m.split(" ")[1] if " " in m else m)
            if key not in seen:
                seen.add(key)
                print("   [%s] %s" % (t, m))
        sys.exit(1)
    app = [r for r in NET_RECORDS if r[1] >= r[2]]
    print("[E] NET: %d (pair, D) cases, %d with D >= D*, largest c_X/bound "
          "there %.3f; largest at D < D* %.1f"
          % (len(NET_RECORDS), len(app), max(r[3] for r in app),
             max(r[3] for r in NET_RECORDS if r[1] < r[2])))
    print("[E] NET(3): %d applicable (word, D) cases, largest c_X/bound %.3f"
          % (NET3[0], NET3[1]))
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
