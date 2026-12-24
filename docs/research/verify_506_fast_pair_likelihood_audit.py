#!/usr/bin/env python3
"""Independent audit checker for fast-pair-likelihood-506.md (#506, epsilon = 1/20).

Written from the note's statements only (no code shared with the note's
verifier).  Standard library; run with `python3 -I`.  Prints "OK: ..." and
exits 0 on success; prints FAILED and exits 1 otherwise.  `--mutate` swaps
five true claims for false stronger ones (radius s(e+1) in [PH]; the
certificate with max instead of the union-bound sum and without the
fallback term in [EXP]; Lemma EX without e^{1/4} and (1+eta)^{n2/2} in
[EX]; Lemma RC without sqrt(1+eta) and with e^{M/2} -> 1 in [RC];
Proposition F1 with 3L for 4L in [F1]); each is caught (exit 1).
`--grid` (slow, numerical, not part of OK) recomputes the section-6 table
with block lengths restricted to the menu grid l <= log_4(B^3), B = h.

Sections
  [K]   constants in Fraction / 60-digit Decimal arithmetic
  [B]   block collision law P_{l,e}(j): DP vs closed form vs brute force,
        monotonicity, union bound
  [PH]  pigeonhole block filter (own implementation, dictionary built by
        neighbourhood enumeration): every window within s(e+1)-1 is found,
        on random and repetitive words, channel reads and planted worst
        reads; tightness at s(e+1)
  [EQ]  q_T/(1+eta) <= q~_T <= q_T in exact integers, deterministic cap 7WL
  [EXP] Theorem ELL(3): EXACT expected operation count (all 4^L reads,
        exact integer weights) <= certificate tau_T^U (exact Fractions),
        both truths; the TV step of Corollary M-ELL
  [MC]  certificate vs a long Monte Carlo at L = 16 (numerical)
  [EX]  Lemma EX / Corollary EX: exact failure probability (multinomial
        enumeration) with both candidates approximated adversarially,
        adversarial rounding and exact ties
  [RC]  Lemma RC: bracket vs exact E e^{-psi/2}, special case at M = 8,
        exact failure probabilities
  [LOC] Lemma LOC (exact over all reads) and Corollary AN (minimizer anchor)
  [SC]  Proposition SC's bound against the exact certificate
  [F1]  Proposition F1 (one-C pairs), exact certificate
  [CL]  Proposition CL: exact expected cost >= the lower bound; Sidon sets
  [CR]  cell-restriction remark: an explicit pair with negative drift
"""
import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

MUT = "--mutate" in sys.argv[1:]
getcontext().prec = 60
NCHK = 0
BAD = []
LET = "ACGT"
CODE = {c: i for i, c in enumerate(LET)}


def ok(cond, msg):
    global NCHK
    NCHK += 1
    if not cond:
        BAD.append(msg)


# ------------------------------------------------------------ encoding
def enc(s):
    v = 0
    for p, ch in enumerate(s):
        v |= CODE[ch] << (2 * p)
    return v


def lowmask(n):
    m = 0
    for p in range(n):
        m |= 1 << (2 * p)
    return m


LOWM = {}


def hd(a, b, n):
    """Hamming distance of two 2-bit-packed words of n letters."""
    if n not in LOWM:
        LOWM[n] = lowmask(n)
    x = a ^ b
    return ((x | (x >> 1)) & LOWM[n]).bit_count()


def cyc_windows(w, L):
    h = len(w)
    ww = (w * ((L // h) + 2))
    return [ww[i:i + L] for i in range(h)]


def window_counts(w, L):
    c = {}
    for z in cyc_windows(w, L):
        c[z] = c.get(z, 0) + 1
    return c


def channel(x, rng):
    out = []
    for ch in x:
        u = rng.random()
        if u < F(57, 60):
            out.append(ch)
        else:
            others = [c for c in LET if c != ch]
            out.append(rng.choice(others))
    return "".join(out)


def channel_fast(x, rng):
    out = []
    for ch in x:
        if rng.random() < 0.95:
            out.append(ch)
        else:
            out.append(rng.choice([c for c in LET if c != ch]))
    return "".join(out)


# ------------------------------------------------------------ exact laws
def binom_pmf(n, p):
    return [F(math.comb(n, i)) * p ** i * (1 - p) ** (n - i) for i in range(n + 1)]


def conv(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


_DL = {}


def dist_law(n, j):
    """Law of d(u, Y) when Y ~ K(.|x), d(x,u) = j, n letters."""
    key = (n, j)
    if key not in _DL:
        _DL[key] = conv(binom_pmf(n - j, F(1, 20)), binom_pmf(j, F(59, 60)))
    return _DL[key]


def P_le(l, j, e):
    law = dist_law(l, j)
    return sum(law[: e + 1], F(0))


def tail_gt(n, j, r):
    if r < 0:
        return F(1)
    law = dist_law(n, j)
    return sum(law[r + 1:], F(0))


# ------------------------------------------------------------ the filter
class ELL:
    def __init__(self, word, L, l, e, Rcl, eta, build_dict=True):
        self.word, self.L, self.l, self.e = word, L, l, e
        self.s = L // l
        self.Rcert = self.s * (e + 1) - 1
        self.h = len(word)
        cnt = window_counts(word, L)
        self.order = sorted(cnt, key=lambda z: (-cnt[z], z))  # A<C<G<T
        self.cnt = cnt
        self.W = len(self.order)
        self.code = {z: enc(z) for z in self.order}
        D = 0
        while F(self.h) / F(57) ** (D + 1) > eta:
            D += 1
        self.Delta = D
        # clusters
        cl_of = {}
        self.cent = []
        for z in self.order:
            if z in cl_of:
                continue
            k = len(self.cent)
            self.cent.append(z)
            cl_of[z] = k
            cz = self.code[z]
            for v in self.order:
                if v not in cl_of and hd(cz, self.code[v], L) <= Rcl:
                    cl_of[v] = k
        self.cl_of = cl_of
        self.mem = [[] for _ in self.cent]
        for z in self.order:
            self.mem[cl_of[z]].append(z)
        # difference lists
        self.diff = {}
        for k, c0 in enumerate(self.cent):
            for z in self.mem[k]:
                self.diff[z] = [(p, z[p]) for p in range(L) if z[p] != c0[p]]
        self.mu = [sum(1 + len(self.diff[z]) for z in self.mem[k]) for k in range(len(self.cent))]
        bm = (1 << (2 * l)) - 1
        self.bm = bm
        self.pat = [[sorted({(self.code[z] >> (2 * b * l)) & bm for z in self.mem[k]})
                     for b in range(self.s)] for k in range(len(self.cent))]
        self.dct = None
        if build_dict:
            self.dct = [dict() for _ in range(self.s)]
            for k in range(len(self.cent)):
                for b in range(self.s):
                    for u in self.pat[k][b]:
                        for v in self.ball(u):
                            self.dct[b].setdefault(v, set()).add(k)

    def ball(self, u):
        l, e = self.l, self.e
        out = []
        for r in range(e + 1):
            for pos in itertools.combinations(range(l), r):
                for alts in itertools.product((1, 2, 3), repeat=r):
                    v = u
                    for p, a in zip(pos, alts):
                        cur = (v >> (2 * p)) & 3
                        v = (v & ~(3 << (2 * p))) | (((cur + a) & 3) << (2 * p))
                    out.append(v)
        return out

    def lst(self, b, v):
        if self.dct is not None:
            return sorted(self.dct[b].get(v, ()))
        return [k for k in range(len(self.cent))
                if any(hd(u, v, self.l) <= self.e for u in self.pat[k][b])]

    def query(self, y, radius=None):
        """Return (Q, ops, fallback, found) with Q = sum c_z 57^{L-d(z,y)}."""
        L, l = self.L, self.l
        yc = enc(y)
        ops = L + self.s
        Fset = []
        seen = set()
        for b in range(self.s):
            lb = self.lst(b, (yc >> (2 * b * l)) & self.bm)
            ops += len(lb)
            for k in lb:
                if k not in seen:
                    seen.add(k)
                    Fset.append(k)
        dist = {}
        for k in Fset:
            c0 = self.cent[k]
            dc = hd(self.code[c0], yc, L)
            ops += L + self.mu[k]
            for z in self.mem[k]:
                d = dc
                for p, a in self.diff[z]:  # update along the difference list
                    if y[p] == c0[p]:
                        d += 1
                    elif y[p] == a:
                        d -= 1
                dist[z] = d
        R = self.Rcert if radius is None else radius
        if not dist or min(dist.values()) + self.Delta > R:
            ops += self.W * L
            Q = sum(self.cnt[z] * 57 ** (L - hd(self.code[z], yc, L)) for z in self.order)
            return Q, ops, True, set(dist)
        Q = sum(self.cnt[z] * 57 ** (L - d) for z, d in dist.items())
        return Q, ops, False, set(dist)

    def qexact(self, y):
        yc = enc(y)
        return sum(self.cnt[z] * 57 ** (self.L - hd(self.code[z], yc, self.L)) for z in self.order)

    def cap(self):
        return 7 * self.W * self.L

    def certificate(self, Ucnt, mutate=False):
        """tau_T^U of Theorem ELL(3), exact Fraction."""
        L, l, s, e = self.L, self.l, self.s, self.e
        hU = sum(Ucnt.values())
        tau = F(L + s)
        for x, cx in Ucnt.items():
            xc = enc(x)
            inner = F(0)
            for k in range(len(self.cent)):
                pib = []
                for b in range(s):
                    xb = (xc >> (2 * b * l)) & self.bm
                    terms = [P_le(l, hd(xb, u, l), e) for u in self.pat[k][b]]
                    v = max(terms) if mutate else sum(terms, F(0))
                    pib.append(min(F(1), v))
                pi = min(F(1), sum(pib, F(0)))
                inner += sum(pib, F(0)) + pi * (L + self.mu[k])
            dnear = min(hd(xc, self.code[z], L) for z in self.order)
            fb = tail_gt(L, dnear, self.Rcert - self.Delta)
            if not mutate:
                inner += self.W * L * fb
            tau += F(cx, hU) * inner
        return tau


def all_reads(L):
    for t in itertools.product(LET, repeat=L):
        yield "".join(t)


def read_weights(Ucnt, L):
    """Exact integer weights w(y) = sum_x c_U(x) 57^{L-d(x,y)} for all reads."""
    xs = [(enc(x), c) for x, c in Ucnt.items()]
    out = {}
    for y in all_reads(L):
        yc = enc(y)
        out[y] = sum(c * 57 ** (L - hd(xc, yc, L)) for xc, c in xs)
    return out


# ------------------------------------------------------------ words
def rand_word(rng, h, alpha=LET):
    return "".join(rng.choice(alpha) for _ in range(h))


def one_C(h):
    return "A" * (h - 1) + "C"


def cluster_word(m, h):
    P = {2 ** j - 1 for j in range(m)}
    return "".join("C" if i in P else "A" for i in range(h))


def tandem(rng, unit, reps, regions):
    out = ""
    for _ in range(regions):
        u = rand_word(rng, unit)
        out += u * reps
    return out


def debruijn2(r):
    a = [0] * (2 * r)
    seq = []

    def db(t, p):
        if t > r:
            if r % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                db(t + 1, t)
    db(1, 1)
    return "".join("AC"[v] for v in seq)


# ============================================================ [K]
def dexp(x):
    return Decimal(x).exp()


def sec_K():
    D = Decimal
    s57 = D(57).sqrt()
    beta = (1 + s57) / 30
    bc = 2 * (D(57) / 3600).sqrt() + 2 * (D(1) / 3600).sqrt()
    ok(abs(bc - beta) < D(10) ** -55, "[K] beta = sum sqrt(K_a K_b)")
    ok(D("0.284994") < beta < D("0.284995"), "[K] beta value")
    lb = -beta.ln()
    # rho: need (rho+1) lb >= 7 ln B + ln(1000 sqrt2 (225/98)^{3/2})
    const = (D(1000) * D(2).sqrt() * (D(225) / D(98)) ** D("1.5")).ln()
    ok(D("5.58") * lb >= 7, "[K] 5.58 ln(1/beta) >= 7")
    ok(D("6.78") * lb >= const, "[K] 6.78 ln(1/beta) >= constant (%s vs %s)" % (D("6.78") * lb, const))
    for B in list(range(2, 400)) + [2 ** k for k in range(9, 400, 7)]:
        lnB = D(B).ln()
        rho = int((D("5.58") * lnB + D("5.78")).to_integral_value(rounding="ROUND_CEILING"))
        Dlb = D(98) / D(225) / D(B) ** 4
        lhs = (D(2) / Dlb).sqrt() * D(B) * beta ** (rho + 1)
        ok(lhs <= Dlb / 1000, "[K] LOC radius B=%d" % B)
    # Delta: 57^Delta <= 4.6 B^5 (|T| = B worst, eta = (49/225) B^-4)
    for B in list(range(2, 2000)) + [10 ** k for k in range(4, 60)]:
        Dl = 0
        # least Delta with B 57^{-(Delta+1)} <= (49/225) B^{-4}  <=>  225 B^5 <= 49 57^{Delta+1}
        while 225 * B ** 5 > 49 * 57 ** (Dl + 1):
            Dl += 1
        ok(10 * 57 ** Dl <= 46 * B ** 5, "[K] 57^Delta <= 4.6 B^5, B=%d" % B)
    # eta <= D_lb/2 for every pair: lcm(h, h') <= B^2 for h, h' <= B
    for B in range(2, 60):
        for h in range(1, B + 1):
            for h2 in range(1, B + 1):
                ok(math.lcm(h, h2) <= B * B, "[K] lcm <= B^2")
    # Corollary EX arithmetic (3/4) and the robust 1/2 version, 3 <= t <= 20000
    ln2_lo, ln2_hi = F(693147, 10 ** 6), F(693148, 10 ** 6)
    ln64_hi = 6 * ln2_hi
    C = F(3 * 10 ** 14)
    for t in list(range(3, 2000)) + list(range(2000, 20001, 97)):
        base = C * (t - 2) * ln2_lo / 4 - F(1, 2000)
        rhs = t * ln2_hi + ln64_hi + F(1, 4)
        ok(F(3, 4) * base >= rhs, "[K] Cor EX t=%d" % t)
        ok(F(1, 2) * base >= rhs, "[K] RC-version t=%d" % t)
    # Lemma RC special case constants: e^{-4} bracket by Taylor with remainder
    em4_lo, em4_hi = taylor_exp_bracket(-4)
    e4_lo, e4_hi = taylor_exp_bracket(4)
    c_clip = 2 * em4_hi / (1 - em4_hi) ** 2
    ok(c_clip <= F(383, 10000), "[K] 2e^-4/(1-e^-4)^2 <= 0.0383")
    ok(e4_hi <= F(546, 10), "[K] e^4 <= 54.6")
    c_tot = c_clip + e4_hi / 500
    ok(c_tot <= F(1475, 10000), "[K] 0.0383 + 54.6/500 <= 0.1475")
    # (1 + D/4)(1 - D + D^2/2) + c D <= 1 - D/2 on (0, 0.2]:  divide by D:
    # g(D) = D/4 + D^2/8 - (0.25 - c) <= 0, increasing, check at D = 1/5
    Dm = F(1, 5)
    ok(Dm / 4 + Dm ** 2 / 8 + c_tot - F(1, 4) <= 0, "[K] RC bracket closed form")
    # and the requirement H^2 <= D, sqrt(1+eta) <= 1 + eta/2 <= 1 + D/4 are standard
    # abort constants
    ok((2 * ln2_lo - 1) * 4 / 14 >= F(11, 100), "[K] (2 ln2 - 1) 4/14 >= 0.11")
    v5 = F(45472, 855)
    cB_lo = ln2_lo / (684 * v5)
    cB_hi = ln2_hi / (684 * v5)
    kap_hi = F(1808, 100) / (C * cB_lo)
    kap_lo = F(1808, 100) / (C * cB_hi)
    ok(F(3162, 10 ** 12) < kap_lo and kap_hi < F(3164, 10 ** 12), "[K] kappa in (3.162, 3.164)e-9")
    ok(49 * 2 * kap_hi <= F(1, 10 ** 6), "[K] 7 sqrt(2 kappa) <= 1e-3")
    ok(C * cB_lo > F(5715, 1000) * 10 ** 9, "[K] C c_B > 5.715e9")
    # n_2/B > 10^9 t : (C c_B B^3 t/L - 1/B)/2 with B > L >= 1, B >= 2
    for B in (2, 3, 10, 10 ** 6):
        for t in (3, 10, 1000):
            L = B - 1
            ok((C * cB_lo * F(B) ** 3 * t / L - F(1, B)) / 2 > F(10 ** 9) * t, "[K] n2/B")
    # deterministic cap 2L + 4WL + W <= 7WL (W, L >= 1): 3WL - 2L - W >= 2W - 2 >= 0
    for W in range(1, 60):
        for L in range(1, 60):
            ok(2 * L + 4 * W * L + W <= 7 * W * L, "[K] cap")
    # the abort cap of Corollary M-ELL is 2 n2 mu_pair <= 8 c_g n2 L (note says 4)
    cg = 20
    mu_pair = 2 * (cg + cg)  # in units of L, taus at the gate
    ok(2 * mu_pair == 8 * cg, "[K] 2 mu_pair = 8 c_g L at the gate (note's 4 c_g is a slip)")


def taylor_exp_bracket(x, terms=40):
    """Rigorous Fraction bracket of e^x for |x| <= 4."""
    x = F(x)
    s = F(0)
    term = F(1)
    for k in range(terms):
        s += term
        term = term * x / (k + 1)
    # remainder |x|^n/n! * e^{|x|} <= |x|^n/n! * 60
    rem = abs(x) ** terms / math.factorial(terms) * 60
    return s - rem, s + rem


# ============================================================ [B]
def sec_B():
    for l in range(1, 5):
        for j in range(l + 1):
            for e in range(l + 1):
                # brute force over all 4^l block reads: source x = A^l, u differs in first j
                x = "A" * l
                u = "C" * j + "A" * (l - j)
                tot = F(0)
                for y in all_reads(l):
                    pr = F(1)
                    for a, b in zip(x, y):
                        pr *= F(57, 60) if a == b else F(1, 60)
                    if sum(1 for a, b in zip(u, y) if a != b) <= e:
                        tot += pr
                ok(tot == P_le(l, j, e), "[B] brute l=%d j=%d e=%d" % (l, j, e))
    # DP over positions vs closed form, l <= 14
    for l in range(1, 15):
        for j in range(l + 1):
            dp = [F(1)]
            for p in range(l):
                q = F(59, 60) if p < j else F(1, 20)
                nd = [F(0)] * (len(dp) + 1)
                for i, v in enumerate(dp):
                    nd[i] += v * (1 - q)
                    nd[i + 1] += v * q
                dp = nd
            ok(dp == dist_law(l, j), "[B] DP l=%d j=%d" % (l, j))
    for l in range(1, 21):
        for e in range(l + 1):
            prev = F(2)
            for j in range(l + 1):
                p = P_le(l, j, e)
                ok(p <= prev, "[B] monotone")
                prev = p
                if j >= e:
                    ok(p <= F(math.comb(j, e)) / F(60) ** (j - e), "[B] union bound")
    # tail monotone in distance (used for phi_T(x) at the nearest window)
    for n in range(1, 25):
        for r in range(-1, n + 1):
            vals = [tail_gt(n, j, r) for j in range(n + 1)]
            ok(all(vals[i] <= vals[i + 1] for i in range(n)), "[B] tail monotone n=%d r=%d" % (n, r))


# ============================================================ [PH]
def sec_PH(rng):
    words = []
    for L in (24, 40, 64):
        words.append(("random", rand_word(rng, 150), L))
        words.append(("tandem", tandem(rng, 7, 6, 4), L))
        words.append(("one-C", one_C(L + 5), L))
        words.append(("cluster", cluster_word(5, 80), L))
        words.append(("debruijn", debruijn2(6) * 2, L))
        words.append(("binary", rand_word(rng, 120, "AC"), L))
    miss_at_plus1 = 0
    for name, w, L in words:
        for (l, e) in ((4, 0), (5, 1), (8, 2), (6, 3)):
            if L // l < 1:
                continue
            T = ELL(w, L, l, e, 2, F(1, 10 ** 6), build_dict=False)
            s, R = T.s, T.Rcert
            for trial in range(40):
                z = rng.choice(T.order)
                kind = trial % 4
                if kind == 0:
                    y = channel_fast(z, rng)
                elif kind == 3:
                    y = rand_word(rng, L)
                else:
                    # planted: e+1 mismatches in s-1 blocks, e in one block, +tail
                    yl = list(z)
                    light = rng.randrange(s)
                    for b in range(s):
                        k = e if b == light else e + 1
                        if kind == 2:
                            k = e + 1  # d = s(e+1): beyond the radius
                        for p in rng.sample(range(b * l, (b + 1) * l), min(k, l)):
                            yl[p] = rng.choice([c for c in LET if c != yl[p]])
                    for p in range(s * l, L):
                        if rng.random() < 0.5:
                            yl[p] = rng.choice([c for c in LET if c != yl[p]])
                    y = "".join(yl)
                Q, ops, fb, found = T.query(y)
                yc = enc(y)
                need = [v for v in T.order if hd(T.code[v], yc, L) <= R]
                ok(all(v in found for v in need), "[PH] completeness %s L=%d l=%d e=%d" % (name, L, l, e))
                if MUT:
                    need2 = [v for v in T.order if hd(T.code[v], yc, L) <= R + 1]
                    ok(all(v in found for v in need2), "[PH-mut] radius s(e+1)")
                if kind == 2 and e + 1 <= l and z not in found:
                    miss_at_plus1 += 1
                ok(ops <= T.cap(), "[PH] cap")
    ok(miss_at_plus1 > 0, "[PH] radius s(e+1) is not covered (tightness seen)")
    return miss_at_plus1


# ============================================================ [EQ]
def sec_EQ(rng):
    cases = []
    for L in (5, 6):
        cases += [("random", rand_word(rng, 30), L), ("one-C", one_C(L + 3), L),
                  ("cluster", cluster_word(3, 2 * (3 + L) + 2), L),
                  ("tandem", tandem(rng, 3, 4, 3), L), ("debruijn", debruijn2(4) * 2, L)]
    n = 0
    for name, w, L in cases:
        for (l, e, Rcl) in ((2, 0, 0), (2, 1, 1), (3, 1, 2), (1, 0, 0)):
            for eta in (F(49, 225) / F(len(w)) ** 4, F(1, 10), F(1, 3)):
                T = ELL(w, L, l, e, Rcl, eta)
                for y in all_reads(L):
                    Q, ops, fb, found = T.query(y)
                    Qx = T.qexact(y)
                    ok(Q <= Qx and Qx <= (1 + eta) * Q, "[EQ] sandwich %s L=%d" % (name, L))
                    ok(ops <= T.cap(), "[EQ] cap %s" % name)
                    if fb:
                        ok(Q == Qx, "[EQ] fallback exact")
                    n += 1
    return n


# ============================================================ [EXP]
def sec_EXP(rng):
    rows = []
    pairs = []
    L = 6
    pairs.append(("random", rand_word(rng, 20), rand_word(rng, 23), L))
    pairs.append(("one-C", one_C(L + 2), one_C(L + 3), L))
    pairs.append(("cluster m=3", cluster_word(3, 20), cluster_word(3, 21), L))
    pairs.append(("tandem", tandem(rng, 3, 4, 2), tandem(rng, 3, 5, 2), L))
    pairs.append(("debruijn r=3", debruijn2(3) * 3, debruijn2(3) * 4, L))
    L7 = 7
    pairs.append(("random L7", rand_word(rng, 26), rand_word(rng, 27), L7))
    pairs.append(("binary L7", rand_word(rng, 25, "AC"), rand_word(rng, 26, "AC"), L7))
    worst_ratio = 0.0
    for name, w1, w2, L in pairs:
        c1, c2 = window_counts(w1, L), window_counts(w2, L)
        W1 = read_weights(c1, L)
        W2 = read_weights(c2, L)
        tot1 = len(w1) * 60 ** L
        tot2 = len(w2) * 60 ** L
        # TV(q1, q2) exactly
        tv = F(0)
        for y in W1:
            tv += abs(F(W1[y], tot1) - F(W2[y], tot2))
        tv /= 2
        params = [(2, 1, 0), (2, 1, 1), (3, 1, 2), (2, 0, 0), (3, 2, 1)]
        for (l, e, Rcl) in params:
            for eta in (F(1, 10), F(49, 225) / F(max(len(w1), len(w2))) ** 4):
                for T_w, Tc in ((w1, c1), (w2, c2)):
                    T = ELL(T_w, L, l, e, Rcl, eta)
                    ops = {y: T.query(y)[1] for y in W1}
                    for U_w, Uc, Wt, tot in ((w1, c1, W1, tot1), (w2, c2, W2, tot2)):
                        Eops = F(sum(ops[y] * Wt[y] for y in Wt), tot)
                        tau = T.certificate(Uc, mutate=MUT)
                        ok(Eops <= tau, "[EXP] %s T=%s U=%s (l,e,Rcl)=%s E=%.3f tau=%.3f" % (
                            name, "w1" if T_w is w1 else "w2", "w1" if U_w is w1 else "w2",
                            (l, e, Rcl), float(Eops) / L, float(tau) / L))
                        worst_ratio = max(worst_ratio, float(Eops / tau))
                        if U_w is T_w:
                            tauTT = tau
                    # TV step: E_U ops_T <= E_T ops_T + (T_max) TV  (ops in [0, cap])
                    U_other = (w2, W2, tot2) if T_w is w1 else (w1, W1, tot1)
                    Wt_T = W1 if T_w is w1 else W2
                    tot_T = tot1 if T_w is w1 else tot2
                    E_T = F(sum(ops[y] * Wt_T[y] for y in Wt_T), tot_T)
                    E_U = F(sum(ops[y] * U_other[1][y] for y in U_other[1]), U_other[2])
                    ok(E_U <= E_T + T.cap() * tv, "[EXP] TV step %s" % name)
                    rows.append((name, (l, e, Rcl), float(E_T) / L, float(tauTT) / L))
    return worst_ratio, rows


# ============================================================ [MC]
def sec_MC(rng):
    out = []
    L, l, e = 16, 4, 1
    for name, w in (("random h=60", rand_word(rng, 60)), ("tandem", tandem(rng, 3, 3, 5) + rand_word(rng, 5))):
        for Rcl in (0, 2):
            T = ELL(w, L, l, e, Rcl, F(49, 225) / F(len(w)) ** 4)
            tau = T.certificate(T.cnt)
            xs = [z for z in cyc_windows(w, L)]
            vals = []
            for _ in range(3000):
                y = channel_fast(rng.choice(xs), rng)
                vals.append(T.query(y)[1])
            m = sum(vals) / len(vals)
            sd = (sum((v - m) ** 2 for v in vals) / (len(vals) - 1)) ** 0.5
            se = sd / len(vals) ** 0.5
            ok(m <= float(tau) + 4 * se, "[MC] %s Rcl=%d mean=%.2f tau=%.2f" % (name, Rcl, m / L, float(tau) / L))
            out.append((name, Rcl, m / L, float(tau) / L, se / L))
    return out


# ============================================================ [EX]
def multinomial_fail(p, score, n, strict_win):
    """Exact Pr[sum score(Y_r) <= 0] (or < 0 if strict_win False) for n i.i.d. draws."""
    N = len(p)
    tot = 0.0
    for comp in compositions(n, N):
        sc = sum(k * s for k, s in zip(comp, score))
        if sc <= 1e-12 if strict_win else sc < -1e-12:
            pr = math.factorial(n)
            for k, pi in zip(comp, p):
                pr = pr / math.factorial(k) * pi ** k
            tot += pr
    return tot


def compositions(n, N):
    if N == 1:
        yield (n,)
        return
    for k in range(n + 1):
        for rest in compositions(n - k, N - 1):
            yield (k,) + rest


def sec_EX(rng):
    worst = 0.0
    for trial in range(250):
        N = rng.randint(2, 5)
        qS = [rng.random() + 0.05 for _ in range(N)]
        sS = sum(qS)
        qS = [v / sS for v in qS]
        qg = [v * math.exp(rng.uniform(-0.6, 0.6)) for v in qS]
        sg = sum(qg)
        qg = [v / sg for v in qg]
        BC = sum(math.sqrt(a * b) for a, b in zip(qS, qg))
        Db = -math.log(BC)
        eta = rng.choice([0.0, Db / 2, 0.05, 0.3])
        for n2 in range(1, 7):
            r = 1 / (4 * n2)
            # truth S, worst case: q~_S = q_S/(1+eta), q~_g = q_g, l^_S rounded down, l^_g up
            score = [math.log(a / (1 + eta)) - r - (math.log(b) + r) for a, b in zip(qS, qg)]
            fail = multinomial_fail(qS, score, n2, True)
            bound = math.exp(0.25) * (1 + eta) ** (n2 / 2) * BC ** n2
            ok(fail <= bound * (1 + 1e-9), "[EX] truth S trial %d n2=%d" % (trial, n2))
            if MUT:
                ok(fail <= BC ** n2 * (1 + 1e-9), "[EX-mut] no e^{1/4}, no (1+eta) factor")
            if bound > 0:
                worst = max(worst, fail / bound)
            # truth g: S declared winner iff sum > 0; failure for g = sum >= 0
            score_g = [math.log(b / (1 + eta)) - r - (math.log(a) + r) for a, b in zip(qS, qg)]
            fail_g = multinomial_fail(qg, score_g, n2, True)
            ok(fail_g <= bound * (1 + 1e-9), "[EX] truth g")
            if eta <= Db / 2:
                ok(bound <= math.exp(0.25) * math.exp(-0.75 * n2 * Db) * (1 + 1e-12), "[EX] Cor EX form")
    # exact ties, eta = 0, no rounding: q_S = (p, 1-p), q_g = (1-p, p)
    for p in (0.3, 0.45, 0.2):
        qS, qg = [p, 1 - p], [1 - p, p]
        BC = 2 * math.sqrt(p * (1 - p))
        sc = [math.log(qS[0] / qg[0]), math.log(qS[1] / qg[1])]
        for n2 in (2, 4, 6, 8):
            fail = multinomial_fail(qS, sc, n2, True)  # ties count as failure
            ok(fail <= math.exp(0.25) * BC ** n2, "[EX] ties p=%g n2=%d" % (p, n2))
            ok(fail <= BC ** n2 + 1e-12, "[EX] ties, plain Chernoff")
    return worst


# ============================================================ [RC]
def rc_psi(a, b, M):
    if a == 0 and b == 0:
        return 0.0
    if b == 0:
        return M
    if a == 0:
        return -M
    return max(-M, min(M, math.log(a / b)))


def sec_RC(rng):
    M = 8.0
    worst = 0.0
    for trial in range(800):
        N = rng.randint(3, 25)
        qS = [rng.random() ** 3 + 1e-3 for _ in range(N)]
        sS = sum(qS)
        qS = [v / sS for v in qS]
        mode = trial % 3
        qg = []
        for v in qS:
            u = rng.random()
            if mode == 0:
                qg.append(v * math.exp(rng.uniform(-0.2, 0.2)))
            elif u < 0.2:
                qg.append(v * rng.choice([1e-6, 1e-4, 0.01]))   # q_g << q_S: clipped side
            elif u < 0.3:
                qg.append(v * rng.choice([100.0, 1e4]))
            else:
                qg.append(v * math.exp(rng.uniform(-1, 1)))
        sg = sum(qg)
        qg = [v / sg for v in qg]
        eta = rng.choice([0.0, 1e-3, 0.1, 1.0])
        bad = set(rng.sample(range(N), rng.randint(0, N // 4)))
        qtS, qtg = [], []
        for i in range(N):
            if i in bad:
                qtS.append(qS[i] * rng.choice([0.0, 1e-12, 0.01]) / (1 + eta))
            else:
                qtS.append(qS[i] / (1 + eta) * rng.choice([1.0, 1.0, rng.uniform(1, 1 + eta)]))
            qtg.append(qg[i] * rng.choice([1.0, rng.random(), 0.0, 1e-9]))
        E = sum(qS[i] * math.exp(-rc_psi(qtS[i], qtg[i], M) / 2) for i in range(N))
        BC = sum(math.sqrt(a * b) for a, b in zip(qS, qg))
        H2 = 1 - BC
        qbad = sum(qS[i] for i in range(N) if qtS[i] < qS[i] / (1 + eta) * (1 - 1e-12))
        rhs = math.sqrt(1 + eta) * BC + 2 * H2 * math.exp(-M / 2) / (1 - math.exp(-M / 2)) ** 2 \
            + math.exp(M / 2) * qbad
        if MUT:
            rhs = BC + 2 * H2 * math.exp(-M / 2) / (1 - math.exp(-M / 2)) ** 2 + qbad
        ok(E <= rhs * (1 + 1e-12) + 1e-15, "[RC] bracket trial %d" % trial)
        worst = max(worst, E / rhs)
        # exact failure probability for small n2 (psi^ rounded adversarially by 1/(2 n2))
        if N <= 6:
            for n2 in range(1, 6):
                sc = [rc_psi(qtS[i], qtg[i], M) - 1 / (2 * n2) for i in range(N)]
                fail = multinomial_fail(qS, sc, n2, True)
                ok(fail <= math.exp(0.25) * rhs ** n2 * (1 + 1e-9), "[RC] exact failure")
    # special case at M = 8: eta = D/2, bad mass = D/500 (adversarial), D <= 0.2
    hits = 0
    for trial in range(3000):
        N = rng.randint(3, 12)
        qS = [rng.random() + 0.02 for _ in range(N)]
        sS = sum(qS)
        qS = [v / sS for v in qS]
        amp = rng.choice([0.05, 0.3, 1.0, 3.0])
        qg = [v * math.exp(amp * rng.uniform(-1, 1)) for v in qS]
        if rng.random() < 0.3:
            i = rng.randrange(N)
            qg[i] *= 1e-5
        sg = sum(qg)
        qg = [v / sg for v in qg]
        BC = sum(math.sqrt(a * b) for a, b in zip(qS, qg))
        Db = -math.log(BC)
        if not (0 < Db <= 0.2):
            continue
        hits += 1
        eta = Db / 2
        # put bad mass D/500 by splitting the cell with the largest q_S into a bad part
        budget = Db / 500
        qtS = [v / (1 + eta) for v in qS]
        qtg = list(qg)
        E = 0.0
        for i in range(N):
            if budget > 0:
                take = min(budget, qS[i])
                budget -= take
                # bad part: q~_S = 0 -> psi = -M ; rest normal
                E += take * math.exp(M / 2)
                rest = qS[i] - take
            else:
                rest = qS[i]
            E += rest * math.exp(-rc_psi(qtS[i], qtg[i], M) / 2)
        ok(E <= math.exp(-Db / 2) * (1 + 1e-12), "[RC] special case D=%.4g" % Db)
    ok(hits > 500, "[RC] special case exercised")
    return worst


# ============================================================ [LOC]
def sec_LOC(rng):
    beta = (1 + math.sqrt(57)) / 30
    worst = 0.0
    for trial in range(10):
        L = rng.choice([4, 5])
        h = rng.randint(L, 11)
        alpha = rng.choice(["ACGT", "AC", "ACG"])
        w = rand_word(rng, h, alpha) if trial % 3 else "A" * (h - 2) + "CA"
        c = window_counts(w, L)
        X = list(c)
        Xc = {z: enc(z) for z in X}
        reads = list(all_reads(L))
        Kint = {y: {z: 57 ** (L - hd(Xc[z], enc(y), L)) for z in X} for y in reads}
        for rho in range(L):
            for eta in (0.5, 0.01):
                avg = 0.0
                for x in X:
                    far = [z for z in X if hd(Xc[x], Xc[z], L) > rho]
                    bnd = eta ** -0.5 * sum(math.sqrt(c[z] / c[x]) * beta ** hd(Xc[x], Xc[z], L) for z in far)
                    prob = 0.0
                    for y in reads:
                        tail = sum(c[z] * Kint[y][z] for z in far)
                        if tail > eta * c[x] * Kint[y][x]:
                            prob += Kint[y][x] / 60 ** L
                    ok(prob <= bnd + 1e-12, "[LOC] (2) %s rho=%d" % (w, rho))
                    if bnd > 0:
                        worst = max(worst, prob / bnd)
                    avg += c[x] / h * prob
                ok(avg <= eta ** -0.5 * len(X) * beta ** (rho + 1) + 1e-12, "[LOC] (3)")
                # Corollary AN with a = nearest window (candidate set = all windows: eps_c = 0)
                for rho_a in range(L):
                    R = rho + rho_a
                    badmass = 0.0
                    epsa = 0.0
                    for x in X:
                        for y in reads:
                            yc = enc(y)
                            dm = min(hd(Xc[z], yc, L) for z in X)
                            a = min((z for z in X if hd(Xc[z], yc, L) == dm))
                            qt = sum(c[z] * Kint[y][z] for z in X if hd(Xc[a], Xc[z], L) <= R)
                            qq = sum(c[z] * Kint[y][z] for z in X)
                            pr = c[x] / h * Kint[y][x] / 60 ** L
                            ok(qt <= qq, "[AN] q~ <= q")
                            if qq > (1 + eta) * qt * (1 + 1e-12):
                                badmass += pr
                            if hd(Xc[a], Xc[x], L) > rho_a:
                                epsa += pr
                    loc = eta ** -0.5 * len(X) * beta ** (rho + 1)
                    sb = sum(c[x] / h * sum(beta ** hd(Xc[x], Xc[z], L) for z in X if hd(Xc[x], Xc[z], L) > rho_a)
                             for x in X)
                    ok(epsa <= sb + 1e-12, "[AN] eps_a bound")
                    ok(badmass <= epsa + loc + 1e-12, "[AN] bad mass")
            if trial > 3:
                break
    return worst


# ============================================================ [SC], [F1], [CL]
def sec_SC(rng):
    n = 0
    for name, w, L in (("random", rand_word(rng, 30), 8), ("one-C", one_C(12), 8),
                       ("random16", rand_word(rng, 40), 16), ("tandem", tandem(rng, 4, 3, 3), 8)):
        for (l, e, Rcl) in ((4, 0, 0), (4, 1, 1), (2, 0, 1)):
            T = ELL(w, L, l, e, Rcl, F(1, 10 ** 4), build_dict=False)
            tau = T.certificate(T.cnt)
            s = T.s
            for j0 in range(e, l + 1):
                eps0 = F(math.comb(j0, e)) / F(60) ** (j0 - e)
                h = T.h
                acc = F(0)
                for x, cx in T.cnt.items():
                    xc = enc(x)
                    for k in range(len(T.cent)):
                        near = any(hd((xc >> (2 * b * l)) & T.bm, u, l) < j0
                                   for b in range(s) for u in T.pat[k][b])
                        if near:
                            acc += F(cx, h) * (s + L + T.mu[k])
                bound = 2 * L + acc + 2 * s * eps0 * T.W ** 2 * (L + 1) + \
                    T.W * L * tail_gt(L, 0, T.Rcert - T.Delta)
                ok(tau <= bound, "[SC] %s (l,e,Rcl,j0)=%s" % (name, (l, e, Rcl, j0)))
                n += 1
    # "in particular" algebra: 2L + (s+L+m) + 2 s eps0 W^2 (L+1) + W L tail <= 6L+1+m
    for _ in range(300):
        L = rng.randint(1, 500)
        s = rng.randint(1, L)
        W = rng.randint(1, 1000)
        m = F(rng.randint(0, 10 ** 4))
        eps0 = F(1, 2 * s * W * W)
        tl = F(1, W)
        ok(2 * L + s + L + m + 2 * s * eps0 * W * W * (L + 1) + W * L * tl <= 6 * L + 1 + m, "[SC] algebra")
    return n


def sec_F1():
    for L in (6, 8, 12):
        for h in (L + 1, L + 2, 2 * L):
            S, g = one_C(h), one_C(h + 1)
            for (l, e, Rcl) in ((2, 1, 1), (3, 1, 1), (4, 1, 3)):
                if L // l < 1:
                    continue
                TS = ELL(S, L, l, e, Rcl, F(1, 10 ** 3), build_dict=False)
                Tg = ELL(g, L, l, e, Rcl, F(1, 10 ** 3), build_dict=False)
                for T in (TS, Tg):
                    ok(T.W == L + 1 and len(T.cent) == 1 and T.cent[0] == "A" * L and T.mu[0] == 2 * L + 1,
                       "[F1] structure L=%d h=%d" % (L, h))
                    for U in (TS, Tg):
                        tau = T.certificate(U.cnt)
                        s = T.s
                        bound = 4 * L + 2 * s + 1 + (L + 1) * L * tail_gt(L, 0, T.Rcert - T.Delta)
                        if MUT:
                            bound = 3 * L + 2 * s + 1 + (L + 1) * L * tail_gt(L, 0, T.Rcert - T.Delta)
                        ok(tau <= bound, "[F1] bound L=%d h=%d" % (L, h))


def sec_CL():
    for m in range(1, 14):
        P = [2 ** j - 1 for j in range(m)]
        diffs = [a - b for a in P for b in P if a != b]
        ok(len(diffs) == len(set(diffs)), "[CL] Sidon m=%d" % m)
    rows = []
    for (m, L, h) in ((3, 6, 18), (3, 6, 25), (3, 7, 20), (2, 5, 14)):
        sm = 2 ** (m - 1) - 1
        nd = sm + L
        w = cluster_word(m, h)
        c = window_counts(w, L)
        Wt = read_weights(c, L)
        tot = h * 60 ** L
        for (l, e, Rcl) in ((2, 1, 0), (2, 1, 3), (3, 2, 1), (1, 0, 0), (2, 1, 1)):
            T = ELL(w, L, l, e, Rcl, F(1, 50))
            Eops = F(sum(T.query(y)[1] * Wt[y] for y in Wt), tot)
            lower = (1 - F(nd, h)) * (1 - tail_gt(L, 0, T.Rcert - m)) * m * (L - sm)
            ok(Eops >= lower, "[CL] m=%d L=%d h=%d (l,e,Rcl)=%s E=%.3f low=%.3f" % (
                m, L, h, (l, e, Rcl), float(Eops), float(lower)))
            rows.append((m, L, h, (l, e, Rcl), float(Eops) / L, float(lower) / L))
    return rows


def sec_CR():
    # q_S, q_g on three reads; cell A = {0}; psi = ln(q_S/q_g) on A, 0 elsewhere
    qS = [F(1, 10), F(5, 10), F(4, 10)]
    qg = [F(3, 10), F(3, 10), F(4, 10)]
    drift = float(qS[0]) * math.log(qS[0] / qg[0])
    ok(drift < 0, "[CR] restricted contest has negative drift under truth S")
    Ee = float(qS[0]) * math.sqrt(qg[0] / qS[0]) + float(qS[1] + qS[2])
    ident = 1 - 0.5 * (math.sqrt(qS[0]) - math.sqrt(qg[0])) ** 2 - float(qS[0] - qg[0]) / 2
    ok(abs(Ee - ident) < 1e-12 and Ee > 1, "[CR] identity and E e^{-psi/2} > 1")


# ============================================================ --grid
def cert_float(T):
    L, l, s, e = T.L, T.l, T.s, T.e
    P = {j: float(P_le(l, j, e)) for j in range(l + 1)}
    tau = L + s
    for x, cx in T.cnt.items():
        xc = enc(x)
        xb = [(xc >> (2 * b * l)) & T.bm for b in range(s)]
        inner = 0.0
        for k in range(len(T.cent)):
            sb = 0.0
            for b in range(s):
                sb += min(1.0, sum(P[hd(xb[b], u, l)] for u in T.pat[k][b]))
            inner += sb + min(1.0, sb) * (L + T.mu[k])
        tau += cx / T.h * inner
    tau += T.W * L * float(tail_gt(L, 0, T.Rcert - T.Delta))
    return tau


def grid_table():
    def best(name, S, L, RCL, ls):
        h = len(S)
        eta = F(49, 225) / F(h) ** 4
        W = len(window_counts(S, L))
        lmax = 0
        while 4 ** (lmax + 1) <= h ** 3:
            lmax += 1
        res = []
        for l in ls:
            if l > lmax:
                continue
            s = L // l
            Delta = ELL(S, L, l, 0, 0, eta, build_dict=False).Delta
            e = next((ee for ee in range(l + 1)
                      if tail_gt(L, 0, s * (ee + 1) - 1 - Delta) <= F(1, 2 * W)), None)
            if e is None:
                continue
            V = sum(math.comb(l, j) * 3 ** j for j in range(e + 1))
            if s * W * V > h ** 3:
                continue
            for R in RCL:
                res.append((cert_float(ELL(S, L, l, e, R, eta, build_dict=False)) / L, l, e, R))
        res.sort()
        print("  %-20s L=%d h=%d W=%d l<=%d  best tau/L, l, e, R_cl = %s" % (name, L, h, W, lmax, res[:1]),
              flush=True)
    rng = random.Random(3)
    for L, h in ((96, 300), (96, 1000)):
        best("random", rand_word(rng, h), L, (0,), (8, 10, 11, 12, 13, 14))
    best("one-C h=400", one_C(400), 96, (1,), (8, 10, 11, 12))
    best("cluster m=5 h=400", cluster_word(5, 400), 96, (0, 5), (8, 10, 11, 12))
    u = debruijn2(7)
    best("deBruijn r=7 k=3", "T" + (u * 3)[1:], 96, (0, 2), (8, 10, 11, 12))


# ============================================================ main
def main():
    if "--grid" in sys.argv[1:]:
        grid_table()
        return
    rng = random.Random(9506)
    sec_K()
    sec_B()
    miss = sec_PH(rng)
    neq = sec_EQ(rng)
    worst_exp, exp_rows = sec_EXP(rng)
    mc = sec_MC(rng)
    w_ex = sec_EX(rng)
    w_rc = sec_RC(rng)
    w_loc = sec_LOC(rng)
    nsc = sec_SC(rng)
    sec_F1()
    cl_rows = sec_CL()
    sec_CR()
    print("[PH] planted reads at distance s(e+1) missed (tightness): %d" % miss)
    print("[EQ] exact sandwich checks over all reads: %d" % neq)
    print("[EXP] max exact E[ops]/tau over all cases: %.4f" % worst_exp)
    for r in exp_rows[::4]:
        print("    %-14s (l,e,Rcl)=%-10s E_T ops/L=%7.3f  tau_T^T/L=%7.3f" % r)
    for r in mc:
        print("[MC] %-12s Rcl=%d mean/L=%.3f tau/L=%.3f se/L=%.3f" % r)
    print("[EX] max exact failure / bound: %.4f" % w_ex)
    print("[RC] max E e^{-psi/2} / bracket: %.4f" % w_rc)
    print("[LOC] max exact prob / bound: %.4f" % w_loc)
    print("[SC] instances: %d" % nsc)
    for r in cl_rows:
        print("[CL] m=%d L=%d h=%d %s  E ops/L=%.3f  lower/L=%.3f" % r)
    if BAD:
        print("FAILED: %d of %d checks; first: %s" % (len(BAD), NCHK, BAD[0]))
        seen = {}
        for b in BAD:
            k = b.split("]")[0] + "]"
            seen[k] = seen.get(k, 0) + 1
        print("  by section: %s" % seen)
        sys.exit(1)
    print("OK: %d audit checks passed" % NCHK)


if __name__ == "__main__":
    main()
