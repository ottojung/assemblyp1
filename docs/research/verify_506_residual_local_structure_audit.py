#!/usr/bin/env python3
"""Independent audit checker for residual-local-structure-506.md (#506,
exactly epsilon = 1/20).

Written from the note's statements only; it shares no code with the note's
verifier.  Standard library only; run with `python3 -I`.  Prints a line
starting "OK:" on success and exits 1 on any failure.  `--mutate` replaces
claims by false stronger variants (see MUTATIONS below: Lemma A1 with 1 for 2; MK
maximal distance 3(t+2) - 1; SH at most 3 C per window; Lemma NET(1) with
64/50 for 64; NET-DN's Lipschitz step without D; the table entry 8.24e7) and must then fail
with exit status 1.

Sections:
  [K]   constants in Fraction / 60-digit Decimal arithmetic: beta, ln(1/beta),
        the D*, D1* and 9.572 constants, theta, the NET-DN table (as lower
        bounds, with the repaired entry 8.23e7) and its valid range in L
        (endpoint argument by concavity; vacuity above ~2.04e21), the
        NET-DN2 example (129,773 sites, repaired from 1.3e5) and the
        short-unit site counts, NET-BG's numbers, the SH constants and the
        MK / SH cost thresholds.
  [ROB] the binomial window bound omega_L(w) <= w e^{1/(12L)} /
        sqrt(2 pi (19L/400 - 1)) against exact Fraction binomial laws.
  [U]   Lemma U and Lemma A1 by brute-force fibres (grouping all words of
        a length by their cyclic L-spectrum).
  [MK]  marker members: fibres by Eulerian-path enumeration (no BEST
        determinant), distances, non-A counts, block collisions, and the
        per-read ELL lower bound ops >= W on an independent ELL.
  [SH]  sparse homopolymer pairs: construction for every L = 13..160,
        fibres by enumeration, gain, n_d, C counts, DP span, gcd, spread
        beta_T exactly, chi by brute force against the closed formula,
        exact H^2 / D_B (Decimal) at h >= h_SH: near-twin and
        Gamma >= 3.307 n_d; ops >= n_d on the independent ELL.
  [NET] Lemma NET (1), (2), (3) on exact read laws (integer weights over
        all 4^L reads, D_B in 60-digit Decimal) for tandem duplications,
        random insertions, homopolymer pairs with runs up to 5e7, and
        unrelated pairs; also the homopolymer violation profile below D*.
  [DN]  NET-DN's chain, NET-DN2's chain and NET-BG's spread bound on the
        k = 1 pairs of [NET].
"""
import itertools
import math
import random
import sys
from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 60
MUT = "--mutate" in sys.argv[1:]
N_OK = 0
BAD = []
SEC = ["?"]
INFO = []


def ok(c, m):
    global N_OK
    N_OK += 1
    if not c:
        BAD.append("[%s] %s" % (SEC[0], m))


# ----------------------------------------------------------------- helpers
def dsqrt(x):
    return Decimal(x).sqrt()


BETA_D = (1 + dsqrt(57)) / 30
LNIB_D = -(BETA_D.ln())
BETA_F = float(BETA_D)
LNIB_F = float(LNIB_D)
KAP_LO, KAP_HI = Decimal("3.162e-9"), Decimal("3.164e-9")


def windows(w, L):
    n = len(w)
    ww = w + w[:L]
    while len(ww) < n + L:
        ww += w
    return [ww[i:i + L] for i in range(n)]


def spec(w, L):
    return Counter(windows(w, L))


def rot_min(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    return all(w[d:] + w[:d] != w for d in range(1, n))


def hd(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def fibre_by_paths(c, L, cap=10 ** 6):
    """All cyclic words (as min rotations) with cyclic L-spectrum c, by
    extending a fixed start window letter by letter (no BEST)."""
    h = sum(c.values())
    start = min(c)
    rem = Counter(c)
    rem[start] -= 1
    out = set()
    word = list(start)
    steps = [0]

    def rec():
        steps[0] += 1
        if steps[0] > cap:
            raise RuntimeError("cap")
        if len(word) == h:
            # close: the L-1 wrap windows must be exactly what remains
            s = "".join(word)
            wr = Counter((s + s[:L - 1])[i:i + L] for i in range(h - L + 1, h))
            if all(rem[k] == v for k, v in wr.items()) and sum(rem.values()) == sum(wr.values()):
                out.add(rot_min(s))
            return
        suf = "".join(word[len(word) - L + 1:]) if L > 1 else ""
        for a in "ACGT":
            x = suf + a
            if rem.get(x, 0) > 0:
                rem[x] -= 1
                word.append(a)
                rec()
                word.pop()
                rem[x] += 1

    if h < L:
        return None
    rec()
    return out


def is_member(w, L):
    if len(w) < L or not primitive(w):
        return False
    fb = fibre_by_paths(spec(w, L), L)
    return fb == {rot_min(w)}


# --------------------------------------------- independent ELL op counter
class Filt:
    def __init__(self, c, L, l, e, Rcl):
        self.L, self.l, self.e = L, l, e
        self.s = L // l
        self.Rcert = self.s * (e + 1) - 1
        order = sorted(c, key=lambda z: (-c[z], z))
        self.W = len(order)
        left = list(order)
        self.cls = []
        taken = set()
        for z in order:
            if z in taken:
                continue
            mem = [u for u in order if u not in taken and hd(u, z) <= Rcl]
            taken.update(mem)
            self.cls.append((z, mem, sum(1 + hd(z, u) for u in mem)))
        self.blocks = [[set(u[b * l:(b + 1) * l] for u in mem) for b in range(self.s)]
                       for _, mem, _ in self.cls]
        h = sum(c.values())
        eta = F(49, 225) / F(h + 1) ** 4
        Dl = 0
        while F(h, 57 ** (Dl + 1)) > eta:
            Dl += 1
        self.Dl = Dl

    def ops(self, y):
        L, l, e, s = self.L, self.l, self.e, self.s
        Fs = set()
        lst = 0
        for b in range(s):
            yb = y[b * l:(b + 1) * l]
            for i, bl in enumerate(self.blocks):
                if any(hd(u, yb) <= e for u in bl[b]):
                    lst += 1
                    Fs.add(i)
        cost = L + s + lst + sum(L + self.cls[i][2] for i in Fs)
        dmin = min((hd(u, y) for i in Fs for u in self.cls[i][1]), default=None)
        fb = dmin is None or dmin + self.Dl > self.Rcert
        if fb:
            cost += self.W * L
        return cost, fb, len(Fs)


def mutate_letter(x, k, rng):
    y = list(x)
    for p in rng.sample(range(len(x)), k):
        y[p] = rng.choice([a for a in "ACGT" if a != y[p]])
    return "".join(y)


def chan(x, rng):
    return "".join(rng.choice([a for a in "ACGT" if a != ch]) if rng.random() < 0.05 else ch
                   for ch in x)


# ------------------------------------------------------------------- [K]
def isqrt_lo(fr):
    """Rational lower bound for sqrt(fr), fr a non-negative Fraction."""
    sc = 10 ** 30
    return F(math.isqrt(fr.numerator * sc * sc // fr.denominator), sc)


def D0_of(B):
    Ds = (Decimal(2).ln() + Decimal(8).ln() / 2 + Decimal("1.5") * Decimal(B).ln()) / LNIB_D
    D0 = int(Ds.to_integral_value(rounding="ROUND_CEILING"))
    return Ds, D0


def zbound(L, D0, beta=F(209, 10) * 10 ** 6, kap=F(3164, 10 ** 12)):
    L = F(L)
    return (isqrt_lo(beta * L) - 1 - 32 * kap * L) / (2 * D0 + 1)


def sec_K():
    ok(abs(BETA_D - Decimal("0.284994")) < Decimal("1e-6"), "beta")
    ok(Decimal("1.255285") < LNIB_D < Decimal("1.255286"), "ln(1/beta) = 1.255285...")
    c1 = Decimal("1.5") / LNIB_D
    c0 = (Decimal(2).ln() + Decimal(8).ln() / 2) / LNIB_D
    ok(c1 <= Decimal("1.19495") and c0 <= Decimal("1.38047"), "D* coefficients")
    ok(c1 > Decimal("1.1949") and c0 > Decimal("1.3804"), "D* coefficients sharp")
    d1 = 1 / LNIB_D
    d0 = (Decimal(2).ln() + Decimal(16).ln() / 2) / LNIB_D
    # R-RLS-5: the printed 0.7966 is below 1/ln(1/beta) = 0.796631...
    ok(d1 > Decimal("0.7966") and d1 <= Decimal("0.7967") and d0 <= Decimal("1.66"),
       "D1* coefficients (0.7967 ln B + 1.66)")
    ok(d1 * Decimal(10 ** 100).ln() + d0 > Decimal("0.7966") * Decimal(10 ** 100).ln() + Decimal("1.66"),
       "printed 0.7966 ln B + 1.66 fails at B = 1e100")
    k3 = 4 / (1 - 1 / dsqrt(8)) ** 2
    ok(k3 <= Decimal("9.572") and k3 > Decimal("9.571"), "NET(3) constant 9.572")
    ok((1 - 1 / dsqrt(8)) ** 2 >= Decimal("0.41789"), "0.41789")
    ok(64 * KAP_HI < Decimal("2.03e-7"), "theta coefficient")
    # the NET-DN table: rigorous lower bounds (sqrt rounded down)
    table = {10 ** 20: (57, 932301, 1864602, F(397, 100) * 10 ** 8),
             10 ** 30: (84, 634405, 1268812, F(270, 100) * 10 ** 8),
             10 ** 100: (277, 193179, 386359, F(823, 100) * 10 ** 7)}
    for B, (d0c, v1, v2, v3) in table.items():
        Ds, D0 = D0_of(B)
        ok(D0 == d0c, "D_0 at B=1e%d" % round(math.log10(B)))
        ok(abs(Ds - round(Ds)) > Decimal("1e-3"), "ceiling margin")
        ok(zbound(F(55, 10) * 10 ** 8, D0) >= v1, "table L=5.5e8 B=%g" % B)
        ok(zbound(F(22, 10) * 10 ** 9, D0) >= v2, "table L=2.2e9 B=%g" % B)
        ok(zbound(10 ** 14, D0) >= v3, "table L=1e14 B=%g" % B)
        # R-RLS-1: the bound is a*sqrt(L) - b*L - 1 (concave in sqrt L), so
        # on [5.5e8, Lmax] its minimum is at an endpoint; Lmax = 2e21.
        ok(zbound(2 * 10 ** 21, D0) >= v1, "table holds at L=2e21 B=%g" % B)
        if B > 10 ** 22:
            # the original claim "for every L up to B" is false: vacuous here
            ok(zbound(10 ** 22, D0) < 0, "NET-DN vacuous at L=1e22 B=%g" % B)
    # R-RLS-2: the printed 8.24e7 overstates the bound at (1e14, 1e100)
    z = zbound(10 ** 14, 277)
    ok(z < F(824, 100) * 10 ** 7, "8.24e7 is above the bound (repair R-RLS-2)")
    ok((not MUT) or z >= F(824, 100) * 10 ** 7, "MUT: 8.24e7 as a lower bound")
    INFO.append("[K] NET-DN at (L=1e14, B=1e100): %.6e" % float(z))
    # R-RLS-3: NET-DN2 example and the short-unit site counts
    r = zbound(10 ** 9, 57) * (2 * 57 + 1) / (999 + 2 * 57 + 1)
    ok(r > 129773 and r < 130000, "NET-DN2 example: 129,773 < 1.3e5")
    for B, D0 in ((10 ** 20, 57), (10 ** 30, 84), (10 ** 100, 277)):
        for P, Lv in ((100, F(55, 10) * 10 ** 8), (100, 2 * 10 ** 21)):
            rr = zbound(Lv, D0) * (2 * D0 + 1) / (P - 1 + 2 * D0 + 1)
            ok(rr > 160000, "units <= 100: > 1.6e5 sites, B=%g" % B)
    rr = zbound(F(55, 10) * 10 ** 8, 57) * 115 / (999 + 115)
    ok(rr < 10 ** 5, "units <= 1000 at L=5.5e8, B=1e20: fewer than 1e5")
    ok(rr > 96000, "units <= 1000 at L=5.5e8, B=1e20: more than 9.6e4")
    rr = zbound(F(55, 10) * 10 ** 8, 277) * 555 / (999 + 555)
    ok(68000 < rr < 69000, "units <= 1000 at L=5.5e8, B=1e100: about 6.8e4")
    one = (isqrt_lo(F(209, 10) * 10 ** 6 * 10 ** 9) - 1 - 32 * F(3164, 10 ** 12) * 10 ** 9 - 115)
    ok(one > F(14, 10) * 10 ** 8 and one > 4571 * isqrt_lo(F(10 ** 9)), "one site: unit > 1.4e8")
    # NET-BG numbers
    ok(4 * 1500 ** 2 == 9 * 10 ** 6 and 256 * F(3164, 10 ** 12) * 10 ** 13 <= F(81, 10) * 10 ** 6,
       "NET-BG numbers")
    ok(9 * 10 ** 6 + F(81, 10) * 10 ** 6 <= 21 * 10 ** 6 - 1, "NET-BG total")
    ok(F(119495, 100000) * 1255 <= 1500 and F(119495, 100000) * 2 >= F(238047, 100000),
       "homopolymer: ln B <= 1255 sqrt L - 2 gives D_0 <= 1500 sqrt L")
    ok(256 * F(3164, 10 ** 12) * (2 * 10 ** 13) + 9 * 10 ** 6 > 21 * 10 ** 6,
       "NET-BG does need L <= ~1e13 (R-RLS-4)")
    # SH constants
    M2 = F(46327, 855)
    ok(M2 == F(1, 3420) + F(3249, 60) + F(1, 30), "M2 from the channel")
    M3 = (F(1, 3249) + 185195) / 60
    ok(abs(float(M3) - 3086.58) < 0.01, "M3")
    # c_w with w = 1/(h+1), a >= 99/100 (h >= 100 n_d), h >= 100
    cw = 2 * (1 + dsqrt(1 + Decimal(1) / (Decimal("0.99") * 101))) ** 2
    ok(cw <= Decimal("8.04"), "c_w <= 8.04")
    ok((M2 - 1) / (2 * F(804, 100)) > F(3307, 1000), "3.307")
    G0 = F(33, 10) * 10 ** 12
    Lr = F(34, 10) * 10 ** 6
    ndlo = (Lr - 7) * (3 * Lr - 11) / 32 + Lr
    ok(F(3307, 1000) * ndlo > G0 and F(3307, 1000) * ndlo > F(111, 10000) * 3 * 10 ** 14,
       "(R1) for SH at L >= 3.4e6")
    ok(F(3307, 1000) * (3 * F(32, 10) ** 2 * 10 ** 12 / 32) < F(111, 10000) * 3 * 10 ** 14,
       "threshold 3.4e6 not far from sharp")


# ------------------------------------------------------------------ [ROB]
def omega_bound(L, w):
    return w * math.exp(1 / (12 * L)) / math.sqrt(2 * math.pi * (19 * L / 400 - 1))


def sec_ROB():
    for L in list(range(22, 260)) + [400, 701, 1000]:
        pmf = []
        p, q = F(1, 20), F(19, 20)
        c = 1
        for k in range(L + 1):
            pmf.append(c * p ** k * q ** (L - k))
            c = c * (L - k) // (k + 1)
        mx = max(pmf)
        ok(float(mx) <= omega_bound(L, 1), "Robbins mode bound L=%d" % L)
        for w in (1, 4, 8, 16):
            best = max(sum(pmf[j + 1:j + 1 + w]) for j in range(-1, L))
            ok(float(best) <= omega_bound(L, w) + 1e-15, "omega_L(%d) L=%d" % (w, L))
    ok(omega_bound(5.5e8, 8) < 6.3e-4, "omega(8) at 5.5e8")
    ok(omega_bound(5.5e8, 8 * 302) < 0.19, "omega(2416) at 5.5e8")
    # thresholds: the left sides are increasing in L (omega decreasing,
    # n_d/L and 2^t (L-t-2)/L increasing), so the start points suffice
    def nd(L):
        G = -(-L // 4)
        n = (L - 1) // 2 - G
        return n * G + n * (n - 1) // 2 + L
    ok((1 - omega_bound(580, 8)) * 0.99 * nd(580) > 20 * 580, "SH(3) at L=580")
    ok((1 - omega_bound(580, 8)) * 0.99 * 3 * 580 / 32 > 20, "SH(3) at L=580 via 3L^2/32")
    for L in range(580, 4000):
        ok((1 - omega_bound(L, 8)) * 0.99 * nd(L) > 20 * L, "SH(3) L=%d" % L)
    ok((1 - omega_bound(32000, 64)) * 64 * (32000 - 8) > 20 * 32000, "MK t=6 at 32000")
    for t in range(5, 301):
        L = 5.5e8
        ok((1 - 0.19) * 2 ** t * (L - t - 2) > 20 * L, "MK t=%d" % t)
    ok((1 - 6.3e-4) * 0.99 >= 0.989 and 0.989 * 3 / 32 > 0.092, "SH 0.989 / 0.092")


# -------------------------------------------------------------------- [U]
def sec_U():
    for alpha, hmax in (("AC", 12), ("ACG", 8), ("ACGT", 6)):
        for h in range(2, hmax + 1):
            words = ["".join(t) for t in itertools.product(alpha, repeat=h)]
            for L in range(2, min(h, 7) + 1):
                fib = defaultdict(set)
                for w in words:
                    fib[frozenset(spec(w, L).items())].add(rot_min(w))
                for cl in fib.values():
                    single = len(cl) == 1
                    for w in cl:
                        if not primitive(w):
                            continue
                        member = single
                        dist = len(set(windows(w, L - 1))) == h
                        if dist:
                            ok(member, "Lemma U %s L=%d" % (w, L))
                        if member:
                            ws = spec(w, L)
                            pre = defaultdict(list)
                            suf = defaultdict(list)
                            for x, m in ws.items():
                                pre[x[:-1]].append(m)
                                suf[x[1:]].append(m)
                            lim = 1 if MUT else 2
                            for grp in list(pre.values()) + list(suf.values()):
                                ok(len(grp) <= lim, "A1 at most two %s L=%d" % (w, L))
                                if len(grp) == 2:
                                    ok(min(grp) == 1, "A1 one occurs once %s" % w)


# ------------------------------------------------------------------- [MK]
def MKw(t, L):
    M = L - 2 * t - 4
    return "".join("A" * M + "T" + "".join(c) + "T" for c in itertools.product("CG", repeat=t))


def sec_MK():
    for t, L in ((1, 7), (1, 8), (1, 11), (2, 9), (2, 12), (3, 11)):
        S = MKw(t, L)
        ok(len(S) == 2 ** t * (L - t - 2), "MK length")
        ok(len(set(windows(S, L - 1))) == len(S), "MK distinct (L-1)-windows")
        ok(is_member(S, L), "MK member by enumeration t=%d L=%d" % (t, L))
    rng = random.Random(2024)
    maxd = {}
    for t, L in ((1, 30), (2, 40), (2, 70), (3, 50), (3, 90), (4, 80)):
        S = MKw(t, L)
        ws = windows(S, L)
        X = set(ws)
        ok(len(X) == len(S), "MK W = h")
        ok(max(sum(1 for ch in x if ch != "A") for x in X) <= 2 * (t + 2), "MK non-A")
        md = max(hd(a, b) for a in X for b in X)
        maxd[t] = max(maxd.get(t, 0), md)
        ok(md <= (3 * (t + 2) - 1 if MUT else 4 * (t + 2)), "MK all distances <= 4(t+2), t=%d L=%d" % (t, L))
        P, M = L - t - 2, L - 2 * t - 4
        for l in (1, 3, 5):
            if l > M:
                continue
            for b in range(L // l):
                n = sum(1 for x in X if x[b * l:(b + 1) * l] == "A" * l)
                ok(n * P >= len(S) * (M - l + 1), "MK block collisions")
        if L >= 50:
            for (l, e, Rcl) in ((5, 1, 0), (7, 1, 3), (10, 2, 12)):
                Fl = Filt(Counter(ws), L, l, e, Rcl)
                w = 4 * (t + 2)
                for k in range(10):
                    x = rng.choice(ws)
                    if k < 6:
                        y = chan(x, rng)
                    else:
                        dd = max(0, min(L, Fl.Rcert - w - rng.randrange(2))) if k < 8 else min(L, Fl.Rcert + w + 1 + rng.randrange(2))
                        y = mutate_letter(x, dd, rng)
                    d = hd(x, y)
                    if d <= Fl.Rcert - w or d > Fl.Rcert + w:
                        cost, fb, nf = Fl.ops(y)
                        ok(fb or nf == len(Fl.cls), "MK: all clusters found or fallback")
                        ok(cost >= Fl.W, "MK ops >= W")
    INFO.append("[MK] largest pairwise window distance: %s" % maxd)


# ------------------------------------------------------------------- [SH]
def SHw(L):
    G = (L + 3) // 4
    n = (L - 1) // 2 - G
    gaps = [G + i - 1 for i in range(1, n + 1)]
    w = "C" + "".join("A" * (g - 1) + "C" for g in gaps)
    return w, gaps, n


def sec_SH():
    lim = 3 if MUT else 4
    for L in range(13, 161):
        w, gaps, n = SHw(L)
        ok(n >= 2 and len(set(gaps)) == n and 2 * max(gaps) <= L - 3, "SH gaps L=%d" % L)
        pn = sum(gaps)
        ok(len(w) == pn + 1 and pn > L / 2, "SH span > L/2 (DP gate fails)")
        nd = pn + L
        ok(nd >= F((L - 7) * (3 * L - 11), 32) + L >= F(3 * L * L, 32), "SH n_d bounds")
        for R in (L, L + 3):
            S, g = "A" * R + w, "A" * (R + 1) + w
            cS, cg = spec(S, L), spec(g, L)
            dif = Counter(cg)
            dif.subtract(cS)
            dif = {k: v for k, v in dif.items() if v}
            ok(dif == {"A" * L: 1}, "SH gain")
            dw = [x for x in cS if "C" in x]
            ok(len(dw) == nd and all(cS[x] == 1 for x in dw), "SH defect windows")
            ok(max(x.count("C") for x in dw) <= lim, "SH at most 4 C")
            ok(math.gcd(len(S), len(g)) == 1, "SH gcd")
            # f_* = (h+1) c_S - h c_g on letters, = m_C (e_C - e_A)
            h = len(S)
            f = {a: (h + 1) * S.count(a) - h * g.count(a) for a in "ACGT"}
            ok(f == {"A": -(n + 1), "C": n + 1, "G": 0, "T": 0}, "SH f_*")
            if L <= 19 and R == L:
                ok(is_member(S, L) and is_member(g, L), "SH members L=%d" % L)
    # spread: exact beta_T at h large, against 32 n_d/(h L)
    for L in (13, 20, 33):
        w, gaps, n = SHw(L)
        nd = sum(gaps) + L
        for h in (10 ** 6, 10 ** 9):
            R = h - len(w)
            s = "A" * L + w + "A" * L
            dw = [s[i:i + L] for i in range(len(s) - L + 1) if "C" in s[i:i + L]]
            mC = n + 1
            for hT in (h, h + 1):
                vals = [mC * (2 * x.count("C") - L) for x in dw]
                base = -mC * L
                cntA = hT - len(dw)
                mean = F(sum(vals) + cntA * base, hT)
                var = F(sum(v * v for v in vals) + cntA * base * base, hT) - mean * mean
                bT = var / (L * 2 * mC * mC)
                ok(bT <= F(32 * nd, h * L), "SH spread bound")
    # chi by brute force (compressed reads over A, C, other) against the
    # closed formula, exact Fractions, and exact H^2 / D_B at h >= h_SH
    M2 = F(46327, 855)
    M3 = (F(1, 3249) + 185195) / 60
    for L in (9, 10):
        w, gaps, n = SHw(L)
        s = "A" * L + w + "A" * L
        dw = [s[i:i + L] for i in range(len(s) - L + 1) if "C" in s[i:i + L]]
        nd = len(dw)
        Cp = [frozenset(i for i, ch in enumerate(x) if ch == "C") for x in dw]
        form = sum(M2 ** len(a & b) - 1 for a in Cp for b in Cp) / (nd * nd)
        # integer weights: K(y|x) 60^L = prod (57 on a match, else 1); reads
        # over {0 = A, 1 = C, 2 = G or T (weight 2 each)}
        num2 = 0
        num3 = 0
        laws = []
        for y in itertools.product((0, 1, 2), repeat=L):
            mult = 2 ** y.count(2)
            nA = y.count(0)
            qa = 57 ** nA
            Q = 0
            for cp in Cp:
                v = 1
                for i, yi in enumerate(y):
                    if (yi == 1) if i in cp else (yi == 0):
                        v *= 57
                Q += v
            num2 += mult * Q * Q * 57 ** (L - nA)
            num3 += mult * Q ** 3 * 57 ** (2 * (L - nA))
            laws.append((mult, qa, Q))
        chi = F(num2, nd * nd * 57 ** L * 60 ** L) - 1
        T3 = F(num3, nd ** 3 * 57 ** (2 * L) * 60 ** L)
        ok(chi == form, "SH chi closed formula L=%d" % L)
        ok(chi >= (M2 - 1) / nd and chi <= M2 ** 4 - 1, "SH chi bounds")
        ok(T3 <= M3 ** 4, "SH T3")
        hSH = max(2 * nd * nd * float(M2) ** 4 / (float(KAP_LO) * L),
                  nd * nd * float(M3) ** 4 / float(M2 - 1), 100 * nd)
        for h in (int(hSH) + 1, 7 * int(hSH)):
            a, b, wt = Decimal(1) - Decimal(nd) / h, Decimal(nd) / h, Decimal(1) / (h + 1)
            H2 = Decimal(0)
            den = Decimal(60) ** L
            for mult, qa, Q in laws:
                qaD = Decimal(qa) / den
                QD = Decimal(Q) / (den * nd)
                qs = a * qaD + b * QD
                dq = wt * b * (qaD - QD)
                qg = qs + dq
                H2 += mult * dq * dq / (qs.sqrt() + qg.sqrt()) ** 2 / 2
            DB = H2 + H2 * H2  # -ln(1 - x) <= x + x^2 for x <= 1/2; D_B >= H2
            ok(DB < KAP_LO * L / Decimal(h + 1) ** 3, "SH near-twin L=%d" % L)
            Gam = H2 * (Decimal(h) * (h + 1)) ** 2
            ok(Gam >= Decimal("3.307") * nd, "SH Gamma >= 3.307 n_d L=%d" % L)
            INFO.append("[SH] L=%d h=%.3g Gamma/n_d=%.4f" % (L, h, float(Gam) / nd))
    # per-read ELL lower bound ops >= n_d
    rng = random.Random(99)
    for L in (30, 50):
        w, gaps, n = SHw(L)
        R = 3 * L
        S = "A" * R + w
        c = spec(S, L)
        nd = sum(1 for x in c if "C" in x)
        for (l, e, Rcl) in ((3, 0, 0), (5, 1, 2), (8, 2, 6)):
            Fl = Filt(c, L, l, e, Rcl)
            for k in range(12):
                if k < 6:
                    y = chan("A" * L, rng)
                elif k < 9:
                    y = mutate_letter("A" * L, max(0, min(L, Fl.Rcert - 4 - rng.randrange(3))), rng)
                else:
                    y = mutate_letter("A" * L, min(L, Fl.Rcert + 5 + rng.randrange(3)), rng)
                d = y.count("C") + y.count("G") + y.count("T")
                if d <= Fl.Rcert - 4 or d > Fl.Rcert + 4:
                    cost, fb, nf = Fl.ops(y)
                    ok(cost >= nd, "SH ops >= n_d")


# ------------------------------------------------------------------ [NET]
REC = []
NET3N = [0]
PAIRS = []
HOMO_PROFILE = []


def laws_int(c, reads, L):
    pw = [57 ** (L - d) for d in range(L + 1)]
    return [sum(m * pw[hd(x, y)] for x, m in c.items()) for y in reads]


def bhatt(qS, h, qg, hg, L):
    den = Decimal(60) ** L
    bc = sum((Decimal(a) * Decimal(b) / (Decimal(h) * hg)).sqrt() for a, b in zip(qS, qg)) / den
    return -(bc.ln())


def net_pair(cS, cg, L, reads, tag):
    h, hg = sum(cS.values()), sum(cg.values())
    assert h < hg
    dh = hg - h
    Ep = {}
    for z, m in cg.items():
        if m > cS.get(z, 0):
            Ep[z] = m - cS.get(z, 0)
    N = list(Ep)
    E = sum(Ep.values())
    qS, qg = laws_int(cS, reads, L), laws_int(cg, reads, L)
    DB = bhatt(qS, h, qg, hg, L)
    bound = 64 * Decimal(h) * hg * hg * DB / dh ** 2
    if MUT:
        bound = bound / 50
    Dst = (math.log(2) + 0.5 * math.log(8 * h * len(N) * E / dh)) / LNIB_F
    dN = {x: min(hd(x, z) for z in N) for x in set(cS) | set(cg)}
    worst = 0.0
    viol = []
    for D in range(1, L + 1):
        cX = sum(m for x, m in cS.items() if dN[x] >= D)
        cXg = sum(m for x, m in cg.items() if dN[x] >= D)
        if D >= Dst:
            ok(Decimal(cX) <= bound * (1 + Decimal("1e-12")), "NET(1) S %s D=%d" % (tag, D))
            ok(Decimal(cXg) <= bound * (1 + Decimal("1e-12")), "NET(1) g %s D=%d" % (tag, D))
            if cX:
                worst = max(worst, float(Decimal(cX) / bound))
        if cX and Decimal(cX) > bound:
            viol.append(D)
        ok(cXg <= cX, "NET(1): far windows of g count at most those of S")
    # (2) heavy windows
    for x, m in cS.items():
        if Decimal(m) > bound:
            Dx = (math.log(2) + 0.5 * math.log(8 * h * len(N) * E / (dh * m))) / LNIB_F
            ok(dN[x] < Dx, "NET(2) heavy window %s" % tag)
    # (3) mutual net
    w3 = 0.0
    for cU, hU, cV, hV in ((cS, h, cg, hg), (cg, hg, cS, h)):
        D1 = (math.log(2) + 0.5 * math.log(16 * hU * len(cV))) / LNIB_F
        for D in range(1, L + 1):
            if D < D1:
                continue
            cX = sum(m for x, m in cU.items() if min(hd(x, z) for z in cV) >= D)
            b3 = Decimal("9.572") * hU * DB
            NET3N[0] += 1
            ok(Decimal(cX) <= b3 * (1 + Decimal("1e-12")), "NET(3) %s D=%d" % (tag, D))
            if cX:
                w3 = max(w3, float(Decimal(cX) / b3))
    REC.append((tag, worst, w3, Dst, viol))
    return Ep, Dst, DB


def homo_spec(u, R, L):
    s = "A" * L + u + "A" * L
    c = Counter(s[i:i + L] for i in range(len(s) - L + 1))
    # the circular word has R - L + 1 windows A^L; the flanks of s gave
    # `flank` of them, which are replaced
    flank = sum(1 for i in range(len(s) - L + 1) if s[i:i + L] == "A" * L)
    c["A" * L] += R - L + 1 - flank
    return c


def sec_NET():
    rng = random.Random(4242)
    for L in (3, 4, 5):
        reads = ["".join(t) for t in itertools.product("ACGT", repeat=L)]
        for trial in range(30 if L < 5 else 16):
            h = rng.randint(L, 9)
            S = "".join(rng.choice("ACGT") for _ in range(h))
            mode = trial % 3
            pos = rng.randrange(h)
            if mode == 0:  # tandem duplication
                k = rng.randint(1, 3)
                g = S[:pos] + (S + S)[pos:pos + k] + S[pos:]
            elif mode == 1:  # random insertion
                g = S[:pos] + "".join(rng.choice("ACGT") for _ in range(rng.randint(1, 2))) + S[pos:]
            else:  # unrelated
                g = "".join(rng.choice("ACGT") for _ in range(h + rng.randint(1, 2)))
            Ep, Dst, DB = net_pair(spec(S, L), spec(g, L), L, reads, "rand")
            PAIRS.append((S, g, L, Ep, Dst))
    for L in (4, 5):
        reads = ["".join(t) for t in itertools.product("ACGT", repeat=L)]
        for u in ("G", "CG", "TCT", "GCAT"):
            for R in (10, 1000, 10 ** 5, 5 * 10 ** 7):
                cS, cg = homo_spec(u, R, L), homo_spec(u, R + 1, L)
                ok(sum(cS.values()) == R + len(u) and sum(cg.values()) == R + len(u) + 1, "homo sizes")
                Ep, Dst, DB = net_pair(cS, cg, L, reads, "homo")
                v = REC[-1][4]
                HOMO_PROFILE.append((L, u, R, Dst, max(v) if v else 0))
    app = [r for r in REC if r[1] > 0]
    ok(len(app) >= 20, "NET(1): enough cases with a non-empty far set at D >= D*")
    ok(NET3N[0] >= 30, "NET(3): enough applicable cases")
    INFO.append("[NET] %d pairs; largest c_X/bound at D >= D*: %.3f; NET(3): %.3f"
                % (len(REC), max(r[1] for r in REC), max(r[2] for r in REC)))
    big = [p for p in HOMO_PROFILE if p[2] == 5 * 10 ** 7]
    INFO.append("[NET] homopolymer R=5e7: D* = %.2f, last violating D = %s"
                % (big[0][3], sorted(set(p[4] for p in big))))
    # ratio D*/(ln h/ln M2) on the largest homopolymer cases
    rat = [p[3] / (math.log(p[2]) / math.log(46327 / 855)) for p in big]
    INFO.append("[NET] D*/(ln h/ln M2) at R=5e7: %.2f..%.2f" % (min(rat), max(rat)))
    for p in big:
        ok(p[4] < p[3], "homopolymer violations stay below D*")


# ------------------------------------------------------------------- [DN]
def sec_DN():
    used = 0
    for S, g, L, Ep, Dst in PAIRS:
        h, hg = len(S), len(g)
        G = math.gcd(h, hg)
        f = {a: (hg // G) * S.count(a) - (h // G) * g.count(a) for a in "ACGT"}
        if not any(f.values()):
            continue
        D = max(f.values()) - min(f.values())
        Phi = sum(v * v for v in f.values())
        N = list(Ep)
        Z = sorted({sum(f[ch] for ch in z) for z in N})
        D0 = math.ceil(Dst)
        for T in (S, g):
            ws = windows(T, L)
            Wv = [sum(f[ch] for ch in x) for x in ws]
            dist = [min(hd(x, z) for z in N) for x in ws]
            far = sum(1 for d in dist if d >= D0)
            lip = 1 if MUT else D
            for v, d in zip(Wv, dist):
                if d < D0:
                    ok(min(abs(v - zz) for zz in Z) <= lip * (D0 - 1), "NET-DN Lipschitz")
            n = len(Wv)
            mean = F(sum(Wv), n)
            var = F(sum(v * v for v in Wv), n) - mean * mean
            rng_ = max(Wv) - min(Wv)
            ok(4 * var <= rng_ * rng_, "Popoviciu")
            # range bound with the actual far count
            ok(rng_ <= 2 * D * D0 * len(Z) + (len(Z) + 1) * D + F(D * far, 2), "NET-DN range bound")
            bT = var / (L * Phi)
            z0 = N[0]
            r = max(hd(z0, z) for z in N)
            eps = F(far, n)
            ok(bT <= 4 * ((r + D0 - 1) ** 2 + eps * L * L) / F(L), "NET-BG spread bound")
            used += 1
    ok(used >= 30, "enough k = 1 cases")
    # NET-DN2 chain on seamless multi-site tandem insertions (deterministic)
    rng = random.Random(77)
    cases = 0
    for trial in range(60):
        L = rng.randint(4, 7)
        sites = rng.randint(1, 3)
        parts_S, parts_g, units = [], [], []
        for i in range(sites):
            P = rng.randint(1, 3)
            u = "".join(rng.choice("ACGT") for _ in range(P))
            if not primitive(u):
                continue
            rr = -(-(L - 1) // P) + 1
            sp = "".join(rng.choice("ACGT") for _ in range(rng.randint(L, L + 3)))
            parts_S.append(sp + u * rr)
            parts_g.append(sp + u * (rr + 1))
            units.append(u)
        if not units:
            continue
        S, g = "".join(parts_S), "".join(parts_g)
        cS, cg = spec(S, L), spec(g, L)
        pred = Counter(cS)
        for u in units:
            for x in windows(u, L):
                pred[x] += 1
        ok(pred == cg, "DN2 window identity")
        h, hg = len(S), len(g)
        G = math.gcd(h, hg)
        f = {a: (hg // G) * S.count(a) - (h // G) * g.count(a) for a in "ACGT"}
        if not any(f.values()):
            continue
        D = max(f.values()) - min(f.values())
        for u in units:
            lv = [sum(f[ch] for ch in x) for x in windows(u, L)]
            ok(max(lv) - min(lv) <= min(len(u) - 1, L) * D, "DN2 per-site level interval")
        cases += 1
    ok(cases >= 20, "enough DN2 cases")


MUTATIONS = ("Lemma A1 with 1 for 2; MK distances 3(t+2) - 1; SH at most 3 C; "
             "NET(1) with 64/50 for 64; NET-DN Lipschitz without D; 8.24e7 as a lower bound")


def main():
    for tag, fn in (("K", sec_K), ("ROB", sec_ROB), ("U", sec_U), ("MK", sec_MK),
                    ("SH", sec_SH), ("NET", sec_NET), ("DN", sec_DN)):
        SEC[0] = tag
        fn()
    for line in INFO:
        print(line)
    if BAD:
        per = Counter(b.split("]")[0] + "]" for b in BAD)
        print("FAILED: %d of %d audit checks (%s)" % (len(BAD), N_OK,
              ", ".join("%s %d" % kv for kv in sorted(per.items()))))
        seen = set()
        for b in BAD:
            k = b.split(" D=")[0][:60]
            if k not in seen:
                seen.add(k)
                print("   " + b)
        sys.exit(1)
    print("OK: %d audit checks passed" % N_OK)


if __name__ == "__main__":
    main()
