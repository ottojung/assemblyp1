#!/usr/bin/env python3
"""Independent audit checker for spread-gain-506.md (#506, epsilon = 1/20).

Written from scratch for the audit; shares no code with
verify_506_spread_gain.py.  Standard library only; run with `python3 -I`.
Prints a line starting "OK:" on success and exits 1 on any failure.
`--mutate` weakens three proved constants into false ones (Lemma DL(2) 32 -> 1,
Lemma PC factor 2 -> 3, the HCR step without its variance denominator);
the run must then FAIL.

Parts
  [K] constants in Fraction arithmetic (M2, v5, M3, kappa bracket, c_m of
      near-twin-residual section 3, Theorem C3 constants, instance L = 1e9,
      h = 1e50 for m = 9, 10, 12), DN1 level counts with a rigorous grid
      bracket.
  [F] brute-force fibres of the cluster family (all {A,C} words with the
      same number of C's; the spectrum fixes the composition), primitivity,
      window identity c_g = c_S + delta_{A^L}, f_*, Phi, gcd.
  [Q] exact Fraction read laws of small cluster pairs over all 4^L reads:
      mixture identity, chi by direct sum vs offset formula vs C2(1)
      bounds, T3 <= M3^m, C2(2), C2(3) (high-precision Decimal for H^2,
      D_B), C1(4) spread bound.
  [M] Lemma K1 ceiling against exact e(f) of Lemma 3.3 (m = 1) on cluster
      pairs and on random k = 1 pairs; menu max ratio 30.
  [C] Proposition C4 chain, exact: chi^2 of the letter-count law of Q vs
      q_A <= chi^2(Qbar || q_A) (exact hypergeometric) <= closed form;
      law of Y_L equals the law of a uniformly chosen letter of the read.
  [D] Lemma DL(1),(2) exact: all 2^16 events at L = 2 for several pairs,
      threshold and random events at L = 3; with H^2 in place of D_B
      (stronger).
  [P] Lemma PC exhaustively on small cycles.
  [N] Theorem DN proof chain with the exact tail eta_t in place of
      McDiarmid's bound (gained-window tail, far-window count <= M_t,
      component lengths, |Z| formula), McDiarmid itself, shift-by-m step
      for m = 2.
  [T] Corollary DN2 window identity with several insertion sites and the
      level-interval bound.
  [L] Proposition LF(2): e(f) <= 2 D_B(law of F) exactly (Decimal BC).
  [X] L = 9 tables of the note (Gamma, best menu exponent, D_B^F) in floats.
"""
import itertools
import math
import random
import sys
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 70
MUT = "--mutate" in sys.argv[1:]
C32 = 1 if MUT else 32
PCF = 3 if MUT else 2
NCHK = 0
BAD = []
INFO = []


def ok(c, msg):
    global NCHK
    NCHK += 1
    if not c:
        BAD.append(msg)


SIG = "ACGT"
LAM = Fr(14, 15)
KD = Fr(57, 60)
KO = Fr(1, 60)


def K(y, x):
    return KD if y == x else KO


def r_ratio(y):
    return K(y, "C") / K(y, "A")


M2 = sum(K(y, "A") * r_ratio(y) ** 2 for y in SIG)
M3 = sum(K(y, "A") * r_ratio(y) ** 3 for y in SIG)
V5 = sum((K(y, "C") - K(y, "A")) ** 2 / K(y, "A") for y in SIG)
LN2_LO, LN2_HI = Fr(69314718055994, 10 ** 14), Fr(69314718055995, 10 ** 14)
CC = Fr(3 * 10 ** 14)


def cyc_windows(w, L):
    h = len(w)
    ww = w * (L // h + 2)
    return [ww[i:i + L] for i in range(h)]


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    h = len(w)
    return all(h % p or w != w[:p] * (h // p) for p in range(1, h))


def cluster(m, h):
    P = {2 ** j - 1 for j in range(m)}
    return "".join("C" if i in P else "A" for i in range(h))


def dsqrt(x):
    return Decimal(x.numerator).sqrt() / Decimal(x.denominator).sqrt() if isinstance(x, Fr) else Decimal(x).sqrt()


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


# ------------------------------------------------------------------ [K]
def part_K():
    ok(M2 == Fr(46327, 855) and V5 == Fr(45472, 855) and M2 == 1 + V5, "[K] M2, v5")
    ok(M3 == (Fr(1, 3249) + 185195) / 60, "[K] M3")
    ok(M2 ** 3 <= M3 ** 2, "[K] M2^(1/2) <= M3^(1/3)")
    cB_lo = LN2_LO / (684 * V5)
    cB_hi = LN2_HI / (684 * V5)
    kap_lo = Fr(1808, 100) / (CC * cB_hi)
    kap_hi = Fr(1808, 100) / (CC * cB_lo)
    ok(Fr(3162, 10 ** 12) < kap_lo < kap_hi < Fr(3164, 10 ** 12), "[K] kappa bracket")
    # ---- c_m of near-twin-residual section 3
    # sharp constant: (1+beta)Gamma/(N Phi) <= C lambda^{2m} / (8 m (1+m^2) * 4 * 9)
    #   from Theorem A (first form, 8(lam^{2m}beta+m^2)+4.25e-4 <= 8(1+beta)(1+m^2),
    #   nu >= N/m), Lemma LC (n_2 >= C (t-2) ln2 /(4 D_B) - 1/2) and
    #   ln(4k/delta) <= (t+6) ln 2, worst ratio (t-2)/(t+6) = 1/9 at t = 3.
    rows = []
    for m in (1, 5):
        lam2m = LAM ** (2 * m)
        sharp = CC * lam2m / (288 * m * (1 + m * m))
        stated_formula_hi = CC * LN2_HI * lam2m / (Fr(3993, 10) * m * (1 + m * m))
        stated_formula_lo = CC * LN2_LO * lam2m / (Fr(3993, 10) * m * (1 + m * m))
        rows.append((m, float(sharp), float(stated_formula_lo)))
        # stated values 4.5e11 (m=1), 4.0e9 (m=5) agree with the sharp constant,
        # not with the 399.3 formula, which is half of them
        stated = {1: Fr(45, 10) * 10 ** 11, 5: Fr(40, 10) * 10 ** 9}[m]
        ok(abs(sharp / stated - 1) < Fr(1, 50), "[K] stated c_m C equals sharp constant m=%d" % m)
        ok(stated_formula_hi / stated < Fr(51, 100), "[K] 399.3 formula is half the stated value m=%d" % m)
        # 288 ln 2 = 199.63, 576 ln 2 = 399.25
    ok(abs(288 * LN2_LO - Fr(19963, 100)) < Fr(1, 100) and abs(576 * LN2_LO - Fr(39925, 100)) < Fr(1, 100),
       "[K] 288 ln2 = 199.63, 576 ln2 = 399.25")
    INFO.append("c_m C: m=1 sharp %.4g vs 399.3-formula %.4g; m=5 sharp %.4g vs %.4g"
                % (rows[0][1], rows[0][2], rows[1][1], rows[1][2]))
    # verify the sharp condition implies the certificate on a t-grid (worst case
    # e/2 term: e <= 2 D_B and D_B < kappa L/B^3 <= kappa; we use e <= 1e-8)
    for m in (1, 2, 5, 9):
        lam2m = LAM ** (2 * m)
        X = CC * lam2m / (288 * m * (1 + m * m)) * Fr(999, 1000)
        for t in (3, 4, 5, 10, 50, 300):
            # n_2 e >= (C(t-2) ln2 /(4 Gamma) lcm^2 - 1/2) e, with
            # e lcm^2 >= N lam^{2m} Phi/(8 m (1+m^2)(1+beta)) = Gamma lam^{2m}/(8m(1+m^2) X)
            lhs = CC * (t - 2) * LN2_LO / 4 * lam2m / (8 * m * (1 + m * m) * X) - Fr(1, 10 ** 8)
            ok(lhs >= (t + 6) * LN2_HI, "[K] sharp c_m suffices m=%d t=%d" % (m, t))
    # ---- Theorem C3 constants
    G0 = Fr(111, 10000) * CC
    for m in (9, 10, 12):
        val = (M2 ** m - 1) / (Fr(324, 10) * m * m)
        if m == 9:
            ok(Fr(152, 100) * 10 ** 12 < val < Fr(154, 100) * 10 ** 12, "[K] (M2^9-1)/(32.4*81) = 1.53e12")
        ok(val > CC * LAM ** 2 / (288 * 2), "[K] no-go beats c_1 C at m=%d" % m)
    ok((M2 ** 8 - 1) / (Fr(324, 10) * 64) < CC * LAM ** 2 / (288 * 2), "[K] m=8 bound does not refute")
    # 8.01 * 1.01 <= 8.1 and 2 * 8.09 * 2 <= 32.4
    ok(Fr(801, 100) * Fr(101, 100) <= Fr(81, 10) and 4 * Fr(801, 100) * Fr(101, 100) <= Fr(324, 10), "[K] 8.1, 32.4")
    ok(2 * (2 + Fr(1, 1000)) ** 2 <= Fr(801, 100), "[K] c_w <= 8.01")
    ok(Fr(56, 10) * 10 ** 8 * Fr(1000, 1001) ** 2 > Fr(554, 100) * 10 ** 8, "[K] (R2) at L=5.6e8")
    # (R1) for m>=3 at L >= 5.6e8 with L - s >= L/2
    ok(Fr(28, 10) * 10 ** 8 * (M2 ** 3 - 1) > Fr(81, 10) * G0, "[K] (R1) m=3 example")
    ok(Fr(28, 10) * 10 ** 8 * (M2 ** 2 - 1) < Fr(81, 10) * G0, "[K] (R1) fails for m=2 at L=5.6e8 (so 'm>=3')")
    # ---- instance L = 1e9, h = 1e50
    L, h = 10 ** 9, 10 ** 50
    B = h + 1
    for m in (9, 10, 12):
        s = 2 ** (m - 1) - 1
        nd = 2 ** (m - 1) + L - 1
        a = Fr(h - nd, h)
        b = Fr(nd, h)
        w = Fr(1, h + 1)
        thr = max(2 * nd, (4 * M2 ** m + 2 * V5 * m * m) / kap_lo,
                  100 * Fr(nd) ** 3 * M3 ** m / ((L - s) * (M2 ** m - 1)), 1000)
        ok(h >= thr and L >= max(2 ** (m - 1) + 1, 2 * s), "[K] C3 hypotheses at instance m=%d" % m)
        chi_hi = (M2 ** m - 1) / nd + V5 * L * m * m / Fr(nd) ** 2
        chi_lo = (L - s) * (M2 ** m - 1) / Fr(nd) ** 2
        DB_hi = b * b * chi_hi / (2 * a * Fr(h + 1) ** 2)
        ok(DB_hi < kap_lo * L / Fr(B) ** 3, "[K] instance near-twin m=%d" % m)
        theta = b * M3 ** m / chi_lo
        # c_w = 2 (1 + sqrt(1 + w/a))^2 <= 2 (2 + w/(2a))^2
        cw = 2 * (2 + w / (2 * a)) ** 2
        Gam_lo = Fr(nd) ** 2 * chi_lo / (cw * (1 + theta))
        ok(Gam_lo > G0, "[K] instance (R1) m=%d" % m)
        lcm = h * (h + 1)
        ok(L * Fr(lcm) ** 2 / Fr(B) ** 4 > Fr(554, 100) * 10 ** 8, "[K] instance (R2)")
        beta_hi = Fr(2 * m * m * nd, h * L)
        ok((1 + beta_hi) * Fr(L, L) * (Fr(lcm) / Fr(B) ** 2) ** 2 <= 21 * 10 ** 6, "[K] instance B^4 form")
        ratio = Gam_lo / (2 * m * m * L)
        INFO.append("instance m=%d: (1+beta)Gamma/(N Phi) >= %.6g" % (m, float(ratio)))
        # the note states >= 3.1e12, 1.4e14, 2.8e17; the proved bounds are
        # 3.11e12, 1.36e14, 2.78e17 (the last two were rounded up: R-SG-3)
        want = {9: Fr(310, 100) * 10 ** 12, 10: Fr(136, 100) * 10 ** 14, 12: Fr(277, 100) * 10 ** 17}[m]
        ok(ratio >= want, "[K] instance ratio m=%d" % m)
        stated = {9: Fr(31, 10) * 10 ** 12, 10: Fr(14, 10) * 10 ** 14, 12: Fr(28, 10) * 10 ** 17}[m]
        INFO.append("instance m=%d: stated lower bound %s by the proved chain" % (m, "is implied" if ratio >= stated else "is NOT implied (rounded up)"))
        # Lemma K1 ceiling for every menu item: e lcm^2 <= L lam^2 m^2 30 /(8 (1-m/h))
        e_hi = L * LAM ** 2 * m * m * 30 / (8 * (1 - Fr(m, h)))
        lc = CC * e_hi / (4 * Gam_lo)
        if m >= 10:
            ok(lc < 1, "[K] LC route fails m=%d" % m)
        INFO.append("instance m=%d: C e lcm^2/(4 Gamma) <= %.3g" % (m, float(lc)))
        # Gamma^comp upper bound with exp(M2 m^2/L) <= 1 + 2 M2 m^2/L (small argument)
        ex = 1 + 2 * M2 * m * m / L
        Gc = Fr(nd) ** 2 * V5 * m * m * ex / (2 * a * L)
        q = Gam_lo / Gc
        want = {9: None, 10: Fr(10, 10) * 10 ** 13, 12: Fr(209, 100) * 10 ** 16}[m]   # note: 2.1e16 (rounded up)
        if want is not None:
            ok(q >= want, "[K] Gamma/Gamma^comp m=%d" % m)
        INFO.append("instance m=%d: Gamma/Gamma^comp >= %.6g, theta = %.2g" % (m, float(q), float(theta)))
    # ---- DN1 level counts, rigorous on a grid: z(L) = (sqrt(beta L) - u)/(a sqrt(L) + u),
    # u = 1 + M/2, M <= 1.0001 max(1/2, 32 kappa L) + 1/L  (h >= L).  Between grid
    # points L_i <= L <= L_{i+1}: numerator >= sqrt(beta L_i) - u(L_{i+1}),
    # denominator <= a sqrt(L_{i+1}) + u(L_{i+1}).
    kh = float(kap_hi) * (1 + 1e-12)
    beta = 2.09e7
    lam = 14 / 15
    for Bexp, f_all, f_low in ((20, 152, 155), (30, 125, 127), (100, 69, 70)):
        lnB = math.log(8) + 2 * Bexp * math.log(10)
        acoef = (2 / lam) * math.sqrt(2 * lnB) * (1 + 1e-12)
        grid = [5.5e8 * (1e14 / 5.5e8) ** (i / 40000) for i in range(40001)]
        wa, wl = 1e300, 1e300
        for L0, L1 in zip(grid, grid[1:]):
            u = 1 + (1.0001 * max(0.5, 32 * kh * L1) + 1 / L0) / 2
            z = (math.sqrt(beta * L0) * (1 - 1e-12) - u) / (acoef * math.sqrt(L1) + u)
            wa = min(wa, z)
            if L1 <= 2.2e9:
                wl = min(wl, z)
        ok(wa >= f_all and wl >= f_low, "[K] DN1 counts B=1e%d (%.2f, %.2f)" % (Bexp, wa, wl))
        INFO.append("DN1 B=1e%d: |Z| >= %.2f (L in [5.5e8,1e14]), %.2f (L <= 2.2e9)" % (Bexp, wa, wl))
    # DN2: single site needs min(P-1, L) >= sqrt(beta L) - 2u - (2/lam) sqrt(2 L ln) ~ 4500 sqrt(L)
    for Bexp in (20, 100):
        lnB = math.log(8) + 2 * Bexp * math.log(10)
        c = math.sqrt(beta) - (2 / lam) * math.sqrt(2 * lnB)
        ok(4400 < c < 4560, "[K] DN2 single-site unit constant B=1e%d (%.0f)" % (Bexp, c))


# ------------------------------------------------------------------ [F]
def spectrum(w, L):
    return tuple(sorted(cyc_windows(w, L)))


def fibre_AC(h, L, nC, spec):
    out = set()
    for pos in itertools.combinations(range(h), nC):
        if pos[0] != 0:
            continue          # every rotation class has a member with C at 0
        P = set(pos)
        w = "".join("C" if i in P else "A" for i in range(h))
        if spectrum(w, L) == spec:
            out.add(canon(w))
    return out


def part_F():
    nf = 0
    for m in (1, 2, 3, 4):
        s = 2 ** (m - 1) - 1
        for L in range(2 ** (m - 1) + 1, 2 ** (m - 1) + 4):
            for h in range(2 ** (m - 1) + L, 2 ** (m - 1) + L + (5 if m < 4 else 3)):
                S = cluster(m, h)
                fib = fibre_AC(h, L, m, spectrum(S, L))
                ok(fib == {canon(S)}, "[F] fibre m=%d L=%d h=%d" % (m, L, h))
                ok(primitive(S), "[F] primitive")
                g = cluster(m, h + 1)
                d = Counter(cyc_windows(g, L))
                d.subtract(Counter(cyc_windows(S, L)))
                d = {x: c for x, c in d.items() if c}
                ok(d == {"A" * L: 1}, "[F] c_g = c_S + delta")
                nd = sum(1 for x in cyc_windows(S, L) if "C" in x)
                ok(nd == 2 ** (m - 1) + L - 1, "[F] n_d")
                lcm = h * (h + 1) // math.gcd(h, h + 1)
                fs = {x: lcm * (Fr(S.count(x), h) - Fr(g.count(x), h + 1)) for x in SIG}
                ok(math.gcd(h, h + 1) == 1 and fs == {"A": -m, "C": m, "G": 0, "T": 0}, "[F] f_*")
                nf += 1
    # informative: what happens below the stated L-threshold
    extra = []
    for m, L, h in ((3, 4, 8), (3, 4, 9), (4, 8, 16), (4, 7, 15)):
        S = cluster(m, h)
        extra.append((m, L, h, len(fibre_AC(h, L, m, spectrum(S, L)))))
    INFO.append("[F] %d fibres checked; below threshold L <= 2^(m-1): fibre sizes %s" % (nf, extra))


# ------------------------------------------------------------------ [Q]
def read_law(cnt, L):
    """exact q(y) for y in SIG^L from Counter of windows (normalised)."""
    tot = sum(cnt.values())
    q = {}
    for y in itertools.product(SIG, repeat=L):
        v = Fr(0)
        for x, c in cnt.items():
            p = Fr(c)
            for yi, xi in zip(y, x):
                p *= K(yi, xi)
            v += p
        q[y] = v / tot
    return q


def H2_of(p, q):
    s = Decimal(0)
    for k in set(p) | set(q):
        a, b = p.get(k, Fr(0)), q.get(k, Fr(0))
        if a and b:
            s += dsqrt(a * b)
    return 1 - s


def part_Q():
    n = 0
    for (m, L, h) in ((1, 3, 5), (1, 4, 9), (2, 3, 6), (2, 4, 8), (3, 5, 9), (3, 5, 12), (2, 5, 30)):
        S, g = cluster(m, h), cluster(m, h + 1)
        cS, cg = Counter(cyc_windows(S, L)), Counter(cyc_windows(g, L))
        qS, qg = read_law(cS, L), read_law(cg, L)
        qA = read_law(Counter({"A" * L: 1}), L)
        cQ = Counter({x: c for x, c in cS.items() if "C" in x})
        nd = sum(cQ.values())
        Q = read_law(cQ, L)
        ok(all(qg[y] == (h * qS[y] + qA[y]) / (h + 1) for y in qS), "[Q] mixture")
        a, b, w = Fr(h - nd, h), Fr(nd, h), Fr(1, h + 1)
        ok(all(qS[y] == a * qA[y] + b * Q[y] for y in qS), "[Q] q_S = a q_A + b Q")
        chi = sum((Q[y] - qA[y]) ** 2 / qA[y] for y in qS)
        # offset formula
        Cs = [frozenset(i for i, ch in enumerate(x) if ch == "C") for x in cQ.elements()]
        chi_o = sum(M2 ** len(c1 & c2) for c1 in Cs for c2 in Cs) / Fr(nd) ** 2 - 1
        ok(chi == chi_o, "[Q] chi offset formula m=%d L=%d" % (m, L))
        s = 2 ** (m - 1) - 1
        lo = (L - s) * (M2 ** m - 1) / Fr(nd) ** 2
        hi = (M2 ** m - 1) / nd + V5 * L * m * m / Fr(nd) ** 2
        ok(lo <= chi <= hi, "[Q] C2(1) bounds")
        T3 = sum(Q[y] ** 3 / qA[y] ** 2 for y in qS)
        ok(T3 <= M3 ** m, "[Q] T3")
        # C2(2)
        H2 = H2_of(qS, qg)
        DB = -(1 - H2).ln()
        ok(DB <= dec(b * b * chi / (2 * a * (h + 1) ** 2)), "[Q] C2(2) D_B upper")
        chi_gS = sum((qg[y] - qS[y]) ** 2 / qS[y] for y in qS)
        ok(chi_gS <= w * w * b * b * chi / a, "[Q] chi^2(q_g||q_S)")
        # C2(3)
        chi_AS = sum((qA[y] - qS[y]) ** 2 / qS[y] for y in qS)
        ok(chi_AS >= (b * b * chi if MUT else b * b * chi * chi / (chi + b * T3)), "[Q] HCR")
        cw = 2 * (1 + dsqrt(1 + w / a)) ** 2
        ok(H2 >= dec(w * w * chi_AS) / cw * (1 - Decimal(10) ** -50), "[Q] Hellinger step")
        Gam = DB * h * h * (h + 1) * (h + 1)
        ok(Gam >= dec(Fr(nd) ** 2 * chi * chi / (chi + b * T3)) / cw * (1 - Decimal(10) ** -50), "[Q] C2(3) Gamma")
        theta = b * M3 ** m * Fr(nd) ** 2 / ((L - s) * (M2 ** m - 1))
        ok(Gam >= dec((L - s) * (M2 ** m - 1) / (1 + theta)) / cw * (1 - Decimal(10) ** -50), "[Q] C2(3) closed form")
        # C1(4) spread bound, exact
        for T, cT in ((h, cS), (h + 1, cg)):
            Wv = [(m * (2 * x.count("C") - L), c) for x, c in cT.items()]
            mean = sum(Fr(v * c, T) for v, c in Wv)
            var = sum(Fr(v * v * c, T) for v, c in Wv) - mean * mean
            beta = var / (L * 2 * m * m)
            ok(beta <= Fr(2 * m * m * nd, h * L), "[Q] C1(4)")
        n += 1
    INFO.append("[Q] %d exact cluster pairs" % n)


# ------------------------------------------------------------------ [M]
def e_m1(S, g, L, f):
    """certified exponent of Lemma 3.3 for m = 1 (J = {L}, nu = N = L, c = 1)."""
    hS, hg = len(S), len(g)
    D1 = {x: Fr(S.count(x), hS) - Fr(g.count(x), hg) for x in SIG}
    fD = sum(f[x] * D1[x] for x in SIG)
    if fD == 0:
        return None
    Delta = L * LAM * abs(fD)
    R = L * (max(f.values()) - min(f.values()))
    best = None
    for T in (S, g):
        ws = cyc_windows(T, L)
        Wl = [sum(f[ch] for ch in x) for x in ws]
        mu = Fr(sum(Wl), len(ws))
        var = Fr(sum(v * v for v in Wl), len(ws)) - mu * mu
        Ef2 = sum(Fr(T.count(x), len(T)) * sum(K(y, x) * f[y] ** 2 for y in SIG) for x in SIG)
        sig = LAM ** 2 * var + L * Ef2
        e = Delta ** 2 / (8 * sig + Fr(4, 3) * R * Delta)
        ceil_T = L * LAM ** 2 * fD ** 2 / (8 * Ef2)
        ok(e <= ceil_T, "[M] K1 ceiling for T")
        best = e if best is None else min(best, e)
    return best


def menu_items(S, g):
    hS, hg = len(S), len(g)
    lcm = hS * hg // math.gcd(hS, hg)
    D1 = {x: Fr(S.count(x), hS) - Fr(g.count(x), hg) for x in SIG}
    fs = {x: int(lcm * D1[x]) for x in SIG}
    items = [fs]
    for v in SIG:
        if D1[v] != 0:
            for sg in (1, 2, 3):
                w_ = SIG[(SIG.index(v) + sg) % 4]
                items.append({x: (1 if x == v else (-1 if x == w_ else 0)) for x in SIG})
    return items, lcm


def part_M():
    n = 0
    # cluster: menu ratio max <f, e_C - e_A>^2 / E_A f^2 = 30
    S, g = cluster(2, 12), cluster(2, 13)
    items, _ = menu_items(S, g)
    rat = max(Fr(f["C"] - f["A"]) ** 2 / sum(K(y, "A") * f[y] ** 2 for y in SIG) for f in items)
    ok(rat == 30, "[M] menu ratio 30")
    for (m, L, h) in ((1, 4, 7), (2, 5, 11), (3, 6, 20), (3, 9, 40), (4, 9, 60)):
        S, g = cluster(m, h), cluster(m, h + 1)
        items, lcm = menu_items(S, g)
        for f in items:
            e = e_m1(S, g, L, f)
            if e is None:
                continue
            ok(e * lcm * lcm <= L * LAM ** 2 * m * m * 30 / (8 * (1 - Fr(m, h))), "[M] 3.267 L m^2 ceiling")
            n += 1
    rnd = random.Random(7)
    for _ in range(150):
        L = rnd.randint(2, 6)
        S = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(rnd.randint(L, 12)))
        g = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(rnd.randint(L, 12)))
        if len(S) == len(g):
            continue
        items, lcm = menu_items(S, g)
        for f in items:
            if all(v == 0 for v in f.values()):
                continue
            if e_m1(S, g, L, f) is not None:
                n += 1
    INFO.append("[M] %d (pair, item) exponents" % n)


# ------------------------------------------------------------------ [C]
def comp_law_of_window(x):
    """exact law of the letter-count vector of a read from window x."""
    d = {(0, 0, 0, 0): Fr(1)}
    for ch in x:
        nd = {}
        for k, v in d.items():
            for i, y in enumerate(SIG):
                k2 = list(k)
                k2[i] += 1
                k2 = tuple(k2)
                nd[k2] = nd.get(k2, Fr(0)) + v * K(y, ch)
        d = nd
    return d


def part_C():
    n = 0
    for (m, L) in ((1, 4), (2, 4), (2, 6), (3, 5), (3, 7), (4, 9)):
        S = cluster(m, 2 ** (m - 1) + L + 3)
        cQ = Counter(x for x in cyc_windows(S, L) if "C" in x)
        nd = sum(cQ.values())
        lawA = comp_law_of_window("A" * L)
        cache = {}
        lawQ = {}
        for x, c in cQ.items():
            key = x.count("C")
            if key not in cache:
                cache[key] = comp_law_of_window("C" * key + "A" * (L - key))
            for k, v in cache[key].items():
                lawQ[k] = lawQ.get(k, Fr(0)) + v * Fr(c, nd)
        chi_comp = sum((lawQ.get(k, Fr(0)) - v) ** 2 / v for k, v in lawA.items())
        js = [x.count("C") for x in cQ.elements()]
        hist = Counter(js)
        chibar = Fr(0)
        for j1, c1 in hist.items():
            for j2, c2 in hist.items():
                E = sum(Fr(math.comb(j1, i) * math.comb(L - j1, j2 - i), math.comb(L, j2)) * M2 ** i
                        for i in range(0, min(j1, j2) + 1))
                chibar += c1 * c2 * E
        chibar = chibar / Fr(nd) ** 2 - 1
        ok(chi_comp <= chibar, "[C] chi^2(count law) <= chi^2(Qbar)")
        ok(float(chibar) <= float(V5) * m * m * math.exp(float(M2) * m * m / L) / L * (1 + 1e-12), "[C] closed form")
        # P(|R cap R'| >= i) <= (j j'/L)^i / i!
        for j1 in range(m + 1):
            for j2 in range(m + 1):
                for i in range(1, min(j1, j2) + 1):
                    p = sum(Fr(math.comb(j1, k) * math.comb(L - j1, j2 - k), math.comb(L, j2))
                            for k in range(i, min(j1, j2) + 1))
                    ok(p <= Fr(j1 * j2, L) ** i / math.factorial(i), "[C] intersection tail")
        n += 1
    # law of Y_L = law of a uniformly chosen letter of the read (randomised
    # function of the count vector), under arbitrary words
    rnd = random.Random(11)
    for _ in range(20):
        L = rnd.randint(2, 4)
        w = "".join(rnd.choice(SIG) for _ in range(rnd.randint(L, 9)))
        q = read_law(Counter(cyc_windows(w, L)), L)
        lastl = {y: sum(v for k, v in q.items() if k[-1] == y) for y in SIG}
        unif = {y: sum(v * Fr(k.count(y), L) for k, v in q.items()) for y in SIG}
        ok(lastl == unif, "[C] Y_L law = uniform letter of read")
    INFO.append("[C] %d count-law cases" % n)


# ------------------------------------------------------------------ [D]
def int_law(cnt, L):
    """60^L * sum_x cnt(x) K(y|x) as integers, indexed by read tuple."""
    out = {}
    for y in itertools.product(SIG, repeat=L):
        v = 0
        for x, c in cnt.items():
            p = c
            for yi, xi in zip(y, x):
                p *= 57 if yi == xi else 1
            v += p
        out[y] = v
    return out


def part_D():
    rnd = random.Random(13)
    pairs = [("AC", "AAC"), ("ACG", "AACGT"), ("AAC", "AACC"), ("ACC", "AACAC"), ("CAGT", "AGTCCA"),
             ("AACG", "AACGG"), ("ACGT", "ACGTT")]
    nev = 0
    for S, g in pairs:
        L = 2
        h, hp = len(S), len(g)
        if h > hp:
            S, g, h, hp = g, S, hp, h
        dh = hp - h
        cS, cg = Counter(cyc_windows(S, L)), Counter(cyc_windows(g, L))
        Ep = Counter({x: cg[x] - cS[x] for x in cg if cg[x] > cS[x]})
        iS, ig, iE = int_law(cS, L), int_law(cg, L), int_law(Ep, L)
        ys = list(iS)
        # exact H^2 in Decimal
        Z = Decimal(60) ** L
        H2 = 1 - sum((Decimal(iS[y]) * Decimal(ig[y]) / (h * hp)).sqrt() for y in ys) / Z
        # Gray-code enumeration of all 2^16 events
        xS = xg = xE = 0
        cur = [False] * len(ys)
        bad1 = bad2 = 0
        for k in range(1, 2 ** len(ys)):
            bit = (k & -k).bit_length() - 1
            y = ys[bit]
            sgn = -1 if cur[bit] else 1
            cur[bit] = not cur[bit]
            xS += sgn * iS[y]
            xg += sgn * ig[y]
            xE += sgn * iE[y]
            # (1): q_g(A) <= (h/h') q_S(A) + KE+(A)/h'  <=>  xg/hp <= (h/hp) xS/h + xE/hp
            if xg > xS + xE:
                bad1 += 1
            # (2): q_S <= max(2 KE+/dh, 32 h'^2 H^2/dh^2), q_S = xS/(h Z), KE+ = xE/Z
            if xS * dh > 2 * xE * h:
                if Decimal(xS) / (h * Z) * dh * dh > C32 * hp * hp * H2:
                    bad2 += 1
            nev += 1
        ok(bad1 == 0, "[D] DL(1) exhaustive %s/%s" % (S, g))
        ok(bad2 == 0, "[D] DL(2) exhaustive %s/%s" % (S, g))
    # L = 3: threshold events of the ratio q_S/KE+ and random events
    for _ in range(25):
        L = 3
        S = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(rnd.randint(3, 7)))
        g = S
        while len(g) == len(S):
            g = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(rnd.randint(3, 9)))
        h, hp = len(S), len(g)
        if h > hp:
            S, g, h, hp = g, S, hp, h
        dh = hp - h
        cS, cg = Counter(cyc_windows(S, L)), Counter(cyc_windows(g, L))
        Ep = Counter({x: cg[x] - cS[x] for x in cg if cg[x] > cS[x]})
        iS, ig, iE = int_law(cS, L), int_law(cg, L), int_law(Ep, L)
        ys = list(iS)
        Z = Decimal(60) ** L
        H2 = 1 - sum((Decimal(iS[y]) * Decimal(ig[y]) / (h * hp)).sqrt() for y in ys) / Z
        order = sorted(ys, key=lambda y: Fr(iS[y], h * iE[y] + 1) if iE[y] else Fr(10 ** 30 + iS[y]), reverse=True)
        events = [order[:k] for k in range(1, len(order) + 1)]
        for _ in range(300):
            events.append([y for y in ys if rnd.random() < rnd.choice((0.1, 0.4, 0.7))])
        for A in events:
            xS = sum(iS[y] for y in A)
            xg = sum(ig[y] for y in A)
            xE = sum(iE[y] for y in A)
            ok(xg <= xS + xE, "[D] DL(1) L=3")
            sx, sy = (Decimal(xS) / (h * Z)).sqrt(), (Decimal(xg) / (hp * Z)).sqrt()
            ok((sx - sy) ** 2 <= 2 * H2 * (1 + Decimal(10) ** -40), "[D] two-point Hellinger")
            if xS * dh > 2 * xE * h:
                ok(Decimal(xS) / (h * Z) * dh * dh <= C32 * hp * hp * H2 * (1 + Decimal(10) ** -40), "[D] DL(2) L=3")
            nev += 1
    INFO.append("[D] %d (pair, event) cases" % nev)


# ------------------------------------------------------------------ [P]
def components(lo, hi, Zs, delta):
    """components of [lo, hi] minus union of open (z - delta, z + delta)."""
    segs = [(lo, hi)]
    for z in Zs:
        new = []
        for a, b in segs:
            l, r = z - delta, z + delta
            if r <= a or l >= b:
                new.append((a, b))
                continue
            if a <= l:
                new.append((a, l))
            if r <= b:
                new.append((r, b))
        segs = new
    return segs


def part_P():
    n = 0
    for nlen in range(1, 7):
        for D in (1, 2):
            for steps in itertools.product(range(-D, D + 1), repeat=nlen - 1):
                Wv = [0]
                for s_ in steps:
                    Wv.append(Wv[-1] + s_)
                if abs(Wv[-1] - Wv[0]) > D:
                    continue
                lo, hi = min(Wv), max(Wv)
                for zs in itertools.combinations(range(lo - 2, hi + 3), 1):
                    for zz in ([zs[0]], [zs[0], hi + 7]):
                        for delta in (Fr(1, 2), Fr(1), Fr(3, 2)):
                            far = sum(1 for v in Wv if min(abs(v - z) for z in zz) >= delta)
                            need = PCF * sum(max(Fr(0), Fr(b - a) / D - 1) for a, b in components(lo, hi, zz, delta))
                            ok(far >= need, "[P] Lemma PC")
                            n += 1
    INFO.append("[P] %d small cycles" % n)


# ------------------------------------------------------------------ [N]
def F_law(x, f):
    d = {0: Fr(1)}
    for ch in x:
        nd = {}
        for v, p in d.items():
            for y in SIG:
                nd[v + f[y]] = nd.get(v + f[y], Fr(0)) + p * K(y, ch)
        d = nd
    return d


def part_N():
    rnd = random.Random(17)
    pairs = [(cluster(1, 6), cluster(1, 7), 4), (cluster(2, 8), cluster(2, 9), 4), (cluster(2, 7), cluster(2, 9), 5)]
    for _ in range(10):
        L = rnd.randint(3, 5)
        P = rnd.randint(1, 3)
        u = "".join(rnd.choice(SIG) for _ in range(P))
        if not primitive(u):
            continue
        r = -(-(L - 1) // P)
        X = "".join(rnd.choice(SIG) for _ in range(rnd.randint(2, 5)))
        pairs.append((X + u * r, X + u * (r + rnd.randint(1, 2)), L))
    for _ in range(8):
        L = 3
        S = "".join(rnd.choice(SIG) for _ in range(rnd.randint(4, 7)))
        g = "".join(rnd.choice(SIG) for _ in range(len(S) + rnd.randint(1, 3)))
        pairs.append((S, g, L))
    ncase = 0
    for S, g, L in pairs:
        h, hp = len(S), len(g)
        dh = hp - h
        cS, cg = Counter(cyc_windows(S, L)), Counter(cyc_windows(g, L))
        Ep = Counter({x: cg[x] - cS[x] for x in cg if cg[x] > cS[x]})
        nE = sum(Ep.values())
        ok(0 < nE <= hp, "[N] |E+| <= h'")
        qS = read_law(cS, L)
        qg = read_law(cg, L)
        H2 = H2_of(qS, qg)
        fs = [{"A": 1, "C": -1, "G": 0, "T": 0}, {"A": 2, "C": -1, "G": -1, "T": 0},
              {"A": 0, "C": 1, "G": 0, "T": -1}]
        for f in fs:
            Dr = max(f.values()) - min(f.values())
            W = lambda x: sum(f[ch] for ch in x)
            laws = {x: F_law(x, f) for x in set(cS) | set(cg)}
            Zs = sorted({W(x) for x in Ep})
            # read-level law of F under S and g
            FS, Fg = Counter(), Counter()
            for x, c in cS.items():
                for v, p in laws[x].items():
                    FS[v] += p * Fr(c, h)
            for x, c in cg.items():
                for v, p in laws[x].items():
                    Fg[v] += p * Fr(c, hp)
            for t in (Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(3)):
                tail = {x: sum(p for v, p in laws[x].items() if abs(v - LAM * W(x)) >= t) for x in laws}
                eta = max(tail.values())
                # McDiarmid
                for x in laws:
                    ok(float(tail[x]) <= 2 * math.exp(-2 * float(t) ** 2 / (L * Dr * Dr)) + 1e-15, "[N] McDiarmid")
                if eta >= 1:
                    continue
                inA = lambda v: all(abs(v - LAM * z) > t for z in Zs)
                KEA = sum(c * sum(p for v, p in laws[x].items() if inA(v)) for x, c in Ep.items())
                ok(KEA <= eta * nE, "[N] gained windows rarely in A")
                qSA = sum(p for v, p in FS.items() if inA(v))
                qgA = sum(p for v, p in Fg.items() if inA(v))
                ok(qgA <= Fr(h, hp) * qSA + KEA / hp, "[N] DL(1) on A")
                if qSA > 2 * KEA / dh:
                    ok(dec(qSA) * dh * dh <= 32 * hp * hp * H2 * (1 + Decimal(10) ** -40), "[N] DL(2) on A")
                delta = 2 * t / LAM
                Mt_d = (max(dec(2 * eta * h * hp / dh), 32 * h * hp * hp * H2 / (dh * dh)) + dec(eta * hp)) / dec(1 - eta)
                for T, cT in ((S, cS), (g, cg)):
                    ws = cyc_windows(T, L)
                    Wl = [W(x) for x in ws]
                    far_idx = [i for i, v in enumerate(Wl) if min(abs(v - z) for z in Zs) >= delta]
                    qTA = qSA if T is S else qgA
                    # each far window lands in A with probability >= 1 - eta
                    for i in far_idx:
                        pin = sum(p for v, p in laws[ws[i]].items() if inA(v))
                        ok(pin >= 1 - eta, "[N] far window lands in A")
                    ok(len(far_idx) * (1 - eta) <= len(T) * qTA, "[N] far count vs q_T(A)")
                    ok(Decimal(len(far_idx)) <= Mt_d * (1 + Decimal(10) ** -40), "[N] far count <= M_t")
                    comps = components(min(Wl), max(Wl), Zs, delta)
                    for a_, b_ in comps:
                        ok(dec(Fr(b_ - a_)) <= Dr * (1 + Mt_d / 2) * (1 + Decimal(10) ** -40), "[N] component <= D(1+M/2)")
                    mu = Fr(sum(Wl), len(Wl))
                    var = Fr(sum(v * v for v in Wl), len(Wl)) - mu * mu
                    u = 1 + Mt_d / 2
                    bound = (2 * dsqrt(var) - Dr * u) / (2 * dec(delta) + Dr * u)
                    ok(Decimal(len(Zs)) >= bound - Decimal(10) ** -40, "[N] |Z| formula")
                ncase += 1
    # shift-by-m step for m = 2 (Sel every 2nd shift of an inclusion-type J = {1, 3})
    for _ in range(200):
        L = rnd.randint(4, 8)
        T = "".join(rnd.choice(SIG) for _ in range(rnd.randint(L, 15)))
        J = (0, 2)
        mJ = 2
        N = L - (J[1] - J[0])
        Sel = list(range(0, N, mJ))
        fv = {(p, q): rnd.randint(-2, 2) for p in SIG for q in SIG}
        Dr = max(fv.values()) - min(fv.values())
        TT = T * (L // len(T) + 4)
        def Wu(u):
            return sum(fv[(TT[u + s + J[0]], TT[u + s + J[1]])] for s in Sel)
        for u in range(len(T)):
            ok(abs(Wu(u + mJ) - Wu(u)) <= Dr, "[N] shift by m changes W by <= D")
    INFO.append("[N] %d (pair, score, t) DN-chain cases" % ncase)


# ------------------------------------------------------------------ [T]
def part_T():
    rnd = random.Random(19)
    n = 0
    for _ in range(400):
        L = rnd.randint(2, 6)
        nsites = rnd.randint(1, 3)
        S, g = "", ""
        gained = Counter()
        units = []
        for _ in range(nsites):
            while True:
                P = rnd.randint(1, 4)
                u = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(P))
                if primitive(u):
                    break
            r = -(-(L - 1) // P) + rnd.randint(0, 2)
            a_ = rnd.randint(1, 3)
            X = "".join(rnd.choice(SIG) for _ in range(rnd.randint(0, 4)))
            S += X + u * r
            g += X + u * (r + a_)
            for x in cyc_windows(u, L):
                gained[x] += a_
            units.append((u, a_))
        cS, cg = Counter(cyc_windows(S, L)), Counter(cyc_windows(g, L))
        want = cS + gained
        ok(cg == want, "[T] multi-site window identity")
        f = {x: rnd.randint(-2, 2) for x in SIG}
        Dr = max(f.values()) - min(f.values())
        for u, a_ in units:
            levels = [sum(f[ch] for ch in x) for x in cyc_windows(u, L)]
            ok(max(levels) - min(levels) <= min(len(u) - 1, L) * Dr, "[T] level interval")
        n += 1
    INFO.append("[T] %d multi-site insertions" % n)


# ------------------------------------------------------------------ [L]
def part_L():
    rnd = random.Random(23)
    n = 0
    worst = 0.0
    cases = [(cluster(1, 5), cluster(1, 6), 3), (cluster(2, 7), cluster(2, 8), 4), (cluster(3, 9), cluster(3, 10), 5)]
    for _ in range(25):
        L = rnd.randint(2, 4)
        S = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(rnd.randint(L, 8)))
        g = "".join(rnd.choice(SIG[:rnd.randint(2, 4)]) for _ in range(rnd.randint(L, 9)))
        if len(S) != len(g):
            cases.append((S, g, L))
    for S, g, L in cases:
        items, lcm = menu_items(S, g)
        for f in items:
            if all(v == 0 for v in f.values()):
                continue
            e = e_m1(S, g, L, f)
            if e is None:
                continue
            laws = []
            for T in (S, g):
                c = Counter(cyc_windows(T, L))
                law = Counter()
                for x, k in c.items():
                    for v, p in F_law(x, f).items():
                        law[v] += p * Fr(k, len(T))
                laws.append(law)
            BC = sum(dsqrt(laws[0][v] * laws[1][v]) for v in set(laws[0]) & set(laws[1]))
            DBF = -BC.ln()
            ok(dec(e) <= 2 * DBF * (1 + Decimal(10) ** -40), "[L] e(f) <= 2 D_B^F")
            if DBF > 0:
                worst = max(worst, float(dec(e) / (2 * DBF)))
            n += 1
    INFO.append("[L] %d (pair, score) cases, max e/(2 D_B^F) = %.3f" % (n, worst))


# ------------------------------------------------------------------ [X]
def part_X():
    """L = 9 tables at h ~ 1e12, floats, by (A, C, G, T)-count classes per
    position pattern: reads reduced to letter classes (A, C, G, T) at C-free
    positions only matter through counts, so enumerate per position class."""
    L = 9
    pA = {"A": 57 / 60, "C": 1 / 60, "G": 1 / 60, "T": 1 / 60}
    pC = {"A": 1 / 60, "C": 57 / 60, "G": 1 / 60, "T": 1 / 60}
    out = []
    for m in (1, 2, 3, 4):
        P = [2 ** j - 1 for j in range(m)]
        offs = []
        for o in range(-P[-1], L):
            Cset = tuple(sorted(p + o for p in P if 0 <= p + o < L))
            if Cset:
                offs.append(Cset)
        nd = len(offs)
        h = 10 ** 12 + 2 ** (m - 1) + L
        a, b, w = (h - nd) / h, nd / h, 1 / (h + 1)
        # enumerate reads over classes A / C / O (G,T merged: they behave alike
        # for every window and for every score below except e_C - e_G; for the
        # full read chi we only need ratios, which treat G,T alike)
        H2 = 0.0
        for tau in itertools.product((0, 1, 2), repeat=L):
            p = 1.0
            for t in tau:
                p *= (57 / 60, 1 / 60, 2 / 60)[t]
            R = 0.0
            for Cs in offs:
                v = 1.0
                for i in Cs:
                    v *= (1 / 57, 57.0, 1.0)[tau[i]]
                R += v
            R /= nd
            sS = a + b * R
            sg = sS + w * b * (1 - R)
            H2 += 0.5 * p * (w * b * (1 - R)) ** 2 / (math.sqrt(sS) + math.sqrt(sg)) ** 2
        Gam = -math.log1p(-H2) * (h * (h + 1)) ** 2
        # best menu exponent: Lemma 3.3, m = 1, exact formula in floats
        hist = Counter(len(c) for c in offs)
        best = 0.0
        for f in ({"A": -m, "C": m, "G": 0, "T": 0}, {"A": 0, "C": 1, "G": -1, "T": 0},
                  {"A": -1, "C": 1, "G": 0, "T": 0}, {"A": 1, "C": 0, "G": -1, "T": 0}):
            fD = (f["C"] - f["A"]) * m / (h * (h + 1))
            if fD == 0:
                continue
            Delta = L * (14 / 15) * abs(fD)
            Rr = L * (max(f.values()) - min(f.values()))
            es = []
            for T in (h, h + 1):
                Wv = [(f["C"] * j + f["A"] * (L - j), c) for j, c in hist.items()] + [(f["A"] * L, T - nd)]
                mu = sum(v * c for v, c in Wv) / T
                var = sum((v - mu) ** 2 * c for v, c in Wv) / T
                Ef2 = ((T - m) / T) * sum(pA[y] * f[y] ** 2 for y in SIG) + (m / T) * sum(pC[y] * f[y] ** 2 for y in SIG)
                sig = (14 / 15) ** 2 * var + L * Ef2
                es.append(Delta ** 2 / (8 * sig + 4 / 3 * Rr * Delta))
            best = max(best, min(es) * (h * (h + 1)) ** 2)
        # law-of-F exponent for f = e_C - e_G (needs G separate) and e_C - e_A
        def Flaw(cpos, f):
            d = {0: 1.0}
            for i in range(L):
                src = pC if i in cpos else pA
                nd_ = {}
                for v, p in d.items():
                    for y in SIG:
                        nd_[v + f[y]] = nd_.get(v + f[y], 0.0) + p * src[y]
                d = nd_
            return d
        DBF = {}
        for name, f in (("CG", {"A": 0, "C": 1, "G": -1, "T": 0}), ("CA", {"A": -1, "C": 1, "G": 0, "T": 0})):
            lA = Flaw((), f)
            lQ = Counter()
            for Cs in offs:
                for v, p in Flaw(set(Cs), f).items():
                    lQ[v] += p / nd
            hf = 0.0
            for v in set(lA) | set(lQ):
                qa, qq = lA.get(v, 0.0), lQ.get(v, 0.0)
                sS = a * qa + b * qq
                sg = sS + w * b * (qa - qq)
                if sS + sg > 0:
                    hf += 0.5 * (w * b * (qa - qq)) ** 2 / (math.sqrt(sS) + math.sqrt(max(sg, 0.0))) ** 2
            DBF[name] = -math.log1p(-hf) * (h * (h + 1)) ** 2
        out.append((m, Gam, best, DBF["CG"], DBF["CA"]))
    want_G = (59.8, 3.07e3, 1.21e5, 2.26e6)
    want_e = (29.4, 118, 265, 470)
    want_F = (49.6, 669, 9352, 5.67e4)
    for (m, Gam, best, dcg, dca), g0, e0, f0 in zip(out, want_G, want_e, want_F):
        ok(abs(Gam / g0 - 1) < 0.01, "[X] Gamma L=9 m=%d (%.4g)" % (m, Gam))
        ok(abs(best / e0 - 1) < 0.01, "[X] best menu e lcm^2 m=%d (%.4g)" % (m, best))
        INFO.append("[X] L=9 m=%d: Gamma=%.4g best e lcm^2=%.4g D_B^F lcm^2 (C-G)=%.4g (C-A)=%.4g"
                    % (m, Gam, best, dcg, dca))
    return out


def main():
    part_K()
    part_F()
    part_Q()
    part_M()
    part_C()
    part_D()
    part_P()
    part_N()
    part_T()
    part_L()
    part_X()
    for line in INFO:
        print("  " + line)
    if BAD:
        print("FAILED: %d of %d checks; first: %s" % (len(BAD), NCHK, BAD[0]))
        for b in BAD[:15]:
            print("   ", b)
        sys.exit(1)
    print("OK: %d independent audit checks passed" % NCHK)


if __name__ == "__main__":
    main()
