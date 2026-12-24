#!/usr/bin/env python3
"""Verifier for spread-gain-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting "OK:"
on success and exits 1 on any failure.  `--mutate` replaces four proved
claims by false variants; the run must then print FAILED and exit 1.

Sections (see the note, section 7):
  [A] cluster family: membership in C_506(L) by brute-force fibres, the
      structural condition of Lemma C1 for larger parameters, the window
      identity c_g = c_S + delta_{A^L}, J-free facts (k = 1, gcd = 1),
      f_* = m (e_C - e_A), Phi = 2 m^2.
  [B] exact (Fraction) read laws on tiny members: q_g = (h q_S + q_A)/(h+1),
      chi = chi^2(Q || q_A) by the offset formula, T3 <= M3^m, M2 = 1 + v5.
  [C] the bounds of Proposition C2 on mid-size members, with h analytic
      (law of the read's letter types under q_A, 3^L types): upper bound on
      D_B, lower bound on Gamma, closed-form bounds on chi, spread bound.
  [D] the menu ceiling (Lemma K1) against the exact certified exponents
      e(f) of Lemma 3.3 for every menu item; excess-factor table.
  [E] large-parameter arithmetic in exact rationals (Theorem C3): the
      hypotheses on L and h, the instance's rounded values as lower bounds
      (repair R-SG-9); Corollary DN1's level counts on a log grid of L in
      floating point (not rigorous; the audit checker's [K] gives a rigorous
      bracket).
  [F] the dilution inequality (Lemma DL) and its two steps on exact laws of
      many pairs and events; the path-counting lemma on random paths.
  [G] seamless tandem insertion: c_g = c_S + a c_U and q_S >= rho q_U.
  [H] law-of-F item: e(f) <= 2 D_B(law of F under S, under g).
  [I] Proposition C4: chi^2 of the read letter-count laws is at most
      chi^2(Qbar || q_A) <= v5 m^2 exp(M2 m^2/L)/L (chi^2(Qbar) by exact
      hypergeometric sums; the count-law chi-squares in floating point,
      repair R-SG-9).
  Not exercised here: Theorem DN's chain and multi-site Corollary DN2; the
  audit checker verify_506_spread_gain_audit.py covers them ([N], [T]).
  Mutations (--mutate): window identity with 2 delta_{A^L} [A]; Gamma lower
  bound times 20 [C]; dilution inequality without its D_B term [F];
  e(f) <= D_B^F/4 [H].
"""
import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction as Fr

MUTATE = "--mutate" in sys.argv[1:]
CHECKS = 0
FAILS = []
AL = "ACGT"
LAM = Fr(14, 15)
LAMf = 14 / 15
V5 = Fr(45472, 855)
M2 = 1 + V5                      # E r^2 under K(.|A), r = K(.|C)/K(.|A)
M3 = Fr(1, 3249 * 60) + Fr(185195, 60)   # E r^3


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


def Kq(y, x):
    return Fr(57, 60) if y == x else Fr(1, 60)


def Kf(y, x):
    return 57 / 60 if y == x else 1 / 60


def windows(w, L):
    h = len(w)
    ww = w * (L // h + 2)
    return [ww[i:i + L] for i in range(h)]


def counts(w, L):
    return Counter(windows(w, L))


def read_law(cnt, total, L, exact=False):
    """q(y) for all y in Sigma^L (index in base 4, first letter most
    significant) from window counts cnt with the given total."""
    Kx = Kq if exact else Kf
    zero = Fr(0) if exact else 0.0
    q = [zero] * (4 ** L)
    for x, c in cnt.items():
        vec = [Fr(c, total) if exact else c / total]
        for ch in x:
            vec = [v * Kx(y, ch) for v in vec for y in AL]
        for i, v in enumerate(vec):
            q[i] += v
    return q


def read_letters(i, L):
    s = []
    for _ in range(L):
        s.append(AL[i % 4])
        i //= 4
    return "".join(reversed(s))


def hellinger2(p, q):
    return 0.5 * sum((math.sqrt(a) - math.sqrt(b)) ** 2 for a, b in zip(p, q))


def dbhat(p, q):
    return -math.log1p(-hellinger2(p, q))


def is_primitive(w):
    h = len(w)
    return all(not (h % d == 0 and w == w[:d] * (h // d)) for d in range(1, h))


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


# ------------------------------------------------------------ the family
def cluster_positions(m):
    return [2 ** j - 1 for j in range(m)]


def cluster_word(m, h):
    P = set(cluster_positions(m))
    return "".join("C" if i in P else "A" for i in range(h))


def defect_offsets(m, L):
    """C-position sets (inside [0, L)) of the windows of the family that
    contain at least one C: one per offset o with (P + o) meeting [0, L)."""
    P = cluster_positions(m)
    out = []
    for o in range(-(P[-1]), L):
        C = tuple(sorted(p + o for p in P if 0 <= p + o < L))
        if C:
            out.append(C)
    return out


def chi_offsets(m, L):
    """chi^2(Q || q_A) = (1/n_d^2) sum_{x,x'} M2^{|C(x) & C(x')|} - 1."""
    Cs = [set(c) for c in defect_offsets(m, L)]
    nd = len(Cs)
    tot = Fr(0)
    for c1 in Cs:
        for c2 in Cs:
            tot += M2 ** len(c1 & c2)
    return tot / (nd * nd) - 1, nd


# ------------------------------------------------------------------ [A]
def block_A():
    # membership by brute-force fibres over {A, C}
    nfib = 0
    for m in (1, 2, 3):
        for L in range(2 ** (m - 1) + 1, 7):
            for h in range(2 ** (m - 1) + L, 14):
                if h - 2 ** (m - 1) < L:
                    continue
                S = cluster_word(m, h)
                spec = sorted(windows(S, L))
                fib = set()
                for t in itertools.product("AC", repeat=h):
                    w = "".join(t)
                    if w.count("C") != m:
                        continue
                    if sorted(windows(w, L)) == spec:
                        fib.add(canon(w))
                check(fib == {canon(S)} and is_primitive(S),
                      "[A] fibre of cluster(%d,%d) at L=%d" % (m, h, L))
                nfib += 1
    # negative control: three C's with A-runs of lengths 2, 3, 4 at L = 3
    # (A^{L-1} visited three times with loops, so the fibre is larger)
    w0 = "CAACAAACAAAA"
    spec = sorted(windows(w0, 3))
    fib0 = {canon("".join(t)) for t in itertools.product("AC", repeat=len(w0))
            if sorted(windows("".join(t), 3)) == spec}
    check(len(fib0) > 1, "[A] negative control fibre")
    # structural condition of Lemma C1: every (L-1)-window with a C occurs
    # once; and the window identity c_g = c_S + delta_{A^L}
    nstruct = 0
    for m in range(1, 9):
        for L in range(2 ** (m - 1) + 1, 2 ** (m - 1) + 12):
            for extra in (0, 1, 5):
                h = 2 ** (m - 1) + L + extra
                S = cluster_word(m, h)
                g = cluster_word(m, h + 1)
                cw = counts(S, L - 1)
                ok = all(c == 1 for x, c in cw.items() if "C" in x)
                check(ok, "[A] C-windows of order L-1 distinct m=%d L=%d" % (m, L))
                cS, cg = counts(S, L), counts(g, L)
                diff = Counter(cg)
                diff.subtract(cS)
                diff = {x: c for x, c in diff.items() if c}
                want = {"A" * L: 2 if MUTATE else 1}
                check(diff == want, "[A] c_g = c_S + delta_{A^L} m=%d L=%d h=%d" % (m, L, h))
                check(math.gcd(h, h + 1) == 1, "[A] gcd")
                # compositions differ (k = 1), f_* = lcm D_1 = m (e_C - e_A)
                lcm = h * (h + 1)
                fstar = {a: lcm * (Fr(S.count(a), h) - Fr(g.count(a), h + 1)) for a in AL}
                check(fstar == {"A": -m, "C": m, "G": 0, "T": 0}, "[A] f_*")
                check(sum(v * v for v in fstar.values()) == 2 * m * m, "[A] Phi")
                nstruct += 1
    print("  [A] %d fibres, %d structural cases" % (nfib, nstruct))


# ------------------------------------------------------------------ [B]
def block_B():
    n = 0
    for (m, L, h) in ((1, 3, 6), (2, 3, 6), (2, 4, 7), (3, 5, 9)):
        S, g = cluster_word(m, h), cluster_word(m, h + 1)
        qS = read_law(counts(S, L), h, L, exact=True)
        qg = read_law(counts(g, L), h + 1, L, exact=True)
        qA = read_law(Counter({"A" * L: 1}), 1, L, exact=True)
        check(all(qg[i] == (h * qS[i] + qA[i]) / (h + 1) for i in range(4 ** L)),
              "[B] mixture identity")
        # Q = law of reads from the non-A^L windows
        cS = counts(S, L)
        nd = h - cS["A" * L]
        cQ = Counter({x: c for x, c in cS.items() if x != "A" * L})
        Q = read_law(cQ, nd, L, exact=True)
        chi_b = sum((Q[i] - qA[i]) ** 2 / qA[i] for i in range(4 ** L))
        chi_o, nd2 = chi_offsets(m, L)
        check(nd2 == nd and chi_b == chi_o, "[B] chi offset formula m=%d L=%d" % (m, L))
        T3 = sum(Q[i] ** 3 / qA[i] ** 2 for i in range(4 ** L))
        check(T3 <= M3 ** m, "[B] T3 <= M3^m")
        n += 1
    # M2 = 1 + v5 and the M_k^{1/k} ordering used in T3 <= M3^m
    r = {"A": Fr(1, 57), "C": Fr(57), "G": Fr(1), "T": Fr(1)}
    Er2 = sum(Kq(y, "A") * r[y] ** 2 for y in AL)
    Er3 = sum(Kq(y, "A") * r[y] ** 3 for y in AL)
    check(Er2 == M2 and Er3 == M3, "[B] M2, M3")
    check(M2 ** 3 <= M3 ** 2 and 1 <= M3, "[B] M_k^{1/k} nondecreasing")
    print("  [B] %d exact instances" % n)


# ------------------------------------------------------------------ [C]
def type_law(m, L):
    """List of (prob under q_A, R) over read letter types (A, C, other) at
    the L positions, R = Q/q_A.  Exact enough in floats."""
    offs = defect_offsets(m, L)
    nd = len(offs)
    pr = (57 / 60, 1 / 60, 2 / 60)
    rv = (1 / 57, 57.0, 1.0)
    out = []
    for tau in itertools.product(range(3), repeat=L):
        p = 1.0
        for t in tau:
            p *= pr[t]
        R = 0.0
        for C in offs:
            v = 1.0
            for i in C:
                v *= rv[tau[i]]
            R += v
        out.append((p, R / nd))
    return out, nd


def block_C():
    n = 0
    rows = []
    for L, ms in ((7, (1, 2, 3)), (9, (1, 2, 3, 4))):
        for m in ms:
            tl, nd = type_law(m, L)
            chi = sum(p * (R - 1) ** 2 for p, R in tl)
            T3 = sum(p * R ** 3 for p, R in tl)
            chi_exact, _ = chi_offsets(m, L)
            check(abs(chi - float(chi_exact)) <= 1e-9 * max(1, chi), "[C] chi float vs exact")
            s = 2 ** (m - 1) - 1
            chi_up = float((M2 ** m - 1) / nd + V5 * L * m * m / nd ** 2)
            chi_lo = float((L - s) * (M2 ** m - 1) / nd ** 2)
            check(chi_lo <= chi * (1 + 1e-12) and chi <= chi_up * (1 + 1e-12), "[C] chi bounds")
            check(T3 <= float(M3 ** m), "[C] T3")
            for h in (10 ** 3, 10 ** 6, 10 ** 9, 10 ** 12):
                h = h + 2 ** (m - 1) + L
                a = (h - 2 ** (m - 1) - L + 1) / h
                b = nd / h
                w = 1 / (h + 1)
                H2 = 0.0
                chiAS = 0.0
                for p, R in tl:
                    sS = a + b * R
                    sg = sS + w * b * (1 - R)
                    H2 += 0.5 * p * (w * b * (1 - R)) ** 2 / (math.sqrt(sS) + math.sqrt(sg)) ** 2
                    chiAS += p * (b * (1 - R)) ** 2 / sS
                DB = -math.log1p(-H2)
                lcm = h * (h + 1)
                Gam = DB * lcm * lcm
                # upper bound (near-twin side)
                DB_up = b * b * chi / (2 * a * (h + 1) ** 2)
                check(DB <= DB_up * (1 + 1e-9), "[C] D_B upper bound m=%d L=%d" % (m, L))
                # lower bound chain
                cw = 2 * (1 + math.sqrt(1 + w / a)) ** 2
                lo1 = w * w * chiAS / cw
                lo2 = b * b * chi * chi / (chi + b * T3)
                check(H2 >= lo1 * (1 - 1e-9), "[C] Hellinger lower bound")
                check(chiAS >= lo2 * (1 - 1e-9), "[C] HCR lower bound")
                Glo = (nd * nd * chi * chi / (cw * (chi + b * T3)))
                theta = b * float(M3 ** m) / chi_lo
                Glo_cf = nd * nd * chi_lo / (cw * (1 + theta))
                check(Gam >= Glo_cf * (1 - 1e-9), "[C] closed-form Gamma lower bound")
                fac = 20.0 if MUTATE else 1.0
                check(Gam >= fac * Glo * (1 - 1e-9), "[C] Gamma lower bound")
                # spread bound beta <= 2 m^2 n_d/(h L): window C-counts
                ccount = [len(C) for C in defect_offsets(m, L)]
                for T in (h, h + 1):
                    E1 = sum(ccount) / T
                    E2 = sum(c * c for c in ccount) / T
                    var = 4 * m * m * (E2 - E1 * E1)
                    beta = var / (L * 2 * m * m)
                    check(beta <= 2 * m * m * nd / (h * L) * (1 + 1e-12), "[C] beta")
                if h > 10 ** 11:
                    rows.append((L, m, Gam, Glo, chi))
                n += 1
    print("  [C] %d (L, m, h) cases" % n)
    return rows


# ------------------------------------------------------------------ [D]
def menu(D1):
    """f_* direction and the product contrasts e_v - e_{v+sigma}."""
    items = []
    supp = [a for a in AL if D1[a] != 0]
    for v in supp:
        for sgm in (1, 2, 3):
            w_ = AL[(AL.index(v) + sgm) % 4]
            items.append({a: (1 if a == v else -1 if a == w_ else 0) for a in AL})
    return items


def exponent(S_hist, g_hist, hS, hg, L, f, D1):
    """Lemma 3.3 certified exponent for m = 1, J = {L}, nu = L, c = 1.
    S_hist: Counter of window compositions (as tuples) with counts."""
    fD = sum(f[a] * D1[a] for a in AL)
    Delta = L * LAM * abs(fD)
    Rng = L * (max(f.values()) - min(f.values()))
    best = None
    for hist, T in ((S_hist, hS), (g_hist, hg)):
        Wm = Fr(0)
        W2 = Fr(0)
        comp1 = Counter()
        for comp, c in hist.items():
            Wv = sum(f[a] * comp[i] for i, a in enumerate(AL))
            Wm += Fr(c * Wv, T)
            W2 += Fr(c * Wv * Wv, T)
            for i, a in enumerate(AL):
                comp1[a] += c * comp[i]
        var = W2 - Wm * Wm
        Ef2 = sum(Fr(comp1[x], T * L) * sum(Kq(y, x) * f[y] ** 2 for y in AL) for x in AL)
        sig = LAM ** 2 * var + L * Ef2
        e = Delta ** 2 / (8 * sig + Fr(4, 3) * Rng * Delta)
        best = e if best is None else min(best, e)
    return best


def comp_hist_family(m, L, T):
    """Window composition histogram of cluster_word(m, T)."""
    hist = Counter()
    offs = defect_offsets(m, L)
    for C in offs:
        hist[(L - len(C), len(C), 0, 0)] += 1
    hist[(L, 0, 0, 0)] += T - len(offs)
    return hist


def block_D(rows):
    n = 0
    table = []
    for (m, L, h) in ((1, 5, 9), (2, 5, 10), (2, 7, 20), (3, 9, 30), (3, 9, 10 ** 9), (4, 9, 10 ** 12)):
        hS, hg = h, h + 1
        D1 = {"A": Fr(hS - m, hS) - Fr(hg - m, hg), "C": Fr(m, hS) - Fr(m, hg),
              "G": Fr(0), "T": Fr(0)}
        if h < 1000:
            check(D1 == {a: Fr(cluster_word(m, hS).count(a), hS)
                         - Fr(cluster_word(m, hg).count(a), hg) for a in AL}, "[D] D_1")
        Sh, gh = comp_hist_family(m, L, hS), comp_hist_family(m, L, hg)
        lcm = hS * hg
        fstar = {a: lcm * D1[a] for a in AL}
        ceiling_const = LAM ** 2 * 30 / 8 * L * m * m / (1 - Fr(m, hS))
        emax = Fr(0)
        for f in [fstar] + menu(D1):
            if sum(f[a] * D1[a] for a in AL) == 0:
                continue
            e = exponent(Sh, gh, hS, hg, L, f, D1)
            # ceiling of Lemma K1
            fD = sum(f[a] * D1[a] for a in AL)
            Ef2S = sum(Fr(cluster_count(m, hS, x), hS) * sum(Kq(y, x) * f[y] ** 2 for y in AL) for x in AL)
            ceil1 = L * LAM ** 2 * fD ** 2 / (8 * Ef2S)
            check(e <= ceil1, "[D] ceiling Lemma K1")
            check(e * lcm * lcm <= ceiling_const, "[D] ceiling 3.267 L m^2")
            emax = max(emax, e)
            n += 1
        table.append((m, L, h, float(emax * lcm * lcm)))
    print("  [D] %d menu items checked" % n)
    # excess factor table: Gamma / (max menu exponent * lcm^2) at h ~ 1e12
    out = []
    for (L, m, Gam, Glo, chi) in rows:
        if L != 9:
            continue
        hS = 10 ** 12 + 2 ** (m - 1) + L
        hg = hS + 1
        D1 = {"A": Fr(hS - m, hS) - Fr(hg - m, hg), "C": Fr(m, hS) - Fr(m, hg), "G": Fr(0), "T": Fr(0)}
        Sh, gh = comp_hist_family(m, L, hS), comp_hist_family(m, L, hg)
        lcm = hS * hg
        fstar = {a: lcm * D1[a] for a in AL}
        emax = max(exponent(Sh, gh, hS, hg, L, f, D1) for f in [fstar] + menu(D1))
        out.append((m, Gam, float(emax * lcm * lcm), Gam / float(emax * lcm * lcm)))
    for m, Gam, el, ratio in out:
        print("  [D] L=9 m=%d: Gamma=%.4g, best menu e*lcm^2=%.4g, excess=%.4g" % (m, Gam, el, ratio))
    check(all(out[i + 1][3] > 10 * out[i][3] for i in range(len(out) - 1)),
          "[D] excess grows by >10x per extra C")
    return out


def cluster_count(m, h, x):
    return m if x == "C" else (h - m if x == "A" else 0)


# ------------------------------------------------------------------ [E]
LN2_LO = Fr(6931471805, 10 ** 10)
LN2_HI = Fr(6931471806, 10 ** 10)
CC = Fr(3 * 10 ** 14)


def block_E():
    kappa_lo = Fr(1808, 100) * 684 * V5 / (CC * LN2_HI)
    kappa_hi = Fr(1808, 100) * 684 * V5 / (CC * LN2_LO)
    check(Fr(3162, 10 ** 12) < kappa_lo < kappa_hi < Fr(3164, 10 ** 12), "[E] kappa bracket")
    G0 = Fr(111, 10000) * CC
    res = []
    for m, L, h in ((9, 10 ** 9, 10 ** 50), (10, 10 ** 9, 10 ** 50), (12, 10 ** 9, 10 ** 50)):
        B = h + 1
        s = 2 ** (m - 1) - 1
        nd = 2 ** (m - 1) + L - 1
        check(L >= 2 ** (m - 1) + 1 and h - 2 ** (m - 1) >= L, "[E] family conditions")
        # Theorem C3's hypotheses on L and h (repair R-SG-9)
        check(L >= 2 * s, "[E] C3: L >= 2 s_m")
        h_min = max(2 * nd, (4 * M2 ** m + 2 * V5 * m * m) / kappa_lo,
                    100 * Fr(nd) ** 3 * M3 ** m / ((L - s) * (M2 ** m - 1)), 1000)
        check(h >= h_min, "[E] C3: h threshold m=%d" % m)
        check(L >= Fr(56, 10) * 10 ** 8, "[E] C3: L >= 5.6e8 for (R2)")
        check((L - s) * (M2 ** m - 1) > Fr(81, 10) * G0, "[E] C3: (R1) condition")
        a = Fr(h - 2 ** (m - 1) - L + 1, h)
        b = Fr(nd, h)
        w = Fr(1, h + 1)
        chi_up = (M2 ** m - 1) / nd + V5 * L * m * m / Fr(nd) ** 2
        chi_lo = (L - s) * (M2 ** m - 1) / Fr(nd) ** 2
        DB_up = b * b * chi_up / (2 * a * Fr(h + 1) ** 2)
        near = DB_up < kappa_lo * L / Fr(B) ** 3
        check(near, "[E] near-twin m=%d" % m)
        theta = b * M3 ** m / chi_lo
        cw_up = 2 * (2 + w / (2 * a)) ** 2
        lcm = h * (h + 1)
        Gam_lo = Fr(nd) ** 2 * chi_lo / (cw_up * (1 + theta))
        check(Gam_lo > G0, "[E] (R1) Gamma > G0")
        check(theta <= Fr(1, 100), "[E] C3: theta <= 0.01")
        check(L * Fr(lcm) ** 2 / Fr(B) ** 4 > Fr(554, 100) * 10 ** 8, "[E] (R2)")
        beta_up = Fr(2 * m * m * nd, h * L)
        # Corollary A (B^4 form) certifies f_*: the pair is resolved
        check((1 + beta_up) * (Fr(lcm) / Fr(B) ** 2) ** 2 <= Fr(21, 10) * 10 ** 7, "[E] B^4 form holds")
        # Lemma LC alone certifies no menu item: C e lcm^2 / (4 Gamma) < 1
        e_lcm2_up = LAM ** 2 * 30 / 8 * L * m * m / (1 - Fr(m, h))
        lc_fails = CC * e_lcm2_up / (4 * Gam_lo) < 1
        if m >= 10:
            check(lc_fails, "[E] LC route fails m=%d" % m)
        ratio_lo = Gam_lo / (2 * m * m * L)   # lower bound on (1+beta) Gamma/(N Phi)
        # Proposition C4: every read-count test has exponent <= 2 D_B^comp
        expo = Fr(int(math.exp(float(M2) * m * m / L) * 10 ** 12) + 1, 10 ** 12)
        Gcomp_up = Fr(nd) ** 2 * V5 * m * m * expo / (2 * a * L)
        check(Gam_lo > 10 ** 10 * Gcomp_up if m >= 10 else True, "[E] count tests lose > 1e10")
        print("  [E] m=%d: Gamma / Gamma_counts >= %.3g" % (m, float(Gam_lo / Gcomp_up)))
        # the note's rounded instance values are lower bounds (repair R-SG-3)
        stated = {9: Fr(31, 10) * 10 ** 12, 10: Fr(136, 100) * 10 ** 14, 12: Fr(277, 100) * 10 ** 17}
        check(ratio_lo >= stated[m], "[E] instance ratio >= stated value m=%d" % m)
        stated_comp = {10: Fr(10, 10) * 10 ** 13, 12: Fr(209, 100) * 10 ** 16}
        if m in stated_comp:
            check(Gam_lo / Gcomp_up >= stated_comp[m], "[E] instance Gamma/Gamma^comp >= stated m=%d" % m)
        res.append((m, float(ratio_lo), lc_fails, float(theta)))
        print("  [E] m=%d L=1e9 h=1e50: (1+beta)Gamma/(N Phi) >= %.3g, LC route fails: %s, theta=%.2g"
              % (m, float(ratio_lo), lc_fails, float(theta)))
    check(res[0][1] > 10 ** 12, "[E] m=9 ratio above 1e12")
    # Corollary DN1 arithmetic: |Z| lower bound on a log grid of L
    kh = float(kappa_hi)
    for Bexp, floor_all, floor_low in ((20, 152, 155), (30, 125, 127), (100, 69, 70)):
        lnB = math.log(8.0) + 2 * Bexp * math.log(10.0)
        worst_all, worst_low = 1e300, 1e300
        for i in range(2001):
            L = 5.5e8 * (1e14 / 5.5e8) ** (i / 2000)
            Mv = 1.0001 * max(0.5, 32 * kh * L) + 1e-9
            u = 1 + Mv / 2
            z = (math.sqrt(2.09e7 * L) - u) / ((2 / LAMf) * math.sqrt(2 * L * lnB) + u)
            worst_all = min(worst_all, z)
            if L <= 2.2e9:
                worst_low = min(worst_low, z)
        check(worst_all >= floor_all and worst_low >= floor_low, "[E] DN1 level counts B=1e%d" % Bexp)
        print("  [E] DN1: B=1e%d: |Z| >= %.1f on L in [5.5e8, 1e14], >= %.1f for L <= 2.2e9"
              % (Bexp, worst_all, worst_low))
    return res


# ------------------------------------------------------------------ [F]
def dilution_pairs():
    rnd = random.Random(5061)
    pairs = []
    # cluster family
    for (m, L, h) in ((1, 4, 6), (2, 4, 7), (2, 5, 9), (3, 5, 10)):
        pairs.append((cluster_word(m, h), cluster_word(m, h + 1), L))
    # seamless tandem insertions
    for _ in range(14):
        L = rnd.choice((3, 4))
        while True:
            P = rnd.randint(1, 3)
            u = "".join(rnd.choice(AL) for _ in range(P))
            if is_primitive(u):
                break
        r = -(-(L - 1 + P) // P)
        X = "".join(rnd.choice(AL) for _ in range(rnd.randint(1, 4)))
        a_ = rnd.randint(1, 2)
        pairs.append((X + u * r, X + u * (r + a_), L))
    # random pairs of different lengths
    for _ in range(10):
        L = 3
        h = rnd.randint(4, 7)
        S = "".join(rnd.choice("AC" if rnd.random() < 0.5 else AL) for _ in range(h))
        g = "".join(rnd.choice(AL) for _ in range(h + rnd.randint(1, 3)))
        pairs.append((S, g, L))
    return pairs


def block_F():
    rnd = random.Random(5062)
    n = 0
    nmut = 0
    for S, g, L in dilution_pairs():
        h, h2 = len(S), len(g)
        if h > h2:
            S, g, h, h2 = g, S, h2, h
        dh = h2 - h
        cS, cg = counts(S, L), counts(g, L)
        Ep = Counter({x: cg[x] - cS[x] for x in cg if cg[x] > cS[x]})
        qS = read_law(cS, h, L)
        qg = read_law(cg, h2, L)
        qE = read_law(Ep, 1, L) if Ep else [0.0] * (4 ** L)   # K E+ (unnormalised)
        H2 = hellinger2(qS, qg)
        DB = -math.log1p(-H2)
        fs = [{"A": 1, "C": -1, "G": 0, "T": 0}, {"A": 0, "C": 1, "G": -1, "T": 0},
              {"A": 2, "C": -1, "G": -1, "T": 0}]
        events = []
        for _ in range(12):
            dens = rnd.choice((0.05, 0.2, 0.5, 0.8))
            events.append([rnd.random() < dens for _ in range(4 ** L)])
        for f in fs:
            Fv = [sum(f[ch] for ch in read_letters(i, L)) for i in range(4 ** L)]
            for th in sorted(set(Fv)):
                events.append([v >= th for v in Fv])
                events.append([v <= th for v in Fv])
            # far-from-gained-levels events A_t
            Z = {sum(f[ch] for ch in x) for x in Ep}
            for t in (0.5, 1.0, 1.5, 2.5):
                events.append([all(abs(v - LAMf * z) > t for z in Z) for v in Fv])
        for A in events:
            xS = sum(p for p, a in zip(qS, A) if a)
            xg = sum(p for p, a in zip(qg, A) if a)
            xE = sum(p for p, a in zip(qE, A) if a)
            check(xg <= h / h2 * xS + xE / h2 + 1e-12, "[F] q_g(A) <= (h/h')q_S(A) + KE+(A)/h'")
            check((math.sqrt(xS) - math.sqrt(xg)) ** 2 <= 2 * H2 + 1e-12, "[F] two-point Hellinger")
            bound = 2 * xE / dh + 32 * h2 * h2 * DB / dh ** 2
            check(xS <= bound + 1e-12, "[F] dilution inequality")
            if MUTATE:
                check(xS <= 2 * xE / dh + 1e-12, "[F] mutated: dilution without D_B term")
            if xS > 2 * xE / dh + 1e-12:
                nmut += 1
            n += 1
    # path-counting lemma: Far >= 2 sum_c (|I_c|/D - 1)_+
    npath = 0
    for _ in range(3000):
        hlen = rnd.randint(3, 60)
        D = rnd.randint(1, 4)
        Wp = [0]
        for _ in range(hlen - 1):
            Wp.append(Wp[-1] + rnd.randint(-D, D))
        # close the loop with steps <= D
        while abs(Wp[-1] - Wp[0]) > D:
            Wp.append(Wp[-1] - D if Wp[-1] > Wp[0] else Wp[-1] + D)
        Zs = sorted(rnd.sample(range(min(Wp) - 3, max(Wp) + 4), rnd.randint(1, 3)))
        delta = rnd.choice((0.5, 1, 2, 3.5))
        far = sum(1 for v in Wp if min(abs(v - z) for z in Zs) >= delta)
        lo, hi = min(Wp), max(Wp)
        # uncovered components of [lo, hi] minus union (z - delta, z + delta)
        cuts = [(lo, hi)]
        for z in Zs:
            new = []
            for (x0, x1) in cuts:
                if z + delta <= x0 or z - delta >= x1:
                    new.append((x0, x1))
                    continue
                if x0 <= z - delta:
                    new.append((x0, z - delta))
                if z + delta <= x1:
                    new.append((z + delta, x1))
            cuts = new
        need = 2 * sum(max(0.0, (x1 - x0) / D - 1) for (x0, x1) in cuts)
        check(far >= need - 1e-9, "[F] path lemma")
        npath += 1
    print("  [F] %d (pair, event) cases (%d where the D_B term is needed), %d paths" % (n, nmut, npath))


# ------------------------------------------------------------------ [G]
def block_G():
    rnd = random.Random(5063)
    n = 0
    for _ in range(600):
        L = rnd.randint(2, 6)
        while True:
            P = rnd.randint(1, 5)
            u = "".join(rnd.choice(AL[:rnd.randint(2, 4)]) for _ in range(P))
            if is_primitive(u):
                break
        r = max(1, -(-(L - 1) // P)) + rnd.randint(0, 2)
        X = "".join(rnd.choice(AL) for _ in range(rnd.randint(1, 6)))
        a_ = rnd.randint(1, 3)
        S, g = X + u * r, X + u * (r + a_)
        cS, cg = counts(S, L), counts(g, L)
        cU = Counter(windows(u, L))    # cyclic windows of u = phase windows of u^infinity
        want = Counter(cS)
        for x, c in cU.items():
            want[x] += a_ * c
        diff_ok = all(cg[x] == want[x] for x in set(cg) | set(want))
        check(diff_ok, "[G] c_g = c_S + a c_U (rP >= L-1)")
        k_in = (r * P - L + 1) // P
        if k_in >= 1:
            check(all(cS[x] >= k_in * c for x, c in cU.items()), "[G] q_S >= rho q_U")
        n += 1
    print("  [G] %d tandem insertions" % n)


# ------------------------------------------------------------------ [H]
def block_H():
    n = 0
    worst = 0.0
    for S, g, L in dilution_pairs():
        hS, hg = len(S), len(g)
        D1 = {a: Fr(S.count(a), hS) - Fr(g.count(a), hg) for a in AL}
        if all(v == 0 for v in D1.values()):
            continue
        lcm = hS * hg // math.gcd(hS, hg)
        qS = read_law(counts(S, L), hS, L)
        qg = read_law(counts(g, L), hg, L)
        Sh = Counter(tuple(x.count(a) for a in AL) for x in windows(S, L))
        gh = Counter(tuple(x.count(a) for a in AL) for x in windows(g, L))
        fstar = {a: lcm * D1[a] for a in AL}
        for f in [fstar] + menu(D1):
            if sum(f[a] * D1[a] for a in AL) == 0:
                continue
            e = float(exponent(Sh, gh, hS, hg, L, f, D1))
            lawS, lawg = Counter(), Counter()
            for i in range(4 ** L):
                v = sum(f[ch] for ch in read_letters(i, L))
                lawS[v] += qS[i]
                lawg[v] += qg[i]
            keys = set(lawS) | set(lawg)
            BC = sum(math.sqrt(lawS[k] * lawg[k]) for k in keys)
            DBF = -math.log(min(1.0, BC))
            check(e <= 2 * DBF * (1 + 1e-9) + 1e-15, "[H] e(f) <= 2 D_B(law of F)")
            if MUTATE:
                check(e <= DBF / 4 + 1e-15, "[H] mutated: e(f) <= D_B^F / 4")
            if DBF > 0:
                worst = max(worst, e / (2 * DBF))
            n += 1
    print("  [H] %d (pair, score) cases, largest e/(2 D_B^F) = %.3f" % (n, worst))


# ------------------------------------------------------------------ [I]
def comp_dist(nA_pos, nC_pos, L):
    """Law of (#A, #C) in a read from a window with nA_pos A's and nC_pos
    C's (other letters 0), as a dict, floats."""
    d = {(0, 0): 1.0}
    for src, k in (("A", nA_pos), ("C", nC_pos)):
        pA = 57 / 60 if src == "A" else 1 / 60
        pC = 57 / 60 if src == "C" else 1 / 60
        pO = 2 / 60
        for _ in range(k):
            nd = {}
            for (x, y), v in d.items():
                nd[(x + 1, y)] = nd.get((x + 1, y), 0.0) + v * pA
                nd[(x, y + 1)] = nd.get((x, y + 1), 0.0) + v * pC
                nd[(x, y)] = nd.get((x, y), 0.0) + v * pO
            d = nd
    return d


def hyper_EM2(j, j2, L):
    tot = Fr(0)
    for i in range(0, min(j, j2) + 1):
        tot += Fr(math.comb(j, i) * math.comb(L - j, j2 - i), math.comb(L, j2)) * M2 ** i
    return tot


def block_I():
    n = 0
    for L in (12, 24, 48):
        cA = comp_dist(L, 0, L)
        for m in (1, 2, 3, 4):
            if L < 2 ** (m - 1) + 1:
                continue
            js = [len(C) for C in defect_offsets(m, L)]
            nd = len(js)
            hist = Counter(js)
            cQ = {}
            for j, c in hist.items():
                for k, v in comp_dist(L - j, j, L).items():
                    cQ[k] = cQ.get(k, 0.0) + v * c / nd
            chi_comp = sum((cQ.get(k, 0.0) - cA[k]) ** 2 / cA[k] for k in cA)
            chi_bar = sum(c1 * c2 * hyper_EM2(j1, j2, L) for j1, c1 in hist.items()
                          for j2, c2 in hist.items()) / Fr(nd * nd) - 1
            bound = float(V5) * m * m * math.exp(float(M2) * m * m / L) / L
            check(chi_comp <= float(chi_bar) * (1 + 1e-9), "[I] composition chi^2 <= chi^2(Qbar)")
            check(float(chi_bar) <= bound * (1 + 1e-12), "[I] chi^2(Qbar) bound")
            chi_full, _ = chi_offsets(m, L)
            n += 1
            print("  [I] L=%d m=%d: chi(full)=%.4g  chi(counts)=%.4g  bound=%.4g"
                  % (L, m, float(chi_full), chi_comp, bound))
    print("  [I] %d cases" % n)


def main():
    print("verify_506_spread_gain%s" % (" (--mutate)" if MUTATE else ""))
    block_A()
    block_B()
    rows = block_C()
    block_D(rows)
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    if FAILS:
        by = Counter(msg.split("]")[0] + "]" for msg in FAILS)
        print("  failures by section: " + ", ".join("%s %d" % kv for kv in sorted(by.items())))
        print("FAILED: %d of %d checks; first: %s" % (len(FAILS), CHECKS, FAILS[0]))
        sys.exit(1)
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
