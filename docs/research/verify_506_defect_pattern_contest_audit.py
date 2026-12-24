#!/usr/bin/env python3
"""Independent audit checker for defect-pattern-contest-506.md (#506, epsilon = 1/20).

Written from the note's statements only (no code shared with the note's verifier).
Standard library only; run with `python3 -I`.  Prints "OK: ..." and exits 0 on
success; prints "FAILED: ..." and exits 1 otherwise.  `--mutate` replaces several
true statements by false (stronger) variants; the run must then exit 1.

Parts
  [K] constants in exact Fraction arithmetic: mu, Mt, Mt3, M2, M3, Mt/M2, the
      covariance ratios, the bracket Br(m) <= 115 m^2 57^m (m <= 400 exact), the
      Xi / kappa_m pieces, the Theorem CF constant 0.25 on a grid of b in (0, 1/2]
      (exact), the Lemma TP threshold 36.01/C (t = 3 exact with ln 2 bracket;
      monotone in t), the range m <= 5.2e6 (rigorous log bracket), Theorem 5's
      budget with the abort share, the Lemma CAP abort for pairs of two near-twins.
  [X] Corollary CF2: C3's hypotheses => (H) at the correct minimal L = max(2^m - 2,
      36, 2^(m-1) + 1): exact for m <= 120, Decimal for m <= 20000; the instance.
  [L] exact cluster read laws (integer arithmetic over {A, C, O}): exact moments of
      the zero-A pattern score, H^2 and D_B in 80-digit Decimal; Theorem CF on the
      note's 60 instances (min and max of e/D_B); the cost gate (exact expected scan
      cost <= 3L); Theorem IT on these laws; count-law Bhattacharyya bound
      2 D_B^comp / D_B (every letter-count test); the linear score BELOW (H).
  [P] Lemmas P1, P2, P3 by brute force over all 4^L reads (exact), random
      patterns, windows and weights.
  [B] Lemma B: exact failure probabilities of the threshold contest (ties fail) on
      tiny cluster laws for n_2 = 1..8 against exp(-n_2 e).
  [I] Theorem IT on random pairs of laws (Fractions + Decimal H^2).
  [D] Lemma ADD on random cell partitions.
  [H] Lemma HR on random two-part laws (variance step and inequality).
  [W] Lemma DIL on random word pairs of different lengths (exact read laws).
"""
import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q

getcontext().prec = 80
MUT = "--mutate" in sys.argv[1:]
NCHK = 0
BAD = []
NOTES = []


def ok(cond, label):
    global NCHK
    NCHK += 1
    if not cond:
        BAD.append(label)


def dsqrt(fr):
    return (Decimal(fr.numerator) / Decimal(fr.denominator)).sqrt()


def dln1m(x):
    """-ln(1 - x) for Decimal x in [0, 1)."""
    return -((Decimal(1) - x).ln())


# ---------------------------------------------------------------- channel
def Kch(y, x):
    return Q(57, 60) if y == x else Q(1, 60)


ALPHA = "ACGT"
WZ = {"A": Q(0), "C": Q(57), "G": Q(1), "T": Q(1)}
mu = sum(Kch(y, "A") * WZ[y] for y in ALPHA)
Mt = sum(Kch(y, "C") * WZ[y] for y in ALPHA)
MtA2 = sum(Kch(y, "A") * WZ[y] ** 2 for y in ALPHA)
Mt3 = sum(Kch(y, "C") * WZ[y] ** 2 for y in ALPHA)
r = {y: Kch(y, "C") / Kch(y, "A") for y in ALPHA}
M2 = sum(Kch(y, "A") * r[y] ** 2 for y in ALPHA)
M3 = sum(Kch(y, "A") * r[y] ** 3 for y in ALPHA)
v5 = M2 - 1
C = Q(3 * 10 ** 14)
LN2_LO, LN2_HI = Q(693147180559, 10 ** 12), Q(693147180560, 10 ** 12)


def Br(m):
    return (Mt3 ** m + m * m * Mt ** (m - 1) * Mt3
            + Q(11008, 100) * m * (m - 1) * Mt ** m * (Mt ** m + m * m * Mt)
            + (Mt ** m + m * m * Mt) ** 2)


# ---------------------------------------------------------------- [K]
def part_K():
    ok(mu == Q(59, 60), "[K] mu")
    ok(Mt == Q(3251, 60) and MtA2 == Mt, "[K] Mt = E[w|C] = E[w^2|A]")
    ok(Mt3 == Q(185195, 60), "[K] Mt3")
    ok(M2 == Q(46327, 855), "[K] M2")
    ok(M3 == (Q(1, 3249) + 185195) / 60, "[K] M3")
    ok(Mt / M2 == 1 - Q(15, 2779620), "[K] Mt/M2")
    ok(Q(15, 2779620) < Q(54, 10 ** 7), "[K] 15/2779620 < 5.4e-6")
    ratA = MtA2 / mu ** 2
    ratC = Mt3 / Mt ** 2
    ok(Q(56036, 1000) - Q(1, 1000) < ratA < Q(56037, 1000), "[K] ratio at A = 56.036")
    ok(Q(10513, 10000) < ratC < Q(10514, 10000), "[K] ratio at C = 1.0514")
    ok(ratA - 1 <= Q(5504, 100) and ratC - 1 <= Q(5504, 100), "[K] covariance excess <= 55.04")
    cbr = 60 if MUT else 115
    for m in range(1, 401):
        ok(Br(m) / Mt ** m <= cbr * m * m * Q(57) ** m, "[K] Br(m) <= 115 m^2 57^m, m=%d" % m)
    # termwise (all m): five bounds
    terms = [Q(1), Mt3 / (57 * Mt), Q(11008, 100) * Mt / 57,
             Q(11008, 100) * 2 * Mt / 57 ** 2, 4 * Mt / 57]
    ok(sum(terms) < 115, "[K] termwise sum < 115")
    ok(Mt3 / Mt < 57 and Mt < 57, "[K] ratios below 57 (powers decrease)")
    # term4 maximal at m = 2: ratio of consecutive terms (m+1)/(m-1) Mt... : 110.08 m(m-1) Mt/57^m
    for m in range(2, 400):
        ok(Q(11008, 100) * m * (m - 1) * Mt / Q(57) ** m <= terms[3], "[K] term4 max at m=2")
        ok(m * (m - 1) * Mt ** (1 - m) <= Q(37, 1000), "[K] m(m-1)Mt^(1-m) <= 0.037")
        ok(Q(5504, 100) * m * (m - 1) / Mt ** m <= Q(375, 10000), "[K] 55.04 m(m-1)/Mt^m")
        ok(2 * v5 * m * (m - 1) / M2 ** m <= Q(725, 10000), "[K] 2 v5 m(m-1)/M2^m")
        ok((1 + m * m * Mt ** (1 - m)) ** 2 <= 4, "[K] (1 + m^2 Mt^(1-m))^2 <= 4")
    # tail m >= 400: each sequence ratio < 1 (consecutive ratio (m+1)/(m-1) / Mt < 1)
    ok(Q(401, 399) / Mt < 1 and Q(401, 399) / M2 < 1, "[K] tails decrease")
    # partial-window sums and kappa_m
    ok(1 / (M2 - 2) + 1 / (2 * M2 - 1) <= Q(285, 10000), "[K] 1/(M2-2) + 1/(2M2-1) <= 0.0285")
    ok(1 / (2 * M2 - 1) <= Q(9314, 10 ** 6), "[K] 1/(2M2-1) <= 0.009314")
    ok(Q(1009314, 10 ** 6) + Q(285, 10000) + Q(725, 10000) <= Q(112, 100), "[K] kappa_m <= 1.12")
    # (1 + sqrt(1 - w))^2 >= 3.998 at w = 1/1001: (1 + s)^2 >= 3.998 with s^2 = 1000/1001
    s_lo = Q(99950, 100000)
    ok(s_lo ** 2 <= Q(1000, 1001) and (1 + s_lo) ** 2 >= Q(3998, 1000), "[K] 3.998")
    # Theorem CF constant: 7.996 a (1 - 1e-3)(1 - mu/Mt)^2 / ((8 Xi + 1/30) 1.12) >= 0.25 for b in (0, 1/2]
    cst = Q(27, 100) if MUT else Q(25, 100)
    worst = None
    for k in range(1, 501):
        b = Q(k, 1000)
        a = 1 - b
        Xi = 1 + Q(37, 1000) + b * Q(10375, 10000) + Q(75, 1000)
        val = Q(7996, 1000) * a * Q(999, 1000) * (1 - mu / Mt) ** 2 / ((8 * Xi + Q(1, 30)) * Q(112, 100))
        worst = val if worst is None else min(worst, val)
        ok(val >= cst, "[K] CF constant at b=%s" % b)
    NOTES.append("[K] CF constant: worst over b in (0,1/2] = %.5f (b = 1/2)" % float(worst))
    ok((1 - mu / Mt) ** 2 >= Q(964, 1000), "[K] (3192/3251)^2 >= 0.964")
    # Lemma TP threshold at t = 3, rigorous: 4 (3 ln2 + 6 ln2 + 0.001) / (C (t-2) ln2)
    thr = 4 * (9 * LN2_HI + Q(1, 1000)) / (C * LN2_LO)
    tlim = Q(3599, 100) if MUT else Q(3601, 100)
    ok(thr <= tlim / C, "[K] TP threshold <= 36.01/C")
    ok(thr >= Q(36005, 1000) / C, "[K] TP threshold >= 36.005/C (tight)")
    # monotone decreasing in t: derivative sign of (t ln2 + 6 ln2 + 0.001)/(t - 2) is -(8 ln2 + 0.001) < 0
    ok(-(8 * LN2_LO + Q(1, 1000)) < 0, "[K] TP monotone")
    ok(abs(Q(3601, 100) / C - Q(12003, 10 ** 17)) < Q(1, 10 ** 17), "[K] 36.01/C = 1.2003e-13")
    # m range: ln 0.25 - m (x + x^2) >= ln(36.01/C), x = 15/2779620 (ln(1-x) >= -x - x^2)
    x = Decimal(15) / Decimal(2779620)
    lhs = Decimal("0.25").ln() - Decimal(5200000) * (x + x * x)
    ok(lhs >= (Decimal("36.01") / Decimal(3 * 10 ** 14)).ln(), "[K] m <= 5.2e6")
    x54 = Decimal("5.4e-6")
    ok(Decimal("0.25").ln() - Decimal(5200000) * (x54 + x54 * x54) >= (Decimal("36.01") / Decimal(3 * 10 ** 14)).ln(),
       "[K] m <= 5.2e6 with 5.4e-6")
    mmax = int(((Decimal("0.25") * Decimal(3 * 10 ** 14) / Decimal("36.01")).ln()) / (x + x * x))
    NOTES.append("[K] largest m with 0.25 (Mt/M2)^m >= 36.01/C: about %d" % mmax)
    # Theorem 5 budget with the abort share
    e_hi = Q(2718281828, 10 ** 9) + Q(1, 10 ** 9)
    e_lo = Q(2718281828, 10 ** 9)
    base = Q(1, 2) + Q(15, 128) + Q(15, 64) + Q(15, 128) / e_lo
    ok(base < Q(8947, 10000), "[K] Theorem 5 budget 0.8947")
    ok(base + Q(1, 16) < Q(98, 100) and base < Q(91, 100), "[K] budget + delta/16 < 0.98")
    # Lemma CAP for a pair of two near-twins of the truth: E_S cost <= tau (1 + eps'),
    # eps' = T_max sqrt(2 D_B)/tau <= (log2(2B) + 1) sqrt(2 kappa L/B^3) <= (log2(2B)+1) sqrt(2 kappa)/B
    kap = 3.164e-9
    worst_eps = max((math.log2(2 * B) + 1) * math.sqrt(2 * kap) / B for B in range(3, 100000))
    ok(worst_eps < 2e-4, "[K] near-twin cost excess < 2e-4")
    ok(2 * math.log(2) - 1 - 2e-4 > 1 / 3, "[K] CAP exponent survives the excess")
    NOTES.append("[K] Lemma CAP excess factor for pairs of two near-twins <= %.2e" % worst_eps)
    # abort below delta/(16 k^2) under the promise: n_2 >= (5.7e9 B^3 t - 1)/2 (B > L)
    for B in (3, 10, 10 ** 3, 10 ** 10, 10 ** 50, 10 ** 200):
        for t in (3, 10, 100, 10 ** 4):
            n2 = (Decimal("5.7e9") * Decimal(B) ** 3 * t - 1) / 2
            expo = n2 / (3 * (Decimal(B).ln() / Decimal(2).ln() + 2))
            need = Decimal(t) * Decimal(2).ln() + Decimal(16 * 256).ln()
            ok(expo > need, "[K] abort below delta/(16 k^2)")


# ---------------------------------------------------------------- [X]
def part_X():
    lin = Decimal(1000611) / Decimal(10 ** 6)
    rat = 57 * M2 / M3
    ok(Q(1000610, 10 ** 6) < rat < Q(1000611, 10 ** 6), "[X] 57 M2/M3")
    for m in range(1, 121):
        s = 2 ** (m - 1) - 1
        L = max(2 * s, 36, 2 ** (m - 1) + 1)
        nd = s + L
        Np = L - s
        hC3 = 100 * Q(nd) ** 3 * M3 ** m / (Np * (M2 ** m - 1))
        ok(hC3 >= 4600 * m * m * Q(57) ** m, "[X] C3 => 4600 m^2 57^m, m=%d" % m)
        ok(hC3 >= 40 * Br(m) / Mt ** m, "[X] C3 => 40 Br/Mt^m, m=%d" % m)
        ok(hC3 >= 2 * nd and hC3 >= 40 * Q(57) ** m, "[X] C3 => 2 n_d, 40 57^m, m=%d" % m)
        # monotone in L for L >= 2 s: (s + L)^3/(L - s) has derivative (s+L)^2 (2L - 4s) >= 0
        ok(2 * L - 4 * s >= 0, "[X] monotone in L, m=%d" % m)
    # Decimal for m <= 20000 at the correct L (2^m - 2 or 36)
    for m in range(1, 20001, 7):
        lnL = max(Decimal(36).ln(), (Decimal(2) ** m - 2).ln() if m >= 2 else Decimal(0))
        need = Decimal(46).ln() + 2 * Decimal(m).ln() + m * lin.ln()
        ok(2 * lnL >= need, "[X] L^2 >= 46 m^2 (57M2/M3)^m, m=%d" % m)
    # instance
    for m in (9, 10, 12):
        L, h = 10 ** 9, 10 ** 50
        s = 2 ** (m - 1) - 1
        nd = s + L
        ok(L >= 2 * s and h >= 2 * nd and h >= 1000 and h >= 40 * Q(57) ** m and h >= 40 * Br(m) / Mt ** m,
           "[X] instance (H) m=%d" % m)
        ok(h + 1 > 2 ** (m - 1) + L, "[X] instance membership length m=%d" % m)
        rho = Q(25, 100) * (Mt / M2) ** m
        marg = rho * C * LN2_LO / 4 / (9 * LN2_HI + Q(1, 1000))
        ok(marg > 10 ** 12, "[X] instance margin > 1e12 m=%d" % m)
        if m == 12:
            NOTES.append("[X] instance margin at m=12: %.3e" % float(marg))


# ---------------------------------------------------------------- [L] cluster laws
NA = {"A": 57, "C": 1, "O": 2}   # 60 K(.|A)
NC = {"A": 1, "C": 57, "O": 2}   # 60 K(.|C)
WI = {"A": 0, "C": 57, "O": 1}


def cluster(m, L):
    P = [2 ** j - 1 for j in range(m)]
    s = P[-1]
    wins = [frozenset(p - i for p in P if 0 <= p - i < L) for i in range(-(L - 1), s + 1)]
    nd = len(wins)
    Np = L - s
    rows = []
    for y in itertools.product("ACO", repeat=L):
        PA = 1
        for c in y:
            PA *= NA[c]
        PQ = 0
        for cs in wins:
            t = 1
            for i, c in enumerate(y):
                t *= NC[c] if i in cs else NA[c]
            PQ += t
        F = 0
        cost = L
        for sh in range(Np):
            pr = 1
            for p in P:
                cost += 1
                pr *= WI[y[sh + p]]
                if pr == 0:
                    break
            F += pr
        comp = (y.count("A"), y.count("C"))
        rows.append((PA, PQ, F, cost, comp))
    return P, s, wins, nd, Np, rows


def laws(rows, nd, h, L):
    """exact q_S, q_g as Fractions (G and T merged into O, sufficient)."""
    den = 60 ** L
    qS = [Q((h - nd) * PA + PQ, h * den) for (PA, PQ, F, c, cp) in rows]
    qg = [Q((h + 1 - nd) * PA + PQ, (h + 1) * den) for (PA, PQ, F, c, cp) in rows]
    assert sum(qS) == 1 and sum(qg) == 1
    return qS, qg


def bernstein(qS, qg, psi, R=None, sig=None):
    Delta = sum((a - b) * p for a, b, p in zip(qS, qg, psi))
    if Delta < 0:
        psi = [-p for p in psi]
        Delta = -Delta
    if R is None:
        R = max(psi) - min(psi)
    out = None
    for k, q in enumerate((qS, qg)):
        m1 = sum(a * p for a, p in zip(q, psi))
        var = sum(a * p * p for a, p in zip(q, psi)) - m1 * m1 if sig is None else sig[k]
        v = Delta * Delta / (8 * var + Q(4, 3) * R * Delta)
        out = v if out is None else min(out, v)
    return out, Delta


def hell(qS, qg):
    tot = Decimal(0)
    for a, b in zip(qS, qg):
        d = dsqrt(a) - dsqrt(b)
        tot += d * d
    return tot / 2


def part_L():
    cst = 1.5 if MUT else 0.25
    ratios = []
    cache = {}
    for m in (1, 2, 3):
        for L in range(2, 10):
            if L < 2 * (2 ** (m - 1) - 1):
                continue
            cache[(m, L)] = cluster(m, L)
    # Theorem CF on the note's grid
    for (m, L), (P, s, wins, nd, Np, rows) in sorted(cache.items()):
        hH = max(2 * nd, 1000, 40 * 57 ** m, math.ceil(40 * Br(m) / Mt ** m))
        for h in (hH, 10 * hH, 10 ** 15):
            qS, qg = laws(rows, nd, h, L)
            F = [Q(rw[2]) for rw in rows]
            e, Delta = bernstein(qS, qg, F, R=Q(Np * 57 ** m))
            H2 = hell(qS, qg)
            DB = dln1m(H2)
            ok(H2 < Decimal("1e-3"), "[L] H^2 < 1e-3")
            ratio = Decimal(e.numerator) / Decimal(e.denominator) / DB
            ratios.append(float(ratio))
            ok(ratio >= Decimal(cst) * (Decimal(1) - Decimal(15) / Decimal(2779620)) ** m,
               "[L] Theorem CF m=%d L=%d h=%d" % (m, L, h))
            # Delta lower bound of the proof (exact)
            w = Q(1, h + 1)
            ok(Delta >= w / h * Np * (Mt ** m - mu ** m), "[L] Delta lower bound")
            # cost gate: exact expected cost <= 3 L under both truths; <= 2.1 L + 2.1 m^2
            for q in (qS, qg):
                ec = sum(a * rw[3] for a, rw in zip(q, rows))
                ok(ec <= 3 * L, "[L] cost gate <= 3L")
                ok(ec <= Q(21, 10) * L + Q(21, 10) * m * m, "[L] cost <= 2.1L + 2.1m^2")
    NOTES.append("[L] Theorem CF: %d instances, e/D_B in [%.4f, %.4f]" % (len(ratios), min(ratios), max(ratios)))
    ok(len(ratios) == 60, "[L] 60 instances")
    ok(0.967 <= min(ratios) and max(ratios) <= 1.05, "[L] ratios in [0.967, 1.05]")
    # Theorem IT and letter-count bound at h = 1e12
    for (m, L) in ((1, 8), (2, 8), (3, 8), (3, 9)):
        P, s, wins, nd, Np, rows = cache[(m, L)]
        h = 10 ** 12
        qS, qg = laws(rows, nd, h, L)
        H2 = hell(qS, qg)
        DB = dln1m(H2)
        u = [(a - b) / (a + b) for a, b in zip(qS, qg)]
        eu, _ = bernstein(qS, qg, u, R=Q(2), sig=[sum(a * x * x for a, x in zip(q, u)) for q in (qS, qg)])
        cit = Decimal(1) if MUT else Decimal(3) / Decimal(16)
        ok(Decimal(eu.numerator) / Decimal(eu.denominator) >= cit * (1 - H2) * DB, "[L] Theorem IT cluster")
        # count laws: comp (nA, nC) (nO determined); G/T split is sufficient-free
        cS, cg = {}, {}
        for a, b, rw in zip(qS, qg, rows):
            cS[rw[4]] = cS.get(rw[4], 0) + a
            cg[rw[4]] = cg.get(rw[4], 0) + b
        BC = sum(dsqrt(cS[k]) * dsqrt(cg[k]) for k in cS)
        DBc = -(BC.ln())
        bound = 2 * DBc / DB
        F = [Q(rw[2]) for rw in rows]
        eF, _ = bernstein(qS, qg, F, R=Q(Np * 57 ** m))
        # a count test that is certified: the triangular score of the count law (Theorem IT on counts)
        ks = sorted(cS)
        uc = {k: (cS[k] - cg[k]) / (cS[k] + cg[k]) for k in ks}
        ucnt = [uc[rw[4]] for rw in rows]
        ec, _ = bernstein(qS, qg, ucnt, R=Q(2), sig=[sum(a * x * x for a, x in zip(q, ucnt)) for q in (qS, qg)])
        lowc = Decimal(ec.numerator) / Decimal(ec.denominator) / DB
        # the three linear contrasts of the note: e_C - e_A, e_C - e_O, e_C - e_A - e_O/2
        best_lin = Decimal(0)
        for fA, fC, fO in ((-2, 2, 0), (0, 2, -2), (-2, 2, -1)):
            lin = [Q(fA * rw[4][0] + fC * rw[4][1] + fO * (L - rw[4][0] - rw[4][1])) for rw in rows]
            el, _ = bernstein(qS, qg, lin)
            best_lin = max(best_lin, Decimal(el.numerator) / Decimal(el.denominator) / DB)
        # the plain C count (f = e_C), not among the note's three contrasts
        ccount = [Q(rw[4][1]) for rw in rows]
        ecc, _ = bernstein(qS, qg, ccount)
        ccr = Decimal(ecc.numerator) / Decimal(ecc.denominator) / DB
        NOTES.append("[L] (m,L)=(%d,%d) h=1e12: note's 3 linear counts e/D_B = %.4g; C count %.4g; triangular count"
                     " score %.4g; every count test <= %.4g; pattern e/D_B = %.4f"
                     % (m, L, float(best_lin), float(ccr), float(lowc), float(bound),
                        float(Decimal(eF.numerator) / Decimal(eF.denominator) / DB)))
        ok(lowc <= bound and best_lin <= bound, "[L] count tests below Le Cam bound")
        if m == 3:
            ok(bound < Decimal("0.3"), "[L] every count test <= 0.3 D_B at m=3")
            ok(ccr >= best_lin and ccr < Decimal("1.2") * best_lin, "[L] C count ~ best linear count")
            ok(lowc > 10 * best_lin, "[L] a nonlinear count test beats the linear counts > 10x")
    # BELOW the (H) threshold: the linear score keeps a constant share (tests the note's
    # [proved] remark that (H)-type hypotheses are needed for a linear score)
    worst_below = None
    for (m, L) in ((2, 4), (3, 6), (3, 8)):
        P, s, wins, nd, Np, rows = cache[(m, L)]
        for h in (2 * nd, 100, 1000, 10 ** 4):
            if h < 2 * nd:
                continue
            qS, qg = laws(rows, nd, h, L)
            F = [Q(rw[2]) for rw in rows]
            e, _ = bernstein(qS, qg, F, R=Q(Np * 57 ** m))
            DB = dln1m(hell(qS, qg))
            rt = float(Decimal(e.numerator) / Decimal(e.denominator) / DB)
            worst_below = rt if worst_below is None else min(worst_below, rt)
    ok(worst_below > 0.15, "[L] linear score below (H) keeps > 0.15 D_B on small cases")
    NOTES.append("[L] below (H) (h from 2 n_d to 1e4 << 57^m): smallest e/D_B = %.3f" % worst_below)


# ---------------------------------------------------------------- [P]
def enum_reads(x):
    L = len(x)
    for y in itertools.product(ALPHA, repeat=L):
        pr = Q(1)
        for i in range(L):
            pr *= Kch(y[i], x[i])
        yield y, pr


def part_P():
    rng = random.Random(2026)
    for trial in range(150):
        L = rng.randint(2, 4)
        x = "".join(rng.choice(ALPHA) for _ in range(L))
        d = rng.randint(0, L - 1)
        P = sorted(set([0, d] + [rng.randint(0, d) for _ in range(rng.randint(0, 2))]))
        phi = {j: {c: Q(rng.randint(0, 6), rng.randint(1, 4)) for c in ALPHA} for j in P}
        Sh = range(L - max(P))
        bf1 = bf2 = Q(0)
        for y, pr in enum_reads(x):
            F = Q(0)
            for sft in Sh:
                t = Q(1)
                for j in P:
                    t *= phi[j][y[sft + j]]
                F += t
            bf1 += pr * F
            bf2 += pr * F * F
        Kphi = lambda j, c: sum(Kch(yy, c) * phi[j][yy] for yy in ALPHA)
        f1 = sum(math.prod([Kphi(j, x[sft + j]) for j in P]) for sft in Sh)
        f2 = Q(0)
        for s1 in Sh:
            for s2 in Sh:
                cover = {}
                for j in P:
                    cover.setdefault(s1 + j, []).append(j)
                    cover.setdefault(s2 + j, []).append(j)
                t = Q(1)
                for i, js in cover.items():
                    t *= sum(Kch(yy, x[i]) * math.prod([phi[j][yy] for j in js]) for yy in ALPHA)
                f2 += t
        if MUT and trial == 0:
            f2 += 1
        ok(f1 == bf1, "[P] Lemma P1 window mean")
        ok(f2 == bf2, "[P] Lemma P2 window second moment")
    # Lemma P3: expected scan cost with zero at background letter a
    for trial in range(80):
        L = rng.randint(2, 5)
        a = rng.choice(ALPHA)
        x = "".join(rng.choice(ALPHA) for _ in range(L))
        d = rng.randint(0, L - 1)
        P = sorted(set([0, d] + [rng.randint(0, d) for _ in range(rng.randint(0, 3))]))
        Sh = range(L - max(P))
        bf = Q(0)
        for y, pr in enum_reads(x):
            cst = L
            for sft in Sh:
                for j in P:
                    cst += 1
                    if y[sft + j] == a:
                        break
            bf += pr * cst
            ok(cst <= len(Sh) * len(P) + L, "[P] cost cap N_P |P| + L")
        fm = Q(L)
        for sft in Sh:
            run = Q(1)
            for j in P:
                fm += run
                run *= 1 - Kch(a, x[sft + j])
        ok(fm == bf, "[P] Lemma P3 expected cost")
    # cluster cost per window: (20/19) N' + m + 3.1 m^2 bound for every window, m <= 7
    for m in range(1, 8):
        P = [2 ** j - 1 for j in range(m)]
        s = P[-1]
        for L in (max(2 * s, 2), max(2 * s, 2) + 5):
            wins = [frozenset(p - i for p in P if 0 <= p - i < L) for i in range(-(L - 1), s + 1)]
            Np = L - s
            for cs in wins + [frozenset()]:
                tot = Q(0)
                for sft in range(Np):
                    run = Q(1)
                    for p in P:
                        tot += run
                        run *= Q(59, 60) if sft + p in cs else Q(1, 20)
                ok(tot <= Q(20, 19) * Np + (m + Q(31, 10) * m * m if cs else 0), "[P] cluster window cost")
    # gate under (H) for every m: L + (20/19) N' + b (m + 3.1 m^2) <= 3L since b <= 1.5 L/(4600 m^2 57^m)
    for m in range(1, 200):
        ok(Q(15, 10) * (m + Q(31, 10) * m * m) / (4600 * m * m * Q(57) ** m) < Q(9, 10) - Q(1, 19),
           "[P] gate 3L under (H)")


# ---------------------------------------------------------------- [B]
def part_B():
    # tiny cluster laws m = 1, L = 2, small h: exact failure probability of the contest
    P, s, wins, nd, Np, rows = cluster(1, 2)
    for h in (8, 12, 30):
        qS, qg = laws(rows, nd, h, 2)
        F = [rw[2] for rw in rows]
        e, Delta = bernstein(qS, qg, [Q(f) for f in F], R=Q(Np * 57))
        mS = sum(a * f for a, f in zip(qS, F))
        mg = sum(b * f for b, f in zip(qg, F))
        thr2 = mS + mg   # S wins iff sum > n (mS+mg)/2, i.e. 2 sum > n thr2
        for T, q in (("S", qS), ("g", qg)):
            dist = {}
            for a, f in zip(q, F):
                dist[f] = dist.get(f, 0) + a
            cur = {0: Q(1)}
            for n in range(1, 9):
                nxt = {}
                for sm, pr in cur.items():
                    for f, pa in dist.items():
                        nxt[sm + f] = nxt.get(sm + f, 0) + pr * pa
                cur = nxt
                if T == "S":
                    fail = sum(pr for sm, pr in cur.items() if 2 * sm <= n * thr2)
                else:
                    fail = sum(pr for sm, pr in cur.items() if 2 * sm >= n * thr2)
                bound = math.exp(-n * float(e)) * (0.5 if MUT else 1.0)
                ok(float(fail) <= bound * (1 + 1e-12), "[B] Lemma B exact failure n=%d T=%s h=%d" % (n, T, h))


# ---------------------------------------------------------------- [I] [D] [H]
def rand_pair(rng, n):
    base = [Q(rng.randint(1, 60)) for _ in range(n)]
    tot = sum(base)
    qS = [b / tot for b in base]
    # perturbation: sometimes concentrated on the smallest atom (adversarial)
    pert = [Q(rng.randint(-30, 30)) for _ in range(n)]
    if rng.random() < 0.3:
        i = min(range(n), key=lambda k: qS[k])
        pert = [Q(0)] * n
        pert[i] = Q(1)
        pert[(i + 1) % n] = Q(-1)
    sp = sum(pert)
    pert = [p - sp / n for p in pert]
    mx = max(abs(p) for p in pert)
    if mx == 0:
        return None
    sc = Q(1, rng.choice([3, 10, 100, 1000])) * min(qS) / mx
    qg = [a + sc * p for a, p in zip(qS, pert)]
    if min(qg) <= 0:
        return None
    return qS, qg


def part_I():
    rng = random.Random(77)
    cit = Q(1) if MUT else Q(3, 16)
    cnt = 0
    for trial in range(500):
        pr = rand_pair(rng, rng.randint(2, 8))
        if pr is None:
            continue
        qS, qg = pr
        H2 = hell(qS, qg)
        if H2 > Decimal("1e-3") or H2 == 0:
            continue
        u = [(a - b) / (a + b) for a, b in zip(qS, qg)]
        Dtri = sum((a - b) ** 2 / (a + b) for a, b in zip(qS, qg))
        Eu2 = [sum(a * x * x for a, x in zip(q, u)) for q in (qS, qg)]
        ok(max(Eu2) <= Dtri, "[I] E_T u^2 <= Delta_tri")
        ok(Decimal(Dtri.numerator) / Decimal(Dtri.denominator) >= 2 * H2 * (1 - Decimal("1e-40")), "[I] Delta_tri >= 2H^2")
        e, Delta = bernstein(qS, qg, u, R=Q(2), sig=Eu2)
        ok(Delta == Dtri, "[I] Delta = Delta_tri")
        ed = Decimal(e.numerator) / Decimal(e.denominator)
        DB = dln1m(H2)
        ok(ed >= Decimal(cit.numerator) / Decimal(cit.denominator) * (1 - H2) * DB, "[I] Theorem IT")
        ok(ed >= Decimal("0.1873") * DB, "[I] Theorem IT 0.1873")
        cnt += 1
    ok(cnt >= 300, "[I] enough random pairs")


def part_D():
    rng = random.Random(31)
    cadd = Q(3, 8) if MUT else Q(3, 32)
    for trial in range(400):
        pr = rand_pair(rng, rng.randint(3, 9))
        if pr is None:
            continue
        qS, qg = pr
        n = len(qS)
        cell = [rng.randint(0, 3) for _ in range(n)]
        psi = [Q(0)] * n
        rhs = Q(0)
        for c in range(4):
            idx = [i for i in range(n) if cell[i] == c]
            if not idx:
                continue
            pc = [Q(0)] * n
            for i in idx:
                pc[i] = Q(rng.randint(-20, 20), 20)
            Dc = sum((qS[i] - qg[i]) * pc[i] for i in range(n))
            if Dc < 0:
                pc = [-v for v in pc]
                Dc = -Dc
            if Dc == 0:
                continue
            Vc = max(sum(q[i] * pc[i] ** 2 for i in range(n)) for q in (qS, qg))
            th = min(Dc / Vc, Q(1))
            rhs += min(Dc * Dc / Vc, Dc)
            psi = [psi[i] + th * pc[i] for i in range(n)]
        if rhs == 0:
            continue
        ok(max(abs(v) for v in psi) <= 1, "[D] |psi| <= 1")
        E2 = [sum(q[i] * psi[i] ** 2 for i in range(n)) for q in (qS, qg)]
        e, Delta = bernstein(qS, qg, psi, R=Q(2), sig=E2)
        ok(Delta == rhs, "[D] Delta_psi = sum min(.)")
        ok(max(E2) <= Delta, "[D] E psi^2 <= Delta_psi")
        ok(e >= cadd * rhs, "[D] Lemma ADD")
        ev, _ = bernstein(qS, qg, psi)   # exact variance, true range
        ok(ev >= e, "[D] exact exponent >= certified")


def part_H():
    rng = random.Random(5)
    for trial in range(300):
        n = rng.randint(2, 7)
        Bk = [Q(rng.randint(1, 40)) for _ in range(n)]
        Bk = [b / sum(Bk) for b in Bk]
        Qd = [Q(rng.randint(0, 40)) for _ in range(n)]
        if sum(Qd) == 0:
            continue
        Qd = [b / sum(Qd) for b in Qd]
        if Qd == Bk:
            continue
        al = Q(rng.randint(1, 20), 20)
        eps = Q(1, rng.choice([1000, 10 ** 4, 10 ** 6]))
        qS = [al * b + (1 - al) * c for b, c in zip(Bk, Qd)]
        qg = [(1 - eps) * s + eps * b for s, b in zip(qS, Bk)]
        psi = [Q(rng.randint(-10, 10)) for _ in range(n)]
        EB = sum(b * p for b, p in zip(Bk, psi))
        V = sum(b * (p - EB) ** 2 for b, p in zip(Bk, psi))
        if V == 0:
            continue
        Rr = [c / b for b, c in zip(Bk, Qd)]
        chi = sum(b * (x - 1) ** 2 for b, x in zip(Bk, Rr))
        cov = sum(b * (p - EB) * (x - 1) for b, p, x in zip(Bk, psi, Rr))
        if cov == 0:
            continue
        if cov < 0:
            psi = [-p for p in psi]
            cov = -cov
            EB = -EB
        eta = (1 - al) * sum(b * x * (p - EB) ** 2 for b, x, p in zip(Bk, Rr, psi)) / V
        for q in (qS, qg):
            m1 = sum(a * p for a, p in zip(q, psi))
            var = sum(a * p * p for a, p in zip(q, psi)) - m1 * m1
            ok(var <= (1 + eta) * V, "[H] Lemma HR variance step")
        Rpsi = max(psi) - min(psi)
        e, Delta = bernstein(qS, qg, psi, R=Rpsi, sig=[(1 + eta) * V] * 2)
        ok(Delta == eps * (1 - al) * cov, "[H] Delta = eps (1-alpha) Cov")
        rr = Q(4, 3) * Rpsi * Delta / V
        corr2 = cov * cov / (V * chi)
        H2 = hell(qS, qg)
        DB = dln1m(H2)
        cc = Decimal("8.5") if MUT else Decimal("7.99")
        rhs = cc * (1 - H2) * Decimal(al.numerator) / Decimal(al.denominator) * \
            Decimal((corr2 / (8 * (1 + eta) + rr)).numerator) / Decimal((corr2 / (8 * (1 + eta) + rr)).denominator) * DB
        ok(Decimal(e.numerator) / Decimal(e.denominator) >= rhs, "[H] Lemma HR inequality")


# ---------------------------------------------------------------- [W] Lemma DIL
def windows(wd, L):
    n = len(wd)
    out = {}
    for i in range(n):
        x = "".join(wd[(i + t) % n] for t in range(L))
        out[x] = out.get(x, 0) + 1
    return out


def readlaw(counts, n, L):
    q = {}
    for y in itertools.product(ALPHA, repeat=L):
        tot = Q(0)
        for x, c in counts.items():
            pr = Q(c)
            for i in range(L):
                pr *= Kch(y[i], x[i])
            tot += pr
        q[y] = tot / n
    return q


def part_W():
    rng = random.Random(11)
    done = 0
    for trial in range(60):
        L = rng.randint(2, 3)
        h = rng.randint(L, 6)
        h2 = rng.randint(h + 1, 8)
        S = "".join(rng.choice("ACG") for _ in range(h))
        g = "".join(rng.choice("ACG") for _ in range(h2))
        cS, cg = windows(S, L), windows(g, L)
        keys = set(cS) | set(cg)
        Gm = {x: Q(cg.get(x, 0) - cS.get(x, 0), h2 - h) for x in keys}
        ok(sum(Gm.values()) == 1, "[W] G has total mass 1")
        qS, qg = readlaw(cS, h, L), readlaw(cg, h2, L)
        KG = readlaw({x: v for x, v in Gm.items()}, 1, L)
        eps = Q(h2 - h, h2)
        for y in qS:
            ok(qg[y] == (1 - eps) * qS[y] + eps * KG[y], "[W] Lemma DIL identity")
        if qS == qg:
            continue
        H2 = hell(list(qS.values()), [qg[y] for y in qS])
        lo = eps ** 2 / 4 * sum((qS[y] - KG[y]) ** 2 / (qS[y] + qg[y]) for y in qS)
        hi = eps ** 2 / 2 * sum((qS[y] - KG[y]) ** 2 / qS[y] for y in qS)
        if MUT:
            lo = lo * 3
        ok(Decimal(lo.numerator) / Decimal(lo.denominator) <= H2 * (1 + Decimal("1e-40")), "[W] DIL lower")
        ok(H2 <= Decimal(hi.numerator) / Decimal(hi.denominator) * (1 + Decimal("1e-40")), "[W] DIL upper")
        done += 1
    ok(done >= 30, "[W] enough word pairs")


def main():
    for f in (part_K, part_X, part_P, part_B, part_I, part_D, part_H, part_W, part_L):
        f()
    for n in NOTES:
        print(n)
    if BAD:
        kinds = {}
        for b in BAD:
            key = b.split(",")[0].split(" m=")[0].split(" n=")[0].split(" at b=")[0]
            kinds[key] = kinds.get(key, 0) + 1
        for k in sorted(kinds):
            print("  failing: %s (%d)" % (k, kinds[k]))
        print("FAILED: %d of %d checks; first: %s" % (len(BAD), NCHK, BAD[0]))
        sys.exit(1)
    print("OK: %d audit checks passed" % NCHK)


if __name__ == "__main__":
    main()
