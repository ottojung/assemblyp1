#!/usr/bin/env python3
"""Verifier for defect-pattern-contest-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting "OK:"
on success and exits 1 on any failure.  `--mutate` replaces five proved
claims by false (stronger) variants; the run must then print FAILED and
exit 1.

Sections (see the note, section 8):
  [A] Lemma P1/P2 (pattern scores): the window formulas for E[F | x] and
      E[F^2 | x] of a product-form pattern score against brute-force
      enumeration of all reads (exact Fractions), random windows over ACGT,
      random position sets and random non-negative product weights; the
      identity E_T F = |Sh| E_{(q_T)_P} phi.
  [B] Lemma P3: exact expected scan cost of the abort-at-first-zero scan
      against its product formula; the cluster bound per C-window.
  [C] Theorem CF on the cluster family: exact read laws over the reduced
      alphabet {A, C, O} (O = G or T, merged), for m = 1, 2, 3 and every
      L with 2 s_m <= L <= 9 (and L >= 2), h at and above the hypothesis
      threshold; checks Delta >= its lower bound, sigma_T^2 <= its upper
      bound, H^2 <= w^2 b^2 chi/(7.996 a), kappa_m <= 1.12, rho' <= 0.075,
      the range ratio <= 1/240, Lemma HR's variance step and inequality
      with psi = F, and the theorem e >= 0.25 (1 - 5.4e-6)^m D_B
      (floating point with large margins); the observed ratios are printed.
  [D] constants and arithmetic in exact rationals: Mt = E[w|C] = E[w^2|A],
      Mt3 = E[w^2|C], Mt/M2 = 1 - 15/2779620; the bracket Br(m) <=
      115 m^2 57^m (exact for m <= 300, the termwise bound beyond); the
      two-point certificate threshold 36.01/C; the m range 5.2 x 10^6; the
      implication "Theorem C3 hypotheses => (H)" for L >= max(2 s_m, 36) on
      m <= 60 exactly and by the closed form; the instance L = 10^9,
      h = 10^50, m = 9, 10, 12.
  [E] Theorem IT and Lemma ADD: the triangular score's certified exponent
      e >= (3/16)(1 - H^2) D_B, and the additive-cell bound
      e >= (3/32) sum_c min(Delta_c^2/V_c, Delta_c), on random pairs of laws
      (Fractions for the moments, floats for D_B) and on cluster read laws.
  [F] numerical comparison (not a proof): the pattern score against the
      best of three linear count contrasts (repair R-DP-9; not the best
      count test) and the full exponent on cluster pairs.
  Mutations (--mutate): Theorem CF with 1.5 in place of 0.25 [C]; Theorem
  IT with 1.0 in place of 3/16 [E]; Lemma P2 with E[w^2|A] replaced by
  M2 [A]; Lemma ADD with 3/8 in place of 3/32 [E]; Br(m) <= 50 m^2 57^m
  [D].
  Not covered here (covered by the audit checker
  verify_506_defect_pattern_contest_audit.py; repair R-DP-9): the menu gate
  (expected cost <= 3L), Lemma DIL, Lemma B against exact failure
  probabilities, and Lemma HR on general two-part laws.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

MUTATE = "--mutate" in sys.argv[1:]
CHECKS = 0
FAILS = []
AL = "ACGT"
LAM = Fr(14, 15)
V5 = Fr(45472, 855)
M2 = 1 + V5
C_PROMISE = Fr(3 * 10 ** 14)


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


def K(y, x):
    """Channel K = lambda I + (1 - lambda) Pi on ACGT (exact)."""
    return (Fr(57, 60) if y == x else Fr(1, 60))


# per-letter weights of the zero-A truncated likelihood ratio (background A)
def wl(c):
    return {"A": Fr(0), "C": Fr(57), "G": Fr(1), "T": Fr(1)}[c]


MU = sum(K(y, "A") * wl(y) for y in AL)          # E[w|A] = 59/60
MT = sum(K(y, "C") * wl(y) for y in AL)          # E[w|C] = 3251/60
MT_A2 = sum(K(y, "A") * wl(y) ** 2 for y in AL)  # E[w^2|A] = 3251/60
MT3 = sum(K(y, "C") * wl(y) ** 2 for y in AL)    # E[w^2|C] = 185195/60


# ---------------------------------------------------------------- [A]
def sec_A():
    rng = random.Random(5061)
    for trial in range(120):
        L = rng.randint(2, 4)
        x = "".join(rng.choice(AL) for _ in range(L))
        msize = rng.randint(1, min(3, L))
        span = rng.randint(msize - 1, L - 1)
        inner = sorted(rng.sample(range(1, span + 1), msize - 1)) if msize > 1 else []
        P = [0] + inner
        if msize > 1 and P[-1] != span:
            P[-1] = span
        P = sorted(set(P))
        Sh = list(range(0, L - P[-1]))
        wts = {j: {c: Fr(rng.randint(0, 5), rng.randint(1, 3)) for c in AL} for j in P}
        # brute force
        E1 = Fr(0)
        E2 = Fr(0)
        for y in itertools.product(AL, repeat=L):
            pr = Fr(1)
            for i in range(L):
                pr *= K(y[i], x[i])
            F = Fr(0)
            for s in Sh:
                t = Fr(1)
                for j in P:
                    t *= wts[j][y[s + j]]
                F += t
            E1 += pr * F
            E2 += pr * F * F
        # window formulas
        ew = {}
        ew2 = {}
        for j in P:
            for i in range(L):
                ew[(j, i)] = sum(K(c, x[i]) * wts[j][c] for c in AL)
        f1 = Fr(0)
        for s in Sh:
            t = Fr(1)
            for j in P:
                t *= ew[(j, s + j)]
            f1 += t
        f2 = Fr(0)
        for s in Sh:
            for s2 in Sh:
                pos = {}
                for j in P:
                    pos.setdefault(s + j, []).append(j)
                for j in P:
                    pos.setdefault(s2 + j, []).append(("b", j))
                t = Fr(1)
                for i, lst in pos.items():
                    # product over the factors that act on read position i
                    t *= sum(K(c, x[i]) * prodw(lst, wts, c) for c in AL)
                f2 += t
        check(f1 == E1, "[A] E[F|x] window formula")
        check(f2 == E2, "[A] E[F^2|x] window formula")
    # identity E_T F = |Sh| E_{(q_T)_P} phi on random small words (cyclic windows)
    for trial in range(40):
        L = rng.randint(2, 3)
        T = "".join(rng.choice("AC") for _ in range(rng.randint(L, 6)))
        P = [0, L - 1] if L > 1 and rng.random() < 0.5 else [0]
        Sh = list(range(0, L - P[-1]))
        wts = {j: {c: Fr(rng.randint(0, 4)) for c in AL} for j in P}
        wins = [tuple(T[(i + t) % len(T)] for t in range(L)) for i in range(len(T))]
        EF = Fr(0)
        EP = Fr(0)
        for x in wins:
            for y in itertools.product(AL, repeat=L):
                pr = Fr(1)
                for i in range(L):
                    pr *= K(y[i], x[i])
                F = sum(prodj(wts, P, y, s) for s in Sh)
                EF += pr * F / len(wins)
                EP += pr * prodj(wts, P, y, 0) / len(wins)
        check(EF == len(Sh) * EP, "[A] E_T F = |Sh| E_P phi")
    # the identities used for the zero-A weights
    check(MU == Fr(59, 60) and MT == Fr(3251, 60), "[A] E[w|A], E[w|C]")
    check(MT_A2 == MT, "[A] E[w^2|A] = E[w|C]")
    check(MT3 == Fr(185195, 60), "[A] E[w^2|C]")
    # mutation: E[w^2|A] replaced by M2 in the second-moment formula of a background window
    L, P, Sh = 4, [0, 1], [0, 1, 2]
    exact = Fr(0)
    for y in itertools.product(AL, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= K(y[i], "A")
        F = sum(wl(y[s]) * wl(y[s + 1]) for s in Sh)
        exact += pr * F * F
    a2 = M2 if MUTATE else MT_A2
    # diagonal: 3 shifts x a2^2; neighbours share one position: 4 ordered pairs a2 MU^2;
    # far pairs (0,2): 2 ordered pairs MU^4
    formula = 3 * a2 ** 2 + 4 * a2 * MU ** 2 + 2 * MU ** 4
    check(formula == exact, "[A] second moment of a background window (mutation target)")


def prodw(lst, wts, c):
    t = Fr(1)
    for item in lst:
        j = item[1] if isinstance(item, tuple) else item
        t *= wts[j][c]
    return t


def prodj(wts, P, y, s):
    t = Fr(1)
    for j in P:
        t *= wts[j][y[s + j]]
    return t


# ---------------------------------------------------------------- cluster helpers
kA = {"A": 57 / 60, "C": 1 / 60, "O": 2 / 60}
kC = {"A": 1 / 60, "C": 57 / 60, "O": 2 / 60}
wf = {"A": 0.0, "C": 57.0, "O": 1.0}


def cluster_windows(m, L):
    P = [2 ** j - 1 for j in range(m)]
    s = P[-1]
    wins = []
    for i in range(-(L - 1), s + 1):
        wins.append(frozenset(p - i for p in P if 0 <= p - i < L))
    return P, s, wins


def cluster_data(m, L):
    """Read-type enumeration over {A,C,O}; returns per-read qA, Q, F."""
    P, s, wins = cluster_windows(m, L)
    nd = len(wins)
    Np = L - s
    data = []
    for y in itertools.product("ACO", repeat=L):
        mult = 1  # kA["O"], kC["O"] already carry both letters G and T
        F = 0.0
        for t in range(Np):
            pr = 1.0
            for p in P:
                pr *= wf[y[t + p]]
                if pr == 0.0:
                    break
            F += pr
        pa = 1.0
        for c in y:
            pa *= kA[c]
        tot = 0.0
        for cs in wins:
            pr = 1.0
            for i, c in enumerate(y):
                pr *= kC[c] if i in cs else kA[c]
            tot += pr
        data.append((pa * mult, tot * mult / nd, F))
    return P, s, wins, nd, Np, data


def Br(m):
    Mt, Mt3 = MT, MT3
    return (Mt3 ** m + m * m * Mt ** (m - 1) * Mt3
            + Fr(11008, 100) * m * (m - 1) * Mt ** m * (Mt ** m + m * m * Mt)
            + (Mt ** m + m * m * Mt) ** 2)


# ---------------------------------------------------------------- [B]
def sec_B():
    # exact expected scan cost: positions read at shift s = sum_i prod_{j<i} P(Y_{s+p_j} != A | x)
    rng = random.Random(77)
    for trial in range(60):
        L = rng.randint(3, 5)
        x = "".join(rng.choice("AC") for _ in range(L))
        P = sorted(set([0] + rng.sample(range(1, L), rng.randint(0, L - 2))))
        Sh = list(range(L - P[-1]))
        brute = Fr(0)
        for y in itertools.product(AL, repeat=L):
            pr = Fr(1)
            for i in range(L):
                pr *= K(y[i], x[i])
            cost = 0
            for s in Sh:
                for j in P:
                    cost += 1
                    if y[s + j] == "A":
                        break
            brute += pr * cost
        formula = Fr(0)
        for s in Sh:
            run = Fr(1)
            for j in P:
                formula += run
                run *= 1 - K("A", x[s + j])
        check(brute == formula, "[B] expected scan cost formula")
    # per-window bound for the cluster: cost(x) <= (20/19) N' + m + 3.1 m^2 (C-windows),
    # (20/19) N' for the background window
    for m in range(1, 7):
        P = [2 ** j - 1 for j in range(m)]
        s = P[-1]
        for L in sorted(set([max(2 * s, 2), max(2 * s, 2) + 3, 4 * s + 5])):
            if L < 2 * s or L < 2:
                continue
            P_, s_, wins = cluster_windows(m, L)
            Np = L - s
            pna = {False: Fr(1, 20), True: Fr(59, 60)}   # P(read != A | letter is C?)
            for cs in list(wins) + [frozenset()]:
                tot = Fr(0)
                for t in range(Np):
                    run = Fr(1)
                    for p in P:
                        tot += run
                        run *= pna[(t + p) in cs]
                bound = Fr(20, 19) * Np + (0 if not cs else m + Fr(31, 10) * m * m)
                check(tot <= bound, "[B] cluster scan-cost bound m=%d L=%d" % (m, L))


# ---------------------------------------------------------------- [C]
RATIOS = []


def sec_C():
    Mt = float(MT)
    mu = float(MU)
    M2f = float(M2)
    v5 = float(V5)
    const = 1.5 if MUTATE else 0.25
    for m in (1, 2, 3):
        Ls = [L for L in range(2, 10) if L >= 2 * (2 ** (m - 1) - 1)]
        if m == 3:
            Ls = [L for L in Ls if L <= 9]
        for L in Ls:
            P, s, wins, nd, Np, data = cluster_data(m, L)
            hH = max(2 * nd, 40 * float(Br(m) / MT ** m), 40 * 57.0 ** m, 1000)
            for h in (math.ceil(hH), 10 * math.ceil(hH), 10 ** 15):
                a = 1 - nd / h
                b = nd / h
                w = 1 / (h + 1)
                H2 = 0.0
                DeltaQ = 0.0
                m1S = m2S = m1g = m2g = 0.0
                chiQ = 0.0
                for (pa, pq, F) in data:
                    qS = a * pa + b * pq
                    qg = qS + w * (pa - qS)
                    d = w * b * (pq - pa)
                    H2 += 0.5 * d * d / (math.sqrt(qS) + math.sqrt(qg)) ** 2
                    DeltaQ += (pq - pa) * F
                    m1S += qS * F
                    m2S += qS * F * F
                    m1g += qg * F
                    m2g += qg * F * F
                    chiQ += (pq - pa) ** 2 / pa
                DB = -math.log1p(-H2)
                Delta = w * b * DeltaQ
                vS = m2S - m1S ** 2
                vg = m2g - m1g ** 2
                R = Np * 57.0 ** m
                e = min(Delta ** 2 / (8 * v + 4 / 3 * R * Delta) for v in (vS, vg))
                # intermediate bounds of the proof
                Dlow = (w / h) * Np * (Mt ** m - mu ** m)
                check(Delta >= Dlow * (1 - 1e-9), "[C] Delta lower bound")
                Xi_bound = (Np * Mt ** m * (1 + m * (m - 1) * Mt ** (1 - m)
                                            + b * (1 + 55.04 * m * (m - 1) * Mt ** (-m)))
                            + b * float(Br(m)))
                check(max(vS, vg) <= Xi_bound * (1 + 1e-9), "[C] variance bound")
                rho1 = b * float(Br(m)) / (Np * Mt ** m)
                check(rho1 <= 0.075, "[C] rho' <= 0.075 under (H)")
                rho4 = (4 / 3) * R * Delta / (8 * Np * Mt ** m)
                check(rho4 <= 1 / 240 + 1e-12, "[C] range ratio <= 1/240")
                # chi^2(Q || q_A) by the offset formula and its use
                sumM = sum(M2f ** len(cs) for cs in wins)
                coinc = 0
                for i in range(L):
                    dg = sum(1 for cs in wins if i in cs)
                    coinc += dg * (dg - 1)
                chi_formula = (sumM - nd + v5 * coinc) / nd ** 2
                check(chiQ <= chi_formula * (1 + 1e-9), "[C] chi <= offset bound")
                check(coinc <= L * m * (m - 1), "[C] coincidences <= L m(m-1)")
                check(H2 <= w * w * b * b * chiQ / (7.996 * a) * (1 + 1e-9), "[C] H^2 upper bound")
                kap = (sumM + v5 * L * m * (m - 1)) / (Np * M2f ** m)
                check(kap <= 1.12, "[C] kappa_m <= 1.12")
                # Lemma HR with psi = F: e_cert >= 7.99 (1 - H^2) a corr^2/(8(1 + eta) + r) D_B
                EA = sum(pa * F for (pa, pq, F) in data)
                VA = sum(pa * F * F for (pa, pq, F) in data) - EA ** 2
                Cov = DeltaQ
                EQc = sum(pq * (F - EA) ** 2 for (pa, pq, F) in data)
                eta = b * EQc / VA
                check(max(vS, vg) <= (1 + eta) * VA * (1 + 1e-9), "[C] Lemma HR variance step")
                rr = (4 / 3) * R * Delta / VA
                ecert = Delta ** 2 / (8 * (1 + eta) * VA + (4 / 3) * R * Delta)
                corr2 = Cov ** 2 / (VA * chiQ)
                check(corr2 <= 1 + 1e-9, "[C] corr^2 <= 1")
                check(ecert >= 7.99 * (1 - H2) * a * corr2 / (8 * (1 + eta) + rr) * DB * (1 - 1e-9),
                      "[C] Lemma HR inequality")
                check(e >= ecert * (1 - 1e-9), "[C] exact-variance exponent >= Lemma HR exponent")
                ratio = e / DB
                RATIOS.append((m, L, h, ratio))
                check(ratio >= const * (1 - 5.4e-6) ** m, "[C] Theorem CF m=%d L=%d h=%g" % (m, L, h))


# ---------------------------------------------------------------- [D]
def sec_D():
    Mt, Mt3 = MT, MT3
    check(Mt / M2 == 1 - Fr(15, 2779620), "[D] Mt/M2")
    check(Fr(54, 10 ** 7) > Fr(15, 2779620), "[D] 15/2779620 < 5.4e-6")
    check(Mt3 / Mt < 57 and Mt3 / Mt > Fr(5696, 100), "[D] Mt3/Mt in (56.96, 57)")
    cB = 115 if not MUTATE else 50
    for m in range(1, 301):
        check(Br(m) / Mt ** m <= cB * m * m * Fr(57) ** m, "[D] Br(m) bound m=%d" % m)
    # termwise bound for every m (as in the note): five terms over m^2 57^m
    t1 = Fr(1)                      # (Mt3/Mt)^m / (m^2 57^m) <= 1
    t2 = Mt3 / Mt / 57              # m^2 Mt3/Mt / (m^2 57^m) <= Mt3/(57 Mt) for m >= 1
    t3 = Fr(11008, 100) * Mt / 57   # 110.08 m(m-1) Mt^m/(m^2 57^m) <= 110.08 (Mt/57)
    t4 = Fr(11008, 100) * 2 * Mt / 57 ** 2   # 110.08 m(m-1) m^2 Mt/(m^2 57^m): max at m = 2 (checked)
    t5 = 4 * Mt / 57                # Mt^m (1 + m^2 Mt^{1-m})^2/(m^2 57^m) <= 4 Mt/57
    check(t1 + t2 + t3 + t4 + t5 <= 115, "[D] termwise Br bound <= 115")
    for m in range(2, 200):
        check(Fr(11008, 100) * m * (m - 1) * Mt / Fr(57) ** m <= t4, "[D] t4 max at m=2")
        check((1 + m * m * Mt ** (1 - m)) ** 2 <= 4, "[D] (1 + m^2 Mt^{1-m})^2 <= 4")
    # the final constant of Theorem CF, exactly: worst case b = 1/2
    b = Fr(1, 2)
    Xi = 1 + Fr(37, 1000) + Fr(10375, 10000) * b + Fr(75, 1000)
    num = Fr(7996, 1000) * (1 - b) * Fr(999, 1000) * (1 - MU / MT) ** 2
    den = (8 * Xi + Fr(1, 30)) * Fr(112, 100)
    check(num / den >= Fr(25, 100), "[D] Theorem CF constant 0.25")
    check(2 * MT ** (-1) <= Fr(37, 1000) and Fr(11008, 100) / MT ** 2 <= Fr(375, 10000), "[D] Xi terms")
    for m in range(2, 60):
        check(m * (m - 1) * MT ** (1 - m) <= Fr(37, 1000), "[D] m(m-1)Mt^{1-m}")
        check(Fr(5504, 100) * m * (m - 1) * MT ** (-m) <= Fr(375, 10000), "[D] 55.04 m(m-1) Mt^{-m}")
        check(2 * V5 * m * (m - 1) / M2 ** m <= Fr(725, 10000), "[D] coincidence term")
    check(Fr(1009314, 10 ** 6) + Fr(285, 10000) + Fr(725, 10000) <= Fr(112, 100), "[D] kappa_m <= 1.12")
    check(1 / (M2 - 2) <= Fr(1917, 100000) and 1 / (2 * M2 - 1) <= Fr(9314, 10 ** 6), "[D] partial-window sums")
    check(MT ** 3 / MT ** 3 == 1 and (3251 * 60) / Fr(59 * 59) - 1 <= Fr(5504, 100), "[D] covariance ratio 55.04")
    check(MT3 / MT ** 2 - 1 <= Fr(5504, 100), "[D] covariance ratio at C")
    # certificate threshold: need rho >= 4 (t ln2 + ln 64 + 0.001)/(C (t-2) ln 2), worst t = 3
    LN2_LO = Fr(6931471805, 10 ** 10)
    LN2_HI = Fr(6931471806, 10 ** 10)
    for t in range(3, 400):
        thr = 4 * (t * LN2_HI + 6 * LN2_HI + Fr(1, 1000)) / (C_PROMISE * (t - 2) * LN2_LO)
        check(thr <= Fr(3601, 100) / C_PROMISE, "[D] two-point threshold t=%d" % t)
    # m range: 0.24 (1 - 5.4e-6)^m >= 36.01/C for m <= 5.2e6
    mmax = 5200000
    lhs = math.log(0.25) + mmax * math.log1p(-5.4e-6)
    check(lhs > math.log(36.01 / 3e14) + 1e-3, "[D] m range 5.2e6")
    # Theorem C3 hypotheses imply (H) when L >= max(2 s_m, 36): exact for m <= 60
    M3 = Fr(1, 3249 * 60) + Fr(185195, 60)
    for m in range(1, 61):
        s = 2 ** (m - 1) - 1
        L = max(2 * s, 36, 2 ** (m - 1) + 1)
        nd = s + L
        Np = L - s
        hC3 = 100 * Fr(nd) ** 3 * M3 ** m / (Np * (M2 ** m - 1))
        check(hC3 >= 40 * Br(m) / Mt ** m, "[D] C3 => (H) m=%d" % m)
        check(hC3 >= 2 * nd, "[D] C3 => h >= 2 n_d m=%d" % m)
    # closed form: 100 L^2 (M3/M2)^m >= 4600 m^2 57^m iff L^2 >= 46 m^2 (57 M2/M3)^m
    ratio = 57 * M2 / M3
    check(Fr(1000610, 10 ** 6) < ratio < Fr(1000611, 10 ** 6), "[D] 57 M2/M3 in (1.000610, 1.000611)")
    lr = math.log(1.000611)
    for m in range(1, 10001):
        # repair R-DP-9: ln(2^m - 2) = m ln 2 + ln(1 - 2^{1-m}) (was ln(2^{m+1} - 4), twice the minimal L)
        lnL = max(math.log(36), m * math.log(2) + math.log1p(-2.0 ** (1 - m)) if m > 1 else 0.0)
        # L >= max(2 s_m, 36) = max(2^m - 2, 36); need L^2 >= 46 m^2 (57 M2/M3)^m and L^2 >= 0.4 (57 M2/M3)^m
        check(2 * lnL >= math.log(46) + 2 * math.log(m) + m * lr + 1e-9, "[D] L >= max(2 s_m, 36) suffices m=%d" % m)
    # beyond m = 10^4: d/dm [m ln 2 - ln(6.8 m) - m ln(1.000611)/2] > 0 since ln 2 > 1/m + ln(1.000611)/2
    check(math.log(2) > 1e-4 + lr / 2, "[D] monotone beyond 10^4")
    for m in range(1, 61):
        s = 2 ** (m - 1) - 1
        L = max(2 * s, 36, 2 ** (m - 1) + 1)
        nd = s + L
        Np = L - s
        hC3 = 100 * Fr(nd) ** 3 * M3 ** m / (Np * (M2 ** m - 1))
        check(hC3 >= 40 * Fr(57) ** m, "[D] C3 => h >= 40 57^m m=%d" % m)
    # instance L = 1e9, h = 1e50, m = 9, 10, 12
    for m in (9, 10, 12):
        L = 10 ** 9
        h = 10 ** 50
        s = 2 ** (m - 1) - 1
        nd = s + L
        check(L >= 2 * s, "[D] instance L >= 2 s_m")
        check(h >= 40 * Br(m) / Mt ** m and h >= 2 * nd and h >= 1000, "[D] instance (H)")
        rho = Fr(25, 100) * (1 - Fr(54, 10 ** 7)) ** m
        check(rho >= Fr(3601, 100) / C_PROMISE, "[D] instance certified via two-point route")
        # margin at t = 3: rho C (t - 2) ln2 / 4 / (t ln 2 + ln 64 + 0.001)
        marg = rho * C_PROMISE * LN2_LO / 4 / (9 * LN2_HI + Fr(1, 1000))
        check(marg > 10 ** 12, "[D] instance margin > 1e12")


# ---------------------------------------------------------------- [E]
def bernstein_e(qS, qg, psi):
    """Certified exponent of the threshold contest on psi (exact means, sigma^2 = Var)."""
    Delta = sum((qS[i] - qg[i]) * psi[i] for i in range(len(psi)))
    if Delta < 0:
        psi = [-v for v in psi]
        Delta = -Delta
    if Delta == 0:
        return Fr(0)
    R = max(psi) - min(psi)
    out = None
    for q in (qS, qg):
        m1 = sum(q[i] * psi[i] for i in range(len(psi)))
        v = sum(q[i] * psi[i] ** 2 for i in range(len(psi))) - m1 * m1
        val = Delta ** 2 / (8 * v + Fr(4, 3) * R * Delta)
        out = val if out is None else min(out, val)
    return out


def sec_E():
    rng = random.Random(9)
    const_IT = Fr(1) if MUTATE else Fr(3, 16)
    const_ADD = Fr(3, 8) if MUTATE else Fr(3, 32)
    worst_IT = None
    for trial in range(400):
        n = rng.randint(2, 7)
        base = [Fr(rng.randint(1, 50)) for _ in range(n)]
        tot = sum(base)
        qS = [v / tot for v in base]
        eps = Fr(1, rng.choice([10, 100, 1000, 10000]))
        pert = [Fr(rng.randint(-20, 20)) for _ in range(n)]
        sp = sum(pert)
        pert = [v - sp / n for v in pert]
        scale = min(qS) / max(abs(v) for v in pert) if any(pert) else 0
        qg = [qS[i] + eps * scale * pert[i] / 2 for i in range(n)]
        if qS == qg or min(qg) <= 0:
            continue
        H2 = sum((math.sqrt(qS[i]) - math.sqrt(qg[i])) ** 2 for i in range(n)) / 2
        if H2 > 1e-3 or H2 == 0:
            continue
        DB = -math.log1p(-H2)
        u = [(qS[i] - qg[i]) / (qS[i] + qg[i]) for i in range(n)]
        # the proof's certified exponent: sigma_T^2 <= E_T u^2, range <= 2
        Dt = sum((qS[i] - qg[i]) * u[i] for i in range(n))
        V = max(sum(q[i] * u[i] ** 2 for i in range(n)) for q in (qS, qg))
        check(V <= Dt, "[E] E_T u^2 <= Delta_tri")
        check(Dt >= 2 * Fr(H2).limit_denominator(10 ** 30) * Fr(999999, 10 ** 6), "[E] Delta_tri >= 2 H^2")
        e = Dt ** 2 / (8 * V + Fr(8, 3) * Dt)
        check(bernstein_e(qS, qg, u) >= e, "[E] exact-variance exponent >= proof exponent")
        r = float(e) / DB
        worst_IT = r if worst_IT is None else min(worst_IT, r)
        check(float(e) >= float(const_IT) * (1 - H2) * DB * (1 - 1e-9), "[E] Theorem IT")
        # Lemma ADD: random partition into cells, random scores supported on cells, |psi_c| <= 1
        cells = [rng.randint(0, 2) for _ in range(n)]
        psis = []
        total = Fr(0)
        psi = [Fr(0)] * n
        for c in range(3):
            idx = [i for i in range(n) if cells[i] == c]
            if not idx:
                continue
            pc = [Fr(0)] * n
            for i in idx:
                pc[i] = Fr(rng.randint(-10, 10), 10)
            Dc = sum((qS[i] - qg[i]) * pc[i] for i in range(n))
            if Dc < 0:
                pc = [-v for v in pc]
                Dc = -Dc
            if Dc == 0:
                continue
            Vc = max(sum(q[i] * pc[i] ** 2 for i in range(n)) for q in (qS, qg))
            th = min(Dc / Vc, Fr(1))
            total += th * Dc
            for i in range(n):
                psi[i] += th * pc[i]
        if total > 0:
            # the proof uses range <= 2 and Var <= E psi^2; certified exponent with those
            Delta = sum((qS[i] - qg[i]) * psi[i] for i in range(n))
            Ebound = max(sum(q[i] * psi[i] ** 2 for i in range(n)) for q in (qS, qg))
            eADD = Delta ** 2 / (8 * Ebound + Fr(4, 3) * 2 * Delta)
            check(Delta == total, "[E] Lemma ADD signal identity")
            check(eADD >= const_ADD * total, "[E] Lemma ADD")
    # Theorem IT on cluster read laws
    for (m, L) in ((1, 4), (2, 4), (3, 6)):
        P, s, wins, nd, Np, data = cluster_data(m, L)
        for h in (10 ** 4, 10 ** 8):
            a = 1 - nd / h
            b = nd / h
            w = 1 / (h + 1)
            qS = [a * pa + b * pq for (pa, pq, F) in data]
            qg = [qS[i] + w * (data[i][0] - qS[i]) for i in range(len(data))]
            d = [w * b * (pq - pa) for (pa, pq, F) in data]
            u = [d[i] / (qS[i] + qg[i]) for i in range(len(data))]
            Dt = sum(d[i] * u[i] for i in range(len(data)))
            V = max(sum(q[i] * u[i] ** 2 for i in range(len(data))) for q in (qS, qg))
            e = Dt ** 2 / (8 * V + 8 / 3 * Dt)
            H2 = sum(0.5 * d[i] ** 2 / (math.sqrt(qS[i]) + math.sqrt(qg[i])) ** 2 for i in range(len(data)))
            DB = -math.log1p(-H2)
            check(e >= float(const_IT) * (1 - H2) * DB * (1 - 1e-9), "[E] Theorem IT cluster")
    return worst_IT


# ---------------------------------------------------------------- [F]
TABLE = []


def sec_F():
    for (m, L) in ((1, 8), (2, 8), (3, 8), (3, 9)):
        P, s, wins, nd, Np, data = cluster_data(m, L)
        h = 10 ** 12
        a = 1 - nd / h
        b = nd / h
        w = 1 / (h + 1)
        H2 = 0.0
        best_count = 0.0
        for (pa, pq, F) in data:
            qS = a * pa + b * pq
            qg = qS + w * (pa - qS)
            H2 += 0.5 * (w * b * (pq - pa)) ** 2 / (math.sqrt(qS) + math.sqrt(qg)) ** 2
        DB = -math.log1p(-H2)
        # letter-count contrasts f in {e_C - e_A, e_C - e_O}: F = <f, comp y>
        reads = list(itertools.product("ACO", repeat=L))
        for f in ({"A": -1, "C": 1, "O": 0}, {"A": 0, "C": 1, "O": -1}, {"A": -1, "C": 1, "O": -0.5}):
            vals = [sum(f[c] for c in y) for y in reads]
            Dl = w * b * sum((pq - pa) * v for (pa, pq, F), v in zip(data, vals))
            Dl = abs(Dl)
            vs = []
            for T in (0, 1):
                m1 = m2 = 0.0
                for (pa, pq, F), v in zip(data, vals):
                    qS = a * pa + b * pq
                    q = qS if T == 0 else qS + w * (pa - qS)
                    m1 += q * v
                    m2 += q * v * v
                vs.append(m2 - m1 * m1)
            R = max(vals) - min(vals)
            ec = min(Dl ** 2 / (8 * v + 4 / 3 * R * Dl) for v in vs)
            best_count = max(best_count, ec)
        pat = [r for (mm, LL, hh, r) in RATIOS if mm == m and LL == L]
        TABLE.append((m, L, best_count / DB, min(pat) if pat else float("nan")))
        check(best_count / DB < 1.0, "[F] counts below the full exponent")


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    worst = sec_E()
    sec_F()
    if RATIOS:
        lo = min(r for (_, _, _, r) in RATIOS)
        print("[C] Theorem CF: %d instances, smallest e/D_B = %.4f (bound 0.25)" % (len(RATIOS), lo))
    if worst is not None:
        print("[E] Theorem IT: smallest e/D_B on random pairs = %.4f (bound 0.1874)" % worst)
    for (m, L, rc, rp) in TABLE:
        print("[F] m=%d L=%d: best of three linear count contrasts e/D_B = %.3g, pattern score e/D_B = %.3f" % (m, L, rc, rp))
    if FAILS:
        print("FAILED: %d of %d checks; first: %s" % (len(FAILS), CHECKS, FAILS[0]))
        sys.exit(1)
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
