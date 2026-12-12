#!/usr/bin/env python3
"""Independent exact verifier for the guard2 second-repair re-audit.

Standard library only.  Every load-bearing decision is exact integer or
Fraction arithmetic.  Lines prefixed NUMERIC use binary floating point only
to display KL values; positivity/support/normalisation decisions for those
KL values are exact.  This script imports nothing from any shipped verifier.
"""

import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

AL = "ACGT"
FAIL = []


def ok(cond, msg):
    if cond:
        print("[ok]", msg)
    else:
        print("[FAIL]", msg)
        FAIL.append(msg)


def section(name):
    print("==", name, "==")


def windows(word, L):
    h = len(word)
    return ["".join(word[(r + j) % h] for j in range(L)) for r in range(h)]


def ln_bracket(x, terms=45):
    """Rigorous bracket for ln((1+x)/(1-x)) = 2*atanh(x), 0<x<1, exact Fractions."""
    lo = Fraction(0)
    xk = x
    k = 1
    for _ in range(terms):
        lo += xk / k
        xk *= x * x
        k += 2
    tail = (xk / k) / (1 - x * x)
    return 2 * lo, 2 * (lo + tail)


# --------------------------------------------------------------------- [A]
section("[A] channel constants (eps = 1/20)")
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60)) for a in AL for b in AL}
ok(all(sum(K[(a, b)] for b in AL) == 1 for a in AL), "K rows sum to 1")
M = {(a, b): (Fraction(59, 56) if a == b else Fraction(-1, 56)) for a in AL for b in AL}
ok(all(sum(K[(y, a)] * M[(y, c)] for y in AL) == (1 if a == c else 0)
       for a in AL for c in AL), "K M = I (59/56 diagonal, -1/56 off diagonal)")
ok(Fraction(19, 20) - Fraction(1, 60) == Fraction(14, 15), "lambda = 19/20 - 1/60 = 14/15")
# e > 27/10 from the positive exponential series (partial sum is a lower bound).
ok(1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24) > Fraction(27, 10),
   "e >= 65/24 > 27/10 (positive series terms)")

# --------------------------------------------------------------------- [B]
section("[B] Theorem A constants and uniform bound ingredients")
l2lo, l2hi = ln_bracket(Fraction(1, 3))
ok(Fraction(693147, 1000000) < l2lo and l2hi < Fraction(693148, 1000000),
   "rigorous ln 2 bracket inside (0.693147, 0.693148)")
ok(l2hi < Fraction(7, 10) and l2hi < Fraction(4, 5), "ln 2 < 7/10 < 4/5 (used below)")
a_lo, a_hi = ln_bracket(Fraction(1, 15))  # ln(8/7)
l167lo, l167hi = l2lo + a_lo, l2hi + a_hi
ok(Fraction(1) - (1 - 2 * Fraction(1, 8)) ** 2 == Fraction(7, 16),
   "1-(1-2 delta)^2 = 7/16 at delta = 1/8")
ok(4 * l2hi / l167lo < Fraction(3354, 1000) and 4 * l2lo / l167hi > Fraction(3353, 1000),
   "C_s(1/8) = 4 ln2/ln(16/7) in (3.353, 3.354)")
ok(6 * l2hi / l167lo < Fraction(5032, 1000) and 6 * l2lo / l167hi > Fraction(5030, 1000),
   "C_ML(1/8) = 6 ln2/ln(16/7) in (5.030, 5.032)")
print("    NUMERIC C_s(1/8)=%.6f C_ML(1/8)=%.6f" % (4 * math.log(2) / math.log(16 / 7),
                                                  6 * math.log(2) / math.log(16 / 7)))
# Uniform crude bound (prose proof): for A=ln(1/delta) >= 3 ln2 > 2 ln2,
# C_ML < 2A/(A-2 ln2).  d/dA [2A/(A-2a)] = -4a/(A-2a)^2 < 0 for a=ln2>0,
# and at A=3a (i.e. a scaled to 1) the value is 2*3/(3-2)=6.
ok(l2lo > 0 and 2 * 3 // (3 - 2) == 6,
   "uniform bound: -4 ln2 < 0 (decreasing in A), value 6 at A=3 ln2 (scale check)")

# --------------------------------------------------------------------- [C]
section("[C] exact read-law weights and KL (NUMERIC display), two-run pairs")
expected_kl = {
    4: ("1.008913", "0.882285", "0.407213", "16.143"),
    5: ("0.838722", "0.708337", "0.292504", "20.968"),
    6: ("0.716454", "0.591366", "0.220294", "25.792"),
    7: ("0.624429", "0.507340", "0.171717", "30.597"),
    8: ("0.552694", "0.444053", "0.137410", "35.372"),
}
for L in range(4, 9):
    a = 2
    S = "A" * a + "C" * (L + 1 - a)
    T = "A" * a + "C" * (L - a)
    hS, hT = L + 1, L
    wS, wT = windows(S, L), windows(T, L)
    groups = Counter()
    groups_count = Counter()
    totalS = totalT = 0
    for yt in product(AL, repeat=L):
        y = "".join(yt)
        ws = sum(57 ** sum(1 for j in range(L) if y[j] == w[j]) for w in wS)
        wt = sum(57 ** sum(1 for j in range(L) if y[j] == w[j]) for w in wT)
        groups[(ws, wt)] += 1
        groups_count[(y.count("A"), ws, wt)] += 1
        totalS += ws
        totalT += wt
    den = 60 ** L
    ok(totalS == hS * den and totalT == hT * den,
       "L=%d: exact normalisation sum_y A_y = h 60^L for both laws" % L)
    ok(all(ws > 0 and wt > 0 for ws, wt in groups),
       "L=%d: both read laws have full support (positive integer weights)" % L)
    ok(any(ws * hT != wt * hS for ws, wt in groups),
       "L=%d: q_S != q_T exactly (integer weights differ)" % L)
    kl_st = kl_ts = 0.0
    for (ws, wt), cnt in groups.items():
        ps = cnt * ws / (hS * den)
        pt = cnt * wt / (hT * den)
        if ps:
            kl_st += ps * math.log((ws * hT) / (wt * hS))
        if pt:
            kl_ts += pt * math.log((wt * hS) / (ws * hT))
    # exact letter-count marginals aggregated by A-count
    margS, margT = {}, {}
    for (ca, ws, wt), cnt in groups_count.items():
        margS[ca] = margS.get(ca, 0) + cnt * ws
        margT[ca] = margT.get(ca, 0) + cnt * wt
    ok(any(margS.get(k, 0) * hT != margT.get(k, 0) * hS
           for k in set(margS) | set(margT)),
       "L=%d: A-count laws differ exactly" % L)
    kl_c = 0.0
    for k in set(margS) | set(margT):
        ps = margS.get(k, 0) / (hS * den)
        pt = margT.get(k, 0) / (hT * den)
        if ps and pt:
            kl_c += ps * math.log(ps / pt)
    e1, e2, e3, e4 = expected_kl[L]
    ok("%.6f" % kl_st == e1 and "%.6f" % kl_ts == e2 and "%.6f" % kl_c == e3
       and "%.3f" % (L * L * kl_st) == e4,
       "L=%d: NUMERIC KL values reproduce recorded table" % L)
    print("    NUMERIC L=%d KL(S||T)=%.6f KL(T||S)=%.6f KL(countA)=%.6f L^2KL=%.3f"
          % (L, kl_st, kl_ts, kl_c, L * L * kl_st))
    ok(clock := (kl_c <= kl_st + 1e-12), "L=%d: NUMERIC KL(count) <= KL(full)" % L)

# L = 400 anchor pair: exact means/supports, NUMERIC KL_A by float convolution.
section("[C2] L=400 anchor pair exact letter-count facts (NUMERIC KL_A)")
L400 = "A" * 9 + "C" * 392
T400 = "A" * 9 + "C" * 391
cntS = Counter(w.count("A") for w in windows(L400, 400))
cntT = Counter(w.count("A") for w in windows(T400, 400))
ok(cntS == Counter({8: 9, 9: 392}) and cntT == Counter({9: 400}),
   "L=400: clean A-counts are {8:9, 9:392} under S and {9:400} under T")
meanS = sum(Fraction(k * v, 401) for k, v in cntS.items())
meanT = sum(Fraction(k * v, 400) for k, v in cntT.items())
ok(meanS == Fraction(3600, 401) and meanT == 9 and meanS != meanT,
   "L=400: exact clean means differ (3600/401 vs 9), hence noisy count laws differ")
ok(all(Fraction(1, 20) ** c * Fraction(59, 60) ** (400 - c) > 0
       and Fraction(19, 20) ** c * Fraction(1, 60) ** (400 - c) > 0 for c in (8, 9)),
   "L=400: endpoint noisy probabilities > 0 for c=8,9 (full support 0..400 by convolution)")


def bin_pmf_float(n, p):
    pmf = [0.0] * (n + 1)
    pmf[0] = (1.0 - p) ** n
    for i in range(n):
        pmf[i + 1] = pmf[i] * (n - i) / (i + 1) * p / (1.0 - p)
    return pmf


def noisy_count_pmf(c, L):
    p1 = bin_pmf_float(c, 19 / 20)
    p2 = bin_pmf_float(L - c, 1 / 60)
    out = [0.0] * (L + 1)
    for i, x in enumerate(p1):
        if x == 0.0:
            continue
        for j, y in enumerate(p2):
            out[i + j] += x * y
    return out


pmf8 = noisy_count_pmf(8, 400)
pmf9 = noisy_count_pmf(9, 400)
klA = 0.0
for ps8, ps9 in zip(pmf8, pmf9):
    ps = (9 * ps8 + 392 * ps9) / 401
    if ps > 0 and ps9 > 0:
        klA += ps * math.log(ps / ps9)
expA = 4.15953136e-05
ok(abs(klA - expA) / expA < 1e-6,
   "L=400: NUMERIC KL_A within 1e-6 relative of 4.15953136e-05")
per_u = (3 + math.log(2)) / (3 * klA)
ok(24000 < per_u < 29600,
   "L=400: NUMERIC (u+ln2)/KL_A per u at u=3 is in (2.4e4, 2.96e4): old display false, repaired true")
print("    NUMERIC L=400 KL_A=%.8e L^2 KL_A=%.4f per-u coefficient=%.1f" % (klA, 160000 * klA, per_u))

# --------------------------------------------------------------------- [D]
section("[D] rotation-offset decomposition and cyclic-spectrum blindness")
for L in range(5, 9):
    allok = True
    for a in range(1, L):
        S = "A" * a + "C" * (L + 1 - a)
        T = "A" * a + "C" * (L - a)
        left = Counter(windows(S, L))
        right = Counter()
        for m in range(0, L - a + 1):
            right["C" * m + "A" * a + "C" * (L - a - m)] += 1
        for x in range(0, a):
            right["A" * (a - 1 - x) + "C" * (L - a + 1) + "A" * x] += 1
        cT = Counter(windows(T, L))
        pdiff = any(left.get(w, 0) * L != cT.get(w, 0) * (L + 1)
                    for w in set(left) | set(cT))
        allok = allok and (left == right) and pdiff
    ok(allok, "L=%d: window multiset decomposition exact for all a, and p_S != p_T" % L)


def cyc_spec(y, k):
    Lw = len(y)
    return tuple(sorted(tuple(y[(r + j) % Lw] for j in range(k)) for r in range(Lw)))


ok(all(cyc_spec(y, k) == cyc_spec(y[1:] + y[:1], k)
       for Lw in (2, 3, 4, 5) for y in ["".join(x) for x in product(AL, repeat=Lw)]
       for k in range(1, Lw + 1)),
   "cyclic k-spectrum invariant under rotation (all words L<=5, via rotation by 1)")

# --------------------------------------------------------------------- [E]
section("[E] Lemma 3.1 constants and the A^19C counterexample to tau''>=L/28")
ok(Fraction(196, 225) * Fraction(1, 4) * Fraction(1, 2) - Fraction(112, 3600) == Fraction(7, 90),
   "margin bracket at (p,f)=(1/4,1/2): -112/3600+(196/225)(1/8)=7/90")
# (h-L)/(h-1) >= 1/2 iff 2(h-L)-(h-1)=h-2L+1 >= 1 for h>=2L; coefficient check:
ok(all(2 * (h - L) - (h - 1) == h - 2 * L + 1 and h - 2 * L + 1 >= 1
       for L in range(2, 300) for h in range(2 * L, 4 * L + 1)),
   "(h-L)/(h-1) >= 1/2 for h>=2L (difference is h-2L+1)")
Lv, hv = 10, 20
pa = Fraction(19, 20)
Vc = Fraction(Lv) * pa * (1 - pa) * Fraction(hv - Lv, hv - 1)
VarX = Fraction(59 * Lv, 3600) + Fraction(112, 3600) * Lv * pa + Fraction(196, 225) * Vc
margin = VarX - Fraction(19 * Lv, 400)
ok(margin == Fraction(91, 450), "L=10,h=20,A^19C: exact margin Var(X_A)-19L/400 = 91/450")
ok(margin < Fraction(Lv, 28), "91/450 < 10/28 = L/28: old deviation display refuted")
ws10 = windows("A" * 19 + "C", 10)
ok(len(ws10) == 20 and sum(1 for w in ws10 if "C" in w) == 10
   and sum(w.count("C") for w in ws10) == 10 and sum(1 for w in ws10 if w == "A" * 10) == 10,
   "A^19C: spectrum size 20, 10 windows contain C, total C-incidence 10, A^10 multiplicity 10")
word19 = "A" * 19 + "C"
ok(all(word19 != (word19[:d] * (20 // d))[:20] for d in range(1, 20) if 20 % d == 0),
   "A^19C is primitive (no shorter repeated block)")
ok(all(Fraction(11, 5) * L ** 3
       - 8 * (3 * Fraction(19, 400) ** 2 * L ** 2 + Fraction(19, 400) * L + Fraction(1, 4) * L ** 3)
       == L * (Fraction(1, 5) * L * L - Fraction(1083, 20000) * L - Fraction(19, 50))
       for L in range(2, 500)),
   "mu4 bound difference = L((1/5)L^2-(1083/20000)L-19/50) (polynomial identity)")
ok(Fraction(1, 5) * 4 - Fraction(1083, 20000) * 2 - Fraction(19, 50) > 0,
   "mu4 difference inner quadratic > 0 at L=2")
ok(Fraction(2, 5) * 2 - Fraction(1083, 20000) > 0,
   "inner quadratic derivative (2/5)L-1083/20000 > 0 at L=2, hence for L>=2: mu4 <= 2.2L^3")
ok(Fraction(19, 400) + Fraction(49, 225) == Fraction(191, 720) <= Fraction(27, 100),
   "Var(X_a) <= 191L/720 <= 0.27L")

# --------------------------------------------------------------------- [F]
section("[F] N1 completeness with tau_{n,u}; union bound 16 e^{-14u}; old threshold")
C_G = 2 ** 28
C_0 = 2 ** 28
c_B = Fraction(1, 52500)
ok(36 * Fraction(5, 100) == Fraction(9, 5),
   "tau_{n,u}^2 = 36L^2(0.05Lu/n) = (9/5)L^3 u/n, so n tau^2 = 1.8 L^3 u")
sqrtcoef = Fraction(82, 1000000)
ok(sqrtcoef ** 2 >= Fraction(9, 5) / C_G, "8.2e-5 >= sqrt(1.8/2^28): tau/L <= 8.2e-5 at n>=C_G L(u+lnL)")
Cq = sqrtcoef / 6
Dq = 3 * Fraction(19, 400) ** 2 + Fraction(19, 400) * sqrtcoef / 6
Eq = Fraction(19, 400)
# S(V,tau) <= L(Cq L^2 + Dq L + Eq) at the maximal V=19L/400, tau=8.2e-5 L (identity):
ok(all(3 * (Fraction(19, 400) * L) ** 2 + Fraction(19, 400) * L
       + (L * L + Fraction(19, 400) * L) * (sqrtcoef * L) / 6
       == L * (Cq * L * L + Dq * L + Eq) for L in range(2, 100)),
   "completeness denominator bound: coefficients C=8.2e-5/6, D, E=19/400 exact")
g2 = Fraction(9, 5) * 4 / (8 * (4 * Cq + 2 * Dq + Eq))
ok(g2 >= 14, "completeness exponent coefficient at L=2 is >= 14 (value below)")
print("    NUMERIC completeness coefficient at L=2 = %.3f" % float(g2))
ok(Cq > 0 and Dq > 0 and Eq > 0,
   "C+D/L+E/L^2 decreasing in L (positive coefficients), so exponent ratio increasing, min at L=2")
ok(Fraction(27, 10) > 2 and 13 * 3 >= 4,
   "union: 16e^{-14u} <= 16*2^{-14u} = 2^{4-14u} <= 2^{-u} (e>=2.7>2, 13u>=4 for u>=3)")
# centring term (redundant overcount in the note; exponent checked anyway)
ok(Fraction(3663) ** 2 <= Fraction(5, 100) * C_G, "3663 <= sqrt(0.05 C_G)")
ok(Fraction(45, 100) / C_G <= Fraction(41, 1000000) ** 2,
   "3 sqrt(0.05)/sqrt(C_G) <= sqrt(4.1e-5)")
ok(Fraction(641, 100000) ** 2 >= Fraction(41, 1000000), "0.00641 >= sqrt(4.1e-5)")
ctr2 = Fraction(10989 * 2) / (Fraction(19, 200) + Fraction(641, 150000) * 2)
ok(ctr2 >= 10000, "centring exponent coefficient at L=2 >= 10^4 (function 10989L/(19/200+(641/150000)L) increasing)")
ok(Fraction(19, 200) > 0, "centring coefficient monotonicity: denominator constant 19/200 > 0")
# old u-free threshold: specific letter at L=2, S=AC, V=23/360
p1, p2 = Fraction(19, 20), Fraction(1, 60)
probs = {(0, 0): (1 - p1) * (1 - p2), (1, 0): p1 * (1 - p2),
         (0, 1): (1 - p1) * p2, (1, 1): p1 * p2}
dist = {}
for (x1, x2), pr in probs.items():
    dist[x1 + x2] = dist.get(x1 + x2, Fraction(0)) + pr
mu = sum(Fraction(k) * pr for k, pr in dist.items())
var = sum((Fraction(k) - mu) ** 2 * pr for k, pr in dist.items())
mu4 = sum((Fraction(k) - mu) ** 4 * pr for k, pr in dist.items())
sigmaW2 = mu4 - var ** 2
ok(var == Fraction(23, 360), "L=2,S=AC: V_A = 23/360 exactly (enumerated distribution)")
ok(Fraction(56903, 1000000) <= sigmaW2 <= Fraction(56904, 1000000),
   "L=2,S=AC: sigma_W^2 = 0.056903... exactly bracketed (enumerated distribution)")
ok(Fraction(72, 5) / sigmaW2 >= 253 and Fraction(72, 5) / sigmaW2 <= 254,
   "14.4/sigma_W^2 in [253,254] (u-free tau sqrt(n) squared = 14.4)")
ok(36 * 4 * Fraction(1, 20) * 2 == Fraction(72, 5), "old tau: (tau sqrt(n))^2 = 14.4 at L=2")
Vspec = Fraction(23, 360)
ok(Fraction(9, 5) * 8 / (8 * (3 * Vspec ** 2 + Vspec)) < 24,
   "old u-free completeness exponent asymptote at L=2,S=AC is < 24 (no u scaling)")

# --------------------------------------------------------------------- [G]
section("[G] N2 soundness deviation, corrected split, and the 3tau''/2 refutation")
tau2coef = Fraction(9, 5) / (C_0 * c_B)
ok(tau2coef <= Fraction(188, 10000) ** 2,
   "tau <= 0.0188 L^2/h^2 at C_0=2^28 (u cancels)")
ok(Fraction(188, 10000) * Fraction(1, 2) == Fraction(94, 10000),
   "tau <= 0.0094 L/h for h>=2L")
kprime = Fraction(7, 90) - Fraction(94, 10000)
ok(kprime == Fraction(3077, 45000), "k' = 7/90 - 0.0094 = 3077/45000")
ok(kprime / 2 < Fraction(1, 28), "k'/2 = 3077/90000 < 1/28 (old L/28 false at h=2L)")
kold = Fraction(7, 90) - Fraction(545, 100000)
ok(kold == Fraction(13019, 180000), "u-free reference: 7/90-0.00545 = 13019/180000")
# denominator bound: (L^2+0.27L) <= (1135/1000)L^3 for L>=2, via
# 1+27/(100L) <= 227/200 <= 227/100 <= (1135/1000)L.
ok(Fraction(1) + Fraction(27, 200) == Fraction(1135, 1000)
   and Fraction(1135, 1000) * 2 == Fraction(227, 100) >= Fraction(1135, 1000),
   "denominator bound chain at L>=2: 1+27/(100L) <= 1.135 <= 1.135L")
den = 8 * (Fraction(11, 5) + Fraction(1135, 1000) * kprime / 12)
coef_c = C_0 * c_B * kprime ** 2 / den
ok(coef_c >= Fraction(4, 3), "centred coefficient C_0 c_B k'^2/den >= 4/3 ")
print("    NUMERIC centred coefficient = %.4f" % float(coef_c))
coef_split = coef_c / 4
ok(coef_split >= Fraction(1, 3), "split (deviation tau''/2) coefficient >= 1/3")
ok(9 * coef_c / 4 >= 3, "arithmetic only: deviation 3tau''/2 multiplier (9/4)*coef >= 3")
# Refutation of the 3tau''/2 implication as written in the repair:
sig2, taupp, S2v, Dv = Fraction(10), Fraction(2), Fraction(15, 2), Fraction(1, 2)
ok(S2v > sig2 - 3 * taupp / 2 and Dv <= taupp / 2 and S2v - Dv <= sig2 - taupp,
   "counterexample: S2=15/2 > 7 and D=1/2 <= 1, yet Var_hat=7 <= sigma^2-tau''=8")
ok(Fraction(-1, 2) + Fraction(-1, 2) == -1,
   "valid split identity: -tau''/2 - tau''/2 = -tau'' (deviation tau''/2 on S2 is the correct split)")
# mean term
ok(Fraction(7, 180) <= Fraction(198, 1000) ** 2, "sqrt(tau''/2) <= sqrt(7/180) <= 0.198")
mean_coef = (C_0 * c_B * kprime / 2) / (2 * (Fraction(27, 100) + Fraction(198, 1000) / 3))
ok(mean_coef >= 260, "mean-term coefficient >= 260")
ok(260 * 32 == 8320, "mean exponent amplifier: h^3/L >= 8L^2 >= 32, so >= 8320u")
# corrected soundness sum: 2e^{-4u/3} + 2e^{-8320u} <= 4e^{-4u/3} <= 2^{-u}
ok(Fraction(8320) >= Fraction(4, 3), "8320 >= 4/3 (second soundness term dominated by first)")
base = Fraction(27, 10) ** 4 / 8
ok(base > 6 and base ** 3 >= 64,
   "soundness sum <=2^{-u}: (e^4/8) >= (27/10)^4/8 > 6 and its cube >= 64 (u>=3, cubing)")
ok(Fraction(16, 3) >= Fraction(4, 3) * 4, "centred exponent >= (4/3)u(h/L)^2 >= 16u/3 (h>=2L)")
# u-free reference coefficients quoted in the repair (historical check only)
den_old = 8 * (Fraction(11, 5) + Fraction(1135, 1000) * kold / 12)
ok(C_0 * c_B * kold ** 2 / den_old >= Fraction(3, 2)
   and C_0 * c_B * kold ** 2 / (4 * den_old) >= Fraction(3, 8),
   "u-free reference: centred >= 3/2, split >= 3/8 (threshold itself refuted in [F])")

# --------------------------------------------------------------------- [H]
section("[H] composition bookkeeping (unchanged imports)")
ok(2 ** 4148 < 2 ** 4149, "2^4148 < 2^4149")
ok(125 * (14 * 10 ** 11) < 2 ** 4148 and 125 * (24 * 10 ** 11) < 2 ** 4148
   and 125 * (3 * 10 ** 13) < 2 ** 4148,
   "125 * (1.4e12, 2.4e12, 3e13) < 2^4148")

print()
if FAIL:
    print("FAILED:", len(FAIL))
    for f in FAIL:
        print(" -", f)
    sys.exit(1)
print("OK: all independent guard2 second-repair re-audit checks passed")
