#!/usr/bin/env python3
"""Independent re-audit of docs/research/x10-o7-w-506.md at
research/506-s50-o7wfix-20261218 (ee60ca59), after the first audit
bd287e17 and its repairs R-O7W-1--R-O7W-7 (#506, O7 packet W fix).

Written from scratch for this audit by re-deriving every statement and
using a different internal route from the packet verifier:
  * Poisson-binomial coefficients by integer polynomial convolution
    (not the binomial sum);
  * windows, reads and profiles by direct enumeration of the circular
    truths (no closed form is assumed);
  * `n_L T_L` by exact integer comparisons (cross-multiplied powers),
    not by Fraction of huge integers;
  * the two-scale monotonicity of Lemma 4.1 by explicit rational upper
    bounds and exact block-start ratios, not by the packet's formula
    (which is checked to be no upper bound at all - R-O7WF-1);
  * Theorem T by the exact covariance over all 4^L reads plus LDL^T
    pivots.

Standard library only; integers and Fractions only in every decision;
no randomness; no floating point in any decision; no code shared with
verify_506_x10_o7_w.py or any other 506 verifier.

Usage:
  python3 verify_506_x10_o7_wfix_audit.py            # default blocks
  python3 verify_506_x10_o7_wfix_audit.py --long     # + longer exact sweep
  python3 verify_506_x10_o7_wfix_audit.py --mutate   # + mutation testing of
                                                    #   the packet verifier
                                                    #   (a few minutes)
"""

from fractions import Fraction as F
from math import comb
import os
import re
import subprocess
import sys
import tempfile

LONG = "--long" in sys.argv
MUTATE = "--mutate" in sys.argv

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL (%d checks so far): %s" % (CHECKS - 1, msg))


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_pow(base, n):
    out = [1]
    for _ in range(n):
        out = poly_mul(out, base)
    return out


def binom_poly(n, c):
    """coefficients of (c+z)^n."""
    return [comb(n, k) * c ** (n - k) for k in range(n + 1)]


# ------------------------------------------------------------ read law
def Pd_poly(d, L):
    """Numerator of P_d over 20^(L-d) 60^d: (19+z)^(L-d) (1+59z)^d."""
    return poly_mul(binom_poly(L - d, 19), poly_pow([1, 59], d))


def Pd(d, L, k):
    if k < 0 or k > L:
        return F(0)
    return F(Pd_poly(d, L)[k], 20 ** (L - d) * 60 ** d)


def window(x, i, L):
    h = len(x)
    return "".join(x[(i + t) % h] for t in range(L))


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def start_profile(x, w):
    h = len(x)
    L = len(w)
    cnt = [0] * (L + 1)
    for i in range(h):
        cnt[hamming(window(x, i, L), w)] += 1
    return [F(c, h) for c in cnt]


def pair_truths(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def read_law(x, w):
    L = len(w)
    prof = start_profile(x, w)
    return [sum(prof[d] * Pd(d, L, k) for d in range(L + 1))
            for k in range(L + 1)]


# ------------------------------------------------ exact n_L T_L values
def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def T_num_den(L):
    """T_L = P_0(K+1) = C(L,K+1) 19^(L-K-1) / 20^L."""
    K = L // 25
    return comb(L, K + 1) * 19 ** (L - K - 1), 20 ** L


def nT_num_den(L):
    n, d = T_num_den(L)
    return n_of(L) * n, d


def nT_cmp(L1, L2):
    """Sign of nT(L1) - nT(L2), exact by cross multiplication."""
    n1, d1 = nT_num_den(L1)
    n2, d2 = nT_num_den(L2)
    return n1 * d2 - n2 * d1


def nT_in(L, lo_num, lo_den, hi_num, hi_den):
    n, d = nT_num_den(L)
    return n * lo_den >= lo_num * d and n * hi_den < hi_num * d


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

# =====================================================================
# [A]  read law, profiles, support
# =====================================================================
print("[A] read law, profiles and support")
for L in (4, 5):
    w = "A" * L
    for d in range(L + 1):
        v = "A" * (L - d) + "C" * d
        law = [F(0)] * (L + 1)
        for word in range(4 ** L):
            Y = "".join("ACGT"[(word // 4 ** i) % 4] for i in range(L))
            pr = F(1)
            for i in range(L):
                pr *= F(19, 20) if Y[i] == v[i] else F(1, 60)
            law[hamming(Y, w)] += pr
        check(law == [Pd(d, L, k) for k in range(L + 1)],
              "P_d by convolution vs 4^L reads at (L,d)=(%d,%d)" % (L, d))

for L in range(2, 41):
    S, g = pair_truths(L)
    for x, dmax in ((S, 2), (g, 3)):
        for i in range(len(x)):
            prof = start_profile(x, window(x, i, L))
            check(all(prof[d] == 0 for d in range(dmax + 1, L + 1)),
                  "profile support d <= %d at L=%d window %d" % (dmax, L, i))

for L in range(2, 41):
    S, g = pair_truths(L)
    w = "A" * L
    check(start_profile(S, w) ==
          [F(6, L + 6), F(L, L + 6)] + [F(0)] * (L - 1),
          "Theorem A1 S-profile at A^L, L=%d" % L)
    check(start_profile(g, w) ==
          [F(13, 2 * L + 12), F(2 * L - 2, 2 * L + 12), F(1, 2 * L + 12)]
          + [F(0)] * (L - 2), "Theorem A1 g-profile at A^L, L=%d" % L)

for L in range(2, 13):
    S, g = pair_truths(L)
    for i in range(len(g)):
        w = window(g, i, L)
        for x in (S, g):
            direct = [F(0)] * (L + 1)
            for v in range(len(x)):
                d = hamming(window(x, v, L), w)
                for k in range(L + 1):
                    direct[k] += F(1, len(x)) * Pd(d, L, k)
            check(read_law(x, w) == direct,
                  "profile-mixture law at L=%d window %d" % (L, i))

# =====================================================================
# [B]  identity (2.1), endpoint (2.2), Lemma 2.2.1, constant 120
# =====================================================================
print("[B] the exact identity, the endpoint, Lemma 2.2.1 and 120/L")


def pS_pg(L, j):
    pS = (6 * Pd(0, L, j) + L * Pd(1, L, j)) / (L + 6)
    pg = (13 * Pd(0, L, j) + (2 * L - 2) * Pd(1, L, j) + Pd(2, L, j)) / (2 * L + 12)
    return pS, pg


def H_formula(L, j):
    return F((L - 20 * j) ** 2 - L - 360 * j, L - j)


def G_formula(L, j):
    r = F(59 * L + 18, L + 342)
    return 1 + 19 * r * j / (L - j)


def ratio_formula(L, j):
    return F(3136, 57) * H_formula(L, j) / (2 * (L + 342) * (L - 1) * G_formula(L, j))


for L in range(2, 61):
    for j in range(L):
        pS, pg = pS_pg(L, j)
        check(pS > 0 and pg / pS - 1 == ratio_formula(L, j),
              "identity (2.1) at (%d,%d)" % (L, j))

for L in range(2, 101):
    pS, pg = pS_pg(L, L)
    check(pg / pS - 1 == F(1568, 177 * L + 54), "endpoint (2.2) at L=%d" % L)
    check(F(1568 * L, 177 * L + 54) <= 120, "endpoint <= 120/L at L=%d" % L)

for L in list(range(2, 301)) + [465, 1000, 5000, 73000, 100000]:
    for j in range(L):
        u = L - j
        numH = (L - 20 * j) ** 2 - L - 360 * j
        check(abs(numH) * (L + 342) <=
              (L + 721) * (u * (L + 342) + (1121 * L + 342) * j),
              "Lemma 2.2.1 at (%d,%d)" % (L, j))

# the algebra of the Lemma 2.2.1 proof, re-derived exactly
for L in (2, 3, 10, 100, 73000):
    R1 = F(1121 * L + 342, L + 342)
    check(F(1121, 343) <= R1 <= 1121, "R_1 in [1121/343, 1121] at L=%d" % L)
    for j in (0, 1, L // 2, L - 1):
        u = L - j
        y = 20 * u - 19 * L
        check(-19 * L <= y <= L, "y range at (%d,%d)" % (L, j))
        check(u + R1 * (L - u) == F(L * (R1 + 19) - (R1 - 1) * y, 20),
              "u+R_1(L-u) identity at (%d,%d)" % (L, j))
        check(H_formula(L, j) == F(y * y + 360 * u - 361 * L, u),
              "H_j in y,u at (%d,%d)" % (L, j))
        check(G_formula(L, j) == F(u + R1 * (L - u), u),
              "G_j in y,u at (%d,%d)" % (L, j))
        # Phi(L) = 0 and Phi is concave in y (leading coefficient -20)
        Phi = (L + 721) * (L * (R1 + 19) - (R1 - 1) * y) - 20 * (y * y + 721 * L)
        if y == L:
            check(Phi == 0, "Phi(L) = 0 at L=%d" % L)

# R-O7W-1: the exact endpoint certificate as a polynomial identity
left = poly_mul([721, 1], [342, 1121])
right = poly_mul([721, 361], [342, 1])
diff = [a - b for a, b in zip(left + [0] * (len(right) - len(left)),
                             right + [0] * (len(left) - len(right)))]
check(diff == [0, 684400, 760], "endpoint certificate polynomial identity")
for L in (1, 2, 3, 342, 1000, 73000, 100000):
    check((L + 721) * (1121 * L + 342) - (361 * L + 721) * (L + 342)
          == 760 * L * L + 684400 * L, "endpoint certificate at L=%d" % L)
L = 73000
check(F(721 * 1121 * L, L + 342) <= 361 * L + 721,
      "the old endpoint estimate fails at L=73000")

# the 120/L constant: 3136 L(L+721) <= 13680(L+342)(L-1) for all L >= 2
cert = poly_mul([13680], [342, 1])
cert = poly_mul(cert, [-1, 1])
sub = [0, 3136 * 721, 3136]
cert = [a - b for a, b in zip(cert + [0] * (len(sub) - len(cert)),
                             sub + [0] * (len(cert) - len(sub)))]
check(cert == [-4678560, 2403824, 10544], "120/L exact quadratic certificate")
check(cert[0] + cert[1] * 2 + cert[2] * 4 > 0, "certificate positive at L=2")
for L in range(2, 2001):
    check(F(3136, 57) * (L + 721) <= F(120, L) * 2 * (L + 342) * (L - 1),
          "120/L inequality at L=%d" % L)

# =====================================================================
# [C]  second-difference collapse
# =====================================================================
print("[C] the second-difference collapse (SD)")
for L in range(2, 41):
    lhs = [9 * 20 ** L * (Pd(0, L, j) - 2 * Pd(1, L, j) + Pd(2, L, j))
           for j in range(L + 1)]
    rhs = poly_mul([56 ** 2], poly_mul(binom_poly(L - 2, 19), [1, -2, 1]))
    for j in range(L + 1):
        check(lhs[j] == rhs[j], "(SD) at (L,j)=(%d,%d)" % (L, j))

# =====================================================================
# [D]  transport and smoothing
# =====================================================================
print("[D] transport and smoothing (Lemmas 3.1, 3.2, QC)")
p = {0: F(1, 3), 1: F(1, 2), 3: F(1, 6)}
pp = {0: F(1, 6), 1: F(1, 3), 3: F(1, 2)}
f = {0: F(2), 1: F(-1), 3: F(5)}
xs = sorted(set(list(p) + list(pp)), key=lambda z: f[z])
cost = F(0)
cdf = F(0)
prev = None
for z in xs:
    if prev is not None:
        cost += abs(cdf) * abs(f[z] - f[prev])
    cdf += p[z] - pp[z]
    prev = z
bound = sum(abs(f[z]) * abs(p[z] - pp[z]) for z in set(list(p) + list(pp)))
check(cost <= bound, "transport: optimal %s <= bound %s" % (cost, bound))
check(cost < bound, "transport bound is not tight on the instance")


def cdf_of(law, t):
    return sum(m for z, m in law.items() if z <= t)


Z = {0: F(1, 2), 1: F(1, 2)}
Zp = {F(1, 2): F(1, 2), F(3, 2): F(1, 2)}
t0 = F(1)
lhs = abs(cdf_of(Z, t0) - cdf_of(Zp, t0))
edelta = F(1, 2)
sup = F(1, 2)
check(lhs == F(1, 2), "smoothing counterexample lhs = 1/2")
check(edelta * sup == F(1, 4) and lhs > edelta * sup,
      "the E|Z-Z'| sup form is false")
check(lhs <= (edelta + 1) * sup, "the repaired (E|Z-Z'|+1) sup form holds")
for delta in (F(1, 2), F(1), F(3, 2), F(2)):
    psi = max(sum(m for z, m in Z.items() if a <= z <= a + delta)
              for a in (F(k, 2) for k in range(-4, 8)))
    check(psi <= (int(delta) + 1) * sup, "Psi(%s) <= (floor+1) sup" % delta)
check(max(sum(m for z, m in Z.items() if a <= z <= a + F(3, 2))
          for a in (F(k, 2) for k in range(-4, 8))) == 2 * sup,
      "Psi(3/2) = 2 sup is attained")

Z2 = {0: F(1, 4), 1: F(1, 4), 2: F(1, 2)}
Z2p = {1: F(1, 4), 2: F(1, 4), 3: F(1, 2)}
for t in (0, 1, 2, 3):
    check(abs(cdf_of(Z2, t) - cdf_of(Z2p, t)) <= F(2),
          "smoothing instance at t=%d" % t)
check(abs(cdf_of(Z2, 2) - cdf_of(Z2p, 2)) == F(1, 2),
      "smoothing instance is non-trivial")

# =====================================================================
# [E]  the two-scale argument of Lemma 4.1
# =====================================================================
print("[E] the two-scale argument of Lemma 4.1 (R-O7W-4)")
L0 = 73000
q0 = L0 // 25
check(L0 == 25 * q0, "L0 is a block start")

# exact K_L sawtooth: nT(73000)/nT(72999) = 1.2496...
check(nT_cmp(L0, L0 - 1) > 0, "nT jumps up at the block start 73000")
n1, d1 = nT_num_den(L0)
n2, d2 = nT_num_den(L0 - 1)
check(n1 * d2 * 10000 > 12496 * n2 * d1, "nT(73000)/nT(72999) > 1.2496")
check(n1 * d2 * 10000 < 12497 * n2 * d1, "nT(73000)/nT(72999) < 1.2497")
check(nT_cmp(25 * (q0 + 1), 25 * (q0 + 1) - 1) > 0, "jump at the next start")

# exact brackets: nT(73000) in [1e-12,1e-11), nT(100000) in [1e-24,1e-23)
check(nT_in(L0, 1, 10 ** 12, 1, 10 ** 11), "nT(73000) in [1e-12,1e-11)")
check(nT_in(100000, 1, 10 ** 24, 1, 10 ** 23), "nT(100000) in [1e-24,1e-23)")

# within-block: for 25q <= L <= 25q+24 the ratio is at most
#   (1+2/(50q+12))^5 ((25q+25)/(24q)) (19/20),
# each factor decreasing in q, so the value at q0 bounds it.
within = (1 + F(2, 50 * q0 + 12)) ** 5 * F(25 * q0 + 25, 24 * q0) * F(19, 20)
check(F(9899, 10000) < within < F(99, 100), "within-block bound at q0 is 0.9899...")
check((1 + F(2, 50 * q0 + 12)) ** 2 * within < 1, "within-block B^2 bound")
for qq in (q0, q0 + 1, q0 + 10):
    check(F(25 * qq + 25, 24 * qq) > F(25 * (qq + 1) + 25, 24 * (qq + 1)),
          "within-block factor decreases at q=%d" % qq)
    check((1 + F(2, 50 * qq + 12)) > (1 + F(2, 50 * (qq + 1) + 12)),
          "n-ratio factor decreases at q=%d" % qq)

# block start, rigorous bound:
#   R(q) = nT(25q+25)/nT(25q)
#        = [n part] [(25q+25)/(q+2)] [prod_{i=1}^{24}(25q+i)/(24q+i-1)]
#          (19/20)^24 / 20
#   n part <= (1+2/(50q+12))^125          (25 steps of (1+2/B)^5, B >= 50q+12)
#   (25q+25)/(q+2) <= 25
#   prod_{i=1}^{24}(25q+i)/(24q+i-1)
#        = (25/24)^24 prod_{i=1}^{24}(1 + (25-i)/(24(24q+i-1)))
#       <= (25/24)^24 e^(25/(48q)) <= (25/24)^24 (1+2/q)   (e^x <= 1+2x)
# so U(q) = (1+2/(50q+12))^125 25 (25/24)^24 (1+2/q)(19/20)^24/20 bounds R(q),
# U is decreasing and U(q0) < 1.
def U(q):
    return ((1 + F(2, 50 * q + 12)) ** 125 * 25 * F(25, 24) ** 24
            * (1 + F(2, q)) * F(19, 20) ** 24 / 20)


check(U(q0) < 1, "corrected block-start bound U(q0) < 1")
for qq in (q0, q0 + 1, q0 + 10, 2 * q0):
    check(U(qq) > U(qq + 1), "U decreases at q=%d" % qq)


def exact_block_ratio(q):
    n1, d1 = nT_num_den(25 * q + 25)
    n2, d2 = nT_num_den(25 * q)
    return F(n1 * d2, d1 * n2)


for qq in (q0, q0 + 1, 3000):
    check(exact_block_ratio(qq) <= U(qq), "exact block ratio <= U at q=%d" % qq)
    check(exact_block_ratio(qq) < 1, "exact block ratio < 1 at q=%d" % qq)
check((1 + F(50, 50 * q0 + 12)) ** 2 * U(q0) < 1, "block-start B^2 bound")

# the packet's displayed block formula is not an upper bound (R-O7WF-1)
packet_block = ((1 + F(2, 50 * q0 + 12)) ** 5 * 25 * F(25, 24) ** 24
                * F(19, 20) ** 24 / 20)
check(packet_block < 1, "the packet block formula is < 1")
check(not (exact_block_ratio(q0) <= packet_block),
      "the packet block formula is not an upper bound of the exact ratio")

# exact instances of the induction conclusion and of the per-step failure
for qq in (q0, q0 + 1, q0 + 2):
    check(nT_cmp(25 * (qq + 1), 25 * qq) < 0, "nT block start %d < previous" % qq)
check(nT_cmp(L0 + 25, L0) < 0 and nT_cmp(L0 + 50, L0) < 0,
      "nT(73025) < nT(73000) and nT(73050) < nT(73000)")
check(nT_cmp(L0 + 24, L0) < 0, "nT(73024) < nT(73000)")
check(nT_cmp(L0 + 25, L0 + 24) > 0, "nT(73025) > nT(73024): per-step fails")
sweep = 400 if LONG else 80
for L in range(L0 + 1, L0 + sweep + 1):
    check(nT_cmp(L, L0) < 0, "nT(%d) < nT(73000) exactly" % L)

# m^2 A <= 1/4 at L0 and 100000, A = (103/100) n_L T_L
for L in (L0, 100000):
    n, d = nT_num_den(L)
    check(4 * (2 * L + 12) ** 2 * F(105, 100) * n <= d,
          "m^2 (105/100) nT <= 1/4 at L=%d" % L)
check(F(103, 100) * (1 + F(120, L0)) <= F(105, 100),
      "(103/100)(1+120/L0) <= 105/100")
# the remark's exact arithmetic at L = 10^5
n, d = nT_num_den(100000)
check(F((2 * 100000 + 12) ** 2) * F(105, 100) * F(n, d) <= F(49, 10 ** 12),
      "(2L+12) sqrt(1.05 nT) <= 7e-7 at L=1e5")

# =====================================================================
# [F]  Theorem P
# =====================================================================
print("[F] Theorem P (R-O7W-2)")


def contains(c, s, t):
    return c - s <= -t and c + s >= t


c, s, t = F(10), F(19, 2), F(1)
check(s >= abs(c) - t, "s >= |c| - t holds")
check(c - s <= t and c + s >= -t, "the interval meets [-t,t]")
check(not contains(c, s, t), "but [-t,t] is not contained")
check(contains(c, abs(c) + t, t), "contained under s >= |c| + t")
check(contains(-c, abs(c) + t, t), "contained under s >= |c| + t, c < 0")
tt = F(1)
zg, zs = tt / 2, -tt / 2
check(0 <= zg <= tt and not (0 <= zs <= tt), "toy box: g inside, S outside")
check(abs(zg) <= tt and abs(zs) <= tt, "both have |Z| <= t")

# =====================================================================
# [H]  evidence attribution (R-O7W-3)
# =====================================================================
print("[H] evidence attribution (R-O7W-3)")


def round3(v):
    return (v * 1000 + F(1, 2)).__floor__()


for L, shown in ((10, "8.596"), (25, "8.752"), (60, "8.814"),
                 (100, "8.832"), (200, "8.845")):
    v = L * F(1568, 177 * L + 54)
    check(round3(v) == int(shown.replace(".", "")),
          "endpoint value at L=%d rounds to %s" % (L, shown))


def ratio_abs(L, j):
    if j < L:
        return abs(ratio_formula(L, j))
    return F(1568, 177 * L + 54)


check(ratio_abs(200, 0) * 200 == F(200 * 3136, 114 * 542),
      "j=0 value at L=200 is 156800/15447")
check(ratio_abs(200, 0) * 200 > F(8845, 1000),
      "j=0 value at L=200 exceeds 8.845")
check(max((ratio_abs(200, j) * 200, j) for j in range(201))
      == (F(156800, 15447), 0), "the L=200 maximum is at j=0")
K = 200 // 25
check(0 <= min(200 - K - 1, 4 * 200), "j=0 lies in the sparse evidence range")
for L, j in ((10, 9), (25, 23), (60, 57), (100, 95), (200, 191)):
    check(L * ratio_abs(L, j) != L * F(1568, 177 * L + 54),
          "the j=%d attribution at L=%d is not the endpoint value" % (j, L))
check(F(3136, 114) == F(1568, 57), "the j=0 limit is 3136/114")

# =====================================================================
# [K]  (JATOM) scope and atom sum (R-O7W-7)
# =====================================================================
print("[K] (JATOM) window scope and atom sum (R-O7W-7)")
# The audited import is for profiles on d <= 3 and L >= 5000.  A window of
# a pair truth has at most two C's and at most one window of g has two, so
# d <= 3 (checked by enumeration in [A] for L <= 40 and used as such).
L = 5000
K = L // 25
r = F(27, 20)
for d in range(4):
    coef = Pd_poly(d, L)
    den = 20 ** (L - d) * 60 ** d
    base = F(coef[K + 1], den)
    partial = F(0)
    J = 80
    for j in range(J):
        partial += F(1, 59) ** j * F(coef[K + 1 + j], den)
    tail = F(1, 59) ** J * F(coef[K + 1 + J], den) / (1 - r / 59)
    check(partial + tail <= F(103, 100) * base,
          "atom sum d=%d at L=5000 <= 103/100 P_d(K+1)" % d)

# =====================================================================
# [T]  Theorem T at L = 4
# =====================================================================
print("[T] Theorem T at L = 4 (R-O7W-6)")
Lt = 4
gt = "A" * (Lt + 12) + "C" + "A" * (Lt - 2) + "C"
mt = len(gt)
Kt = Lt // 25
spant = Lt - Kt - 1
wins = [window(gt, i, Lt) for i in range(mt)]
reads = ["".join("ACGT"[(word // 4 ** i) % 4] for i in range(Lt))
         for word in range(4 ** Lt)]
prob = {}
for Y in reads:
    pr = F(0)
    for w in wins:
        pr += F(57 ** (Lt - hamming(Y, w)), 60 ** Lt)
    prob[Y] = pr / mt
check(sum(prob.values()) == 1, "read law normalises at L=4")


def zval(Y, w):
    k = hamming(Y, w)
    if k <= Kt:
        return 0
    j = k - Kt - 1
    return (-1) ** j * 59 ** (spant - j)


Zv = [[zval(Y, w) for Y in reads] for w in wins]
EZ = [sum(prob[Y] * Zv[i][ri] for ri, Y in enumerate(reads)) for i in range(mt)]
EZ2 = [[sum(prob[Y] * Zv[i][ri] * Zv[j][ri] for ri, Y in enumerate(reads))
        for j in range(mt)] for i in range(mt)]
COV = [[EZ2[i][j] - EZ[i] * EZ[j] for j in range(mt)] for i in range(mt)]
check(len(set(EZ)) > 1, "per-window means vary")
check(COV[1][0] != COV[0][19], "covariance is not Toeplitz at separation -1")
check(COV[1][0] == F(20411101865638313412719, 2073600000000),
      "exact scaled covariance at (1,0)")
check(COV[0][19] == F(-89928334299920398824757, 10368000000000),
      "exact scaled covariance at (0,19)")
check((0 - 1) % mt == (19 - 0) % mt, "both separations are -1 mod 20")


def ldl_pivots(mat):
    a = [row[:] for row in mat]
    piv = []
    for k in range(len(a)):
        p = a[k][k]
        piv.append(p)
        if p == 0:
            continue
        for i in range(k + 1, len(a)):
            fac = a[i][k] / p
            for j in range(k, len(a)):
                a[i][j] -= fac * a[k][j]
    return piv


check(all(p >= 0 for p in ldl_pivots(COV)), "C is positive semidefinite")
reps = {}
for i, w in enumerate(wins):
    reps.setdefault(w, i)
idx = sorted(reps.values())
M = [[COV[i][j] for j in idx] for i in idx]
check(all(M[a][b] == COV[idx[a]][idx[b]]
          for a in range(len(idx)) for b in range(len(idx))),
      "M_g is a principal submatrix of C")
check(all(p >= 0 for p in ldl_pivots(M)), "M_g is positive semidefinite")

# =====================================================================
# [S]  scope statements of the note (exact anchored text checks)
# =====================================================================
print("[S] scope statements of the note (exact anchored checks)")
note = open(os.path.join(HERE, "x10-o7-w-506.md"), encoding="utf-8").read()
for pat, msg in [
    (r"Exactly\s+`epsilon = 1/20`; no Lean\.", "exactly epsilon = 1/20"),
    (r"O7 stays \*\*OPEN\*\*, E27 keeps its label\.", "O7 OPEN, E27 label"),
    (r"claims no milestone completion", "no milestone completion"),
    (r"[Tt]he\s+two-run pair is therefore \*\*not decided\*\* for any `L > 600`",
     "pair not decided"),
    (r"`\(6\.1\)` is not decided\s+at the two-run pair for any `L >= 601`",
     "(6.1) not decided for L >= 601"),
    (r"No circulant `C`, symbol\s+`Lambda_k` or zero-mode reduction is available",
     "no circulant/symbol/zero-mode claim"),
    (r"The Toeplitz/circulant claim is withdrawn\s+in full\.",
     "Toeplitz claim withdrawn in full"),
    (r"`\(H-cov\)` remains the\s+separate open hypothesis",
     "(H-cov) stays a separate open hypothesis"),
    (r"<= 0\.9746 < 1", "corrected block-start bound displayed"),
    (r"R-O7WF-1: the earlier display paired", "R-O7WF-1 repair present"),
    (r"\(3136/57\)/\(2\(L-1\)\(L\+342\)\)", "corrected constant chain"),
    (r"rounded to three decimals", "evidence values labelled rounded"),
]:
    check(re.search(pat, note, re.M) is not None, "note: " + msg)
for bad in ("sorry", "admit", "axiom"):
    check(bad not in note, "note contains no %r" % bad)
check(all("0.9723" not in line or "corrects the earlier" in line
          for line in note.splitlines()),
      "the non-upper-bound display is gone (outside the repair record)")

# =====================================================================
# [M]  mutation testing of the packet verifier (behind --mutate)
# =====================================================================
if MUTATE:
    print("[M] mutation testing of the packet verifier (--mutate)")
    packet_path = os.path.join(HERE, "verify_506_x10_o7_w.py")
    src = open(packet_path, encoding="utf-8").read()
    tmpdir = tempfile.mkdtemp(prefix="o7wfix_mut_", dir="/tmp/opencode"
                             if os.path.isdir("/tmp/opencode") else None)
    base = os.path.join(tmpdir, "base.py")
    open(base, "w", encoding="utf-8").write(src)
    base_run = subprocess.run([sys.executable, base], capture_output=True,
                              text=True, cwd=ROOT, timeout=3600)
    check(base_run.returncode == 0, "packet verifier base copy passes")

    mutations = [
        # the two the previous audit found surviving
        ("721->720 at the certificate", "endpoint_cert(L, 721)", "endpoint_cert(L, 720)"),
        ("L0 73000->72999", "L0 = 73000\n", "L0 = 72999\n"),
        # statement-level and constant-level mutations
        ("3136/57->3136/56", "return F(3136, 57) * H_of(L, j)",
         "return F(3136, 56) * H_of(L, j)"),
        ("centre 20->19", "second=-38, centre=20", "second=-38, centre=19"),
        ("-360j->-361j", "** 2 - L - 360 * j, L - j)", "** 2 - L - 361 * j, L - j)"),
        ("19r->18r", "return 1 + 19 * r * j / (L - j)",
         "return 1 + 18 * r * j / (L - j)"),
        ("120->115", "<= F(120, L) * 2 * (L + 342)", "<= F(115, L) * 2 * (L + 342)"),
        ("56^2->55^2", "right = poly_mul([56 ** 2],", "right = poly_mul([55 ** 2],"),
        ("177L+54->177L+55", "F(1568, 177 * L + 54), \"identity (2.2)",
         "F(1568, 177 * L + 55), \"identity (2.2)"),
        ("T_L = P_0(K+1) -> P_0(K)",
         "TL = F(comb(L, K + 1) * 19 ** (L - K - 1), 20 ** L)",
         "TL = F(comb(L, K) * 19 ** (L - K), 20 ** L)"),
        ("Markov A/t -> A/(2t)", "check(tail <= A / t,", "check(tail <= A / (2 * t),"),
        ("D 0.00112 -> 0.00113", "check(D_lo >= F(112, 100000),",
         "check(D_lo >= F(113, 100000),"),
        ("profile_g(2) -> 2/m", "out[2] = F(1, 2 * L + 12)",
         "out[2] = F(2, 2 * L + 12)"),
        ("G3 direction flip", "check(lhs > rhs0, \"G3 mutation",
         "check(lhs < rhs0, \"G3 mutation"),
        ("[T] Toeplitz: != -> ==",
         "check(cov[1][0] != cov[0][19], \"cov is not Toeplitz",
         "check(cov[1][0] == cov[0][19], \"cov is not Toeplitz"),
        ("[J] containment under s >= |c|-t",
         "check(contains(c, abs(c) + t, t), \"contained under s >= |c| + t\")",
         "check(contains(c, abs(c) - t, t), \"contained under s >= |c| + t\")"),
        ("[E2] sawtooth direction",
         "check(nT_val(25 * (q0 + 1)) > nT_val(25 * q0 + 24),",
         "check(nT_val(25 * (q0 + 1)) < nT_val(25 * q0 + 24),"),
        ("[T] M_g PSD -> NSD pivots",
         "check(all(p >= 0 for p in ldl_pivots(M)), \"M_g is positive semidefinite\")",
         "check(all(p <= 0 for p in ldl_pivots(M)), \"M_g is positive semidefinite\")"),
    ]
    for label, old, new in mutations:
        check(src.count(old) >= 1, "mutation target present: " + label)
        path = os.path.join(tmpdir, "mut.py")
        open(path, "w", encoding="utf-8").write(src.replace(old, new))
        run = subprocess.run([sys.executable, path], capture_output=True,
                             text=True, cwd=ROOT, timeout=3600)
        check(run.returncode != 0, "mutation killed: " + label)

print("OK (%d exact checks)" % CHECKS)
