#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o7-w-506.md (#506, O7 packet W).

Standard library only; integers and Fractions only in every decision; no
randomness; no shared code with any other 506 verifier.  Rational logarithm
brackets are computed by the atanh series.

  [A] P_d against brute force over all 4^L reads (L = 4,5); the two-run
      window profiles against direct start counting (L = 4..12).
  [B] the exact identity (2.1) for every L = 2..60 and every j < L;
      (2.2) at j = L for L = 2..100; the bound |H_j|/G_j <= L+721 for
      L = 2..300 and L = 10^5 (every j); the final 120/L inequality.
  [C] the second-difference collapse (SD) as an exact integer polynomial
      identity for L = 2..40.
  [D] the j = L ratio against direct summation.
  [E] n_L T_L at L = 10^5 (exact rational, magnitude pinned); the
      logarithm-bracket certificate D(1/25+1/10^5 || 1/20) >= 0.00112 and
      the monotonicity pieces of Lemma 4.1.
  [F] Lemma 4.2 on explicit multinomial instances by exact enumeration.
  [G] mutations: each check passes before the mutation and fails after it,
      including the endpoint certificate 721 -> 720 and the threshold
      L0 73000 -> 72999.
  [B2] the exact endpoint certificate of Lemma 2.2.1 (R-O7W-1).
  [E2] the K_L sawtooth: two-scale monotonicity of n_L T_L (R-O7W-4).
  [H] the Section 2.3 evidence values are the j = L endpoint (R-O7W-3).
  [I] the integer specialization of Lemma QC (R-O7W-5).
  [J] the Theorem P containment step (R-O7W-2).
  [K] the (JATOM) window scope d <= 3 (R-O7W-7).
  [T] Theorem T at L = 4: M_g is PSD but not Toeplitz (R-O7W-6).
"""

from fractions import Fraction as F
from math import comb
import sys

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL (%d checks so far): %s" % (CHECKS - 1, msg))


# ---------------------------------------------------------------- basics
def Pd(d, L, j):
    """Poisson-binomial: d sites at 59/60, L-d sites at 1/20."""
    if j < 0 or j > L:
        return F(0)
    s = F(0)
    for a in range(0, min(d, j) + 1):
        b = j - a
        if 0 <= b <= L - d:
            s += (F(comb(d, a)) * F(59, 60) ** a * F(1, 60) ** (d - a)
                  * F(comb(L - d, b)) * F(1, 20) ** b * F(19, 20) ** (L - d - b))
    return s


def profile_S(L):
    return [F(6 if d == 0 else 0) / (L + 6) if d == 0 else F(L, L + 6) if d == 1 else F(0)
            for d in range(L + 1)]


def profile_g(L):
    out = [F(0)] * (L + 1)
    out[0] = F(13, 2 * L + 12)
    out[1] = F(2 * L - 2, 2 * L + 12)
    out[2] = F(1, 2 * L + 12)
    return out


def start_counts(x, w):
    """Exact start-distance profile of the circular truth x at window w."""
    h, L = len(x), len(w)
    cnt = [0] * (L + 1)
    for i in range(h):
        d = sum(1 for t in range(L) if x[(i + t) % h] != w[t])
        cnt[d] += 1
    return [F(c, h) for c in cnt]


def pS_pg(L, j):
    pS = (6 * Pd(0, L, j) + L * Pd(1, L, j)) / (L + 6)
    pg = (13 * Pd(0, L, j) + (2 * L - 2) * Pd(1, L, j) + Pd(2, L, j)) / (2 * L + 12)
    return pS, pg


def H_of(L, j, second=-38, centre=20):
    return F((L - centre * j) ** 2 - L - 360 * j, L - j)


def G_of(L, j):
    r = F(59 * L + 18, L + 342)
    return 1 + 19 * r * j / (L - j)


def ratio_formula(L, j):
    """(2.1): p_g/p_S - 1 for j < L."""
    return F(3136, 57) * H_of(L, j) / (2 * (L + 342) * (L - 1) * G_of(L, j))


# ------------------------------------------------------- logarithm brackets
LN2_LO = None
LN2_HI = None


def _atanh_ln(x_num, x_den, terms=80):
    """Bracket ln(x_num/x_den) for positive integers, via range reduction."""
    # ln(N) = (bit-1) ln 2 + ln(N/2^(bit-1))
    def ln_int(N):
        b = N.bit_length()
        m = F(N, 1 << (b - 1))          # in [1,2)
        y = (m - 1) / (m + 1)           # in [0, 1/3)
        y2 = y * y
        term = y
        lo = F(0)
        for k in range(terms):
            lo += term / (2 * k + 1)
            term *= y2
        lo *= 2
        # tail: 2 * sum_{k>=terms} y^(2k+1)/(2k+1) <= 2 y^(2 terms+1)/((2 terms+1)(1-y^2))
        tail = 2 * term / ((2 * terms + 1) * (1 - y2))
        hi = lo + tail
        # ln 2 bracket
        l2 = _ln2()
        return lo + (b - 1) * l2[0], hi + (b - 1) * l2[1]
    lo1, hi1 = ln_int(x_num)
    lo2, hi2 = ln_int(x_den)
    return lo1 - hi2, hi1 - lo2


_LN2_CACHE = {}


def _ln2():
    if not _LN2_CACHE:
        # ln 2 = 2 atanh(1/3)
        y = F(1, 3)
        y2 = y * y
        term = y
        lo = F(0)
        terms = 120
        for k in range(terms):
            lo += term / (2 * k + 1)
            term *= y2
        lo *= 2
        tail = 2 * term / ((2 * terms + 1) * (1 - y2))
        _LN2_CACHE["lo"] = lo
        _LN2_CACHE["hi"] = lo + tail
    return _LN2_CACHE["lo"], _LN2_CACHE["hi"]


def ln_frac_lo(p, q):
    return _atanh_ln(p, q)[0]


def ln_frac_hi(p, q):
    return _atanh_ln(p, q)[1]


# ------------------------------------------------------------------ [A]
print("[A] profile and Poisson-binomial checks")
for L in (4, 5):
    w = "A" * L
    for d in range(L + 1):
        v = "A" * (L - d) + "C" * d          # a truth at distance d from w
        law = [F(0)] * (L + 1)
        for word in range(4 ** L):
            y = []
            t = word
            for _ in range(L):
                y.append("ACGT"[t % 4])
                t //= 4
            prob = F(1)
            for i in range(L):
                prob *= F(19, 20) if y[i] == v[i] else F(1, 60)
            k = sum(1 for i in range(L) if y[i] != w[i])
            law[k] += prob
        for j in range(L + 1):
            check(law[j] == Pd(d, L, j), "P_d vs all 4^L reads (%d,%d,%d)" % (L, d, j))
    # profiles against start counting
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    check(start_counts(S, w) == profile_S(L), "profile S L=%d" % L)
    check(start_counts(g, w) == profile_g(L), "profile g L=%d" % L)

for L in range(4, 13):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    w = "A" * L
    mS = [sum(start_counts(S, w)[d] * Pd(d, L, j) for d in range(L + 1)) for j in range(L + 1)]
    check(mS == [pS_pg(L, j)[0] for j in range(L + 1)], "p_S closed form L=%d" % L)
    mg = [sum(start_counts(g, w)[d] * Pd(d, L, j) for d in range(L + 1)) for j in range(L + 1)]
    check(mg == [pS_pg(L, j)[1] for j in range(L + 1)], "p_g closed form L=%d" % L)

# ------------------------------------------------------------------ [B]
print("[B] the exact intensity identity and its uniform bound")
for L in range(2, 61):
    for j in range(L):
        pS, pg = pS_pg(L, j)
        check(pg / pS - 1 == ratio_formula(L, j), "identity (2.1) at (%d,%d)" % (L, j))

for L in list(range(2, 301)) + [465, 1000, 5000, 100000]:
    for j in range(L):
        u = L - j
        numH = (L - 20 * j) ** 2 - L - 360 * j
        lhs = abs(numH) * (L + 342)
        rhs = (L + 721) * (u * (L + 342) + (1121 * L + 342) * j)
        check(lhs <= rhs, "Lemma 2.2.1 at (%d,%d)" % (L, j))

for L in range(2, 2001):
    check(F(3136, 57) * (L + 721) <= F(120, L) * 2 * (L + 342) * (L - 1),
          "120/L final inequality at L=%d" % L)
check(F(3136 * 1, 1) < F(13680), "leading coefficient 3136 < 13680")

# ----------------------------------------------------------------- [B2]
print("[B2] the Lemma 2.2.1 endpoint certificate (R-O7W-1)")


def endpoint_cert(L, c):
    return (L + c) * (1121 * L + 342) - (361 * L + c) * (L + 342)


for L in (0, 1, 2, 3, 10, 342, 343, 1000, 73000, 100000):
    check(endpoint_cert(L, 721) == 760 * L * L + 684400 * L,
          "endpoint certificate 760L^2+684400L at L=%d" % L)
check(760 > 0 and 684400 > 0, "endpoint quadratic has positive coefficients")
# the note's earlier displayed estimate is false for large L
L = 73000
check(F(721 * 1121 * L, L + 342) <= 361 * L + 721,
      "the old endpoint estimate fails at L=73000")

# ------------------------------------------------------------------ [C]
print("[C] the second-difference collapse (SD)")
for L in range(2, 41):
    # 9*20^L*(P_0-2P_1+P_2) == 56^2 (19+z)^(L-2) (1-z)^2 as integer polynomials
    def poly_mul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out
    def binom_poly(n, c):  # (c+z)^n
        return [comb(n, k) * c ** (n - k) for k in range(n + 1)]
    left = [9 * 20 ** L * (Pd(0, L, j) - 2 * Pd(1, L, j) + Pd(2, L, j))
            for j in range(L + 1)]
    # left entries are rationals with denominator 20^L etc; clear them
    right = poly_mul([56 ** 2], poly_mul(binom_poly(L - 2, 19), [1, -2, 1]))
    # compare 9*20^L*(P0-2P1+P2)(j) with the integer coefficient of (56^2..)-scaled
    # (SD) as stated: P0-2P1+P2 = 20^-L (56^2/9)(19+z)^(L-2)(1-z)^2
    for j in range(L + 1):
        check(left[j] == right[j], "(SD) coefficient %d at L=%d" % (j, L))

# ------------------------------------------------------------------ [D]
print("[D] the j = L endpoint")
for L in range(2, 101):
    pS, pg = pS_pg(L, L)
    check(pg / pS - 1 == F(1568, 177 * L + 54), "identity (2.2) at L=%d" % L)

# ------------------------------------------------------------------ [E]
print("[E] n_L T_L and the logarithm certificate")


def nT_at(L):
    B = 2 * L + 12
    nL = 4 * B ** 4 * (B + 3)
    K = L // 25
    TL = F(comb(L, K + 1) * 19 ** (L - K - 1), 20 ** L)
    return B, nL * TL


# exact magnitude sweep (evidence for how far below 10^5 the argument works)
for Ls, k in [(50000, -1), (60000, -6), (67603, -9), (73000, -12), (80000, -15), (100000, -24)]:
    _, val = nT_at(Ls)
    check(F(10) ** k <= val < F(10) ** (k + 1), "n_L T_L bracket at L=%d" % Ls)

B0, nT0 = nT_at(100000)
check(nT0 <= F(1, 10 ** 15), "n_L T_L <= 1e-15 at L=10^5")
check(nT0 <= F(1, 10 ** 20), "n_L T_L <= 1e-20 at L=10^5")
check(nT0 >= F(1, 10 ** 24), "n_L T_L >= 1e-24 at L=10^5")
check(nT0 < F(1, 10 ** 23), "n_L T_L < 1e-23 at L=10^5")

# the threshold used by Theorem P: L_0 = 73000
L0 = 73000
B1, nT1 = nT_at(L0)
check(nT1 <= F(1, 10 ** 11), "n_L T_L <= 1e-11 at L=73000")
check(nT1 >= F(1, 10 ** 12), "n_L T_L >= 1e-12 at L=73000")
check(B1 * B1 * F(105, 100) * nT1 <= F(1, 4), "B_0^2 (105/100) nT_0 <= 1/4")
check(4 * 100000 <= 102 * (2 * L0 + 12), "log derivative of (2L+12)^2 nT_L < 0")
check(F(103, 100) * (1 + F(120, L0)) <= F(105, 100), "(103/100)(1+120/L) <= 105/100")

# D(1/25+1/L0 || 1/20) >= 0.00112
t = F(1, 25) + F(1, L0)
q = F(1, 20)
lo1 = ln_frac_lo((t / q).numerator, (t / q).denominator)
lo2 = ln_frac_lo(((1 - t) / (1 - q)).numerator, ((1 - t) / (1 - q)).denominator)
D_lo = t * lo1 + (1 - t) * lo2
check(D_lo >= F(112, 100000), "D(1/25+1/L0||1/20) >= 0.00112 (got %s)" % float(D_lo))
x = F(112, 100000)
check(1 - x + x * x / 2 == F(9988806272, 10000000000), "alternating-series rational")
check(F(10001, 10000) * (1 - x + x * x / 2) < 1, "monotonicity factor < 1")
check((1 + F(2, 146012)) ** 5 <= F(10001, 10000), "(1+2/B)^5 <= 1.0001")

# ----------------------------------------------------------------- [E2]
print("[E2] the K_L sawtooth: two-scale monotonicity of n_L T_L (R-O7W-4)")


def nT_val(L):
    return nT_at(L)[1]


q0 = L0 // 25
check(L0 == 25 * q0, "L0 is a block start (73000 = 25*2920)")
# the ceiling is the identity and the ratio is exact (R-O7W-4)
for L in (10, 1000, L0):
    B = 2 * L + 12
    check(F((B + 2) ** 4 * (B + 5), B ** 4 * (B + 3))
          == (1 + F(2, B)) ** 4 * (1 + F(2, B + 3)), "exact n ratio at L=%d" % L)
check(nT_val(L0) >= F(1, 10 ** 12) and nT_val(L0) < F(1, 10 ** 11),
      "n_L T_L in [1e-12,1e-11) at L0")
check(nT_val(100000) >= F(1, 10 ** 24) and nT_val(100000) < F(1, 10 ** 23),
      "n_L T_L in [1e-24,1e-23) at 100000")
for Lc in (L0, 100000):
    Bc, vc = nT_at(Lc)
    check(Bc * Bc * F(105, 100) * vc <= F(1, 4),
          "m^2 (105/100) nT <= 1/4 at L=%d" % Lc)
check(F(200012) ** 2 * F(105, 100) * nT_val(100000) <= F(49, 10 ** 12),
      "(2L+12) sqrt(1.05 nT) <= 7e-7 at L=1e5")
# the per-step ratio fails exactly at the K jump:
check(nT_val(25 * (q0 + 1)) > nT_val(25 * q0 + 24),
      "T_L jumps up at a block start (per-step monotonicity is false)")
# within a block: the worst factor is at the block start and decreases in q
for q in (q0, q0 + 1, 2 * q0):
    B = 50 * q + 12
    nratio = (1 + F(2, B)) ** 5
    check(F(25 * q + 25, 24 * q) * F(19, 20) * nratio < 1,
          "within-block ratio bound at q=%d" % q)
    check((1 + F(2, B)) ** 2 * F(25 * q + 25, 24 * q) * F(19, 20) * nratio < 1,
          "within-block ratio bound for (2L+12)^2 nT at q=%d" % q)
# at a block start
B = 50 * q0 + 12
block = (1 + F(2, B)) ** 5 * 25 * F(25, 24) ** 24 * F(19, 20) ** 24 / 20
check(block < 1, "block-start ratio bound")
check((1 + F(2, B)) ** 2 * block < 1, "block-start ratio bound for (2L+12)^2 nT")
check(nT_val(25 * (q0 + 1)) / nT_val(25 * q0) < F(1), "exact block ratio at q0")
check(F(25 * q0 + 25, 24 * q0) > F(25 * (q0 + 1) + 25, 24 * (q0 + 1)),
      "the within-block factor decreases in q")

# ------------------------------------------------------------------ [F]
print("[F] Lemma 4.2 on explicit instances")
for L in (4, 10):
    K = L // 25
    for n in (1, 2, 3):
        # exact law of Z = sum over reads of f(k), f(k)=0 for k<=K,
        # f(k) = (-1)^(k-K-1)/59^(k-K-1) for k>K, on the lattice scaled by
        # a common denominator 59^(L-K-1)
        scale = 59 ** (L - K - 1)
        vals = {}
        for k in range(L + 1):
            if k <= K:
                v = 0
            else:
                jj = k - K - 1
                v = ((-1) ** jj) * 59 ** (L - K - 1 - jj)
            vals[k] = v
        # one-read law
        law = {}
        for k in range(L + 1):
            p = (6 * Pd(0, L, k) + L * Pd(1, L, k)) / (L + 6)
            if p:
                law[vals[k]] = law.get(vals[k], F(0)) + p
        # n-fold convolution
        cur = {0: F(1)}
        for _ in range(n):
            new = {}
            for a, pa in cur.items():
                for b, pb in law.items():
                    new[a + b] = new.get(a + b, F(0)) + pa * pb
            cur = new
        mean_abs = sum(abs(v) * pv for v, pv in cur.items()) / scale
        A = n * sum(F(1, 59 ** j) * (6 * Pd(0, L, K + 1 + j) + L * Pd(1, L, K + 1 + j)) / (L + 6)
                    for j in range(0, L - K))
        check(mean_abs <= A, "E|Z| <= A instance L=%d n=%d" % (L, n))
        for t in (F(1, 100), F(1, 10), F(1, 2), F(1)):
            tail = sum(pv for v, pv in cur.items() if abs(v) >= t * scale)
            check(tail <= A / t, "Markov instance L=%d n=%d t=%s (%s vs %s)"
                  % (L, n, t, float(tail), float(A / t)))
        # Markov step on the counts: Pr[N_j > 0] <= E[N_j], by enumeration
        for k in range(L + 1):
            p = (6 * Pd(0, L, k) + L * Pd(1, L, k)) / (L + 6)
            mu = n * p
            check(1 - (1 - p) ** n <= mu, "Markov step (%d,%d,%d)" % (L, n, k))

# ------------------------------------------------------------------ [H]
print("[H] Section 2.3 evidence values are the j = L endpoint (R-O7W-3)")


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


best = max((ratio_abs(200, j) * 200, j) for j in range(201))
check(best[0] == F(627200, 61788), "L=200 maximum is 627200/61788")
check(best[1] == 0, "L=200 maximum is attained at j=0")
check(F(3136, 114) == F(1568, 57), "the j=0 limit is 3136/114 = 27.508...")

# ------------------------------------------------------------------ [I]
print("[I] Lemma QC integer specialization (R-O7W-5)")
Z2 = {0: F(1, 2), 1: F(1, 2)}
Z2p = {F(1, 2): F(1, 2), F(3, 2): F(1, 2)}
t0 = F(1)
lhsI = abs(sum(m for z, m in Z2.items() if z <= t0)
           - sum(m for z, m in Z2p.items() if z <= t0))
edelta = F(1, 2)                      # the coupling Z' = Z + 1/2
sup_atom = max(Z2.values())
check(lhsI == F(1, 2), "shifted instance lhs = 1/2")
check(edelta * sup_atom == F(1, 4), "E|Z-Z'| sup = 1/4")
check(lhsI > edelta * sup_atom, "the E|Z-Z'| sup form is false")
check(lhsI <= (edelta + 1) * sup_atom, "the repaired (E|Z-Z'|+1) sup form")
# the mechanism: for integer Z, [t,t+3/2] holds at most floor(3/2)+1 = 2 atoms
psi = max(sum(m for z, m in Z2.items() if a <= z <= a + F(3, 2))
          for a in (F(k, 2) for k in range(-2, 6)))
check(psi == 1 and psi == 2 * sup_atom, "Psi(3/2) <= (floor(3/2)+1) sup")

# ------------------------------------------------------------------ [J]
print("[J] the Theorem P containment step (R-O7W-2)")


def contains(c, s, t):
    return c - s <= -t and c + s >= t


c, s, t = F(10), F(19, 2), F(1)
check(s >= abs(c) - t, "hypothesis s >= |c| - t holds")
check(c - s <= t and c + s >= -t, "the interval meets [-t,t]")
check(not contains(c, s, t), "but [-t,t] is not contained")
check(contains(c, abs(c) + t, t), "contained under s >= |c| + t")
check(contains(-c, abs(c) + t, t), "contained under s >= |c| + t, negative centre")
# Markov alone gives no box mass under S: Z_g = t/2, Z_S = -t/2, I = [0,t]
tt = F(1)
zg, zs = tt / 2, -tt / 2
check(F(0) <= zg <= tt and not (F(0) <= zs <= tt), "toy box: g inside, S outside")
check(abs(zg) <= tt and abs(zs) <= tt, "both have |Z| <= t")

# ------------------------------------------------------------------ [K]
print("[K] the (JATOM) window scope d <= 3 at the pair (R-O7W-7)")
for L in (4, 6, 10, 25):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    for x, dmax in ((S, 2), (g, 3)):
        for i in range(len(x)):
            w = "".join(x[(i + t) % len(x)] for t in range(L))
            prof = start_counts(x, w)
            check(all(prof[d] == 0 for d in range(dmax + 1, L + 1)),
                  "profile support d <= %d at L=%d" % (dmax, L))

# ------------------------------------------------------------------ [T]
print("[T] Theorem T at L=4: M_g is PSD but not Toeplitz (R-O7W-6)")


def ldl_pivots(mat):
    a = [row[:] for row in mat]
    piv = []
    for k in range(len(a)):
        p = a[k][k]
        piv.append(p)
        if p == 0:
            continue
        for i in range(k + 1, len(a)):
            f = a[i][k] / p
            for j in range(k, len(a)):
                a[i][j] -= f * a[k][j]
    return piv


Lt = 4
gt = "A" * (Lt + 12) + "C" + "A" * (Lt - 2) + "C"
mt = len(gt)
Kt = Lt // 25
spant = Lt - Kt - 1
wins = ["".join(gt[(i + t) % mt] for t in range(Lt)) for i in range(mt)]
reads = []
for word in range(4 ** Lt):
    Y = []
    w = word
    for _ in range(Lt):
        Y.append("ACGT"[w % 4])
        w //= 4
    reads.append("".join(Y))
prob = {}
for Y in reads:
    p = F(0)
    for w in wins:
        k = sum(1 for i in range(Lt) if Y[i] != w[i])
        p += F(57 ** (Lt - k), 60 ** Lt)
    prob[Y] = p / mt
check(sum(prob.values()) == 1, "read law normalises at L=4")


def zval(Y, w):
    """59^span times Z: integer-scaled odd atom weights."""
    k = sum(1 for i in range(Lt) if Y[i] != w[i])
    if k <= Kt:
        return 0
    j = k - Kt - 1
    return ((-1) ** j) * 59 ** (spant - j)


Zt = [[zval(Y, w) for Y in reads] for w in wins]
Ez = [sum(prob[Y] * Zt[i][r] for r, Y in enumerate(reads)) for i in range(mt)]
Ez2 = [[sum(prob[Y] * Zt[i][r] * Zt[j][r] for r, Y in enumerate(reads))
        for j in range(mt)] for i in range(mt)]
cov = [[Ez2[i][j] - Ez[i] * Ez[j] for j in range(mt)] for i in range(mt)]
check(len(set(Ez)) > 1, "the per-window means are not constant")
check(cov[1][0] != cov[0][19], "cov is not Toeplitz: c_{-1} differs")
check(cov[1][0] == F(20411101865638313412719, 2073600000000),
      "exact scaled cov at (1,0)")
check(cov[0][19] == F(-89928334299920398824757, 10368000000000),
      "exact scaled cov at (0,19)")
eta = F(59, 56) ** Lt / 59 ** (Kt + 1)
fac = eta ** 2 / 59 ** (2 * spant)     # scaled -> F units, common positive factor
check(fac * cov[1][0] != fac * cov[0][19], "Cov(F) is not Toeplitz either")
check(all(p >= 0 for p in ldl_pivots(cov)), "C is positive semidefinite")
reps = {}
for i, w in enumerate(wins):
    reps.setdefault(w, i)
idx = sorted(reps.values())
M = [[cov[i][j] for j in idx] for i in idx]
check(all(M[a][b] == cov[idx[a]][idx[b]]
          for a in range(len(idx)) for b in range(len(idx))),
      "M_g is a principal submatrix of C")
check(all(p >= 0 for p in ldl_pivots(M)), "M_g is positive semidefinite")

# ------------------------------------------------------------------ [G]
print("[G] mutations")
# (G1) the coefficient -38 in H_j is real
L, j = 2, 1
pS, pg = pS_pg(L, j)
check(pg / pS - 1 == ratio_formula(L, j), "G1 base")
Hm = F(L - 1 - j) - 19 * j + F(361 * j * (j - 1), L - j)
mut = F(3136, 57) * Hm / (2 * (L + 342) * (L - 1) * G_of(L, j))
check(mut != pg / pS - 1, "G1 mutation of -38 survived at (2,1)")
# (G2) the centre 20 is real
mut2 = F(3136, 57) * F((L - 19 * j) ** 2 - L - 360 * j, L - j) / (2 * (L + 342) * (L - 1) * G_of(L, j))
check(mut2 != pg / pS - 1, "G2 mutation 20->19 survived at (2,1)")
# (G3) 721 is real: at L=100, j=99 the bound without 721 fails
L, j = 100, 99
u = L - j
numH = (L - 20 * j) ** 2 - L - 360 * j
lhs = abs(numH) * (L + 342)
rhs0 = (L + 0) * (u * (L + 342) + (1121 * L + 342) * j)
check(lhs > rhs0, "G3 mutation 721->0 survived at (100,99)")
# (G4) (SD) with 55^2 instead of 56^2 fails at L=2
L = 2
right55 = 55 ** 2 * 1
left = 9 * 20 ** L * (Pd(0, L, 0) - 2 * Pd(1, L, 0) + Pd(2, L, 0))
check(left == F(56 ** 2), "G4 base")
check(left != F(right55, 9), "G4 mutation 56^2->55^2 survived")
# (G5) T_L = P_0(K+1) is the right entrance atom: P_S(K+1) <= T_L holds
#      at L=1000, but not with T_L replaced by P_0(K)
L = 1000
K = L // 25
TL = Pd(0, L, K + 1)
PSK1 = (6 * Pd(0, L, K + 1) + L * Pd(1, L, K + 1)) / (L + 6)
check(PSK1 <= TL, "G5 base P_S(K+1) <= P_0(K+1)")
check(PSK1 > Pd(0, L, K), "G5 mutation K+1 -> K survived at L=1000")
# (G6) the box arithmetic is sensitive to the constant 1.05e-15
m = 2 * 100000 + 12
check(F(m * m) * F(105, 100) * F(1, 10 ** 15) <= F(49, 1000000), "box arithmetic base")
check(F(m * m) * F(1, 10 ** 14) > F(49, 1000000), "G6 mutation 1.05e-15 -> 1e-14 survived")
# (G7) the alternating-sum identity of LLT-3 is sensitive to the base 1/59
L = 10
d = 2
s59 = sum(Pd(d, L, k) * F(-1, 59) ** k for k in range(L + 1))
s58 = sum(Pd(d, L, k) * F(-1, 58) ** k for k in range(L + 1))
check(s59 == 0, "G7 base alternating sum")
check(s58 != 0, "G7 mutation 59->58 survived")
# (G8) the 721 of the endpoint certificate is real: with 720 the exact
#      quadratic identity fails (the bound |H|/G <= L+721 itself is loose)
for L in (1, 2, 10):
    check(endpoint_cert(L, 721) == 760 * L * L + 684400 * L, "G8 base at L=%d" % L)
    check(endpoint_cert(L, 720) != 760 * L * L + 684400 * L,
          "G8 mutation 721->720 survived at L=%d" % L)
# (G9) L0 = 73000 is pinned as a block start and by the exact bracket:
#      nT(73000) >= 4e-12 but nT(72999) < 4e-12
check(L0 % 25 == 0, "G9 base L0 is a block start")
check(nT_val(L0) >= F(4, 10 ** 12), "G9 base nT(73000) >= 4e-12")
check(nT_val(L0 - 1) < F(4, 10 ** 12), "G9 mutation L0->72999 survived")

print("OK (%d exact checks)" % CHECKS)
