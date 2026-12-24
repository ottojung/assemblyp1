#!/usr/bin/env python3
"""Verifier for subsampled-exact-contest-506.md (#506, exactly epsilon = 1/20).

Repaired after the independent audit (subsampled-exact-contest-506-review.md,
R-SX-1..R-SX-7).  Standard library only; run with `python3 -I`.  Prints a line starting "OK:"
on success and exits 1 on any failure.  `--mutate` replaces six claims by
false variants; the run must then report failures and exit 1.

Sections (see the note, section 7):
  [A] constants in Fraction arithmetic with rigorous brackets on ln 2 and e:
      the subsample thresholds Phi_4 = 38.9 (budget delta/(4k)) and
      Phi_2 = 34.9 (budget delta/(2k)) at t = 3 and their monotonicity in t
      (exact derivative-sign identity, plus a rational grid 3 <= t <= 400);
      the strong-beating threshold 71.6 of TOUR2_B's unchanged cheap phase;
      the slack factors (1 - 1/C)(1 - 10^-6); the subsample slack
      psi/(theta n_2) <= 10^-6 under X5(2) (B > L) and X5(4) (B = L);
      Psi = floor(C/38.9), floor(C/34.9), floor(C/71.6) at C = 3 x 10^14;
      the residual numbers of (R0); the uniform form of Theorem ST
      (floor(theta_B C/34.9) >= psi_max) and the TOUR2'_L chain at
      L = floor(C/71.6) (repairs R-SX-1, R-SX-3).  The slack is checked at six
      sample values of B and of L; the envelopes are decreasing, so B = 3 and
      L = 2 are the worst cases.  The (R0) consequences B > 1.3e20 and
      B L > 7e28 are checked only by the audit checker [G].
  [B] block profile (Lemma BP): the profile M_phi(y, g), phi in Z_h, of a
      read against a circular word of length h >= L, computed from
      ceil(h/L) cyclic convolutions of length N >= 2L (an exact NTT modulo
      998244353), equals the direct count; random and adversarial cases.
  [C] log extraction (Lemma LH): from the profile, the top-K truncation
      with K = ceil(log_57(16 m L h)) and four logarithms rounded to the
      grid 2^-b, b = ceil(log2(64 m L)), is within 1/(8 m L) of ln q_g(y)
      (70-digit Decimal reference), for every read of small instances.
  [D] exact small-case failure probabilities of the subsampled contest
      (Lemma SX): for pairs of circular words (cross-length and
      same-length, L = 2, 3) and m reads (all multisets enumerated,
      Fractions), Pr_T[contest fails] <= e^{1/2} BC^m under both truths,
      for the exact event {Lambda(S,g) <= 1} and for the rounded contest
      of [C] (which is checked to imply that event read-multiset by
      read-multiset); also the two-point ingredient of Lemma LC,
      TV(P^m, Q^m)^2 <= 1 - BC^{2m}, exactly.
  [E] the budget arithmetic of Theorem SX on toy constants: with a toy
      promise constant C', n = ceil(C' N2pt) for the pair's own two-point
      bound N2pt, n_2 = n - floor(n/2), m = floor(theta n_2/psi), the
      inequality m D_B >= ln(4k/delta) + 1/2 holds whenever
      psi <= theta C'/38.9, with the real subsample theta n_2/psi times the
      slack factor (1 - 10^-6) (floating point D_B, margins printed); the
      floor slack itself is checked in [A] under X5(2)/X5(4).
  Mutations (--mutate): Phi_4 = 35 in place of 38.9 [A]; the strong-beating
  threshold 65 in place of 71.6 [A]; convolution length L in place of 2L [B];
  truncation level K - 3 [C]; the bound BC^m without e^{1/2} [D]; the
  toy budget with psi up to C'/30 [E].
"""
import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

MUTATE = "--mutate" in sys.argv[1:]
CHECKS = 0
FAILS = []
AL = "ACGT"


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


# ---------------------------------------------------------------- brackets
def ln2_bracket(terms=60):
    # ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^{2k+1}/(2k+1); remainder
    # after `terms` terms is at most 2 (1/3)^{2 terms + 1} / (1 - 1/9).
    s = Fr(0)
    for k in range(terms):
        s += Fr(1, (2 * k + 1) * 3 ** (2 * k + 1))
    lo = 2 * s
    rem = 2 * Fr(1, 3 ** (2 * terms + 1)) / (1 - Fr(1, 9))
    return lo, lo + rem


def e_bracket(terms=40):
    s = Fr(0)
    f = 1
    for k in range(terms):
        if k > 0:
            f *= k
        s += Fr(1, f)
    # remainder sum_{k>=terms} 1/k! <= 2/terms!
    return s, s + Fr(2, f * terms)


LN2_LO, LN2_HI = ln2_bracket()
E_LO, E_HI = e_bracket()
check(LN2_HI - LN2_LO < Fr(1, 10 ** 50), "ln2 bracket width")
check(Fr(693147180559945, 10 ** 15) < LN2_HI and LN2_LO < Fr(693147180559946, 10 ** 15),
      "ln2 bracket value")
check(E_LO < Fr(2718281828459046, 10 ** 15) and Fr(2718281828459045, 10 ** 15) < E_HI,
      "e bracket value")


def isqrt_lo(x, bits=120):
    """Rigorous lower bound for sqrt(x), x a non-negative Fraction."""
    s = 1 << bits
    v = (x.numerator * s * s) // x.denominator
    return Fr(math.isqrt(v), s)


def isqrt_hi(x, bits=120):
    s = 1 << bits
    v = -((-x.numerator * s * s) // x.denominator)
    r = math.isqrt(v)
    if r * r < v:
        r += 1
    return Fr(r, s)


SQRTE_LO = isqrt_lo(E_LO)

# ---------------------------------------------------------------- [A]
C = Fr(3 * 10 ** 14)
SLACK = (1 - 1 / C) * (1 - Fr(1, 10 ** 6))
PHI4 = Fr(35) if MUTATE else Fr(389, 10)
PHI2 = Fr(349, 10)
SB = Fr(65) if MUTATE else Fr(716, 10)


def need_ratio_hi(t, a, k=16, ln2=None):
    """Upper bound on 4 (t ln2 + ln(a k) + 1/2) / ((t - 2) ln 2), t > 2."""
    # numerator increasing in ln2 terms; ratio = 4 (t + log2(a k) + 1/(2 ln2))/(t - 2)
    # use ln(a k) = log2(a k) ln 2 for a k a power of two.
    lg = Fr(int(math.log2(a * k)))
    assert 2 ** int(lg) == a * k
    return 4 * (t + lg + 1 / (2 * LN2_LO)) / (t - 2)


def sb_ratio_hi(t, k=16):
    """Upper bound on 4 (1.5 eta + 0.5)/((t-2) ln 2), eta = ln(8 e k) + t ln 2."""
    # 1.5 eta + 0.5 = 1.5 (ln 8k + 1 + t ln2) + 0.5 = 1.5 ln2 (log2(8k) + t) + 2
    lg = Fr(int(math.log2(8 * k)))
    return 4 * (Fr(3, 2) * (lg + t) + 2 / LN2_LO) / (t - 2)


r4 = need_ratio_hi(Fr(3), 4)
r2 = need_ratio_hi(Fr(3), 2)
rsb = sb_ratio_hi(Fr(3))
check(r4 <= PHI4 * SLACK, "Phi_4: 4(3 ln2 + ln64 + 1/2)/ln2 <= 38.9 (1-1/C)(1-1e-6)")
check(r4 > Fr(38885, 1000), "Phi_4 value is 38.885...")
check(r2 <= PHI2 * SLACK, "Phi_2 at t = 3")
check(rsb <= SB * SLACK, "strong-beating 71.6 at t = 3")
check(rsb > Fr(7154, 100), "strong-beating value is 71.54...")
# monotone decreasing in t: ratio = 4 (t + a0)/(t - 2) with a0 > 0, derivative
# -4 (2 + a0)/(t - 2)^2 < 0; check a grid as well.
prev4 = prev2 = prevsb = None
for num in range(300, 40001, 7):
    t = Fr(num, 100)
    a4, a2, asb = need_ratio_hi(t, 4), need_ratio_hi(t, 2), sb_ratio_hi(t)
    check(a4 <= PHI4 * SLACK and a2 <= PHI2 * SLACK and asb <= SB * SLACK, "grid t=%s" % t)
    if prev4 is not None:
        check(a4 < prev4 and a2 < prev2 and asb < prevsb, "monotone at t=%s" % t)
    prev4, prev2, prevsb = a4, a2, asb
# lower-bracket version shows the threshold cannot be lowered to 38.88:
check(4 * (3 + 6 + 1 / (2 * LN2_HI)) / 1 > Fr(3888, 100), "38.88 would fail at t=3")

PSI4 = (3 * 10 ** 14 * 10) // 389
PSI2 = (3 * 10 ** 14 * 10) // 349
PSISB = (3 * 10 ** 14 * 10) // 716
check(PSI4 == 7712082262210, "Psi_4 = floor(C/38.9) = %d" % PSI4)
check(PSI2 == 8595988538681, "Psi_2 = floor(C/34.9) = %d" % PSI2)
check(PSISB == 4189944134078, "floor(C/71.6) = %d" % PSISB)

# X5(2): c_B = ln2/(684 v5), v5 = 45472/855.
V5 = Fr(45472, 855)
CB_LO = LN2_LO / (684 * V5)
check(C * CB_LO > Fr(5716, 10 ** 3) * 10 ** 6 * 1000, "C c_B > 5.716e9")
# slack psi/(theta n_2) <= 1e-6, B > L, theta >= 1: psi <= 2 (B/L)(log2 B + 3)
# and n_2 >= (1 - 1/C) C c_B B^4 t/(2L); ratio <= 4 (log2 B + 3)/((1-1/C) C c_B B^3 t),
# decreasing in B >= 3, t >= 3.  Direct psi = h <= B: ratio <= 2/((1-1/C) C c_B B^2 t).
for B in [3, 4, 5, 10, 100, 10 ** 6]:
    lgB = Fr(math.ceil(math.log2(B)) + 1)
    rat = 4 * (lgB + 3) / ((1 - 1 / C) * C * CB_LO * B ** 3 * 3)
    check(rat <= Fr(1, 10 ** 6), "slack B>L FFT at B=%d" % B)
    check(2 / ((1 - 1 / C) * C * CB_LO * B ** 2 * 3) <= Fr(1, 10 ** 6), "slack B>L direct")
# B = L: X5(4) N* >= 1e-8 L (t + ln L); n_2 >= (1-1/C) C 1e-8 L (t + ln L)/2.
for Lb in [2, 3, 4, 10, 1000, 10 ** 9]:
    lnL_lo = Fr(int(math.log2(Lb))) * LN2_LO  # ln L >= floor(log2 L) ln 2
    n2_over_L = (1 - 1 / C) * C * Fr(1, 10 ** 8) * (3 + lnL_lo) / 2
    psiF = math.ceil(math.log2(4 * Lb)) + 1
    check(Fr(psiF) / (n2_over_L * Lb) <= Fr(1, 10 ** 6), "slack B=L FFT at L=%d" % Lb)
    check(Fr(Lb) / (n2_over_L * Lb) <= Fr(1, 10 ** 6), "slack B=L direct at L=%d" % Lb)

# residual (R0): ceil(h/L) ceil(log2 4L) > Psi_4 => h > L (Psi_4/ceil(log2 4L) - 1).
L0 = 55 * 10 ** 7
lg = (4 * L0 - 1).bit_length()  # ceil(log2(4 L0))
check(lg == 32, "ceil(log2(4 x 5.5e8)) = 32")
check(Fr(PSI4, lg) - 1 > Fr(241, 10 ** 2) * 10 ** 9 * 100, "h/L > 2.41e11 at L = 5.5e8")
# for every L >= 5.5e8 with ceil(log2 4L) <= 64 (L <= 2^62): h/L > Psi/64 - 1 > 1.2e11
check(Fr(PSI4, 64) - 1 > Fr(12, 10) * 10 ** 11, "h/L > 1.2e11 for L <= 2^62")
check(PSI4 - 2 == 7712082262208, "TOUR6 range exponent Psi_4 - 2")
check(PSI2 - 2 == 8595988538679, "B = L closed for L <= 2^8595988538679 (FFT variant)")
# the direct variant at B = L: L <= Psi_2; the unchanged cheap phase: L <= floor(C/71.6)
check(PSISB < PSI4 < PSI2, "ordering of the three ranges")
# uniform form of Theorem ST (repair R-SX-1): theta_B = max(1, 34.9 psi_max/C)
for (Bu, Lu) in [(2, 2), (10, 3), (10 ** 6, 10 ** 3), (10 ** 13, 10 ** 9), (10 ** 20, 10 ** 9),
                 (2 ** 70, 2 ** 70), (10 ** 30, 5 * 10 ** 8)]:
    lg4 = (4 * Lu - 1).bit_length()
    psimax = min(Bu, -(-Bu // Lu) * lg4)
    thetaB = max(Fr(1), PHI2 * psimax / C)
    check((thetaB * C / PHI2).__floor__() >= psimax, "uniform ST: floor(theta_B C/34.9) >= psi_max")
    check(thetaB <= 1 + PHI2 * psimax / C, "uniform ST: theta_B <= theta + 34.9 psi_max/C")
# TOUR2'_L (repair R-SX-3): at L = floor(C/71.6), with m' >= (1 - 1e-6) n_2/L and
# Lemma BUD, m' D_B >= SLACK (C/L)(t-2) ln2/4 >= 1.5 eta + 0.5 (ratio rsb at t = 3)
check(SLACK * C / PSISB >= rsb, "TOUR2'_L chain at L = floor(C/71.6)")

# ---------------------------------------------------------------- read laws
def read_counts(g, y):
    """List of match counts M_phi(y, g), phi in Z_h (direct)."""
    h, L = len(g), len(y)
    return [sum(1 for j in range(L) if y[j] == g[(p + j) % h]) for p in range(h)]


def q_scaled(g, y):
    """h 60^L q_g(y) = sum_phi 57^{M_phi} (integer)."""
    return sum(57 ** m for m in read_counts(g, y))


def q_law(g, L):
    h = len(g)
    den = h * 60 ** L
    return {y: Fr(q_scaled(g, y), den) for y in map("".join, itertools.product(AL, repeat=L))}


# ---------------------------------------------------------------- [B] NTT
MOD = 998244353
ROOT = 3


def ntt(a, invert=False):
    n = len(a)
    a = a[:]
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j |= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        w = pow(ROOT, (MOD - 1) // length, MOD)
        if invert:
            w = pow(w, MOD - 2, MOD)
        for i in range(0, n, length):
            wn = 1
            for k in range(length // 2):
                u = a[i + k]
                v = a[i + k + length // 2] * wn % MOD
                a[i + k] = (u + v) % MOD
                a[i + k + length // 2] = (u - v) % MOD
                wn = wn * w % MOD
        length <<= 1
    if invert:
        ninv = pow(n, MOD - 2, MOD)
        a = [x * ninv % MOD for x in a]
    return a


def cyc_conv(u, s):
    n = len(u)
    fu, fs = ntt(u), ntt(s)
    return ntt([x * y % MOD for x, y in zip(fu, fs)], invert=True)


def block_profile(g, y, mutate=False):
    """Lemma BP: M_phi(y,g) for phi in Z_h via ceil(h/L) cyclic convolutions."""
    h, L = len(g), len(y)
    need = L if mutate else 2 * L
    N = 1
    while N < need:
        N <<= 1
    out = [0] * h
    nblocks = -(-h // L)
    for a in AL:
        u = [0] * N
        for i in range(L):
            u[i] = 1 if y[L - 1 - i] == a else 0
        for b in range(nblocks):
            s = [0] * N
            for i in range(2 * L - 1):
                if i < N:
                    s[i] = 1 if g[(b * L + i) % h] == a else 0
            w = cyc_conv(u, s)
            for p in range(L):
                phi = b * L + p
                if phi < h:
                    out[phi] += w[(p + L - 1) % N]
    return out


rng = random.Random(506)
nb = 0
bad_mut = 0
for trial in range(140):
    L = rng.randint(2, 9)
    h = rng.randint(L, 5 * L)
    if trial % 5 == 0:
        g = "A" * (h - 1) + "C"
        y = "A" * L
    elif trial % 5 == 1:
        g = ("AC" * h)[:h]
        y = ("CA" * L)[:L]
    else:
        g = "".join(rng.choice(AL) for _ in range(h))
        y = "".join(rng.choice(AL) for _ in range(L))
    d = read_counts(g, y)
    bp = block_profile(g, y, mutate=MUTATE)
    check(bp == d, "block profile mismatch L=%d h=%d" % (L, h))
    nb += 1

# ---------------------------------------------------------------- [C] log extraction
getcontext().prec = 70
DLN57 = Decimal(57).ln()
DLN60 = Decimal(60).ln()


def grid_round(x, b):
    """Round a Decimal to a multiple of 2^-b (nearest), returned as Fraction."""
    s = 1 << b
    return Fr(int((x * s).to_integral_value()), s)


def ell_hat(g, y, m):
    """Lemma LH: rounded ln q_g(y) from the profile, accuracy 1/(8 m L)."""
    h, L = len(g), len(y)
    M = read_counts(g, y)
    Ms = max(M)
    K = 0
    while 57 ** K < 16 * m * L * h:
        K += 1
    if MUTATE:
        K = max(0, K - 3)
    NK = 0
    for k in range(K + 1):
        r = sum(1 for v in M if v == Ms - k)
        NK += r * 57 ** (K - k)
    b = (64 * m * L - 1).bit_length()  # 2^b >= 64 m L
    terms = [-Decimal(h).ln(), -L * DLN60, (Ms - K) * DLN57, Decimal(NK).ln()]
    return sum(grid_round(x, b) for x in terms)


def dec_ln_frac(x):
    return Decimal(x.numerator).ln() - Decimal(x.denominator).ln()


ncase_c = 0
worst_c = Fr(0)
words_c = [("AC", 2), ("AAC", 2), ("ACC", 2), ("AACC", 2), ("AAAC", 2), ("AAC", 3),
           ("AAAC", 3), ("AACAC", 3), ("ACGT", 3), ("AACGT", 3)]
for g, L in words_c:
    for m in [1, 5, 50]:
        law = q_law(g, L)
        tol = Fr(1, 8 * m * L)
        for y, q in law.items():
            lh = ell_hat(g, y, m)
            err = abs(Decimal(lh.numerator) / Decimal(lh.denominator) - dec_ln_frac(q))
            ratio = Fr(err) / tol
            worst_c = max(worst_c, ratio)
            check(ratio <= 1, "Lemma LH accuracy g=%s y=%s m=%d" % (g, y, m))
            ncase_c += 1

# ---------------------------------------------------------------- [D] exact failure probabilities
def multisets(values, m):
    return itertools.combinations_with_replacement(values, m)


def multinom(counts, m):
    r = math.factorial(m)
    for c in counts:
        r //= math.factorial(c)
    return r


def bc_lo(P, Q):
    return sum(isqrt_lo(P[y] * Q[y]) for y in P)


def bc_hi(P, Q):
    return sum(isqrt_hi(P[y] * Q[y]) for y in P)


def le_e(R):
    """Decide R <= e for a positive Fraction R (rigorously)."""
    if R <= E_LO:
        return True
    if R >= E_HI:
        return False
    raise ValueError("undecided against e")


pairs = [(("AC", "AAC"), 2), (("AAC", "AAAC"), 2), (("AC", "ACC"), 2), (("AAC", "ACC"), 2),
         (("AACC", "AAACC"), 2), (("AAAC", "AACC"), 2),
         (("AAC", "AAAC"), 3), (("AAC", "ACC"), 3), (("AACAC", "AAACAC"), 3)]
nd = 0
worst_d = Fr(0)
worst_tv = Fr(0)
mut_hits = 0
for (S, g), L in pairs:
    P, Q = q_law(S, L), q_law(g, L)
    ys = sorted(P)
    blo, bhi = bc_lo(P, Q), bc_hi(P, Q)
    check(blo <= bhi and bhi < 1, "BC bracket for %s/%s" % (S, g))
    mmax = 5 if L == 2 else 3
    for m in range(1, mmax + 1):
        lS = {y: ell_hat(S, y, m) for y in ys}
        lg_ = {y: ell_hat(g, y, m) for y in ys}
        pf_S = Fr(0)  # Pr_S[Lambda(S,g) <= 1]
        pf_g = Fr(0)  # Pr_g[Lambda(g,S) <= 1]
        pr_S = Fr(0)  # Pr_S[rounded contest: Lambda^(S,g) <= 0]
        pr_g = Fr(0)
        tv = Fr(0)
        for ms in multisets(ys, m):
            cnt = {}
            for y in ms:
                cnt[y] = cnt.get(y, 0) + 1
            w = multinom(cnt.values(), m)
            pS = Fr(1)
            pg = Fr(1)
            for y, c in cnt.items():
                pS *= P[y] ** c
                pg *= Q[y] ** c
            pS *= w
            pg *= w
            tv += abs(pS - pg)
            lam_hat = sum(c * (lS[y] - lg_[y]) for y, c in cnt.items())
            sfail = le_e(pS / pg)   # Lambda(S,g) <= 1
            gfail = le_e(pg / pS)   # Lambda(g,S) <= 1
            if sfail:
                pf_S += pS
            if gfail:
                pf_g += pg
            if lam_hat <= 0:
                pr_S += pS
                check(sfail, "rounded failure implies Lambda<=1 (S side) %s/%s" % (S, g))
            if lam_hat >= 0:
                pr_g += pg
                check(gfail, "rounded failure implies Lambda<=1 (g side) %s/%s" % (S, g))
        tv /= 2
        pref = Fr(1) if MUTATE else SQRTE_LO
        bound = pref * blo ** m
        for val, name in [(pf_S, "exact S"), (pf_g, "exact g"), (pr_S, "rounded S"), (pr_g, "rounded g")]:
            check(val <= bound, "Lemma SX %s %s/%s L=%d m=%d" % (name, S, g, L, m))
            worst_d = max(worst_d, val / (SQRTE_LO * blo ** m))
            nd += 1
        # two-point ingredient: TV(P^m, Q^m)^2 <= 1 - BC^{2m}
        check(tv * tv <= 1 - bhi ** (2 * m), "TV two-point bound %s/%s m=%d" % (S, g, m))
        worst_tv = max(worst_tv, tv * tv / (1 - bhi ** (2 * m)))
        nd += 1

# ---------------------------------------------------------------- [E] toy budget
# For the pair's own two-point bound N2pt = (t-2) ln2/(2 D_B) (Lemma LC holds
# for every admissible n, so n >= C' N* >= C' N2pt), check the arithmetic
# chain of Theorem SX with a toy C' (floating point, margins printed).
ne = 0
min_margin = float("inf")
for (S, g), L in pairs:
    P, Q = q_law(S, L), q_law(g, L)
    DB = -math.log(float(bc_hi(P, Q)))
    for t in [3, 4, 7, 20]:
        k = 16
        delta = 2.0 ** (-t)
        for Cp in [10 ** 4, 10 ** 6, 10 ** 9]:
            N2pt = (t - 2) * math.log(2) / (2 * DB)
            n = math.ceil(Cp * N2pt)
            n2 = n - n // 2
            for theta in [1, 3]:
                psi_max = int(theta * Cp / (30 if MUTATE else 38.9))
                for psi in sorted({1, max(1, psi_max // 2), psi_max}):
                    m_real = min(n2, theta * n2 / psi) * (1 - 1e-6)
                    lhs = m_real * DB
                    rhs = math.log(4 * k / delta) + 0.5
                    margin = lhs / rhs
                    min_margin = min(min_margin, margin)
                    check(lhs >= rhs, "toy budget S=%s t=%d C'=%d psi=%d" % (S, t, Cp, psi))
                    ne += 1

# ---------------------------------------------------------------- report
if FAILS:
    print("FAILED: %d of %d checks" % (len(FAILS), CHECKS))
    keys = ["Phi_4", "strong-beating", "block profile", "Lemma LH", "Lemma SX", "toy budget"]
    for key in keys:
        print("  %-15s %d failures" % (key, sum(1 for f in FAILS if f.startswith(key))))
    for f in FAILS[:6]:
        print("  -", f)
    sys.exit(1)
print("[A] Phi_4 at t=3: %.6f (<= 38.9); Phi_2: %.6f (<= 34.9); strong beating: %.6f (<= 71.6)"
      % (float(r4), float(r2), float(rsb)))
print("[A] Psi_4 = %d, Psi_2 = %d, floor(C/71.6) = %d" % (PSI4, PSI2, PSISB))
print("[B] block profiles checked: %d" % nb)
print("[C] Lemma LH reads checked: %d, worst error/(1/(8mL)) = %.4f" % (ncase_c, float(worst_c)))
print("[D] exact contest bounds checked: %d, worst Pr/(e^{1/2} BC^m) = %.4f, worst TV^2/(1-BC^2m) = %.4f"
      % (nd, float(worst_d), float(worst_tv)))
print("[E] toy budget checks: %d, min margin %.4f" % (ne, min_margin))
print("OK: %d checks passed" % CHECKS)
