#!/usr/bin/env python3
"""Independent finite verifier for the audit of r2-low-distance-final-506.md.

Standard library only. Exact integer/Fraction arithmetic for every check;
no Monte Carlo and no floating-point assertion. It imports neither the
audited verifier nor any shipped verifier.

The audited note and its verifier live on
origin/research/506-s49-r2low3-20261211 at e5a018c8; this script checks
only the finite constants and endpoint inequalities quoted in the audit
r2-low-distance-final-audit-506.md.

Run: python3 docs/research/verify_506_r2_low_distance_final_audit.py
"""
import math
from fractions import Fraction as F

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


def ceil_div(a, b):
    return -(-a // b)


def ceil_log2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


# --------------------------------------------------------------------------
# A. Holder / Bhattacharyya direction (the audit's own display, decided).
#
# BC_s(fine) = sum_i p_i^{1-s} q_i^s, BC_s(coarse) = sum_g P_g^{1-s} Q_g^s
# with P_g = sum_{i in g} p_i.  Per-group Holder says BC_s(fine) <=
# BC_s(coarse).  Exact instances:
#   s = 1/2: p = a^2/sum a^2, q = b^2/sum b^2, per group Cauchy-Schwarz
#            (sum a_i b_i)^2 <= (sum a_i^2)(sum b_i^2);
#   s = 1/3: p = a^3/sum a^3, q = b^3/sum b^3, per group
#            (sum a_i^2 b_i)^3 <= (sum a_i^3)^2 (sum b_i^3);
#   s = 2/3: the same with a and b exchanged.
# In each case termwise per-group bounds sum to BC_fine <= BC_coarse.
# --------------------------------------------------------------------------
AB = [([3, 4, 0, 5], [1, 2, 6, 2]),
      ([1, 1, 1, 1], [4, 0, 2, 3]),
      ([7, 2, 9, 1], [1, 8, 2, 4]),
      ([5, 5, 0, 0, 5], [2, 1, 7, 9, 3])]
GROUPS = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0,), (1,), (2,), (3,)]]
for a, b in AB:
    n = len(a)
    groups = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(i,) for i in range(n)]]
    for gs in groups:
        for g in gs:
            g = [i for i in g if i < n]
            if not g:
                continue
            s2 = sum(a[i] * b[i] for i in g)
            sa = sum(a[i] ** 2 for i in g)
            sb = sum(b[i] ** 2 for i in g)
            check(s2 * s2 <= sa * sb, f"Cauchy-Schwarz s=1/2 group {g}")
            s3 = sum(a[i] ** 2 * b[i] for i in g)
            ca = sum(a[i] ** 3 for i in g)
            cb = sum(b[i] ** 3 for i in g)
            check(s3 ** 3 <= ca * ca * cb, f"Holder s=1/3 group {g}")
            t3 = sum(a[i] * b[i] ** 2 for i in g)
            check(t3 ** 3 <= ca * cb * cb, f"Holder s=2/3 group {g}")

# The decisive counterexample: P=(1,0), Q=(0,1), s=1/2.
# fine BC = 0, constant coarse-graining BC = 1.
bc_fine = F(0)
bc_coarse = F(1)
check(bc_fine <= bc_coarse, "example: BC_fine <= BC_coarse")
check(not (bc_fine >= bc_coarse), "example contradicts the audit's displayed >=")
# A coarse-graining can only increase BC: the coarse value on the example
# is the larger one.
check(bc_coarse >= bc_fine, "coarse-graining increases BC on the example")

# --------------------------------------------------------------------------
# B. F_L lag separation (Lemma 4.3), with the correct frequency condition.
# For m = 1 lengths are equal, so frequency equality is count_S == count_T;
# for m >= 2 it is count_T == m * count_S.
# --------------------------------------------------------------------------
def FL(L):
    return "A" * (L - 1) + "C" + "GT" + "A" * (L - 3) + "C"


def block_word(L, aa, bb):
    return "".join("C" + "GT" + "A" * aa[i] + "C" + "A" * bb[i]
                   for i in range(len(aa)))


def lagcount(w, u, v, d):
    n = len(w)
    return sum(1 for i in range(n) if w[i] == u and w[(i + d) % n] == v)


def claimed_pair(L, a, b):
    if a <= L - 2:
        return a + 1, ("T", "C")
    return b + 2, ("C", "G")


for L in list(range(6, 41)) + [50, 400]:
    S = FL(L)
    for a in range(1, 2 * L - 4):
        if a == L - 3:
            continue
        b = 2 * L - 4 - a
        T = block_word(L, [a], [b])
        d, (u, v) = claimed_pair(L, a, b)
        check(1 <= d < L, f"claimed lag in range L={L} a={a}")
        check(lagcount(S, u, v, d) != lagcount(T, u, v, d),
              f"m=1 separation L={L} a={a} pair={(u, v)} d={d}")

# Structural counts of F_L used in the proof, for L >= 6.
for L in (6, 7, 27, 400):
    S = FL(L)
    check(lagcount(S, "C", "G", 1) == 1, f"F_L (C,G) at 1, L={L}")
    check(all(lagcount(S, "C", "G", d) == 0 for d in range(2, L)),
          f"F_L (C,G) elsewhere, L={L}")
    check(lagcount(S, "T", "C", L - 2) == 1, f"F_L (T,C) at L-2, L={L}")
    check(all(lagcount(S, "T", "C", d) == 0 for d in range(1, L) if d != L - 2),
          f"F_L (T,C) elsewhere, L={L}")
    check(all(lagcount(S, "C", "C", d) == 0 for d in range(1, L)),
          f"F_L (C,C) vanishes, L={L}")

# Sampled m = 2 blocks (sum(a_i+b_i) = 2Lm - 4m), brute over the three pairs.
M2CASES = [(27, [23, 25], [26, 26]), (27, [24, 24], [25, 27]),
           (27, [2, 2], [46, 50]), (50, [46, 48], [49, 49]),
           (50, [47, 47], [48, 50]), (50, [2, 2], [92, 96])]
for L, aa, bb in M2CASES:
    check(sum(aa) + sum(bb) == 2 * L * 2 - 8, f"m=2 block sum L={L}")
    S, T = FL(L), block_word(L, aa, bb)
    check(len(T) == 2 * L * 2, f"m=2 length L={L}")
    found = any(lagcount(S, u, v, d) * 2 != lagcount(T, u, v, d)
                for (u, v) in [("C", "G"), ("T", "C"), ("C", "C")]
                for d in range(1, L))
    check(found, f"m=2 separation L={L} aa={aa} bb={bb}")

# The audited verifier's m = 1 condition is `cs != ct or 2*cs != ct`, which
# accepts cs == ct == 1 although there is no frequency difference then.
cs = ct = 1
check((cs != ct) or (2 * cs != ct), "weak m=1 condition accepts cs=ct=1")
check(not (cs != ct), "but cs=ct=1 is not a separation")

# --------------------------------------------------------------------------
# C. Sharp duplicate tail (Theorem 3.2) and the threshold displays.
# --------------------------------------------------------------------------
def Kguard(L):
    return L * (1 << ceil_div(L, 25)) + L


def mq2_within(L, bits):
    k = ceil_div(23 * L, 100)
    m = 60 * L * Kguard(L)
    s = sum(math.comb(L, j) * 29 ** j * 271 ** (L - j)
            for j in range(k + 1, L + 1))
    return s * m * (1 << bits) <= 300 ** L


for L in range(410, 600):
    check(mq2_within(L, 9), f"exact m q2 <= 2^-9 at L={L}")
check(not mq2_within(403, 10), "exact m q2 > 2^-10 at 403")
check(not mq2_within(404, 10), "exact m q2 > 2^-10 at 404")
check(mq2_within(400, 10), "exact m q2 <= 2^-10 at 400")
check(mq2_within(405, 10), "exact m q2 <= 2^-10 at 405")

# Analytic ingredients of the proof.
check(69 ** 4 >= 32 * 29 ** 4, "log2(69/29) >= 5/4")
check(271 ** 25 <= 64 * 231 ** 25, "log2(231/271) >= -6/25")
D0 = F(23, 100) * F(5, 4) - F(77, 100) * F(6, 25)
check(D0 == F(1027, 10000) and D0 >= F(1, 10), "D0 >= 1/10")
check(10 * 6233 ** 2 >= 28 * 2233 ** 2, "slope >= 1/2 nat")
check(F(6233, 4000) <= 2, "geometric-tail factor <= 2")
check(-F(3, 50) * 600 + F(3, 2) * 10 + F(65, 7) <= -9, "analytic endpoint L=600")
check(F(3, 50) > F(3, 2) * F(3, 1200), "analytic increment at 600")
check(2 * 3 * F(437, 2500) > 1, "2 pi alpha(1-alpha) > 1")
check(600 <= 2 ** 10, "log2 600 <= 10")
# alpha' = (k+1)/L lies in (23/100, 24/100) and k' < L for L >= 410.
for L in (410, 599, 600, 10 ** 6):
    kp = ceil_div(23 * L, 100) + 1
    check(F(kp, L) >= F(23, 100) + F(1, L), f"alpha' >= alpha0+1/L at {L}")
    check(F(kp, L) <= F(23, 100) + F(2, L), f"alpha' <= alpha0+2/L at {L}")
    check(F(kp, L) < F(24, 100), f"alpha' < 24/100 at {L}")
    check(kp < L, f"k' < L at {L}")
# Tier-threshold displays.
for L, holds in ((572, False), (573, True)):
    check((L ** 10000 * 2 ** 90000 <= 2 ** (317 * L)) == holds,
          f"tier-B duplicate line at L={L}")


def gap_eps(L):
    return ((6 * L * L) ** 20 * 2 ** 29) ** 200 <= 2 ** (209 * L)


check(not gap_eps(409), "tier-B gap endpoint fails at 409")
check(gap_eps(410), "tier-B gap endpoint holds at 410")

# --------------------------------------------------------------------------
# D. Tier B at L0 = 410 (Theorem 3.4).
# --------------------------------------------------------------------------
def budget(c, a, const, L0, thr):
    cl = ceil_log2(L0)
    check(c * L0 - a * cl - const >= thr, f"budget endpoint L0={L0} thr={thr}")
    check(c > F(3 * a, 2 * L0), f"budget increment L0={L0} thr={thr}")


budget(F(14319, 100000), 2, F(13871, 1000), 410, 1)
budget(F(10319, 100000), 1, F(5871, 1000), 410, 11)
budget(F(23, 125), 2, F(33, 5), 410, 11)
budget(F(23, 125), 3, F(58, 5), 410, 10)
budget(F(14319, 100000), 1, F(7871, 1000), 410, 1)

theta = F(101, 1000)
g0 = F(29, 100)
check((g0 - 2 * theta) * 410 - 1 == F(877, 25), "tier-B uniqueness = 877/25")
check(2 * theta * 410 + 1 < g0 * 410 - 1, "tier-B uniqueness increment")
check(theta ** 2 * 410 + theta >= 2, "tier-B delta-sequence")
check(400000 * 410 >= 900 * 200 ** 2, "tier-B 3tau margin")
check(((300 * 410 ** 2) ** 5 * 64) ** 10 <= 2 ** 6314, "tier-B range endpoint")
check(((F(9 * 410 ** 2) / theta * 1000) ** 5 * 64) ** 10 <= 2 ** 5494,
      "tier-B TV endpoint")
check(F(3, 410) < F(209, 4000), "tier-B eps increment")
check(F(6, 1000) + F(1, 512) < F(1, 48), "DEC total with 2^-9 duplicate")
check(F(6, 1000) + F(1, 512) + F(3, 256) < F(1, 24), "per-block complete < 1/24")

# The two pre-seed endpoints: the first audited integer form is exact; the
# second displayed form is true but strictly weaker than the endpoint.
check(800 ** 40 * 2 ** 273 <= 3 ** 40 * 2 ** 1024,
      "pre-seed endpoint, exact form (2*400/3)^40 2^273 <= 2^1024")
check(400 ** 10 <= 243 * 2 ** 371,
      "misassignment endpoint, exact form 400^10 <= 3^5 2^371")
check((20 * 400 ** 2) ** 5 * 2 ** 8 <= 2 ** 409,
      "the note's displayed misassignment form is true")
check(F(2 ** 401, 20 ** 5) > 243 * 2 ** 371,
      "... but it is strictly weaker than the endpoint")

# Branch constants.
check(2 * 10 ** 8 * F(4, 3) * 52500 == 14000000000000, "c_q tiers B/C")
check(2 * 30000 * F(4, 3) * 52500 == 4200000000, "c_q tier A")
check(F(10 ** 13, 52500) / 10 ** 8 == F(40, 21), "C0 c_B / 10^8 = 40/21")
check(400000 ** 4 * 202 ** 3 <= 6 ** 4 * 150 ** 3 * (10 ** 8) ** 3,
      "m' chain tiers B/C")
check(F(4, 3) * 3 >= 4, "u+1 <= 4u/3 at u=3")

# --------------------------------------------------------------------------
# E. (LOW-D) constants and quantisation.
# --------------------------------------------------------------------------
lam = F(14, 15)
check(lam ** 2 / 4 >= F(1, 5), "k=1 constant >= 1/5")
check(lam ** 4 / 4 == F(9604, 50625) and lam ** 4 / 4 >= F(3, 16),
      "k=2 constant >= 3/16")
check(lam ** 6 / 4 >= F(1, 7), "k=3 constant >= 1/7")
for N in (1, 2, 3, 10, 399, 400, 10 ** 6):
    check(F(N + N * N, 8) <= F(N * N, 4), f"A <= N^2/4 at N={N}")

# Unequal lengths: a nonzero frequency difference is |cS hT - cT hS|/(hS hT),
# the numerator is a multiple of gcd, hence the difference is >= 1/lcm.
for (hS, hT, cS, cT) in [(6, 4, 1, 2), (6, 4, 1, 1), (12, 18, 5, 7),
                        (400, 600, 3, 5), (400, 401, 1, 1)]:
    num = abs(cS * hT - cT * hS)
    if num:
        g = math.gcd(hS, hT)
        check(num % g == 0, f"numerator multiple of gcd {hS},{hT}")
        check(F(num, hS * hT) >= F(1, hS * hT // g),
              f"frequency gap >= 1/lcm {hS},{hT}")
# Block alternatives: |m cF - cT| / (2 L m) >= 1/h_T when nonzero.
for (cF, cT, L, m) in [(1, 0, 400, 2), (1, 3, 400, 2), (0, 1, 400, 5)]:
    num = abs(m * cF - cT)
    if num:
        check(F(num, 2 * L * m) >= F(1, 2 * L * m), f"block quantisation {L},{m}")

# --------------------------------------------------------------------------
# F. F_L and the P3 decoder scale.
# --------------------------------------------------------------------------
for L in (6, 27, 50, 400):
    S = FL(L)
    check(len(S) == 2 * L, f"|F_L| = 2L at L={L}")
    check(sum(1 for c in S if c != "A") == 4, f"F_L has 4 non-A positions L={L}")
    check(all(S != S[k:] + S[:k] for k in range(1, 2 * L)), f"F_L primitive L={L}")
    check(F((2 * L) ** 4, L) == 16 * L ** 3, f"h^4/L = 16 L^3 at L={L}")

# --------------------------------------------------------------------------
# G. (C1) arithmetic.
# --------------------------------------------------------------------------
b400 = ceil_log2(400)
a400 = math.isqrt(33 * 400 * b400)
if a400 * a400 < 33 * 400 * b400:
    a400 += 1
check(b400 == 9 and a400 == 345, "a(400) = 345")
check(344 ** 2 < 33 * 400 * 9 <= 345 ** 2, "a(400) bracket")
check(24 * a400 > 400, "(C1) empty at L=400")
L0 = 2 ** 40
a0 = math.isqrt(33 * L0 * 40)
if a0 * a0 < 33 * L0 * 40:
    a0 += 1
check(24 * a0 < L0, "24a < L at 2^40")
check(F(6 * L0, 5) <= L0 * L0, "6L/5 <= L^2 at 2^40")

# --------------------------------------------------------------------------
# H. Per-position mismatch probabilities (source facts q1/q2 shapes).
# --------------------------------------------------------------------------
ps = 2 * F(1, 20) * F(19, 20) + F(1, 20) ** 2 * F(2, 3)
check(ps == F(29, 300), "same-window mismatch p_s = 29/300 (single binomial)")
pd = 1 - (2 * F(19, 20) * F(1, 20) * F(1, 3) + F(1, 20) ** 2 * F(2, 9))
check(pd == F(871, 900), "different-window mismatch p_d = 871/900")

# --------------------------------------------------------------------------
# I. Display constants that are true but not sharp.
# --------------------------------------------------------------------------
check(2 ** 126 <= 3 ** 100, "log2 3 >= 1.26")
check(3 <= 2 ** 2, "log2 3 <= 2")
check(F(6, 1) + F(8, 5) - F(126, 100) <= F(634, 100),
      "6 + 8/5 - log2 3 <= 6.34 (true via log2 3 >= 1.26)")
check(F(6, 1) + F(8, 5) - F(1585, 1000) < F(634, 100),
      "the true constant is below 6.34")
check(3 ** 1000 < 2 ** 1585, "log2 3 < 1.585")
check(F(624, 100) <= F(273, 40) + 1 - F(1585, 1000) <= F(625, 100),
      "6.24 <= 273/40 + 1 - log2 3 <= 6.25 (the note's 6.24 is a rounding)")

print(f"r2-low-distance-final audit checks passed ({CHECKS} exact checks)")
