#!/usr/bin/env python3
"""Independent finite verifier for docs/research/r2-gamma-band-audit-506.md.

Standard library only; exact integer/Fraction arithmetic.  This script is an
independent re-implementation: it imports neither the audited verifier
(verify_506_r2_gamma_band.py) nor any shipped verifier.  It re-derives the
finite instances and the rational endpoint inequalities of the audited note
r2-gamma-band-506.md, and it records the two places where the audited
argument needs a stated repair (majority cluster size / second-pass event,
and the finite-u factor in the Bcap ratio).

Universal statements for L >= 400 remain the analytic arguments in the
notes; what is checked here are the exact constants, exact tails at L = 400,
and the monotonicity endpoints.
"""
from fractions import Fraction
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")


# ------------------------------------------------------------------ basics
# e in [27/10, 28/10] by the exponential series with geometric tail.
FACT = [1]
for i in range(1, 9):
    FACT.append(FACT[-1] * i)
s5 = sum(Fraction(1, FACT[k]) for k in range(6))
e_lo, e_hi = Fraction(27, 10), Fraction(28, 10)
check(s5 > e_lo, "e > 27/10 by partial series")
check(s5 + Fraction(1, FACT[6]) * Fraction(7, 6) < e_hi, "e < 28/10 by geometric tail")
# ln 2 in [2/3, 7/10].
check(2 ** 10 * 10 ** 7 <= 27 ** 7, "ln2 <= 7/10 via e >= 27/10")
check(8 * 100 >= 28 ** 2, "ln2 >= 2/3 via e <= 28/10")
LN2_LO, LN2_HI = Fraction(2, 3), Fraction(7, 10)

# Exact per-position mismatch laws (Fact 3.3).
p0 = Fraction(29, 300)          # same clean letter
pd = Fraction(871, 900)         # different clean letters
check(Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2 == 1 - p0, "same-window mismatch 29/300")
check(1 - (2 * Fraction(19, 20) * Fraction(1, 60) + 2 * Fraction(1, 60) ** 2) == pd,
      "different-window mismatch 871/900")

V = Fraction(3307, 3136)


def K_of(L):
    """Least k with k^2 * 3136^L >= L^2 * 3307^L (integer binary search)."""
    target = L * L * 3307 ** L
    lo, hi = L, L
    while hi * hi * 3136 ** L < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * 3136 ** L >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def Kguard(L):
    return L * 2 ** (-(-L // 25)) + L


K400 = K_of(400)
KH400 = Kguard(400)
check(K400 == 16356417, "K(400) = 16356417")
check(KH400 == 26214800, "Kguard(400) = 26214800")
check(K400 <= KH400, "K <= Kguard at L = 400")
# K <= Kguard ingredients: sqrt(V) <= 1027/1000 and 1027/1000 ^25 <= 2.
check(Fraction(1027, 1000) ** 2 >= V, "(1027/1000)^2 >= V")
check(Fraction(1027, 1000) ** 25 <= 2, "(1027/1000)^25 <= 2")
# ln Kguard <= 189L/4000 needs the +ln2 term; at L = 400 it is exactly tight:
# 7/400 + (7/10)(1/25) + (7/10)/400 = 189/4000.
check(Fraction(7, 400) + Fraction(7, 10) * (Fraction(1, 25) + Fraction(1, 400))
      == Fraction(189, 4000), "lnKguard/L coefficient 189/4000")
check(Fraction(189, 4000) * 400 - (Fraction(7, 400) * 400
      + Fraction(7, 10) * (Fraction(400, 25) + 1)) == 0,
      "lnKguard endpoint margin is exactly zero at L = 400")

# ------------------------------------------------- capture law and q1 tail
# r = 1/13 Chernoff factors for the two-binomial sum.
Ms = 1 - p0 + p0 * Fraction(1, 13)
Md = 1 - pd + pd * Fraction(1, 13)
check(Ms == Fraction(296, 325), "Ms(1/13) = 296/325")
check(Md == Fraction(104, 975), "Md(1/13) = 104/975")
check(Md < Ms, "capture bound decreases with the clean distance d")
check(2 * 296 ** 8 <= 325 ** 8, "Ms <= 2^(-1/8)")
check(2 ** 16 * 104 ** 5 <= 975 ** 5, "Md <= 2^(-16/5)")
check(13 ** 4 <= 2 ** 15, "13 <= 2^(15/4)")
check(-(Fraction(13, 20) * Fraction(1, 8) + Fraction(7, 20) * Fraction(16, 5))
      + Fraction(15, 16) == Fraction(-211, 800), "q1 net bits -211/800 per L")
check(-Fraction(1, 8) + Fraction(16, 5) + Fraction(15, 4) == Fraction(273, 40)
      and Fraction(273, 40) <= 7, "q1 constant bits <= 7")


_PMF = {}
_PREF = {}


def binpmf(n, p):
    key = (n, p)
    if key not in _PMF:
        _PMF[key] = [Fraction(comb(n, i)) * p ** i * (1 - p) ** (n - i)
                     for i in range(n + 1)]
    return _PMF[key]


def prefix(n, p):
    key = (n, p)
    if key not in _PREF:
        t, out = Fraction(0), []
        for x in binpmf(n, p):
            t += x
            out.append(t)
        _PREF[key] = out
    return _PREF[key]


def capture_cdf(L, d, k):
    """P(Bin(d,pd) + Bin(L-d,p0) <= k), exact."""
    A, pref = binpmf(d, pd), prefix(L - d, p0)
    tot = Fraction(0)
    for i in range(max(0, k - (L - d)), min(d, k) + 1):
        tot += A[i] * pref[k - i]
    return tot


def binom_cdf(n, p, k):
    return prefix(n, p)[k]


L0, d0, k0 = 400, 139, 100
q1_100 = capture_cdf(L0, d0, k0)
q1_98 = capture_cdf(L0, d0, 98)
q1_90 = capture_cdf(L0, d0, 90)
check(q1_100 * q1_100 <= Fraction(1, 2 ** 197), "exact q1(100) below the Chernoff bits bound at L=400")
check(K400 * q1_100 <= Fraction(1, 24000), "h q1 <= 1/24000 at k=100")
check(K400 * q1_98 <= Fraction(10, 28) ** 68, "strong form h q1 <= e^{-68} holds at k=98 (e <= 28/10)")
check(K400 * q1_100 > Fraction(10, 27) ** 68, "strong form fails at k=100 (e >= 27/10)")
check(K400 * q1_90 <= Fraction(1, 24000), "h q1 <= 1/24000 at k=90")

# The single-binomial average law used by the residual note and its audit.
p_avg_139 = Fraction((L0 - d0) * 29, 300 * L0) + Fraction(d0 * 871, 900 * L0)
p_avg_140 = Fraction((L0 - 140) * 29, 300 * L0) + Fraction(140 * 871, 900 * L0)
check(p_avg_140 == Fraction(1807, 4500) and f"{float(p_avg_140):.5f}" == "0.40156",
      "p_avg = 0.40156 at d = gamma L = 140 (exactly 1807/4500)")
q1_single_139 = binom_cdf(L0, p_avg_139, 100)
q1_single_140 = binom_cdf(L0, p_avg_140, 100)
check(q1_100 < q1_single_139, "two-binomial q1 is smaller than the single-binomial q1 at the same d")


def strong_max_k(cdf):
    best = None
    for k in range(0, 200):
        if K400 * cdf(k) <= Fraction(10, 28) ** 68:
            best = k
    return best


def two_binom(k):
    return capture_cdf(L0, d0, k)


def single_binom(k):
    return binom_cdf(L0, p_avg_140, k)


check(strong_max_k(single_binom) <= 45, "single-binomial strong-form scan stops at k <= 45")
check(strong_max_k(two_binom) == 98, "two-binomial strong form holds through k = 98")

# ------------------------------------------------------------------- q2 tail
M3 = 1 - p0 + 3 * p0
check(M3 == Fraction(179, 150), "M3 = 179/150 at r = 3")
check(179 ** 200 * 2 ** 28 <= 3 ** 50 * 150 ** 200, "q2 <= 2^(-7L/50) integer form at L=200")
q2_100 = sum(binpmf(L0, p0)[101:])
m_cap = KH400 * 60 * L0
check(m_cap * q2_100 <= Fraction(1, 48), "m q2 <= 1/48 at k=100 with the Kguard cap")
lnmq2_slope = Fraction(189, 4000) + Fraction(11, 400) - Fraction(7, 50) * LN2_LO
check(lnmq2_slope == Fraction(-223, 12000) and lnmq2_slope * 400 <= Fraction(-743, 100),
      "ln(m q2) slope -223/12000, value <= -7.43 at L=400")
budget_min_k = min(k for k in range(0, 200) if m_cap * sum(binpmf(L0, p0)[k + 1:]) <= Fraction(1, 48))
check(budget_min_k == 89, "m q2 <= 1/48 first holds at k = 89")
check(budget_min_k <= strong_max_k(two_binom),
      "under the correct law the strong form and the m q2 budget overlap (k = 89..98)")

# ------------------------------------------- misassignment three-point law
LETTERS = "ACGT"
q = {"A": Fraction(19, 20), "C": Fraction(1, 60), "G": Fraction(1, 60), "T": Fraction(1, 60)}


def law_D(same):
    """Exact law of D = [R != seed_y] - [R != seed_x] at one position."""
    a = "A"
    b = a if same else "C"
    qb = {c: (Fraction(19, 20) if c == b else Fraction(1, 60)) for c in LETTERS}
    out = {-1: Fraction(0), 0: Fraction(0), 1: Fraction(0)}
    for r in LETTERS:
        for sy in LETTERS:
            for sx in LETTERS:
                key = (0 if r == sy else 1) - (0 if r == sx else 1)
                out[key] += q[r] * qb[sy] * q[sx]
    return out


D_eq, D_diff = law_D(True), law_D(False)
check(sum(D_eq.values()) == 1 and sum(D_diff.values()) == 1, "misassignment laws normalise")
check({-k: v for k, v in D_eq.items()} ==
      {-1: Fraction(827, 18000), 0: Fraction(8173, 9000), 1: Fraction(827, 18000)},
      "audited eq coefficients are the law of -D")
check({-k: v for k, v in D_diff.items()} ==
      {-1: Fraction(47953, 54000), 0: Fraction(2567, 27000), 1: Fraction(913, 54000)},
      "audited diff coefficients are the law of -D")
# E[e^{-3D/2}] <= p(-1) e^{3/2} + p(0) + p(1) e^{-3/2};
# e^{3/2} in [44/10, 47/10].
check(Fraction(44, 10) ** 2 <= e_lo ** 3, "(44/10)^2 <= (27/10)^3")
check(Fraction(47, 10) ** 2 >= e_hi ** 3, "(47/10)^2 >= (28/10)^3")


def mgf_upper(law):
    return law[-1] * Fraction(47, 10) + law[0] + law[1] * Fraction(10, 44)


Ue, Ud = mgf_upper(D_eq), mgf_upper(D_diff)
check(Ue ** 5 <= 2, "eq mgf <= 2^(1/5)")
check(32 * Ud ** 5 <= 1, "diff mgf <= 2^(-7/5)")
check(Fraction(13, 20) * Fraction(1, 5) - Fraction(7, 20) * Fraction(7, 5) == Fraction(-9, 25),
      "misassignment net bits -9/25 per L")
check(Fraction(1, 5) + Fraction(7, 5) == Fraction(8, 5), "misassignment constant 8/5 bits")
slope_ma = Fraction(122, 1000) - Fraction(9, 25) * LN2_LO
check(slope_ma == Fraction(-59, 500), "ln(m h p_ma) slope -59/500")
check(slope_ma * 400 + Fraction(8, 5) * LN2_HI <= -46, "ln(m h p_ma) <= -46 at L=400")

# --------------------------------------------------- seed product / union
check(Fraction(211, 800) * LN2_LO == Fraction(211, 1200), "capture nats rate 211/1200")
check(Fraction(189, 4000) - Fraction(211, 1200) == Fraction(-1543, 12000), "ln(2hq1) slope")
check(Fraction(-1543, 12000) + Fraction(1, 40) == Fraction(-1243, 12000), "bracket slope")
B400 = Fraction(-1243, 12000) * 400 + Fraction(28, 5)
check(B400 == Fraction(-215, 6) and B400 <= -35, "bracket at L=400 is <= -35")
check(30 * 400 * B400 <= -2 * 400 ** 2, "product <= exp(-2L^2) at L=400")
check(443 * 400 >= 400 * 168, "30L*B(L) <= -2L^2 for every L >= 400")
check(Fraction(189, 4000) * 400 <= 400 ** 2, "union over h absorbed")

# ------------------------------------- majority cluster size / six budgets
check(2 * Fraction(9, 20) ** 2 == Fraction(81, 200), "majority rate 81/200")
# With only the first-pass M <= 15L the cluster has >= 15L reads.
check(Fraction(81, 200) * 15 == Fraction(243, 40), "majority exponent at c = 15L is 6.075L")
check(Fraction(243, 40) - (Fraction(189, 4000) + Fraction(7, 400)) > 6,
      "c = 15L still beats the hL union (exponent > 6L)")
# The note's 12.15L uses c = 30L, justified only on the second-pass M2 = 0
# event (E M2 <= e^{-46}, so P(M2 >= 1) <= 1/1000 by Markov).
check(Fraction(81, 200) * 30 == Fraction(243, 20), "majority exponent at c = 30L is 12.15L")
check(Fraction(1, 1000) * 6 < Fraction(1, 48), "six 1/1000 budgets < 1/48")
check(37 ** 4 <= 192 * 10 ** 4, "192^(1/4) >= 37/10")
check(Fraction(15, 2) - Fraction(189, 4000) > 7, "J concentration union <= exp(-7L)")

# ---------------------------------------------------------- branch constants
# Exact finite-u limit: ratio^4 = 384 C^3 (u/(u+1))^3.
def ratio4(C, u):
    return 384 * C ** 3 * Fraction(u, u + 1) ** 3


check(ratio4(1000, 3) < 1000 ** 4, "Bcap1000 ratio^4 < 1000^4 at u=3")
check(all(ratio4(1000, u) < 1000 ** 4 for u in range(3, 200)), "Bcap1000 infeasible for u = 3..199")
check(ratio4(4000, 3) >= 1000 ** 4, "Bcap4000 ratio^4 >= 1000^4 at the worst u=3")
check(384 * 4000 ** 3 >= 1000 ** 4, "the note's u -> infinity form also passes for 4000")
check(1000 ** 4 * 101 ** 3 <= 6 ** 4 * 150000 ** 3, "m' guard chain 1000 Bcap^3/L <= 6X'")
check(Fraction(10 ** 9, 52500) / 4000 == Fraction(100, 21), "C0 c_B / 4000 = 100/21")
check(6144 >= 4000, "completeness scale 6144 >= Bcap constant 4000")
check(16384 * 52500 == 860160000, "c_q = 860160000")
check(Fraction(6144 * 4, 3) * 2 == 16384, "Nq <= c_q N* factor")
check(all(Fraction(u + 1) <= Fraction(4 * u, 3) for u in range(3, 200)), "u+1 <= 4u/3 for u=3..199")
check(12 ** 4 >= 4 ** 3 and all(12 ** (u + 1) >= 4 ** u for u in range(3, 200)),
      "amplification (2 sqrt(1/48))^(u+1) <= 2^-u for u=3..199")
check(27 ** 10 >= 22 ** 3 * 10 ** 10, "e^(10/3) >= 22")
check(Fraction(1000, 288) >= Fraction(10, 3), "1000/288 >= 10/3")
check(72 ** 2 <= 40 * 130, "3 tau margin needs |S| >= 130")
check(Fraction(1, 22) + Fraction(1, 256) <= Fraction(1, 20), "per-block soundness <= 1/20")
check(Fraction(1, 48) + Fraction(3, 256) <= Fraction(1, 24), "per-block completeness <= 1/24")

# ------------------------------------------------------- gamma gap constants
theta = Fraction(11, 100)


def M(gamma, th):
    return Fraction(6, 5) * gamma - Fraction(53, 20) * th - Fraction(1, 25)


check(1 - 1 / (10 * theta) == Fraction(1, 11), "bad-index coefficient 1/11")
check(M(Fraction(7, 20), theta) == Fraction(177, 2000), "margin 177/2000 at gamma=7/20")
check(M(Fraction(61, 240), Fraction(1, 10)) == 0, "M(61/240, 1/10) = 0")
# M > 0 and theta > 1/10 force gamma > 61/240.
check((Fraction(53, 20) * Fraction(1, 10) + Fraction(1, 25)) * Fraction(5, 6) == Fraction(61, 240),
      "theta > 1/10 and M > 0 force gamma > 61/240")
check((4 * 400 ** 2 * 50) ** 5 <= 2 ** 166, "eps_L(400) <= 1/50")
check((4 * 400 ** 2 * 100) ** 5 <= 2 ** 749, "range term <= 1/100")
coef_tv = Fraction(16 * 400 ** 2, theta) * 1000
check(coef_tv ** 3 <= 2 ** 298, "TV coefficient <= 1/1000 at L=400")
check(401 ** 150 <= 400 ** 150 * 2 ** 19, "TV monotone ratio exponent 19/75")
check(Fraction(1, 11) - Fraction(1, 1000) == Fraction(989, 11000)
      and Fraction(989, 11000) >= Fraction(1, 12), "gap 989/11000 >= 1/12")

# ------------------------------------------------------ coverage set algebra
def in_W(dmin, L):
    return L >= 400 and dmin >= Fraction(2, 5) * L - 1


def in_Wgam(dmin, L):
    return L >= 400 and dmin >= Fraction(7, 20) * L - 1


for dmin in (138, 139, 158, 159, 200):
    check((in_Wgam(dmin, 400) and not in_W(dmin, 400)) ==
          (400 >= 400 and Fraction(7, 20) * 400 - 1 <= dmin < Fraction(2, 5) * 400 - 1),
          f"new-coverage identity at L=400, dmin={dmin}")
check(not in_Wgam(10 ** 6, 399) and not in_W(10 ** 6, 399), "L=399 is residual for every dmin")
check(in_Wgam(159, 400) and in_W(159, 400), "dmin=159 at L=400 is already B*")
check(in_Wgam(158, 400) and not in_W(158, 400), "dmin=158 at L=400 is newly covered")
check(not in_Wgam(138, 400), "dmin=138 at L=400 remains residual")
check(Fraction(7, 20) > Fraction(61, 240) and Fraction(7, 20) < Fraction(2, 5),
      "61/240 < 7/20 < 2/5")

print(f"r2-gamma-band audit checks passed ({CHECKS} checks)")
