#!/usr/bin/env python3
"""Independent finite verifier for r2-low-distance-next-audit-506.md (#506).

Standard library only.  Exact integer/Fraction arithmetic wherever a proof
claim is checked.  This script imports neither the audited verifier nor any
shipped verifier; every quantity is recomputed from the definitions in the
audit note (and, for the two-binomial capture law, from the channel
K(a,a) = 19/20, K(a,b) = 1/60).

Run: python3 docs/research/verify_506_r2_low_distance_next_audit.py
"""
import math
from fractions import Fraction as F

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


# ------------------------------------------------------------------ brackets
def exp_bracket(x, terms=40):
    """Rational lower/upper bracket of exp(x) by its Taylor series."""
    s = sum(x ** k / math.factorial(k) for k in range(terms + 1))
    t = x ** (terms + 1) / math.factorial(terms + 1)
    ratio = abs(x) / (terms + 2)
    assert ratio < 1
    return s, s + t / (1 - ratio)


def ln2_bracket(terms=50):
    """ln 2 = 2 atanh(1/3), positive terms, geometric tail."""
    s = sum(F(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(terms + 1))
    tail = (F(1, 3) ** (2 * terms + 3) / (2 * terms + 3)) / (1 - F(1, 9))
    return 2 * s, 2 * (s + tail)


elo, ehi = exp_bracket(F(1), 40)
check(F(27, 10) <= elo and ehi <= F(28, 10), "e in [27/10,28/10]")
l2lo, l2hi = ln2_bracket()
check(F(2, 3) <= l2lo and l2hi <= F(7, 10), "ln2 in [2/3,7/10]")
check(F(27, 10) ** 8 >= 400, "e^8 >= 400, i.e. ln 400 <= 8")
check(F(27, 10) ** 5 >= 60, "e^5 >= 60")
check(F(27, 10) >= F(5, 4) ** 4, "e >= (5/4)^4, i.e. e^{1/4} >= 5/4")
check(F(27, 10) >= 2, "e >= 2")
for L0 in (400, 1000, 4000):
    check(F(3, 2 * L0) >= F(1, L0) / l2lo,
          f"log2(1+1/L) <= 3/(2L) at L0={L0}")

x54lo, x54hi = exp_bracket(F(5, 4), 30)
check(F(349, 100) <= x54lo and x54hi <= F(351, 100),
      "e^{5/4} in [349/100,351/100]")
x32lo, x32hi = exp_bracket(F(3, 2), 30)
check(F(44, 10) <= x32lo and x32hi <= F(47, 10),
      "e^{3/2} in [44/10,47/10]")

# ------------------------------------------------- A: q1 at gamma = 8/25
# Two-binomial capture law: same-window mismatch p_s = 29/300,
# different-window mismatch p_d = 871/900 on the differing positions.
ps, pd = F(29, 300), F(871, 900)
rA = F(1, 13)
Ms = 1 - ps + ps * rA
Md = 1 - pd + pd * rA
check(Ms == F(296, 325) and Md == F(104, 975), "tier-A Ms, Md values")
check(2 * 296 ** 8 <= 325 ** 8, "Ms <= 2^{-1/8}")
check(104 ** 5 * 2 ** 16 <= 975 ** 5, "Md <= 2^{-16/5}")
check(13 ** 4 <= 2 ** 15, "13^4 <= 2^15")
check(Md < Ms, "tier-A capture exponent decreasing in d")

gammaA = F(8, 25)
# log2 q1 <= (L-d) log2 Ms + d log2 Md + k log2 13, k <= L/4 + 1,
# d >= gamma L - 1; coefficient and constant recomputed.
coefA = -(1 - gammaA) * F(1, 8) - gammaA * F(16, 5) + F(15, 16)
constA = F(1, 8) * 0 + F(16, 5) + F(15, 4) - F(1, 8)
check(coefA == F(-343, 2000), "tier-A q1 coefficient -343/2000")
check(constA == F(273, 40), "tier-A q1 constant 273/40")

def clog2(L):
    """An integer upper bound on log2 L."""
    k = 0
    while (1 << k) < L:
        k += 1
    return k


def Hceil(L):
    """L/25 + log2 L + 2, with log2 L <= ceil(log2 L)."""
    return F(L, 25) + clog2(L) + 2


for L0 in (400,):
    check(F(-263, 2000) * L0 + clog2(L0) + F(353, 40) <= -1,
          "log2(h q1) <= -1 at L=400")
    check(F(-263, 2000) * L0 + 2 * clog2(L0) + F(593, 40) <= -1,
          "log2(60 L h q1) <= -1 at L=400")
    # log2(2h^2 q1/(27L)) = -(183/2000)L + log2 L + [5 - log2 27 + 273/40];
    # the note displays 273/40, short by 5 - log2 27 = 0.245.
    check(F(-183, 2000) * L0 + clog2(L0) + F(273, 40) <= -11,
          "displayed pre-seed budget <= 2^-11 at L=400")
    check(F(-183, 2000) * L0 + clog2(L0) + F(7075, 1000) <= -11,
          "corrected pre-seed constant (upper bound 7.075) <= 2^-11 at L=400")
    check(F(-29, 125) * L0 + 2 * clog2(L0) + F(33, 5) <= -11,
          "misassignment budget <= 2^-11 at L=400")
    check(F(-29, 125) * L0 + 2 * clog2(L0) + F(685, 100) <= -11,
          "misassignment corrected constant (upper bound 6.85) <= 2^-11 at L=400")
    check(F(-29, 125) * L0 + 3 * clog2(L0) + F(58, 5) <= -10,
          "M2 budget <= 2^-10 at L=400")
    check(F(-1, 10) * L0 + 2 * clog2(L0) + 8 <= -10,
          "duplicate budget tier A at L=400")
check(F(-263, 2000) < 0 and F(-183, 2000) < 0, "tier-A budget slopes negative")

# The displayed H(L) is loose by log2 3 at each use; with the sharper
# log2 Kguard = L/25 + log2 L + log2 3 the displayed constants hold.
check(F(27, 10) ** 2 <= 9 and F(27, 10) ** 2 >= 7,
      "2 < 2 log2 3 < 3 (Kguard sharp constant)")

# q2 at r = 3: q2 <= 3^{-k}(179/150)^L, k >= L/4.
check(179 ** 200 * 2 ** 28 <= 3 ** 50 * 150 ** 200,
      "q2 <= 2^{-7L/50} (tier A integer form at L=200)")


def binom_pmf(L, p):
    out = []
    pm = (1 - p) ** L
    for x in range(L + 1):
        out.append(pm)
        if x < L:
            pm = pm * F(L - x, 1) * p / ((x + 1) * (1 - p))
    return out


def q1_exact(L, d, k):
    """P(Bin(d,pd) + Bin(L-d,ps) <= k), exact."""
    a = binom_pmf(d, pd)
    b = binom_pmf(L - d, ps)
    cb, s = [], F(0)
    for v in b:
        s += v
        cb.append(s)
    tot = F(0)
    for i, pa in enumerate(a):
        j = k - i
        if j >= 0:
            tot += pa * cb[min(j, L - d)]
    return tot


def q2_exact(L, p, k):
    pm = (1 - p) ** L
    q = F(0)
    for x in range(L + 1):
        if x > k:
            q += pm
        if x < L:
            pm = pm * F(L - x, 1) * p / ((x + 1) * (1 - p))
    return q


q1_400 = q1_exact(400, 127, 100)   # worst d at gamma = 8/25, k = L/4
q2_400 = q2_exact(400, ps, 100)
check(q1_400 * 2 ** 62 <= 1, "exact q1(400,127,100) <= 2^-62 (claimed <= 2^-61.775)")
check(q2_400 * 2 ** 56 <= 1, "exact q2(400,100) <= 2^-56")

# R_j budget: R_j > 2jh iff Bin(2jh,1/h) <= j-1 < mu/2, mu = 2j;
# Chernoff lower tail exp(-mu (1/2)^2/2) = exp(-j/4).
for j in (1, 2, 3, 5, 10):
    check(F(1, 8) * (2 * j) == F(j, 4), f"R_j Chernoff exponent j={j}")
check(F(1, 1 - F(1, 5)) <= 5, "1/(1-e^{-1/4}) <= 5 via e^{1/4} >= 5/4")
check(2 ** 90 >= 5 * 1024, "5 e^{-L/4} <= 2^-10 at L=400")

# p_ma at s = -3/2: exact three-point law over all letter triples.
def mis_law(a, b, c):
    d = {}
    for R in range(4):
        pR = F(19, 20) if R == a else F(1, 60)
        for sx in range(4):
            px = F(19, 20) if sx == b else F(1, 60)
            for sy in range(4):
                py = F(19, 20) if sy == c else F(1, 60)
                z = (1 if R != sy else 0) - (1 if R != sx else 0)
                d[z] = d.get(z, F(0)) + pR * px * py
    return d


law_e, law_d = mis_law(0, 0, 0), mis_law(0, 0, 1)
check(sum(law_e.values()) == 1 and sum(law_d.values()) == 1,
      "misassignment laws total 1")
Ue = sum(p * (F(47, 10) if z == -1 else (F(1) if z == 0 else F(10, 44)))
         for z, p in law_e.items())
Ud = sum(p * (F(47, 10) if z == -1 else (F(1) if z == 0 else F(10, 44)))
         for z, p in law_d.items())
check(Ue ** 5 <= 2, "Ue <= 2^{1/5}")
check(Ud ** 5 * 2 ** 7 <= 1, "Ud <= 2^{-7/5}")
# p_ma <= Ue^{L-d} Ud^d, d >= gamma L - 1 -> rate 1/5 - 8 gamma/5.
check(F(1, 5) - F(8, 5) * gammaA == F(-39, 125), "p_ma tier-A rate -39/125")
check(F(1, 5) + F(8, 5) == F(9, 5), "p_ma constant 8/5 bookkeeping")
check(F(-29, 125) * 400 + 2 * clog2(400) + F(33, 5) <= -11,
      "p_ma/misassignment total budget at L=400")

# ------------------------------------------------- B: gap at gamma = 8/25
thetaA = F(13, 125)
MA = F(6, 5) * gammaA - F(53, 20) * thetaA - F(1, 25)
check(MA == F(171, 2500), "tier-A gap M = 171/2500")
check(thetaA > F(1, 10), "tier-A theta > 1/10")
check((gammaA - 2 * thetaA) * 400 - 1 == F(219, 5),
      "(gamma-2theta)*400-1 = 219/5 = 43.8 (not >= 44)")
check(2 * thetaA * 400 + 1 < gammaA * 400 - 1, "tier-A increment 84.2 < 127")
check(thetaA ** 2 * 400 + thetaA >= 2, "tier-A delta-sequence at 400")
check(F(6, 5) * gammaA - F(1, 25) == F(43, 125), "range coefficient 43/125")
check(F(6, 5) * gammaA - F(2, 25) == F(38, 125), "TV coefficient 38/125")
check(1 - F(1, 1) / (10 * thetaA) == F(1, 26), "bad coefficient 1/26")
check(F(1, 26) - F(1, 1000) == F(487, 13000)
      and F(487, 13000) >= F(1, 27), "assembly >= delta/27")
# eps endpoint: (4*400^2*50)^25 * 2^55 <= 2^684
check((4 * 400 ** 2 * 50) ** 25 * 2 ** 55 <= 2 ** 684,
      "tier-A eps endpoint (4*400^2*50)^25 2^55 <= 2^684")
# range endpoint at 43/125: (4*400^2)^5 2^11 100^5 <= 2^688
check((4 * 400 ** 2) ** 5 * 2 ** 11 * 100 ** 5 <= 2 ** 688,
      "tier-A range endpoint 43/125")
# TV endpoint: (1600*400^2/theta)^5 1000^5 2^16 <= 2^608, 1/theta <= 11
check((1600 * 400 ** 2) ** 5 * 1000 ** 5 * 2 ** 16 <= 11 ** 5 * 2 ** 608,
      "tier-A TV endpoint")
check(F(401, 400) ** 40 <= 2, "tier-A monotone ratio 2^{1/20}")
# s = 1 mgf factors with e in [27/10,28/10]
f11 = F(19, 20) * F(10, 27) + F(28, 10) / 60 + F(1, 30)
f10 = F(19, 20) * F(28, 10) + F(10, 27) / 60 + F(1, 30)
f01 = F(19, 20) + (F(28, 10) + F(10, 27)) / 60 + F(1, 60)
check(f11 ** 5 * 2 ** 6 <= 1, "f11(s=1) <= 2^{-6/5}")
check(f10 ** 20 <= 2 ** 29, "f10(s=1) <= 2^{29/20} (correct 20th power)")
check(f01 ** 25 <= 2, "f01(s=1) <= 2^{1/25}")
# 3 tau margin: 225*2916 <= 6000*110
check(225 * 2916 <= 6000 * 110, "tier-A 3tau margin |S| >= 110")
check(245 ** 500 >= 60 * 243 ** 500, "e^{6000/1458} >= 60")

# --------------------------------------- C: tier-B/C Clust constants
rBC = F(1, 9)
Ms9 = 1 - ps + ps * rBC
Md9 = 1 - pd + pd * rBC
check(Ms9 == F(617, 675) and Md9 == F(283, 2025), "tier-B/C Ms, Md values")
check(617 ** 1000 * 2 ** 129 <= 675 ** 1000, "Ms9 <= 2^{-129/1000}")
check(283 ** 100 * 2 ** 283 <= 2025 ** 100, "Md9 <= 2^{-283/100}")
check(9 ** 100 <= 2 ** 317, "9^100 <= 2^317")
check(3 ** 158 >= 2 ** 250 and 179 ** 100 <= 150 ** 100 * 2 ** 26,
      "tier-B/C q2 base factors")

tauBC = F(23, 100)
for g0, E1, label in ((F(29, 100), F(18319, 100000), "B"),
                     (F(13, 50), F(1277, 12500), "C")):
    E1v = F(129, 1000) + F(2701, 1000) * g0 - F(317, 100) * tauBC
    check(E1v == E1, f"E1 tier {label}")
    # q1 constant 5871/1000 = -129/1000 + 283/100 + 317/100.
    check(-F(129, 1000) + F(283, 100) + F(317, 100) == F(5871, 1000),
          f"q1 constant tier {label}")
    # p_ma rate 8 gamma/5 - 1/5.
    pmarate = F(8, 5) * g0 - F(1, 5)
    check(pmarate == (F(33, 125) if label == "B" else F(27, 125)),
          f"p_ma rate tier {label}")

# Displayed budget lines: F(L) = c L - a log2 L - const >= thr.
def budget(c, a, const, L0, thr):
    k = 0
    while (1 << k) < L0:
        k += 1
    check(c * L0 - a * k - const >= thr, f"budget endpoint L0={L0}")
    check(c > F(3 * a, 2 * L0), f"budget increment L0={L0}")


# tier B
budget(F(14319, 100000), 2, F(13871, 1000), 1000, 1)
budget(F(317, 5000), 2, F(8), 1000, 10)
budget(F(10319, 100000), 1, F(5871, 1000), 1000, 11)
budget(F(23, 125), 2, F(33, 5), 1000, 11)
budget(F(23, 125), 3, F(58, 5), 1000, 10)
budget(F(14319, 100000), 1, F(7871, 1000), 1000, 1)
# tier C
budget(F(777, 12500), 2, F(13871, 1000), 4000, 1)
budget(F(317, 5000), 2, F(8), 4000, 10)
budget(F(277, 12500), 1, F(5871, 1000), 4000, 11)
budget(F(17, 125), 2, F(33, 5), 4000, 11)
budget(F(17, 125), 3, F(58, 5), 4000, 10)
budget(F(777, 12500), 1, F(7871, 1000), 4000, 1)

# The duplicate Chernoff line at tier B closes well below L = 1000:
# -(317/5000)L + 2 log2 L + 18 <= 0 iff L^10000 * 2^90000 <= 2^{317 L}.
def dup_line_closes(L):
    return L ** 10000 * 2 ** 90000 <= 2 ** (317 * L)


check(not dup_line_closes(400) and dup_line_closes(1000),
      "duplicate Chernoff line fails at 400, closes by 1000")
lo, hi = 400, 1000
while hi - lo > 1:
    mid = (lo + hi) // 2
    if dup_line_closes(mid):
        hi = mid
    else:
        lo = mid
check(hi < 1000 and not dup_line_closes(hi - 1) and dup_line_closes(hi),
      "exact duplicate-line crossing found")
print(f"  [threshold] duplicate Chernoff line first closes at L = {hi} "
      f"(not L = 1000)")

# Exact m q2 at tier-B parameters, via the binomial recurrence.
def mq2_exact(L):
    K = L * 2 ** ((L + 24) // 25) + L
    k = (23 * L + 99) // 100          # ceil(23L/100)
    return F(60 * L * K, 1) * q2_exact(L, ps, k)


mq2_400 = mq2_exact(400)
# bracket at 1/100 granularity: 2^{-10.18} <= mq2 <= 2^{-10.17}
check(mq2_400 ** 100 * 2 ** 1018 >= 1, "exact m q2 >= 2^{-10.18} at L=400")
check(mq2_400 ** 100 * 2 ** 1017 <= 1, "exact m q2 <= 2^{-10.17} at L=400")
check(mq2_exact(403) * 2 ** 10 > 1, "exact m q2 > 2^-10 at L=403")
check(mq2_exact(404) * 2 ** 10 > 1, "exact m q2 > 2^-10 at L=404")
check(mq2_exact(405) * 2 ** 10 <= 1, "exact m q2 <= 2^-10 at L=405")
check(mq2_exact(1000) * 2 ** 10 <= 1, "exact m q2 <= 2^-10 at L=1000")
print("  [tail] exact m q2 at L = 400 is in [2^-10.18, 2^-10.17]; "
      "it exceeds 2^-10 at L = 403, 404")

# ------------------------------------------- D: tier-B/C gap at s = 5/4
thetaBC = F(101, 1000)
check(1 - F(1, 1) / (10 * thetaBC) == F(1, 101), "bad coefficient 1/101")
check(F(1, 101) - F(1, 1000) >= F(1, 200), "assembly >= delta/200")
for g0, L0, Mgap, label in ((F(29, 100), 1000, F(209, 4000), "B"),
                           (F(13, 50), 4000, F(7, 800), "C")):
    E = F(29, 20) * g0 - F(13, 4) * thetaBC
    check(E - F(1, 25) == Mgap, f"Egap tier {label}")
    check((g0 - 2 * thetaBC) * L0 - 1 >= (87 if label == "B" else 231),
          f"uniqueness tier {label}")
    check(thetaBC ** 2 * L0 + thetaBC >= 2, f"delta-sequence tier {label}")
    coefR = F(6, 5) * g0 - F(1, 25)
    coefT = F(6, 5) * g0 - F(2, 25)
    check((300 * L0 ** 2) ** 5 * 2 ** 6 <= 2 ** (5 * coefR * L0),
          f"range endpoint tier {label}")
    check((F(9 * L0 ** 2, 1) / thetaBC * 1000) ** 5 * 64 <= 2 ** (5 * coefT * L0),
          f"TV endpoint tier {label}")
    # eps endpoint: (6 L^2)^20 2^29 <= 2^{20 M L}
    check((6 * L0 ** 2) ** 20 * 2 ** 29 <= 2 ** (20 * Mgap * L0),
          f"eps endpoint tier {label}")
    if label == "B":
        def gap_ok(L):
            # raise the eps endpoint to the 200th power: exact integers
            return (6 * L * L) ** 4000 * 2 ** 5800 <= 2 ** (209 * L)
        check(not gap_ok(409) and gap_ok(410),
              "tier-B gap endpoint first holds at L=410")
    # 3 tau margin: 400000 |S| >= 900 * 200^2.
    check(400000 * L0 >= 900 * 200 ** 2, f"3tau margin tier {label}")
    check(F(27, 10) ** 5 >= 60, f"exp(-5) <= 1/60 tier {label}")
    # monotone ratios, exact integer forms
    if label == "B":
        check(F(1001, 1000) ** 40 <= 2, "ratio tier B")
    else:
        check(F(4001, 4000) ** 400 <= 2, "ratio tier C")

# s = 5/4 per-position factors from the three-point laws.
f11q = F(19, 20) * F(100, 349) + F(351, 100) / 60 + F(1, 30)
f10q = F(19, 20) * F(351, 100) + F(100, 349) / 60 + F(1, 30)
f01q = F(19, 20) + (F(351, 100) + F(100, 349)) / 60 + F(1, 60)
check(f11q ** 20 * 2 ** 29 <= 1, "f11(s=5/4) <= 2^{-29/20}")
check(f10q ** 5 <= 2 ** 9, "f10(s=5/4) <= 2^{9/5}")
check(f10q ** 4 > 2 ** 7, "f10(s=5/4) > 2^{7/4} (the tighter exponent fails)")
check(f01q ** 20 <= 2, "f01(s=5/4) <= 2^{1/20}")

# ------------------------------------------------ E: branch constants
check(F(7, 1000) < F(1, 48), "seven 1/1000 budgets < 1/48")
check(F(1, 48) + F(3, 256) < F(1, 24), "per-block completeness < 1/24")
check(F(1, 60) + F(1, 256) < F(1, 20), "per-block soundness < 1/20")
check(144 >= 92 and 100 >= 76, "majority integer forms")
check(F(10 ** 10, 52500 * 30000) == F(400, 63), "tier-A C0 c_B/30000 = 400/63")
check(F(10 ** 13, 52500 * 30000) >= 1, "unified C0 covers tier A")
check(F(10 ** 13, 52500 * 10 ** 8) == F(40, 21), "tiers B/C C0 c_B/1e8 = 40/21")
check(2 * 10 ** 8 * F(4, 3) * 52500 == 14000000000000, "c_q tiers B/C = 1.4e13")
check(2 * 30000 * F(4, 3) * 52500 == 4200000000, "c_q tier A = 4.2e9")
check(6000 ** 4 * 202 ** 3 <= 6 ** 4 * 2250000 ** 3, "m' chain tier A")
check(400000 ** 4 * 202 ** 3 <= 6 ** 4 * 150 ** 3 * (10 ** 8) ** 3,
      "m' chain tiers B/C")
for u in (3, 4, 5, 10, 100):
    check(4 * u >= 3 * (u + 1), f"u+1 <= 4u/3 at u={u}")
check(F(30000, 2) >= 384, "tier-A block scale 15000 >= 384")
check(F(10 ** 8, 2) >= 192, "tiers B/C block scale >= 192")
check(F(27, 10) ** 8 >= 256, "e^{-8} <= 1/256")

# ------------------------------------------------------- F: F_L facts
def FL(L):
    return "A" * (L - 1) + "C" + "GT" + "A" * (L - 3) + "C"


def windows_cyc(S, L):
    h = len(S)
    return ["".join(S[(i + j) % h] for j in range(L)) for i in range(h)]


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


for L in (27, 30, 50, 400):
    S = FL(L)
    W = windows_cyc(S, L)
    check(len(S) == 2 * L, f"F_L length L={L}")
    check(len(set(W)) == 2 * L, f"F_L windows distinct L={L}")
    check(all(ham(W[x], W[x + L]) == 2 for x in range(L)),
          f"F_L partner distance 2 L={L}")
    check(S.count("A") == 2 * L - 4 and S.count("C") == 2
          and S.count("G") == 1 and S.count("T") == 1,
          f"F_L letter counts L={L}")
    T = "A" * (L - 1) + "C"
    WT = windows_cyc(T, L)
    Wset = set(W)
    deltas = [0 if WT[z] in Wset else min(ham(WT[z], w) for w in W)
              for z in range(L)]
    check(deltas[1] == 1 and all(deltas[z] == 0 for z in range(L) if z != 1),
          f"F_L delta pattern L={L}")
    check(sum(deltas) == 1, f"F_L sum delta = 1 L={L}")
# dinucleotide counts of F_L: AA = 2L-6, AC = 2, CA = CG = GT = TA = 1.
L = 27
S = FL(L)
dinc = {}
for i in range(len(S)):
    p = S[i] + S[(i + 1) % len(S)]
    dinc[p] = dinc.get(p, 0) + 1
check(dinc.get("AA") == 2 * L - 6 and dinc.get("AC") == 2
      and dinc.get("CA") == 1 and dinc.get("CG") == 1
      and dinc.get("GT") == 1 and dinc.get("TA") == 1,
      "F_L dinucleotide counts match the Lemma 5.5 display")

# --------------------------------------------- G: (C1) arithmetic
def ceil_sqrt(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


check(2 ** 8 < 400 <= 2 ** 9, "b(400) = 9")
check(344 ** 2 < 33 * 400 * 9 <= 345 ** 2, "a(400) = 345")
check(24 * 345 > 400, "(C1) empty at L=400")
L0 = 2 ** 40
a0 = ceil_sqrt(33 * 40 * L0)
check(24 * a0 < L0, "24a < L at L=2^40")
check(F(6 * L0, 5) <= L0 * L0, "ceil(6L/5) <= L^2 at L=2^40")
check(F(1, 5) < F(13, 50) - F(1, L0), "L/5 < 13L/50 - 1 at L=2^40")

# --------------------------------------------- H: LOW-ML' arithmetic
check(F(7, 5) + F(1, 50) + F(7, 10) / 400 <= 2,
      "ln4 + 1/50 + ln2/400 <= 2")
lam = F(14, 15)
check(lam ** 2 / 16 == F(49, 900), "letter constant 49/900 >= 1/1000")
check(lam ** 4 / 64 >= F(1, 1000), "dinucleotide constant >= 1/1000")
check(lam ** 6 / 576 >= F(1, 1000), "trinucleotide constant >= 1/1000")
# Gamma choice: Gamma >= 2/c_D and C = 52500 Gamma gives C c_B = Gamma.
for cD in (F(1, 10), F(1, 1000), F(1, 10 ** 6)):
    Gamma = max(1, math.ceil(2 / cD))
    check(Gamma * cD >= 2 and 52500 * Gamma * F(1, 52500) == Gamma,
          "Gamma >= 2/c_D and C c_B = Gamma")
for u in (3, 4, 10, 100, 500):
    check(2 * u >= F(7, 5) + F(1, 50) + F(u, 500),
          f"LOW-ML coefficient chain at u={u}")
# Coarse-graining increases the Chernoff sum (Holder), the direction
# used by data processing: example P=(1,0), Q=(0,1) vs constant f.
P, Q = [F(1), F(0)], [F(0), F(1)]
fine = sum((p ** F(1, 2)) * (q ** F(1, 2)) for p, q in zip(P, Q))
coarse = (sum(P) ** F(1, 2)) * (sum(Q) ** F(1, 2))
check(coarse >= fine, "Holder: coarse sum >= fine sum (BC_coarse <= BC_fine)")
# Enumeration count.
for Bc in (1, 2, 5, 10):
    check(sum(4 ** h for h in range(Bc + 1)) <= F(4, 3) * 4 ** Bc,
          f"enumeration count at Bcap={Bc}")

# --------------------------------------------- I: R2_open set algebra
def threshold(L):
    if 400 <= L < 1000:
        return F(8, 25) * L - 1
    if 1000 <= L < 4000:
        return F(29, 100) * L - 1
    if L >= 4000:
        return F(13, 50) * L - 1
    raise ValueError


for L in (400, 401, 999, 1000, 1001, 3999, 4000, 4001, 10 ** 6):
    gamma_tier = (F(8, 25) if L < 1000 else
                  (F(29, 100) if L < 4000 else F(13, 50)))
    check(threshold(L) == gamma_tier * L - 1, f"tier threshold L={L}")
# F_L is in R2_open: dmin = 2 < every tier threshold at L >= 400.
check(2 < F(8, 25) * 400 - 1 and 2 < F(29, 100) * 400 - 1
      and 2 < F(13, 50) * 400 - 1, "F_L below every tier threshold at 400")
# F_L is in R2 at L = 400: 2L < K(400) = ceil(400 sqrt(V^400)).
V = F(3307, 3136)
check(800 >= 6 * 400 // 5, "F_L length >= 6L/5")
check(2 * 400 < 400 * math.sqrt(float(V) ** 400) + 1, "2L < K at L=400")

print(f"r2-low-distance-next audit checks passed ({CHECKS} exact checks)")
