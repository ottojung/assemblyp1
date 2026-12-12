#!/usr/bin/env python3
"""Finite verifier for r2-low-distance-next-506.md (#506, session 49).

Standard library only.  Exact integer/Fraction arithmetic everywhere a
proof claim is checked.  The Monte Carlo block at the end is labelled
corroboration only: it estimates population quantities for the F_L
run-variant alternatives and is not used by any proof assertion beyond
loose sanity signs (deterministic seed).

Run: python3 docs/research/verify_506_r2_low_distance_next.py
"""
import math
import random
from fractions import Fraction as F

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


def ceil_log2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def ceil_sqrt(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


# ---------------------------------------------------------------- A: basics
# e bracket by series with geometric tail (exact Fractions).
def e_bracket(terms=25):
    s = sum(F(1, math.factorial(k)) for k in range(terms + 1))
    # tail <= term_{terms+1} * 1/(1 - 1/(terms+2))
    tail = F(1, math.factorial(terms + 1)) * F(terms + 2, terms + 1)
    return s, s + tail


def exp54_bracket(terms=30):
    x = F(5, 4)
    s = sum(x ** k / math.factorial(k) for k in range(terms + 1))
    t = x ** (terms + 1) / math.factorial(terms + 1)
    ratio = x / (terms + 2)  # < 1/20
    tail = t / (1 - ratio)
    return s, s + tail


def ln2_bracket(terms=40):
    # ln 2 = 2 * atanh(1/3) = 2 * sum_{k>=0} (1/3)^(2k+1)/(2k+1), positive terms.
    s = sum(F(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(terms + 1))
    z2 = F(1, 9)
    tail = (F(1, 3) ** (2 * terms + 3) / (2 * terms + 3)) / (1 - z2)
    return 2 * s, 2 * (s + tail)


elo, ehi = e_bracket()
check(F(27, 10) <= elo and ehi <= F(28, 10), "e in [27/10,28/10]")
check(F(2718, 1000) <= elo and ehi <= F(2719, 1000), "e tight bracket")
xlo, xhi = exp54_bracket()
check(F(349, 100) <= xlo and xhi <= F(351, 100), "e^{5/4} in [349/100,351/100]")
l2lo, l2hi = ln2_bracket()
check(F(2, 3) <= l2lo and l2hi <= F(7, 10), "ln2 in [2/3,7/10]")
check(l2hi - l2lo < F(1, 1000), "ln2 bracket width")
check(F(27, 10) ** 4 >= 20, "ln 400 <= 8 via e^4 >= 20")
check(F(27, 10) ** 5 >= 60, "e^5 >= 60")
check(F(27, 10) ** 7 >= 1000, "ln 1000 <= 7")

# log2(1+1/L) <= 3/(2L) increment bound used in budget monotonicity:
# ln(1+x) <= x and ln2 >= 2/3 (checked above).
for L0 in (400, 1000, 4000):
    check(F(3, 2 * L0) >= F(1, L0) / l2lo, f"increment log bound L0={L0}")

# ------------------------------------------------- B: tier-A gap constants
gammaA, thetaA = F(8, 25), F(13, 125)
check(F(6, 5) * gammaA - F(53, 20) * thetaA - F(1, 25) == F(171, 2500), "M tierA")
check((gammaA - 2 * thetaA) * 400 - 1 == F(219, 5), "(gamma-2theta)*400-1 = 43.8")
check(F(6, 5) * gammaA - F(1, 25) == F(43, 125), "range coef 43/125")
check(F(6, 5) * gammaA - F(2, 25) == F(38, 125), "range/TV coef 38/125")
check(1 - F(1, 1) / (10 * thetaA) == F(1, 26), "bad coeff tierA 1/26")
check(F(1, 26) - F(1, 1000) == F(487, 13000) and F(487, 13000) >= F(1, 27),
      "assembly tierA >= delta/27")
# eps endpoint: (4*400^2*50)^25 * 2^55 <= 2^684  (exact integer form)
check((4 * 400 ** 2 * 50) ** 25 * 2 ** 55 <= 2 ** 684, "eps endpoint tierA")
# range endpoint 43/125: (4*400^2)^5 * 2^11 * 100^5 <= 2^688
check((4 * 400 ** 2) ** 5 * 2 ** 11 * 100 ** 5 <= 2 ** 688, "range endpoint tierA 43/125")
check((4 * 400 ** 2) ** 5 * 2 ** 11 * 100 ** 5 <= 2 ** 608, "range endpoint tierA 38/125")
# TV endpoint: (1600*400^2/11)^5 * 1000^5 * 2^16 <= 2^608
check((1600 * 400 ** 2) ** 5 * 1000 ** 5 * 2 ** 16 <= 11 ** 5 * 2 ** 608, "TV endpoint tierA")
# monotone ratios ((L+1)/L)^2 <= 2^{1/20}
check(F(401, 400) ** 40 <= 2, "ratio tierA/L400")
check(F(1001, 1000) ** 40 <= 2, "ratio tierB/L1000")
check(F(4001, 4000) ** 400 <= 2, "ratio tierC/L4000 (2^{1/200})")
# 3 tau margin tierA: |S| >= 110 suffices (225*2916 <= 6000*110)
check(225 * 2916 <= 6000 * 110, "3tau margin tierA")
# Hoeffding exp(6000/1458) >= 60 via (245/243)^500
check(245 ** 500 >= 60 * 243 ** 500, "e^{6000/1458} >= 60")
# s=1 mgf factors with e in [27/10,28/10]
f11A = F(19, 20) * F(10, 27) + F(28, 10) / 60 + F(1, 30)
check(f11A ** 5 * 2 ** 6 <= 1, "f11(s=1) <= 2^{-6/5}")
f10A = F(19, 20) * F(28, 10) + F(10, 27) / 60 + F(1, 30)
check(f10A ** 20 <= 2 ** 29, "f10(s=1) <= 2^{29/20}")
f01A = F(19, 20) + (F(28, 10) + F(10, 27)) / 60 + F(1, 60)
check(f01A ** 25 <= 2, "f01(s=1) <= 2^{1/25}")

# --------------------------------------------- C: Clust budget endpoints
# Budget form: F(L) = c*L - a*log2(L) - const >= thr for all L >= L0.
# Endpoint uses log2(L0) <= ceil_log2(L0); monotonicity uses increment
# c > a*3/(2*L0) (log2(1+1/L) <= 3/(2L), block A).
def budget(c, a, const, L0, thr, label):
    cl = ceil_log2(L0)
    check(c * L0 - a * cl - const >= thr, f"{label} endpoint")
    check(c > F(a * 3, 2 * L0), f"{label} increment")


# Tier A (L0=400, tau=1/4, gamma=8/25, r=1/13 rates as in proof Sec. 2)
budget(F(263, 2000), 2, F(593, 40), 400, 1, "A prod per-factor")
budget(F(1, 10), 2, F(8), 400, 10, "A mq2")
# The two pruning budgets use the sharper log2 Kguard = L/25 + log2 L + log2 3:
# log2(2h^2 q1/(27L)) <= -(183/2000)L + log2 L + (273/40 + 1 - log2 3)
# log2(m h p_ma/(27L)) <= -(29/125)L + 2log2 L + (6 + 8/5 - log2 3)
# Endpoint at L=400, raised to clear denominators (exact integers):
check(F(800, 3) ** 40 * 2 ** 273 <= 2 ** 1024, "A preseed/(27L) endpoint (sharp Kguard)")
check(400 ** 10 <= 3 ** 5 * 2 ** 371, "A mis/(27L) endpoint (sharp Kguard, exact form)")
budget(F(29, 125), 3, F(58, 5), 400, 10, "A M2")
budget(F(263, 2000), 1, F(353, 40), 400, 1, "A hq1")
budget(F(1868, 175), 1, F(2), 400, 10, "A J union")
budget(F(424, 25), 2, F(2), 400, 10, "A majority")
# Tier B (L0=1000, tau=23/100, gamma=29/100, r=1/9)
budget(F(14319, 100000), 2, F(13871, 1000), 1000, 1, "B prod per-factor")
budget(F(317, 5000), 2, F(8), 1000, 10, "B mq2")
budget(F(10319, 100000), 1, F(5871, 1000), 1000, 11, "B preseed/(27L)")
budget(F(23, 125), 2, F(33, 5), 1000, 11, "B mis/(27L)")
budget(F(23, 125), 3, F(58, 5), 1000, 10, "B M2")
budget(F(14319, 100000), 1, F(7871, 1000), 1000, 1, "B hq1")
# Tier C (L0=4000, tau=23/100, gamma=13/50, r=1/9)
budget(F(777, 12500), 2, F(13871, 1000), 4000, 1, "C prod per-factor")
budget(F(317, 5000), 2, F(8), 4000, 10, "C mq2")
budget(F(277, 12500), 1, F(5871, 1000), 4000, 11, "C preseed/(27L)")
budget(F(17, 125), 2, F(33, 5), 4000, 11, "C mis/(27L)")
budget(F(17, 125), 3, F(58, 5), 4000, 10, "C M2")
budget(F(777, 12500), 1, F(7871, 1000), 4000, 1, "C hq1")

# Chernoff factor bounds, tier A r=1/13 (gamma-note bounds, rechecked):
check(2 * 296 ** 8 <= 325 ** 8, "Ms <= 2^{-1/8}")
check(104 ** 5 * 2 ** 16 <= 975 ** 5, "Md <= 2^{-16/5}")
check(13 ** 4 <= 2 ** 15, "13^4 <= 2^15")
# q2 tier A: 2^{-7L/50} integer form at L=200 (gamma note, audited):
check(179 ** 200 * 2 ** 28 <= 3 ** 50 * 150 ** 200, "q2 <= 2^{-7L/50}")
# Tier B/C r=1/9 factors:
check(617 ** 1000 * 2 ** 129 <= 675 ** 1000, "Ms9 <= 2^{-129/1000}")
check(283 ** 100 * 2 ** 283 <= 2025 ** 100, "Md9 <= 2^{-283/100}")
check(9 ** 100 <= 2 ** 317, "9^100 <= 2^317")
# q2 tiers B/C: 3^{158} >= 2^{250} and (179/150)^100 <= 2^26
check(3 ** 158 >= 2 ** 250, "3^k >= 2^{158k/100}")
check(179 ** 100 <= 150 ** 100 * 2 ** 26, "(179/150)^100 <= 2^26")
# E1 values
E1B = F(129, 1000) + F(2701, 1000) * F(29, 100) - F(317, 100) * F(23, 100)
check(E1B == F(18319, 100000), "E1 tierB value")
E1C = F(129, 1000) + F(2701, 1000) * F(13, 50) - F(317, 100) * F(23, 100)
check(E1C == F(1277, 12500), "E1 tierC value")
check(F(15, 4) * F(1, 4) - F(17, 25) * F(1, 8) - F(8, 25) * F(16, 5)
      == F(-343, 2000), "q1 rate tierA value")

# Misassignment mgf at s=-3/2 (exact three-point law re-enumeration).
def mis_coefficients():
    # letters 0..3; clean x-letter a=0. For agreeing positions b=c=0;
    # differing b=0,c=1.  D-contrib = 1{R!=c} - 1{R!=b}; enumerate R,seed_x,seed_y
    # is not needed: seeds are independent noisy reads of b,c; R noisy read of a.
    # Law of Z = 1{R!=seed_y} - 1{R!=seed_x} by enumeration over all letter triples.
    from collections import defaultdict
    def law(a, b, c):
        d = defaultdict(F)
        for R in range(4):
            pR = F(19, 20) if R == a else F(1, 60)
            for sx in range(4):
                px = F(19, 20) if sx == b else F(1, 60)
                for sy in range(4):
                    py = F(19, 20) if sy == c else F(1, 60)
                    z = (1 if R != sy else 0) - (1 if R != sx else 0)
                    d[z] += pR * px * py
        return d
    return law(0, 0, 0), law(0, 0, 1)


law_e, law_d = mis_coefficients()
check(sum(law_e.values()) == 1 and sum(law_d.values()) == 1, "mis laws total 1")
# t = e^{3/2} in [44/10,47/10] from e in [27/10,28/10]:
check(F(27, 10) ** 3 >= F(44, 10) ** 2, "e^{3/2} >= 44/10")
check(F(28, 10) ** 3 <= F(47, 10) ** 2, "e^{3/2} <= 47/10")
# P(D<=0) <= E[e^{-3D/2}]; bound factors with t_hi for e^{3/2}, t_lo for e^{-3/2}.
Ue = F(0)
for z, p in law_e.items():
    # e^{-3z/2}: z=-1 -> t, z=0 -> 1, z=+1 -> 1/t ; upper-bound t by 47/10, 1/t by 10/44
    Ue += p * (F(47, 10) if z == -1 else (F(1) if z == 0 else F(10, 44)))
Ud = F(0)
for z, p in law_d.items():
    Ud += p * (F(47, 10) if z == -1 else (F(1) if z == 0 else F(10, 44)))
check(Ue ** 5 <= 2, "Ue <= 2^{1/5}")
check(Ud ** 5 * 2 ** 7 <= 1, "Ud <= 2^{-7/5}")

# R_j budget: e^{1/4} >= 5/4 iff e >= (5/4)^4; sum_{j>=L} e^{-j/4}
# <= 5 e^{-L/4} <= 5*2^{-100} <= 2^{-10} for L>=400 (e>=2).
check(F(27, 10) >= F(5, 4) ** 4, "e^{1/4} >= 5/4")
check(2 ** 90 >= 5 * 1024, "Rj sum <= 2^-10")

# ------------------------------------------- D: gap tiers B/C (s = 5/4)
thetaBC = F(101, 1000)
check(1 - F(1, 1) / (10 * thetaBC) == F(1, 101), "bad coeff tiersBC 1/101")
check(F(1, 101) - F(1, 1000) >= F(1, 200), "assembly tiersBC >= delta/200")
for g0, L0, Mgap, label in [(F(29, 100), 1000, F(209, 4000), "B"),
                            (F(13, 50), 4000, F(7, 800), "C")]:
    E = F(29, 20) * g0 - F(13, 4) * thetaBC
    check(E - F(1, 25) == Mgap, f"Egap tier{label}")
    check((g0 - 2 * thetaBC) * L0 - 1 == (87 if label == "B" else 231),
          f"uniqueness tier{label} displayed constant")
    check(thetaBC ** 2 * L0 + thetaBC >= 2, f"delta-seq tier{label}")
# eps endpoints (integers): (6L^2)^20 * 2^29 <= 2^{20*M*L}
check((6 * 1000 ** 2) ** 20 * 2 ** 29 <= 2 ** 1045, "eps endpoint tierB")
check((6 * 4000 ** 2) ** 20 * 2 ** 29 <= 2 ** 700, "eps endpoint tierC")
# range endpoints: (300 L^2)^5 * 2^6 <= 2^{5*coef*L}
check((300 * 1000 ** 2) ** 5 * 2 ** 6 <= 2 ** 1540, "range endpoint tierB")
check((300 * 4000 ** 2) ** 5 * 2 ** 6 <= 2 ** 5440, "range endpoint tierC")
# TV endpoints (Fractions): (9L^2/theta * 1000)^5 * 2^6 <= 2^{5*coef*L}
check((F(9 * 1000 ** 2, 1) / thetaBC * 1000) ** 5 * 64 <= 2 ** 1340, "TV endpoint tierB")
check((F(9 * 4000 ** 2, 1) / thetaBC * 1000) ** 5 * 64 <= 2 ** 4640, "TV endpoint tierC")
# s=5/4 mgf factors with e^{5/4} bracket [349/100,351/100]
f11 = F(19, 20) * F(100, 349) + F(351, 100) / 60 + F(1, 30)
check(f11 ** 20 * 2 ** 29 <= 1, "f11(s=5/4) <= 2^{-29/20}")
f10 = F(19, 20) * F(351, 100) + F(100, 349) / 60 + F(1, 30)
check(f10 ** 5 <= 2 ** 9, "f10(s=5/4) <= 2^{9/5}")
f01 = F(19, 20) + (F(351, 100) + F(100, 349)) / 60 + F(1, 60)
check(f01 ** 20 <= 2, "f01(s=5/4) <= 2^{1/20}")
# 3tau margins tiers B/C: G3*|S| >= 900*200^2
check(400000 * 1000 >= 900 * 200 ** 2, "3tau margin tierB")
check(400000 * 4000 >= 900 * 200 ** 2, "3tau margin tierC")
# Hoeffding tiers B/C: exp(-5) <= 1/60
check(F(27, 10) ** 5 >= 60, "e^5 >= 60 (again, Hoeffding)")

# ------------------------------------------------- E: branch constants
check(F(7, 1000) < F(1, 48), "7 budgets < 1/48")
check(F(1, 48) + F(3, 256) < F(1, 24), "per-block complete < 1/24")
check(F(1, 60) + F(1, 256) < F(1, 20), "per-block sound < 1/20")
check(144 >= 92 and 100 >= 76, "majority D(1/2||p) >= ln2 integer forms")
check(F(10 ** 10, 52500 * 30000) == F(400, 63), "tierA C0 cB /30000 = 400/63 (at C0=1e10)")
check(F(10 ** 13, 52500 * 30000) >= 1, "unified C0 tierA inclusion")
check(F(10 ** 13, 52500 * 10 ** 8) == F(40, 21), "unified C0 tiersBC inclusion")
check(2 * 10 ** 8 * F(4, 3) * 52500 == 14000000000000, "c_q tiersBC = 1.4e13")
check(2 * 30000 * F(4, 3) * 52500 == 4200000000, "c_q tierA = 4.2e9")
check(6000 ** 4 * 202 ** 3 <= 6 ** 4 * 2250000 ** 3, "m' chain tierA")
check(400000 ** 4 * 202 ** 3 <= 6 ** 4 * 150 ** 3 * (10 ** 8) ** 3, "m' chain tiersBC")
# u+1 <= 4u/3 iff u >= 3; checked symbolically at the endpoint (monotone).
check(4 * 3 >= 3 * (3 + 1), "u+1 <= 4u/3 for all u >= 3 (endpoint + monotone)")
check(F(30000, 2) >= 384, "tierA N_A scale 192->384 arithmetic")
check(F(10 ** 8, 2) >= 192, "tiersBC N_A scale")
# Bernstein exp(-8) <= 1/256
check(F(27, 10) >= 2, "e>=2 for exp(-8)<=1/256 chain")

# ---------------------------------------------------------------- F: F_L
def FL(L):
    return "A" * (L - 1) + "C" + "GT" + "A" * (L - 3) + "C"


def windows_cyc(S, L):
    h = len(S)
    return [''.join(S[(i + j) % h] for j in range(L)) for i in range(h)]


def mers_cyc(S, k):
    h = len(S)
    return [''.join(S[(i + j) % h] for j in range(k)) for i in range(h)]


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


for L in (27, 30, 50):
    S = FL(L)
    check(len(S) == 2 * L, f"F_L length L={L}")
    W = windows_cyc(S, L)
    check(len(set(W)) == 2 * L, f"F_L windows distinct L={L}")
    check(len(set(mers_cyc(S, L - 1))) == 2 * L, f"F_L (L-1)mers distinct L={L}")
    check(all(ham(W[x], W[x + L]) == 2 for x in range(L)), f"F_L partner dist2 L={L}")
    # letter counts
    check(S.count("A") == 2 * L - 4 and S.count("C") == 2 and S.count("G") == 1
          and S.count("T") == 1, f"F_L letter counts L={L}")
    # delta pattern vs T=A^{L-1}C
    T = "A" * (L - 1) + "C"
    WT = windows_cyc(T, L)
    Wset = set(W)
    deltas = []
    for z in range(L):
        deltas.append(0 if WT[z] in Wset else min(ham(WT[z], w) for w in W))
    check(deltas[1] == 1 and all(deltas[z] == 0 for z in range(L) if z != 1),
          f"F_L delta pattern L={L}")
    check(sum(deltas) == 1, f"F_L sum delta =1 L={L}")
# L=400 (hashing/membership version)
L = 400
S = FL(L)
W = windows_cyc(S, L)
check(len(set(W)) == 2 * L, "F_L windows distinct L=400")
check(len(set(mers_cyc(S, L - 1))) == 2 * L, "F_L (L-1)mers distinct L=400")
check(all(ham(W[x], W[x + L]) == 2 for x in range(L)), "F_L partner dist2 L=400")
T = "A" * (L - 1) + "C"
WT = windows_cyc(T, L)
Wset = set(W)
ok = True
for z in range(L):
    if z == 1:
        ok = ok and (WT[z] not in Wset) and ham(WT[z], W[1]) == 1
    else:
        ok = ok and (WT[z] in Wset)
check(ok, "F_L delta pattern L=400 (membership)")
# Sep checks reject F_L at L=400
check(25 * 2 < 8 * 400 - 25 and 100 * 2 < 29 * 400 - 100 and 50 * 2 < 13 * 400 - 50,
      "Sep tiers reject F_L")

# Exact q distinctness at L=6 (F_6 vs A^5 C), Fractions; KL printed as float.
def qval(Wlist, y):
    h = len(Wlist)
    tot = F(0)
    for w in Wlist:
        m = sum(1 for a, b in zip(w, y) if a == b)
        tot += F(19, 20) ** m * F(1, 60) ** (len(y) - m)
    return tot / h


L6 = 6
S6, T6 = FL(L6), "A" * 5 + "C"
W6, WT6 = windows_cyc(S6, L6), windows_cyc(T6, L6)
diff_read = None
kl_float = 0.0
import itertools
for y in itertools.product("ACGT", repeat=L6):
    ys = ''.join(y)
    qs, qt = qval(W6, ys), qval(WT6, ys)
    if qs != qt and diff_read is None:
        diff_read = ys
    if qs > 0:
        kl_float += float(qs) * (math.log(float(qs)) - math.log(float(qt)))
check(diff_read is not None, "q_{F6} != q_{A5C} exact differing read exists")
print(f"  [exact L=6] differing read {diff_read}, KL float eval = {kl_float:.4f}")

# ---------------------------------------------------------------- G: (C1)
check(2 ** 8 < 400 <= 2 ** 9, "b(400)=9")
check(344 ** 2 < 33 * 400 * 9 <= 345 ** 2, "a(400)=345")
check(24 * 345 > 400, "(C1) empty at L=400 (24a>L)")
L0 = 2 ** 40
check(2 ** 39 < L0 <= 2 ** 40, "b(2^40)=40")
a0 = ceil_sqrt(33 * 40 * L0)
check((a0 - 1) ** 2 < 33 * 40 * L0 <= a0 ** 2, "a(2^40) ceil sqrt")
check(24 * a0 < L0, "24a < L at 2^40")
check(F(6 * L0 + 4, 5) >= 0 and F(6 * L0, 5) <= L0 * L0, "ceil(6L/5) <= L^2 at 2^40")
check(F(1, 5) < F(13, 50) - F(1, L0), "L/5 < 8L/25-1 form at 2^40")

# ------------------------------------------------- H: LOW-ML arithmetic
# ln4 <= 7/5, ln2 <= 7/10 (block A brackets); ln L <= L/50 for L>=400:
# endpoint ln400 <= 8 (block A) and L/lnL increasing for L>e (in proof).
check(F(7, 5) + F(1, 50) + F(7, 10) / 400 <= 2, "LOW-ML coefficient chain <=2")
# letter/dinuc/trinuc mismatch constants (Sec. 5 lemma):
lam = F(14, 15)
check(lam ** 2 / 16 == F(49, 900), "letter const 49/900")
check(lam ** 6 / 576 >= F(1, 1000), "trinuc const >= 1/1000")
check(lam ** 4 / 64 >= F(1, 1000), "dinuc const >= 1/1000")
# quantization: |cS/(2L) - cT/h| either 0 or >= 1/(2Lh) (finite grid sanity)
for (Lv, hv, cS, cT) in [(400, 801, 1, 1), (400, 1601, 2, 3), (500, 999, 3, 2),
                         (400, 800, 1, 1), (600, 1234, 5, 7)]:
    num = abs(cS * hv - 2 * Lv * cT)
    if num:
        check(F(num, 2 * Lv * hv) >= F(1, 2 * Lv * hv), "quantization grid")
# Gamma choice illustration: Gamma >= 2/c_D
check(2000000 * F(1, 1000000) >= 2, "Gamma example for c_D=1e-6")

# --------------------------------- I: Monte Carlo corroboration (labelled)
# Estimates KL(q_S||q_T) and Chernoff info for F_L alternatives by sampling
# reads from q_S (deterministic seed).  CORROBORATION ONLY: no proof claim
# in the note rests on these numbers.  q values are computed exactly per
# sample via logsumexp over window match counts (float logs).
print("  [Monte Carlo corroboration only -- not used in proofs]")
rng = random.Random(20261211)
letters = "ACGT"


def sample_read(S, L, rng):
    h = len(S)
    x = rng.randrange(h)
    out = []
    for j in range(L):
        a = S[(x + j) % h]
        r = rng.random()
        if r < 19 / 20:
            out.append(a)
        else:
            choices = [c for c in letters if c != a]
            out.append(choices[rng.randrange(3)])
    return ''.join(out)


def log_q(Wlist, y):
    h = len(Wlist)
    L = len(y)
    terms = []
    for w in Wlist:
        m = sum(1 for a, b in zip(w, y) if a == b)
        terms.append(m * math.log(57.0))
    mx = max(terms)
    return -math.log(h) - L * math.log(60.0) + mx + math.log(sum(math.exp(t - mx) for t in terms))


def mc_estimate(L, T, N, label):
    S = FL(L)
    WS, WT = windows_cyc(S, L), windows_cyc(T, L)
    rs = []
    for _ in range(N):
        y = sample_read(S, L, rng)
        rs.append(log_q(WT, y) - log_q(WS, y))
    kl = -sum(rs) / N
    var = sum((r + kl) ** 2 for r in rs) / N
    best = (0.0, None)
    for si in range(1, 10):
        s = si / 10
        bc = sum(math.exp(s * r) for r in rs) / N
        if bc > 0:
            val = -math.log(bc)
            if val > best[0]:
                best = (val, s)
    print(f"  MC L={L} {label}: KL~{kl:.5f} (KL*L^2~{kl*L*L:.3f}), "
          f"Var~{var:.4f}, Chat~{best[0]:.6f} at s={best[1]} (C*L^2~{best[0]*L*L:.3f})")
    return kl, best[0]


for L, N in ((20, 1500), (30, 1500)):
    a, b = L - 3, L - 1
    Sswap = "GT" + "A" * b + "C" + "A" * a + "C"
    Sinsert = "GT" + "A" * (a + 1) + "C" + "A" * b + "C"
    Sextra = list(FL(L))
    Sextra[2] = "C"  # an A in the long run -> C (extra marker)
    Sextra = ''.join(Sextra)
    kl1, c1 = mc_estimate(L, Sswap, N, "run-swap a<->b")
    kl2, c2 = mc_estimate(L, Sinsert, N, "run-insert A (len 2L+1)")
    kl3, c3 = mc_estimate(L, Sextra, N, "extra-C marker")
    check(kl1 > 0 and c1 > 0, f"MC sanity swap L={L}")
    check(kl2 > 0 and c2 > 0, f"MC sanity insert L={L}")
    check(kl3 > 0 and c3 > 0, f"MC sanity extra-C L={L}")

print(f"r2-low-distance-next checks passed ({CHECKS} exact checks + labelled Monte Carlo)")
