#!/usr/bin/env python3
"""Finite verifier for docs/research/r2-gamma-band-506.md.

Standard library only; exact integer/Fraction arithmetic. Checks the finite
instances and endpoint/rational inequalities used in the note. Universal
statements for L >= 400 are the analytic arguments in the note; the
monotonicity steps named there are checked here at the endpoint L = 400
together with the exact rational constants.
"""
from fractions import Fraction
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")


# --------------------------------------------------------------- A: basics
e_lo = Fraction(27, 10)
e_hi = Fraction(28, 10)
# e bracket by the exponential series: partial sum to k=5 plus geometric tail.
FACT = [1]
for i in range(1, 9):
    FACT.append(FACT[-1] * i)
s5 = sum(Fraction(1, FACT[k]) for k in range(6))          # 1+1+1/2+...+1/120
check(s5 > e_lo, "e > 27/10 by series partial sum")
tail = Fraction(1, FACT[6]) * Fraction(7, 6)              # 1/720 * 1/(1-1/7)
check(s5 + tail < e_hi, "e < 28/10 by series with geometric tail")
# ln 2 in [2/3, 7/10]: 2 <= e^{7/10} and 8 >= e^2.
check(2 ** 10 * 10 ** 7 <= 27 ** 7, "ln2 <= 7/10")
check(8 * 100 >= 28 ** 2, "ln2 >= 2/3 (8 >= (28/10)^2)")
LN2_LO = Fraction(2, 3)
LN2_HI = Fraction(7, 10)

p0 = Fraction(29, 300)
pd = Fraction(871, 900)
check(Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2 == 1 - p0, "same-window mismatch 29/300")
check(1 - (2 * Fraction(19, 20) * Fraction(1, 60) + 2 * Fraction(1, 60) ** 2) == pd,
      "different-window mismatch 871/900")

V = Fraction(3307, 3136)


def K_of(L):
    # least k with k^2 * 3136^L >= L^2 * 3307^L, by binary search
    lo, hi = L, L                                  # hi grows until feasible
    target = L * L * 3307 ** L
    while hi * hi * 3136 ** L < target:
        hi *= 2
    lo = L
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * 3136 ** L >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


K400 = K_of(400)
check(K400 == 16356417, "K(400) = 16356417")


def Kguard(L):
    import math as _m
    return L * 2 ** (-(-L // 25)) + L


KH400 = Kguard(400)
check(KH400 == 26214800, "Kguard(400) = 26214800")
check(K400 <= KH400, "K <= Kguard at 400")
check(Fraction(1027, 1000) ** 2 >= V, "(1027/1000)^2 >= V")
check(Fraction(1027, 1000) ** 25 <= 2, "(1027/1000)^25 <= 2")
# ln bounds used in the note (via e >= 27/10): ln800<=7, ln12000<=10, ln24000<=11, ln50<=4.
check(27 ** 7 >= 800 * 10 ** 7, "ln800 <= 7")
check(27 ** 10 >= 12000 * 10 ** 10, "ln12000 <= 10")
check(27 ** 11 >= 24000 * 10 ** 11, "ln24000 <= 11")
check(27 ** 4 >= 50 * 10 ** 4, "ln50 <= 4")
check(27 ** 7 >= 1000 * 10 ** 7, "e^7 >= 1000")
check(27 ** 8 >= 256 * 10 ** 8, "e^8 >= 256")
# ln(Kguard)/L <= 189/4000 for L>=400: lnKguard <= ln(2L)+(L/25+1)ln2,
# ln(2L)/L <= 7/400, ln2 <= 7/10.  (monotonicity of ln(cL)/L in the note)
check(Fraction(7, 400) + Fraction(7, 10) * (Fraction(1, 25) + Fraction(1, 400))
      == Fraction(189, 4000), "lnKguard/L <= 189/4000")
check(KH400 <= 2 * 400 * 2 ** 17, "Kguard(400) <= 2L*2^(L/25+1) at 400")

# ------------------------------------------------- B: capture tail (correct law)
# r = 1/13 Chernoff factors.
Ms = 1 - p0 + p0 * Fraction(1, 13)
Md = 1 - pd + pd * Fraction(1, 13)
check(Ms == Fraction(296, 325), "Ms(1/13) = 296/325")
check(Md == Fraction(104, 975), "Md(1/13) = 104/975")
check(2 * 296 ** 8 <= 325 ** 8, "Ms <= 2^(-1/8)")
check(2 ** 16 * 104 ** 5 <= 975 ** 5, "Md <= 2^(-16/5)")
check(13 ** 4 <= 2 ** 15, "13 <= 2^(15/4)")
net_bits = -(Fraction(13, 20) * Fraction(1, 8) + Fraction(7, 20) * Fraction(16, 5)) \
    + Fraction(15, 16)
check(net_bits == Fraction(-211, 800), "capture net bits -211/800 per L")
const_bits = -Fraction(1, 8) + Fraction(16, 5) + Fraction(15, 4)
check(const_bits == Fraction(273, 40) and const_bits <= 7, "capture const bits <= 7")


def binpmf(n, p):
    return [Fraction(comb(n, i)) * p ** i * (1 - p) ** (n - i) for i in range(n + 1)]


def capture_cdf(L, d, k):
    A = binpmf(d, pd)
    B = binpmf(L - d, p0)
    pref = []
    t = Fraction(0)
    for x in B:
        t += x
        pref.append(t)
    tot = Fraction(0)
    for i in range(max(0, k - (L - d)), min(d, k) + 1):
        tot += A[i] * pref[k - i]
    return tot


q1_100 = capture_cdf(400, 139, 100)
q1_98 = capture_cdf(400, 139, 98)
q1_90 = capture_cdf(400, 139, 90)
# Chernoff bits bound q1 <= 2^(-211L/800 + 7) at L=400: exponent -98.5 bits.
check(q1_100 * q1_100 <= Fraction(1, 2 ** 197), "exact q1(100) below Chernoff bits bound")
check(K400 * q1_100 <= Fraction(1, 24000), "h q1 <= 1/24000 at k=100 (correct law)")
check(K400 * q1_90 <= Fraction(1, 24000), "h q1 <= 1/24000 at k=90 (correct law)")
# Strong form h q1 <= e^{-0.17L} = e^{-68} at L=400, e in [27/10, 28/10]:
check(K400 * q1_98 <= Fraction(10, 28) ** 68, "strong form holds at k=98 (suff. bracket)")
check(K400 * q1_100 > Fraction(10, 27) ** 68, "strong form fails at k=100 at L=400")
print(f"  q1(k=100,d=139)={float(q1_100):.3e} h*q1={float(K400*q1_100):.3e}")

# ------------------------------------------------- C: duplicate-seed tail q2
# r = 3 Chernoff: q2 <= 2^(-7L/50).  M = 1-p0+3p0 = 179/150.
M3 = 1 - p0 + 3 * p0
check(M3 == Fraction(179, 150), "M3 = 179/150")
check(179 ** 200 * 2 ** 28 <= 3 ** 50 * 150 ** 200, "q2 <= 2^(-7L/50) bits check")
check(3 ** 2 >= 2 ** 3, "3^(1/4) >= 2^(3/8)... auxiliary")
pdf2 = binpmf(400, p0)
q2_100 = sum(pdf2[101:])
m_cap = KH400 * 60 * 400
check(m_cap * q2_100 <= Fraction(1, 48), "m q2 <= 2^-3/6 at k=100, Kguard cap")
print(f"  q2={float(q2_100):.3e} m*q2={float(m_cap*q2_100):.3e}")
# ln(m q2) <= L*[189/4000 + 11/400] - (7/50)(2/3)L for L >= 400.
lnmq2_slope = Fraction(189, 4000) + Fraction(11, 400) - Fraction(7, 50) * LN2_LO
check(lnmq2_slope == Fraction(-223, 12000) and lnmq2_slope < 0, "ln(mq2) slope -223/12000")
# At L=400: -223*400/12000 = -7.43 < -7, and e^7 >= 1000 >= 48, so m q2 <= 1/48.
check(lnmq2_slope * 400 < -7, "ln(mq2) <= -7 at L=400, decreasing in L")

# ------------------------------------------------- D: seed product algebra
# ln q1 <= -(211/800)(2/3)L + 49/10 ; ln(2 h q1) <= -(1543/12000)L + 28/5.
check(Fraction(211, 800) * LN2_LO == Fraction(211, 1200), "capture nats rate 211/1200")
check(Fraction(189, 4000) - Fraction(211, 1200) == Fraction(-1543, 12000),
      "ln(2hq1) slope -1543/12000")
# bracket B(L) = ln(2hq1) + ln(30L) <= -(1243/12000)L + 28/5, ln(30L) <= L/40.
check(Fraction(-1543, 12000) + Fraction(1, 40) == Fraction(-1243, 12000), "bracket slope")
B400 = Fraction(-1243, 12000) * 400 + Fraction(28, 5)
check(B400 == Fraction(-215, 6) and B400 <= -35, "bracket at 400 <= -35")
check(B400 < 0, "2 j h q1 <= 1 for j <= 30L at L=400 (bracket<0, decreasing)")
# product <= exp(-2L^2) for L>=400: 30L*B(L) <= -2L^2 iff B(L) <= -L/15.
rhs400 = Fraction(-1243, 12000) * 400 + Fraction(28, 5) - Fraction(-400, 15)
check(rhs400 < 0, "product <= exp(-2L^2) at 400, linear in L")
# union over h: exp(-2L^2 + 189L/4000) <= exp(-L^2) for L>=400.
check(Fraction(189, 4000) * 400 <= 400 ** 2, "union term absorbed")

# ------------------------------------------------- E: misassignment mgf at s=-3/2
def sub(c):
    return [(c, Fraction(19, 20))] + [(o, Fraction(1, 60)) for o in "ACGT" if o != c]


def coeffs(eq):
    a, b = "A", ("A" if eq else "C")
    out = {-1: Fraction(0), 0: Fraction(0), 1: Fraction(0)}
    for rx, pr in sub(a):
        for ry, py in sub(b):
            for rz, pz in sub(a):
                key = (0 if rx == rz else 1) - (0 if rx == ry else 1)
                out[key] += pr * py * pz
    return out


ce, cd = coeffs(True), coeffs(False)
check(ce == {-1: Fraction(827, 18000), 0: Fraction(8173, 9000), 1: Fraction(827, 18000)},
      "eq coefficients")
check(cd == {-1: Fraction(47953, 54000), 0: Fraction(2567, 27000), 1: Fraction(913, 54000)},
      "diff coefficients")
# t = e^{3/2} in [44/10, 47/10] from e in [27/10, 28/10].
check(Fraction(44, 10) ** 2 <= e_lo ** 3, "(44/10)^2 <= (27/10)^3")
check(Fraction(47, 10) ** 2 >= e_hi ** 3, "(47/10)^2 >= (28/10)^3")
Ue = ce[-1] * Fraction(10, 44) + ce[0] + ce[1] * Fraction(47, 10)
Ud = cd[-1] * Fraction(10, 44) + cd[0] + cd[1] * Fraction(47, 10)
check(Ue ** 5 <= 2, "M_eq(-3/2) <= 2^(1/5)")
check(32 * Ud ** 5 <= 1, "M_diff(-3/2) <= 2^(-7/5)")
net_ma = Fraction(13, 20) * Fraction(1, 5) - Fraction(7, 20) * Fraction(7, 5)
check(net_ma == Fraction(-9, 25), "misassign net bits -9/25 per L")
check(Fraction(1, 5) + Fraction(7, 5) == Fraction(8, 5), "misassign const 8/5 bits")
# ln(m h p_ma) <= 122L/1000 - (9/25)(2/3)L + (8/5)(7/10) < 0 slope.
slope_ma = Fraction(122, 1000) - Fraction(9, 25) * LN2_LO
check(slope_ma < 0 and slope_ma * 400 + Fraction(8, 5) * LN2_HI < -7,
      "mh p_ma <= 1/1000 for L>=400")

# ------------------------------------------------- F: majority / J / budgets
check(2 * Fraction(9, 20) ** 2 == Fraction(81, 200), "Hoeffding majority constant 81/200")
check(Fraction(81, 200) * 30 >= 12, "majority exponent >= 12L at c>=30L")
check(Fraction(1, 1000) * 6 < Fraction(1, 48), "6 budgets of 1/1000 < 1/48")
check(37 ** 4 <= 192 * 10 ** 4, "192^(1/4) >= 37/10")
# P(J<30L) <= exp(-60L/8) = exp(-7.5L); union over h slope 189/4000.
check(Fraction(15, 2) - Fraction(189, 4000) > 7, "J-concentration union <= exp(-7L)")

# ------------------------------------------------- G: branch constants
# Asymptotic m'/(Bcap^3/L) ratio^4 = 384 * C_Bcap^3 (C_Bcap = Bcap constant):
# guard 1000 fails for C_Bcap=1000 (384 < 1000), holds for 4000 (384*64 >= 1000).
check(384 * 1000 ** 3 < 1000 ** 4, "Bcap1000 ratio^4 < 1000^4 (guard1000 infeasible)")
check(384 * 4000 ** 3 >= 1000 ** 4, "Bcap4000 ratio^4 >= 1000^4")
check(1000 ** 4 * 101 ** 3 <= 6 ** 4 * 150000 ** 3, "m' guard: 1000*Bcap^3/L <= 6X'")
check(Fraction(10 ** 9, 52500) / 4000 == Fraction(100, 21), "C0 c_B /4000 = 100/21")
check(Fraction(100, 21) >= 1, "B <= Bcap4000 under promise")
check(6144 >= 4000, "scale 6144 >= Bcap constant 4000")
check(16384 * 52500 == 860160000, "c_q = 860160000")
check(Fraction(6144 * 4, 3) * 2 == 16384, "Nq <= c_q N* factor")
for u in range(3, 200):
    check(Fraction(u + 1) <= Fraction(4 * u, 3), "u+1 <= 4u/3")
check(27 ** 10 >= 22 ** 3 * 10 ** 10, "e^(10/3) >= 22")
check(Fraction(1000, 288) >= Fraction(10, 3), "1000/288 >= 10/3")
check(Fraction(72) ** 2 <= 40 * 130, "|S|>=130 margin (72^2 <= 40*130)")
check(Fraction(1, 22) + Fraction(1, 256) <= Fraction(1, 20), "per-block soundness <= 1/20")
check(Fraction(1, 48) + Fraction(3, 256) <= Fraction(1, 24), "per-block completeness <= 1/24")
check(144 >= 92 and 100 >= 76, "Chernoff D(1/2||p) >= ln2 conditions")
check(6 ** 4 <= 192 * 400 ** 4, "N_A >= 6X' auxiliary")
check(192 * 400 ** 3 >= 100, "N_A >= 100 at scale auxiliaries")
check(4000 * 3 * 400 ** 3 >= 400, "Bcap^2 <= n auxiliary at minimum")

# ------------------------------------------------- H: gap lemma recap (gamma=7/20)
theta = Fraction(11, 100)
check(1 - 1 / (10 * theta) == Fraction(1, 11), "bad coefficient 1/11")
check(Fraction(6, 5) * Fraction(7, 20) - Fraction(53, 20) * theta - Fraction(1, 25)
      == Fraction(177, 2000), "margin 177/2000")
check((4 * 400 ** 2 * 50) ** 5 <= 2 ** 166, "eps_L(400) <= 1/50 endpoint")
check((4 * 400 ** 2 * 100) ** 5 <= 2 ** 749, "range term <= 1/100 endpoint")
coef_tv = Fraction(16 * 400 ** 2, 1) / theta * 1000
check(coef_tv ** 3 <= 2 ** 298, "TV coefficient <= 1/1000 at 400 (corrected exponent)")
check(401 ** 150 <= 400 ** 150 * 2 ** 19, "TV monotone ratio exponent 19/75")
check(Fraction(1, 11) - Fraction(1, 1000) == Fraction(989, 11000), "gap 989/11000")
check(Fraction(989, 11000) >= Fraction(1, 12), "gap >= delta-bar/12")
check(Fraction(7, 20) > Fraction(61, 240), "7/20 > 61/240")
check(Fraction(7, 20) < Fraction(2, 5), "7/20 < 2/5")

# ------------------------------------------------- I: amplification
# (2 sqrt(1/48))^(u+1) <= 2^-u  iff  12^(u+1) >= 4^u.
for u in (3, 4, 10, 100):
    check(12 ** (u + 1) >= 4 ** u, "amplification (2 sqrt p)^nb <= 2^-u")

print(f"r2-gamma-band checks passed ({CHECKS} checks)")
