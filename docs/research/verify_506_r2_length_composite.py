#!/usr/bin/env python3
"""Finite verifier for docs/research/r2-length-composite-506.md (#506).

Standard library only.  Exact integer/Fraction arithmetic throughout;
no floating point.  Logarithm of 2 is bracketed by the atanh series
ln 2 = 2 * sum_{k>=0} (1/3)^{2k+1}/(2k+1) with an explicit tail bound.
Euler's number is bracketed by its series with an explicit tail bound.
Every `check` is one exact assertion; the script prints the count.
"""

from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- e bracket
# e = sum 1/k! ; partial sum to k=5 is a lower bound; tail from k=6 is
# <= (1/720) * sum_{j>=0} (1/7)^j = 7/4320 because (k+1)! >= 7*k! for k>=6.
partial = Fraction(0)
fact = 1
for k in range(6):
    if k > 0:
        fact *= k
    partial += Fraction(1, fact)
e_low = partial
e_high = partial + Fraction(7, 4320)
check(e_low >= Fraction(27, 10), "e >= 27/10")
check(e_high <= Fraction(28, 10), "e <= 28/10")
check((Fraction(9, 8)) ** 8 <= e_low, "(9/8)^8 <= e, so e^(1/8) >= 9/8")
check(e_low ** 3 * Fraction(9, 8) >= 22, "e^(25/8) >= 22 via e^3 * e^(1/8)")

# ---------------------------------------------------------------- ln 2 bracket
# ln 2 = 2 * sum_{k>=0} x^{2k+1}/(2k+1), x = 1/3 (all terms positive).
def atanh_partial(n_terms):
    s = Fraction(0)
    x = Fraction(1, 3)
    for k in range(n_terms):
        p = 2 * k + 1
        s += (x ** p) / p
    return 2 * s


ln2_low = atanh_partial(14)  # lower bound: dropped terms are positive
# tail bound: sum_{k>=14} 2*(1/3)^{2k+1}/(2k+1)
#   <= 2*(1/3)^{29}/29 * sum_{j>=0} (1/9)^j = 2*(1/3)^{29}/29 * 9/8
tail = 2 * Fraction(1, 3) ** 29 / 29 * Fraction(9, 8)
ln2_high = ln2_low + tail
check(ln2_low >= Fraction(693, 1000), "ln2 >= 0.693")
check(ln2_low >= Fraction(45472, 65625), "ln2 >= 45472/65625 (c_B numerator)")
check(ln2_high <= Fraction(7, 10), "ln2 <= 0.7")

# ---------------------------------------------------------------- c_B
# (ln2)/(684*v5) >= 1/52500 with v5 = 45472/855  <=>  ln2 >= 684*v5/52500
# and 684/855 = 4/5 exactly.
check(Fraction(684, 855) == Fraction(4, 5), "684/855 = 4/5")
check(Fraction(4, 5) * Fraction(45472, 1) / 52500 == Fraction(45472, 65625),
      "684*v5/52500 = 45472/65625")
check(Fraction(1, 52500) > 0, "c_B positive")

# ---------------------------------------------------------------- band ceiling
# sqrt(V) <= 1027/1000 for V = 3307/3136, and (1027/1000)^25 <= 2.
check(Fraction(1027, 1000) ** 2 >= Fraction(3307, 3136), "sqrt(V) <= 1027/1000")
check(1027 ** 25 <= 2 * 1000 ** 25, "(1027/1000)^25 <= 2")

# ---------------------------------------------------------------- mgf bounds at s=1
# Per-position variable xi = 1{Y != c} - 1{Y != b} for clean letters a,b,c.
# Type 11 (a=b!=c):  E[exp(-xi)] = (19/20)e^{-1} + e/60 + 1/30  <= 2^{-6/5}.
# Type 10 (a=c!=b):  E[exp(-xi)] = (19/20)e + e^{-1}/60 + 1/30  <= 2^{29/20}.
# Type 01 (a neither): E[exp(-xi)] = 19/20 + (e+e^{-1})/60 + 1/60 <= 2^{1/25}.
ehi = Fraction(28, 10)
elo_inv = Fraction(10, 27)  # 1/e <= 10/27 since e >= 27/10
u11 = Fraction(19, 20) * elo_inv + ehi / 60 + Fraction(1, 30)
check(u11 ** 5 * 64 <= 1, "mgf11 <= 2^{-6/5}  (u11^5 <= 1/64)")
u10 = Fraction(19, 20) * ehi + elo_inv / 60 + Fraction(1, 30)
check(u10 <= Fraction(27, 10), "mgf10 upper bound <= 27/10")
check(Fraction(27, 10) ** 20 <= 2 ** 29, "27/10 <= 2^{29/20}")
u01 = Fraction(19, 20) + (ehi + elo_inv) / 60 + Fraction(1, 60)
check(u01 <= Fraction(51, 50), "mgf01 upper bound <= 51/50")
check(Fraction(51, 50) ** 25 <= 2, "51/50 <= 2^{1/25}")
# replacement coefficients (per unit of delta replacing a type-11 position):
# type10: 6/5 + 29/20 ; type01: 6/5 + 1/25 ; type10 is the worst.
check(Fraction(6, 5) + Fraction(29, 20) > Fraction(6, 5) + Fraction(1, 25),
      "type-10 replacement is worst case")
# exponent coefficient at delta = 7L/50, in ln2 units:
#   -(2/5)(6/5) + (7/50)(6/5 + 29/20) = -109/1000
check(-(Fraction(2, 5) * Fraction(6, 5)) + Fraction(7, 50) * (Fraction(6, 5) + Fraction(29, 20))
      == Fraction(-109, 1000), "good-window mgf rate coefficient -109/1000")

# ---------------------------------------------------------------- decay bounds
# One ratio check covers every sequence L^2 * 2^{-cL+d} with c >= 31/500:
# ((L+1)/L)^2 is decreasing in L, so L>=400 suffices at L=400.
check(Fraction(401, 400) ** 1000 <= 2 ** 31,
      "monotonicity ratio ((L+1)/L)^2 * 2^{-31/500} <= 1 for L>=400")
check(Fraction(69, 1000) >= Fraction(31, 500), "69/1000 >= 31/500")
check(Fraction(22, 75) >= Fraction(31, 500), "22/75 >= 31/500")
check(Fraction(19, 75) >= Fraction(31, 500), "19/75 >= 31/500")

# epsilon_L(L) = 4 L^2 2^{-(69/1000)L + 11/5} <= 1/50 for L>=400.
# At L=400 the exponent is -127/5.
check((4 * 400 ** 2 * 50) ** 5 <= 2 ** 127, "epsilon_L(400) <= 1/50")
# epsilon'_var(L) = 4 L^2 2^{-(22/75)L + 1} <= 1/100 for L>=400.
# At L=400 the exponent is -349/3.
check((4 * 400 ** 2 * 100) ** 3 <= 2 ** 349, "epsilon'_var(400) <= 1/100")
# TV coefficient: (800/7) L^2 2^{-(19/75)L + 2} <= 1/1000 for L>=400.
# At L=400 the exponent is -298/3.
tv_num = Fraction(800, 7) * 400 ** 2 * 1000
check(tv_num ** 3 <= 2 ** 298, "TV coefficient at 400 <= 1/1000")
# Hoeffding rate for delta=0: mu >= 9/25 (per-position mean), rate
# 2*(9/25)^2 = 162/625 >= (ln 2)/3 because ln2 <= 7/10 and 486 >= 437.5.
check(Fraction(162, 625) >= Fraction(7, 30), "162/625 >= (ln2)/3 via ln2<=7/10")
check(Fraction(14, 15) * (Fraction(2, 5) - Fraction(1, 400)) >= Fraction(9, 25),
      "per-position mean >= 9/25 at L=400 (increasing in L)")

# ---------------------------------------------------------------- delta-bar algebra
# Bad triangle: P >= 7L/50  =>  P(P+1)/2 >= L iff L >= 4650/49.
check(Fraction(4650, 49) <= 400, "triangle sum >= L for L>=400")
# WinSep uniqueness / increment: (7/25)L + 1 < (2/5)L - 1 iff L > 50/3.
check(Fraction(50, 3) < 400, "increment contradiction for L>=400")
# nearest unique: (13/50)L - 1 > (7/50)L iff L > 25/3.
check(Fraction(25, 3) < 400, "nearest unique for L>=400")
# bad-window ratio: delta >= 7L/50 => delta - L/10 >= (2/7) delta.
check(Fraction(1, 10) <= Fraction(5, 7) * Fraction(7, 50), "L/10 <= (5/7)*(7L/50)")

# ---------------------------------------------------------------- gamma
# gamma >= 2/7 - 1/50 - 1/1000 = 1853/7000 >= 1/4.
check(Fraction(2, 7) - Fraction(1, 50) - Fraction(1, 1000) >= Fraction(1, 4),
      "gap constant gamma >= 1/4")

# ---------------------------------------------------------------- tau condition
# tau^2 <= L^2/(4 h^3) <= gamma^2 L^2/(36 h^2) (gamma=1/4) iff h >= 144.
check(Fraction(36, 4) * 16 <= 400, "tau condition needs h>=144<=400<=h_S")

# ---------------------------------------------------------------- exponents / majority
# Hoeffding exponent >= 100/32 = 25/8 (h_S>=L); e^{-25/8} <= 1/22 (block V1).
check(Fraction(100, 32) == Fraction(25, 8), "exponent 100/32 = 25/8")
check(e_low >= 2, "e >= 2 so e^{-8} <= 1/256")
check(Fraction(1, 22) + Fraction(1, 256) <= Fraction(1, 20),
      "per-block wrong pass <= 1/20")
# Bernstein exponent >= 25/3 >= 8.
check(Fraction(25, 3) >= 8, "Bernstein exponent >= 8")
# completeness per-block failure <= 1/48 + 3/256 <= 1/24.
check(Fraction(1, 48) + Fraction(3, 256) <= Fraction(1, 24),
      "per-block completeness failure <= 1/24")
# Chernoff D(1/2||p) >= ln 2 exact forms:
# p=1/20: D = (1/2) ln(100/19) >= ln2 iff 100/19 >= 4.
check(Fraction(100, 19) >= 4, "D(1/2||1/20) >= ln2")
# p=1/24: D = (1/2) ln(144/23) >= ln2 iff 144/23 >= 4.
check(Fraction(144, 23) >= 4, "D(1/2||1/24) >= ln2")

# ---------------------------------------------------------------- Bcap / C0 / c_q
check(Fraction(10 ** 8, 52500) >= 1000, "C0*c_B = 40000/21 >= 1000")
check(1536 >= 1000, "completeness constant 1536 >= 1000 (Bcap scale)")
check(2048 * 52500 == 107520000, "2048/c_B = 107520000")
check(4096 * 52500 == 215040000, "c_q = 4096/c_B = 215040000 (ceil absorbs factor 2)")
# (u+1) <= 4u/3 iff u >= 3.
check(4 * 3 >= 3 * 3 + 3, "(u+1)<=4u/3 at u=3 (increasing gap)")

# ---------------------------------------------------------------- floors / blocks
# X = 192 B^4/L >= 192 L^3 >= 1/2 for B>=L>=400.
check(192 * 400 ** 3 >= 1, "X>=1 at completeness scale")
# m' guard ratio constants:
#   192^{1/4} >= 37/10  iff (37/10)^4 <= 192.
check(Fraction(37, 10) ** 4 <= 192, "192^{1/4} >= 3.7")
#   (3/250)^{3/4} <= 1/20  iff (3/250)^3 <= (1/20)^4.
check(Fraction(3, 250) ** 3 <= Fraction(1, 20) ** 4, "(3/250)^{3/4} <= 1/20")
# X' = N_A^{3/4} L^{-1/4} >= 1 suffices: N_A >= 192 L^3 gives X'^4 = N_A^3/L >= 1.
check((192 * 400 ** 3) ** 3 >= 400, "X' >= 1 at completeness scale")

# ---------------------------------------------------------------- work bound
# Bcap^2 <= n when 1000*Bcap^4*u <= nL, n>=L>=400, u>=3:
# suffices L <= 1000*u*n^3, checked at the smallest values.
check(400 <= 1000 * 3 * 400 ** 3, "Bcap^2 <= n (smallest case)")

print(f"r2-length-composite checks passed ({CHECKS} checks)")
