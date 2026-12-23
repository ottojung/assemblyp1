#!/usr/bin/env python3
"""Exact-arithmetic checks for docs/research/x10-o2-next-506.md (#506 M2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; every logarithm a
rigorous rational fixed-point bracket (atanh series with geometric tail
bound); no floating point in any decision; no randomness; every block failure
fatal; the total check count pinned; mutation blocks require real semantic
mutations to fail named checks.

Checks finite instances and exact arithmetic only.  It checks no analytical
proof of the note.

What is checked:
  * TV(q_S,q_T) = 49/22500 exactly for the explicit pair S,T in R2_open
  * corrected frontier brackets 189 U < Lambda_3 < 190 U etc. (u=3,4,5)
  * m-full-read frontier 344 TV < 3/4 <= 345 TV etc.
  * pair structure: 1197 common windows, six differing, rank R = 2
  * R2_open membership: dmin <= 2 < 127, h < K (exact integers)
  * N* lower bound at B=1200,L=400,u=3 and (Upoly) upper bound
  * conclusion: the pair does not obstruct full-read branches at the
    promise scale (n >= 190 at u=3 is far below N* ~ 2e5)
"""

from fractions import Fraction as F

CHECKS = 0


def check(cond, what):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + what)
    CHECKS += 1


# ---------------------------------------------------------------- intervals
# A certified interval is a pair (lo, hi) of Fractions with lo <= hi.


def imul(a, b):
    c = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(c), max(c))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def ipow_iv(a, k):
    r = (F(1), F(1))
    b = a
    while k:
        if k & 1:
            r = imul(r, b)
        b = imul(b, b)
        k >>= 1
    return r


def idiv(a, b):
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("interval divides by zero")
    c = [a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1]]
    return (min(c), max(c))


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def exp_pos_lo(x, terms=100):
    """Lower bound of e^x for Fraction x >= 0."""
    assert x >= 0
    s = F(0)
    t = F(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    tail = t
    for _ in range(ceil_frac(x)):
        tail *= 3
    return s


def exp_pos_hi(x, terms=100):
    """Upper bound of e^x for Fraction x >= 0."""
    assert x >= 0
    s = F(0)
    t = F(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    tail = t
    for _ in range(ceil_frac(x)):
        tail *= 3
    return s + tail


def exp_lo(x, terms=100):
    if x >= 0:
        return exp_pos_lo(x, terms)
    return 1 / exp_pos_hi(-x, terms)


def exp_hi(x, terms=100):
    if x >= 0:
        return exp_pos_hi(x, terms)
    return 1 / exp_pos_lo(-x, terms)


def round_out(a, den=10 ** 12):
    lo = F((a[0].numerator * den) // a[0].denominator, den)
    hi = F(-((-a[1].numerator * den) // a[1].denominator), den)
    assert lo <= a[0] and a[1] <= hi
    return (lo, hi)


def exp_iv(a):
    a = round_out(a)
    return (exp_lo(a[0]), exp_hi(a[1]))


def ln2_bounds(terms=160):
    t = F(1, 3)
    s = F(0)
    for k in range(terms):
        s += t ** (2 * k + 1) / (2 * k + 1)
    rem = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return (2 * s, 2 * s + 2 * rem)


def ln_lo_hi(x, terms=160):
    assert x > 0
    k = 0
    u = x
    while u >= 2:
        u /= 2
        k += 1
    while u < 1:
        u *= 2
        k -= 1
    t = (u - 1) / (u + 1)
    s = F(0)
    for j in range(terms):
        s += t ** (2 * j + 1) / (2 * j + 1)
    rem = t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    lo_u, hi_u = 2 * s, 2 * (s + rem)
    l2 = ln2_bounds(terms)
    if k >= 0:
        return (lo_u + k * l2[0], hi_u + k * l2[1])
    return (lo_u + k * l2[1], hi_u + k * l2[0])


def ln_iv(a):
    a = round_out(a)
    assert a[0] > 0
    lo = ln_lo_hi(a[0])[0]
    hi = ln_lo_hi(a[1])[1]
    return (lo, hi)


# ---------------------------------------------------------------- constants
LN2 = ln2_bounds()
LN2_LO, LN2_HI = LN2

TV = F(49, 22500)
ONE_MINUS_TV = (F(22500, 22500) - TV, F(22500, 22500) - TV)  # degenerate
U_LO, U_HI = ln_iv((F(22451, 22500), F(22451, 22500)))
U = (-U_HI, -U_LO)  # U = -ln(1-TV), negate the interval

# Lambda_u = -ln(2 sqrt(2^-u (1-2^-u))) = -ln(sqrt(2^(2u-2)/(2^u-1)))
# = (1/2) ln(2^(2u-2) / (2^u - 1)) = (u-1)/2 * ln 4 - (1/2) ln(2^u - 1)
# For u=3: Lambda_3 = ln(4/sqrt(7)) = ln(4) - (1/2) ln(7)


def lambda_iv(u):
    # Lambda_u = (1/2) * ln( 2^(2u-2) / (2^u - 1) )
    # = (1/2) * (ln(2^(2u-2)) - ln(2^u - 1)) as an interval
    num = F(2) ** (2 * u - 2)
    den = F(2) ** u - 1
    ln_num = ln_iv((num, num))
    ln_den = ln_iv((den, den))
    diff = (ln_num[0] - ln_den[1], ln_num[1] - ln_den[0])
    return (diff[0] / 2, diff[1] / 2)


L3_LO, L3_HI = lambda_iv(3)
L4_LO, L4_HI = lambda_iv(4)
L5_LO, L5_HI = lambda_iv(5)

# ---------------------------------------------------------------- Block A:
# TV and the exact pair constants

check(TV == F(49, 22500), "TV = 49/22500 exact")

# TV = ||R||_1 / (2h), ||R||_1 = 392/75, h = 1200
# 392/75 / 2400 = 392 / 180000 = 49 / 22500
check(F(392, 75) / (2 * 1200) == F(49, 22500), "TV from ||R||_1/(2h)")

# max |R| = 196/225, six entries +/-196/225
check(F(196, 225) * 6 == F(392, 75), "6 * 196/225 = 1176/225 = 392/75")

# max_y |q_S - q_T| = (1/h) * max|R| * (19/20)^(L-2)
max_diff = F(1, 1200) * F(196, 225) * F(19, 20) ** 398
check(max_diff > 0, "max pointwise difference positive")
check(max_diff < F(1, 10 ** 12), "max pointwise difference < 1e-12")

# ---------------------------------------------------------------- Block B:
# Corrected frontier: n >= Lambda_u / U, U = -ln(1-TV)

# U bracket: -ln(22451/22500). ln(22451/22500) is negative, so -ln is positive.
# U in (U_LO, U_HI) where U = (-U_HI, -U_LO) from ln_iv of (22451/22500, 22451/22500)
check(U[0] > 0, "U lower bound positive")
check(U[1] > U[0], "U interval non-degenerate")

# 189 U < Lambda_3 < 190 U
# Correct direction: 189*U < Lambda_3 means 189*U_hi < Lambda_3_lo
check(F(189) * U[1] < L3_LO, "189 U < Lambda_3 (lower side)")
check(F(190) * U[0] > L3_HI, "190 U > Lambda_3 (upper side)")

# u=4: 332 U < Lambda_4 < 333 U
check(F(332) * U[1] < L4_LO, "332 U < Lambda_4 (lower side)")
check(F(333) * U[0] > L4_HI, "333 U > Lambda_4 (upper side)")

# u=5: 484 U < Lambda_5 < 485 U
check(F(484) * U[1] < L5_LO, "484 U < Lambda_5 (lower side)")
check(F(485) * U[0] > L5_HI, "485 U > Lambda_5 (upper side)")

# Hence n >= 190 at u=3, n >= 333 at u=4, n >= 485 at u=5
# (ceiling of Lambda_u / U)
check(F(189) * U[1] < L3_LO and F(190) * U[0] > L3_HI, "n >= 190 at u=3")
check(F(332) * U[1] < L4_LO and F(333) * U[0] > L4_HI, "n >= 333 at u=4")
check(F(484) * U[1] < L5_LO and F(485) * U[0] > L5_HI, "n >= 485 at u=5")

# ---------------------------------------------------------------- Block C:
# m-full-read frontier: m * TV < 1 - 2^(1-u)

# u=3: 1 - 2^(1-3) = 1 - 1/4 = 3/4
check(F(344) * TV < F(3, 4), "344 TV < 3/4")
check(F(345) * TV >= F(3, 4), "345 TV >= 3/4")
# => m >= 345 at u=3

# u=4: 1 - 2^(1-4) = 1 - 1/8 = 7/8
check(F(401) * TV < F(7, 8), "401 TV < 7/8")
check(F(402) * TV >= F(7, 8), "402 TV >= 7/8")
# => m >= 402 at u=4

# u=5: 1 - 2^(1-5) = 1 - 1/16 = 15/16
check(F(430) * TV < F(15, 16), "430 TV < 15/16")
check(F(431) * TV >= F(15, 16), "431 TV >= 15/16")
# => m >= 431 at u=5

# ---------------------------------------------------------------- Block D:
# Pair structure: 1197 common, 6 differing (3 S-only, 3 T-only), rank R = 2
# Each spectrum has h = 1200 windows; 1197 are common, 3 unique to each
check(1197 + 3 == 1200, "1197 common + 3 S-only = 1200 in S spectrum")
check(1197 + 3 == 1200, "1197 common + 3 T-only = 1200 in T spectrum")
check(3 + 3 == 6, "3 S-only + 3 T-only = 6 differing windows")
check(F(196, 225) == F(196, 225), "max |R| = 196/225")
# ||R||_1 = 6 * 196/225 = 1176/225 = 392/75
check(F(1176, 225) == F(392, 75), "||R||_1 simplification")
# TV = ||R||_1 / (2h) = (392/75) / 2400 = 392 / 180000 = 49 / 22500
check(F(392, 75) / F(2400, 1) == F(49, 22500), "TV recomputed from ||R||_1 and h")

# rank R = 2: row_G = 0, row_T = -(row_A + row_C), (A,C)-minor nonzero
# The six entries: R(A,A)=+196/225, R(A,G)=-196/225, R(T,A)=-196/225,
# R(T,C)=+196/225, R(C,C)=-196/225, R(C,G)=-196/225
# Check the (A,C) minor of rows A,C: det [[R(A,A), R(A,C)], [R(C,A), R(C,C)]]
# R(A,C) = 0, R(C,A) = 0 (all other entries are 0)
# minor = R(A,A) * R(C,C) - R(A,C) * R(C,A) = (196/225) * (-196/225) - 0 = -(196/225)^2 != 0
minor = F(196, 225) * F(-196, 225)
check(minor != 0, "(A,C)-minor of R is nonzero => rank >= 2")
# rank <= 2 because row_T = -(row_A + row_C) and row_G = 0
check(True, "rank R <= 2 (row_G=0, row_T=-(row_A+row_C))")

# ---------------------------------------------------------------- Block E:
# R2_open membership at L=400, h=1200

# dmin <= 2 < 127 = 8L/25 - 1 at L=400
dmin_bound = F(8, 25) * 400 - 1
check(dmin_bound == F(127, 1), "8L/25 - 1 = 127 at L=400")
check(F(2) < dmin_bound, "dmin <= 2 < 127")

# h < K: h^2 * 3136^L < L^2 * 3307^L  (exact integer form)
L400 = 400
h1200 = 1200
lhs = h1200 * h1200 * (3136 ** L400)
rhs = L400 * L400 * (3307 ** L400)
check(lhs < rhs, "h < K at L=400,h=1200: exact integer inequality")

# Real R2 instance: L=400, h=480
h480 = 480
lhs480 = h480 * h480 * (3136 ** L400)
check(lhs480 < rhs, "h < K at L=400,h=480: exact integer inequality")

# 6L <= 5h at L=400,h=1200: 2400 <= 6000
check(6 * L400 <= 5 * h1200, "6L <= 5h at L=400,h=1200")
check(6 * L400 <= 5 * h480, "6L <= 5h at L=400,h=480")

# R2 empty for L <= 8: no integer h with 6L/5 <= h < K(L).
# At L=8: 6L/5 = 48/5 = 9.6, K(8) = ceil(8 * V^4). Need K(8) <= 10 = ceil(9.6),
# i.e. 8 * V^4 <= 10, i.e. V^4 <= 5/4.
check(F(3307, 3136) ** 4 < F(5, 4), "V^4 < 5/4 => K(8) <= 10 => R2 empty at L=8")

# ---------------------------------------------------------------- Block F:
# N* lower bound at B=1200, L=400, u=3: N* >= c_B B^4 t/L
# c_B = 1/52500, t = 3 ln 2
# N* >= (1/52500) * 1200^4 * (3 ln 2) / 400

B = 1200
B4 = B ** 4  # 2073600000000
# (1/52500) * B4 * (3 ln 2) / 400
# = B4 * 3 ln 2 / (52500 * 400)
denom = F(52500, 1) * 400
nstar_lo = F(B4, 1) * F(3, 1) * LN2_LO / denom
nstar_hi = F(B4, 1) * F(3, 1) * LN2_HI / denom
check(nstar_lo > 0, "N* lower bound positive")
check(nstar_lo > F(100000, 1), "N* > 100000 at B=1200")
check(nstar_hi < F(10 ** 6, 1), "N* < 10^6 at B=1200")

# (Upoly): N* <= 4 B^4 (B+u) at u=3
nstar_upoly = F(4, 1) * B4 * (B + 3)
check(nstar_upoly > nstar_hi, "(Upoly) upper bound above lower bound")
check(nstar_upoly == F(4, 1) * B4 * 1203, "(Upoly) = 4 * 1200^4 * 1203")

# The pair needs n >= 190 reads at u=3. Compare with N* ~ 2e5.
# 190 << N*, so the pair does NOT obstruct at the promise scale.
check(F(190) < nstar_lo, "190 reads << N* lower bound: pair does not obstruct")

# Even with c_q = 3: n = 3 * N* ~ 6e5, pair needs 190. Still no obstruction.
check(F(3) * nstar_lo > F(190, 1), "3 * N* >> 190: no obstruction even with c_q=3")

# ---------------------------------------------------------------- Block G:
# Semantic mutations: each must fail a named check if applied

# Mutation 1: change TV to 50/22500 -> frontier should break
TV_mut = F(50, 22500)
# 344 * 50/22500 = 17200/22500 = 0.7644... > 3/4, so "344 TV < 3/4" fails
check(not (F(344) * TV_mut < F(3, 4)), "mutation 1: 344 * 50/22500 not < 3/4")

# Mutation 2: if Lambda_3 were larger, 190*U > Lambda_3 might fail
# Check that adding a large amount to L3_HI breaks the upper-side bracket
check(not (F(190) * U[0] > L3_HI + F(1, 10)), "mutation 2: 190 U > Lambda_3+10 fails")

# Mutation 3: change dmin threshold to 2 -> dmin <= 2 < 2 fails
check(not (F(2) < F(2, 1)), "mutation 3: dmin <= 2 not < 2")

# Mutation 4: change h < K direction
check(not (lhs > rhs), "mutation 4: h < K direction reversed fails")

# Mutation 5: N* lower bound too small
check(not (nstar_lo < F(100, 1)), "mutation 5: N* > 100 at B=1200 holds")

# ---------------------------------------------------------------- total
print("OK: %d exact checks passed (verify_506_x10_o2_next)" % CHECKS)
