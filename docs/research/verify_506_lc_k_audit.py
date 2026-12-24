#!/usr/bin/env python3
"""Independent audit checker for Proposition LC-K of list-completeness-map-506.md (#506).

Standard library only; exact Fraction arithmetic.  Logarithms and exponentials are
bracketed rigorously by Taylor series of exp with explicit remainders and bisection
(a different method from the map's verifier, which uses atanh series).

Run:   python3 -I verify_506_lc_k_audit.py            -> prints "OK: N checks passed"
       python3 -I verify_506_lc_k_audit.py --mutate   -> replaces claims by false variants,
                                                         must report failures and exit 1.

Blocks
  [B] LO-F error budget at family size k (R-LC-1 repair), LO-P budget, exact-phase 1/Q.
  [A] cheap-phase constant a_c(k), a*(k); merged 4.52 fails from k = 34.
  [K] near-twin constant kappa_k against every merged numerical use of kappa; c_B.
  [G] per-candidate Guard M term 17500 k K_M; SEP guard C_SEP(k).
  [R] table constant R(k), exact-phase constant 52 + 4 log2 k, step-3b constant (R-LK-3).
  [C] C_LO(k) at K_M = 10^9; LO-CP ranges; one-marginal range L1'(k) (values at C_LO(128)).
  [M] menu thresholds at target delta/(8k): Theorem G floor, Corollary A, Lemma TP,
      Corollary CF1 range (R-LK-2).
  [T] abort exponents; K(L) boundary 906 (exact integers).
  [F] family count and the R3 schedule (R-LK-1): H7^Q is nondecreasing in Q.
  [L] list-size limit (R-LK-4): the unchanged code caps k independently of C.
"""
import sys
from fractions import Fraction as F
from math import isqrt

MUTATE = "--mutate" in sys.argv
COUNT = 0
FAILS = []


def ok(block, cond, msg):
    global COUNT
    COUNT += 1
    if not cond:
        FAILS.append("[%s] %s" % (block, msg))


def mut(normal, mutated):
    return mutated if MUTATE else normal


# ------------------------------------------------------------------ rigorous exp / ln
P = 160                      # dyadic outward rounding precision


def _down(x):
    return F((x.numerator << P) // x.denominator, 1 << P)


def _up(x):
    return F(-((-x.numerator << P) // x.denominator), 1 << P)


_FACT = [1]
for _j in range(1, 80):
    _FACT.append(_FACT[-1] * _j)

# e in [sum_{j<=40} 1/j!, that + 2/41!]
_E_LO = sum(F(1, _FACT[j]) for j in range(41))
_E_HI = _E_LO + F(2, _FACT[41])


def exp_br(y):
    """Bracket (lo, hi) of exp(y) for rational y >= 0."""
    y = F(y)
    assert y >= 0
    n = y.numerator // y.denominator
    f = y - n
    s = F(0)
    term = F(1)
    N = 40
    for j in range(N + 1):
        s += term
        term = term * f / (j + 1)
    # remainder <= f^(N+1)/(N+1)! * e^f <= term * 3
    lo_f, hi_f = s, s + 3 * term
    lo = _down(_E_LO ** n * lo_f)
    hi = _up(_E_HI ** n * hi_f)
    return lo, hi


def _ln_bisect(x, a, b, iters=110):
    """Bracket of ln x knowing exp(a) <= x <= exp(b)."""
    for _ in range(iters):
        c = (a + b) / 2
        lo, hi = exp_br(c)
        if hi <= x:
            a = c
        elif lo >= x:
            b = c
        else:
            break
    return a, b


LN2 = _ln_bisect(F(2), F(0), F(1))
_LN_CACHE = {}


def _primes(n):
    s = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if s[i]:
            out.append(i)
            for j in range(i * i, n + 1, i):
                s[j] = False
    return out


def ln_int(m):
    """Bracket of ln m for an integer 1 <= m <= 2048 via prime factorisation."""
    if m in _LN_CACHE:
        return _LN_CACHE[m]
    lo = hi = F(0)
    x = m
    for p in _primes(2048):
        while x % p == 0:
            x //= p
            if p == 2:
                l, h = LN2
            else:
                if p not in _LN_CACHE:
                    e = 0
                    while (1 << (e + 1)) <= p:
                        e += 1
                    r = F(p, 1 << e)
                    a, b = _ln_bisect(r, F(0), F(1))
                    _LN_CACHE[p] = (e * LN2[0] + a, e * LN2[1] + b)
                l, h = _LN_CACHE[p]
            lo += l
            hi += h
    assert x == 1
    _LN_CACHE[m] = (lo, hi)
    return lo, hi


def ln_frac(x):
    """Bracket of ln x for a positive rational x."""
    x = F(x)
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    while x < 1:
        x *= 2
        e -= 1
    a, b = _ln_bisect(x, F(0), F(1))
    if e >= 0:
        return e * LN2[0] + a, e * LN2[1] + b
    return e * LN2[1] + a, e * LN2[0] + b


# ------------------------------------------------------------------ constants
LAM = F(14, 15)
V5 = F(45472, 855)
CB = (LN2[0] / (684 * V5), LN2[1] / (684 * V5))       # c_B = ln 2/(684 v5), bracket
CB_LB = F(1, 52500)                                      # the map's lower bound
CA = (2 * LAM * LAM) ** 5 / 1040                         # c_A of uniform-near-twin Theorem A
KM = 10 ** 9


def lo_(br):
    return br[0]


def hi_(br):
    return br[1]


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def scal(c, a):
    c = F(c)
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def const(c):
    return (F(c), F(c))


def ln8k(k):
    return ln_int(8 * k)


def ln64k(k):
    return ln_int(64 * k)


def log2_br(k):
    l = ln_int(k)
    return (l[0] / LN2[1], l[1] / LN2[0]) if l[0] >= 0 else (l[0] / LN2[0], l[1] / LN2[1])


def div(a, b):
    """a / b for brackets with b > 0 and a >= 0."""
    assert b[0] > 0 and a[0] >= 0
    return (a[0] / b[1], a[1] / b[0])


# ------------------------------------------------------------------ [B] budget
def lof_budget(k):
    # first half 1/2; per rival soundness: cheap, table, step 3b delta/(64k) each, exact
    # 1/Q <= delta/1024, menu delta/(8k); completeness delta/(8k); deciding abort delta/(16k^2)
    k = F(k)
    return (F(1, 2) + (k - 1) * (3 / (64 * k) + F(1, 1024) + 1 / (8 * k))
            + (k - 1) / (8 * k) + (k - 1) / (16 * k * k))


def block_B():
    b = "B"
    prev = None
    for k in range(2, 129):
        v = lof_budget(k)
        if prev is not None:
            ok(b, v > prev, "budget increasing at k=%d" % k)
        prev = v
        ok(b, v <= F(920, 1000), "budget(%d) <= 0.920" % k)
        ok(b, v - F(k - 1, 64 * k) <= F(904, 1000), "budget without step 3b (%d) <= 0.904" % k)
    ok(b, abs(lof_budget(16) - F(7966, 10000)) < F(1, 10000), "budget(16) = 0.7966")
    ok(b, F(9190, 10000) <= lof_budget(128) <= F(9191, 10000), "budget(128) = 0.9191")
    last = max(k for k in range(2, 1000) if lof_budget(k) <= 1)
    ok(b, last == mut(210, 211), "budget <= 1 exactly up to k = %d" % last)
    ok(b, all(lof_budget(k) > 1 for k in range(211, 1000)), "budget > 1 for 211 <= k < 1000")
    # exact phase: 1/Q = 2^-(s+10) <= 2^-(t+10) = delta/1024; <= delta/(64k) iff k <= 16
    ok(b, [k for k in range(2, 200) if F(1, 1024) <= F(1, 64 * k)] == list(range(2, mut(17, 33))),
       "1/1024 <= 1/(64k) iff k <= 16")
    # the merged budget (exact soundness delta/(64k)) at k = 128 would be 0.9070: the repair costs
    merged128 = lof_budget(128) - 127 * F(1, 1024) + 127 * F(1, 64 * 128)
    ok(b, merged128 < lof_budget(128), "repair raises budget at k=128")
    # LO-P budget (k-1)(1/1024 + 1/(8k)) < 1/4 iff k <= 129
    lop = [k for k in range(2, 400) if (k - 1) * (F(1, 1024) + F(1, 8 * k)) < F(1, 4)]
    ok(b, lop == list(range(2, mut(130, 140))), "LO-P budget holds iff k <= 129")


# ------------------------------------------------------------------ [A] cheap phase
def a_c(k):
    """Bracket of a_c(k) = (1.005 + ln(64k)/2 + ln(8k))/3 + 1.5 ln 2."""
    c = add(add(const(F(201, 200)), scal(F(1, 2), ln64k(k))), ln8k(k))
    return add(scal(F(1, 3), c), scal(F(3, 2), LN2))


def a_star_hi(k):
    return max(F(452, 100), a_c(k)[1])


def a_star_lo(k):
    return max(F(452, 100), a_c(k)[0])


def block_A():
    b = "A"
    small, big = [], []
    for k in range(2, 129):
        lo, hi = a_c(k)
        ok(b, hi - lo < F(1, 10 ** 25), "a_c bracket tight k=%d" % k)
        if hi <= F(452, 100):
            small.append(k)
        if lo > F(452, 100):
            big.append(k)
    ok(b, small == list(range(2, mut(34, 35))), "a_c(k) <= 4.52 for k <= 33 (rigorous)")
    ok(b, big == list(range(34, 129)), "a_c(k) > 4.52 for 34 <= k <= 128 (rigorous)")
    ok(b, a_c(16)[1] <= F(4148, 1000) and a_c(16)[0] > F(4147, 1000), "a_c(16) in (4.147, 4.148]")
    ok(b, a_c(128)[1] <= F(5188, 1000) and a_c(128)[0] > F(5187, 1000), "a_c(128) in (5.187, 5.188]")
    # requirement: 1.005 + ln(64k/delta)/2 + ln(8k/delta) = c0(k) + 1.5 t ln 2 <= a*(k) t for all
    # t >= 3: c0 > 0 so the ratio decreases in t; equality form at t = 3 is a_c(k).
    for k in range(2, 129):
        c0 = add(add(const(F(201, 200)), scal(F(1, 2), ln64k(k))), ln8k(k))
        ok(b, c0[0] > 0, "c0(k) > 0 at k=%d" % k)
        for t in (F(3), F(301, 100), F(4), F(10), F(1000)):
            need = c0[1] + F(3, 2) * t * LN2[1]
            # exact a*(k) gives equality at t = 3 for k >= 34; the upper bracket is admissible
            ok(b, a_star_hi(k) * t >= need, "cheap requirement k=%d t=%s" % (k, t))
    # the merged constant 4.52 fails at k = 34 at t = 3 (rigorous lower bracket)
    need34 = add(add(const(F(201, 200)), scal(F(1, 2), ln64k(34))), ln8k(34))
    ok(b, need34[0] + F(9, 2) * LN2[0] > mut(F(452, 100) * 3, F(10 ** 6)), "4.52 t fails at k=34, t=3")


# ------------------------------------------------------------------ [K] kappa
def block_K():
    b = "K"
    ok(b, CB[0] >= CB_LB, "c_B >= 1/52500")
    ok(b, CB[1] < F(19055, 10 ** 9), "c_B < 1.9055e-5")
    # kappa_k = 4 a*(k)/(C c_B); smallest admissible C = 3e14 a*(k)/4.52 gives exactly the merged
    # 18.08/(3e14 c_B); every larger C gives less.  Use c_B >= 1/52500.
    kap_max = F(1808, 100) / (3 * 10 ** 14 * CB_LB)
    for k in range(2, 129):
        for ast in (a_star_lo(k), a_star_hi(k)):
            Cmin = F(3 * 10 ** 14) * ast / F(452, 100)
            kap = 4 * ast / (Cmin * CB_LB)
            ok(b, kap <= kap_max, "kappa_k <= merged value, k=%d" % k)
    ok(b, kap_max < mut(F(32, 10 ** 10), F(31, 10 ** 10)), "kappa < 3.2e-9 (value %.4e)" % float(kap_max))
    ok(b, kap_max < F(98, 225), "Corollary 1 of near-twin-narrow: kappa < 98/225")
    ok(b, 98 * kap_max <= F(1, 10 ** 6), "step-3b / M-ELL abort: 7 sqrt(2 kappa) <= 1e-3")
    ok(b, F(256, 9) * 2 * kap_max <= F(425, 10 ** 6) ** 2, "Theorem A: (16/3) sqrt(2 kappa) <= 4.25e-4")
    # DP abort factor (log2(2B)+1) sqrt(2 kappa)/B <= 9.6e-5 for B >= 3 (decreasing in B):
    # square both sides at B = 3 with log2 6 < 2.585
    ok(b, (F(3585, 1000)) ** 2 * 2 * kap_max / 9 <= F(96, 10 ** 6) ** 2, "DP abort factor at B=3")
    # near-twins at kappa_k are a subset of the merged ones: kappa_k <= kappa(3e14) as above, and
    # Corollary 2 of near-twin-narrow (B L > (98/225)/kappa) only gets larger: >= 1.377e8
    kap_exact = F(1808, 100) / (3 * 10 ** 14 * CB[0])
    ok(b, F(98, 225) / kap_exact >= F(1377, 10) * 10 ** 6 * mut(1, 10), "B L > 1.377e8 still valid")


# ------------------------------------------------------------------ [G] guards
def block_G():
    b = "G"
    # per-candidate Guard M: S passes iff C c_B |S|^4 t >= K_M k |S|^4 (X5(2) at B := |S|,
    # nL >= C c_B |S|^4 t, t >= 3): sufficient 3 C c_B >= K_M k; C = 17500 k K_M works.
    ok(b, 3 * CB_LB * 17500 == 1, "17500 = 52500/3")
    for k in (2, 16, 17, 18, 125, 128):
        C = F(17500 * k * KM)
        ok(b, 3 * C * CB[0] >= KM * k, "Guard M passes at C = 17500 k K_M, k=%d" % k)
        if MUTATE:
            ok(b, 3 * (C / 2) * CB[1] >= KM * k, "half the guard term would suffice, k=%d" % k)
    # C_SEP(k) = sup_{t>=3} 2 m_1/(1e-8 t), m_1 = ceil((ln 8k + t ln 2)/0.0162) <= g(t) + 1;
    # (g(t)+1)/t decreases in t, so sup <= 2 (g(3)+1)/(3e-8).
    for k in range(2, 129):
        g3 = (ln8k(k)[1] + 3 * LN2[1]) / F(162, 10000)
        ub = 2 * (g3 + 1) / (F(1, 10 ** 8) * 3)
        ok(b, ub <= F(372, 100) * 10 ** 10, "C_SEP(%d) <= 3.72e10" % k)
        if k <= 16:
            ok(b, ub <= F(29, 10) * 10 ** 10, "C_SEP(%d) <= 2.9e10" % k)
    # lower: at t = 3 exactly, ceil(g(3)) votes: C_SEP(128) >= 3.71e10 (the bound is tight)
    g3lo = (ln8k(128)[0] + 3 * LN2[0]) / F(162, 10000)
    m1 = -((-g3lo.numerator) // g3lo.denominator)
    ok(b, 2 * F(m1) / (F(3, 10 ** 8)) >= mut(F(371, 100), F(373, 100)) * 10 ** 10,
       "C_SEP(128) >= 3.71e10 (m_1 = %d at t = 3)" % m1)


# ------------------------------------------------------------------ [R] small constants
def R_table(k):
    """R(k) = 4 c_k/ln 2 + 18, c_k = 1.005 + ln(64k)/2 + ln(8k)."""
    c = add(add(const(F(201, 200)), scal(F(1, 2), ln64k(k))), ln8k(k))
    return add(div(scal(4, c), LN2), const(18))


def R_exact(k):
    """sup_{t>=3} 4((s+10)/2 + log2(8k) + t)/(t-2), s = ceil(t): the limit t -> 3+ is
    4(7 + 3 + log2 k + 3) = 52 + 4 log2 k."""
    return add(const(52), scal(4, log2_br(k)))


def R_3b(k):
    """Step 3b completeness: n_2 D_B >= theta + 1 + 2 ln(8k/delta) with theta = ln(64k/delta)
    and n_2 D_B >= C (t-2) ln 2/4:  C >= sup_t 4(ln 64k + 1 + 2 ln 8k + 3 t ln 2)/((t-2) ln 2)
    = 4(ln 64k + 1 + 2 ln 8k)/ln 2 + 36 (attained at t = 3; the constant part is positive)."""
    c = add(add(ln64k(k), const(1)), scal(2, ln8k(k)))
    return add(div(scal(4, c), LN2), const(36))


def block_R():
    b = "R"
    for k in range(2, 129):
        r = R_table(k)
        ok(b, r[1] <= mut(F(898, 10), F(890, 10)), "R(%d) <= 89.8" % k)
        # closed form 4.02/ln 2 + 42 + 6 log2 k
        cf = add(add(div(const(F(402, 100)), LN2), const(42)), scal(6, log2_br(k)))
        ok(b, abs(cf[0] - r[0]) < F(1, 10 ** 20), "closed form R(%d)" % k)
        e = R_exact(k)
        ok(b, e[1] <= 80 + F(1, 10 ** 20), "exact-phase constant 52 + 4 log2 k <= 80 at k=%d" % k)
        # i >= 4 pieces are smaller: 4(1.5 i + 8.5 + log2 k)/(i - 2) at i = 4 < value at i = 3
        lg = log2_br(k)[1]
        ok(b, 4 * (6 + F(17, 2) + lg) / 2 < 52 + 4 * log2_br(k)[0], "sup at t->3+ k=%d" % k)
        s = R_3b(k)
        ok(b, s[1] <= mut(F(174), F(100)), "step-3b constant R_3b(%d) <= 174" % k)
        ok(b, s[0] > r[1] and s[0] > e[1], "R_3b(%d) exceeds R(k) and 52+4log2k" % k)
    ok(b, R_table(16)[1] <= F(718, 10) and R_table(16)[0] > F(7179, 100), "R(16) = 71.80")
    ok(b, R_table(125)[1] <= F(896, 10), "R(125) <= 89.6")
    ok(b, F(1737, 10) < R_3b(128)[0] and R_3b(128)[1] < F(1738, 10), "R_3b(128) = 173.8")
    ok(b, F(1377, 10) < R_3b(16)[0] and R_3b(16)[1] < F(1379, 10), "R_3b(16) = 137.8")
    for j, want in ((4, 68), (5, 72), (6, 76), (7, 80)):
        e = R_exact(2 ** j)
        ok(b, e[0] <= want <= e[1] + F(1, 10 ** 20), "LO-P sup at k=2^%d is %d" % (j, want))


# ------------------------------------------------------------------ [C] C_LO and ranges
def C_LO_hi(k, km=KM):
    return max(F(3 * 10 ** 14) * a_star_hi(k) / F(452, 100), F(17500 * k * km),
               F(372, 100) * 10 ** 10, F(898, 10), F(80), F(174))


def C_LO_lo(k, km=KM):
    return max(F(3 * 10 ** 14) * a_star_lo(k) / F(452, 100), F(17500 * k * km))


def block_C():
    b = "C"
    for k in range(2, 18):
        ok(b, C_LO_lo(k) == C_LO_hi(k) == 3 * 10 ** 14, "C_LO(%d) = 3e14" % k)
    for k in range(18, 129):
        ok(b, C_LO_lo(k) == C_LO_hi(k) == 17500 * k * KM, "C_LO(%d) = 1.75e13 k" % k)
    ok(b, F(3 * 10 ** 14) * a_star_hi(128) / F(452, 100) <= F(3443, 1000) * 10 ** 14, "first term <= 3.443e14")
    # LO-CP range (1 - 1e-6)(1 - 1/C) C/R(k)
    def rng(C, R):
        C = F(C)
        return (1 - F(1, 10 ** 6)) * (1 - 1 / C) * C / R
    ok(b, rng(17500 * 128 * KM, F(898, 10)) >= mut(F(249, 10), F(26)) * 10 ** 12, "range 2.49e13 at C_LO(128)")
    ok(b, rng(3 * 10 ** 14, F(718, 10)) >= F(4178, 1000) * 10 ** 12, "range 4.178e12 at k<=16")
    # at the map's own k = 125 run at C = C_LO(125) the range is below 2.45e13
    ok(b, F(17500 * 125 * KM) / R_table(125)[0] < F(245, 10) * 10 ** 12, "C_LO(125)/R(125) < 2.45e13")
    # one-marginal automatic range L1'(k, C) = (49/225) C c_B/(a8(k) + 0.004)
    def a8(k):
        return add(scal(F(1, 3), add(ln8k(k), const(F(1, 2)))), LN2)
    ok(b, a8(16)[1] <= F(2478, 1000) and a8(128)[1] <= F(3171, 1000), "a8(16), a8(128)")
    L1 = lambda C, k: F(49, 225) * F(C) * CB_LB / (a8(k)[1] + F(4, 1000))
    ok(b, L1(3 * 10 ** 14, 16) >= 5 * 10 ** 8, "L1' >= 5.0e8 (k<=16, C=3e14)")
    ok(b, L1(17500 * 128 * KM, 128) >= F(29, 10) * 10 ** 9, "L1' >= 2.9e9 (k<=128, C=C_LO(128))")
    L1hi = lambda C, k: F(49, 225) * F(C) * CB[1] / (a8(k)[0] + F(4, 1000))
    ok(b, L1hi(17500 * 125 * KM, 125) < mut(F(29, 10), F(28, 10)) * 10 ** 9, "L1' < 2.9e9 at k=125, C=C_LO(125)")
    # requirement validity: sup_t (ln(8k/delta) + 1/2)/t at t = 3 (constant part positive)
    for k in range(2, 129):
        ok(b, ln8k(k)[0] + F(1, 2) > 0, "a8 sup at t=3 k=%d" % k)


# ------------------------------------------------------------------ [M] menu thresholds
def G0_over_C(k):
    """Theorem G floor at target delta/(8k): min over t >= 3, lcm >= 2 of
    (t-2) ln 2/(4((225/98)(t ln 2 + ln 8k + 1/2) + 1/(2 lcm^2))) -> t = 3, lcm = 2."""
    X = add(add(scal(3, LN2), ln8k(k)), const(F(1, 2)))
    den = add(scal(4 * F(225, 98), X), const(F(1, 2)))
    return div(LN2, den)


def QLC_over_C(k):
    """Corollary A two-point form at delta/(8k): ln 2 c_A/(4(3 ln 2 + ln 8k)) (t = 3)."""
    den = scal(4, add(scal(3, LN2), ln8k(k)))
    return div(scal(CA, LN2), den)


def rho_times_C(k):
    """Lemma TP at delta/(8k): 4(3 ln 2 + ln 8k + 0.001)/ln 2 (t = 3, decreasing in t)."""
    return div(scal(4, add(add(scal(3, LN2), ln8k(k)), const(F(1, 1000)))), LN2)


def QB_at(k, C):
    """Corollary A B^4 form: C c_B c_A/(2 a_A(k)), a_A(k) = ln 2 + ln(8k)/3."""
    aA = add(LN2, scal(F(1, 3), ln8k(k)))
    return F(C) * CB_LB * CA / (2 * aA[1])


def block_M():
    b = "M"
    # c_A: minimum at m = 5 and terms increasing beyond
    terms = [(2 * LAM * LAM) ** m / (8 * m * (1 + m * m)) for m in range(1, 200)]
    ok(b, min(terms) == terms[4] == CA, "c_A minimum at m = 5")
    ok(b, all(terms[i + 1] > terms[i] for i in range(4, 198)), "c_A terms increase for m >= 5")
    ok(b, F(15434, 10 ** 6) < CA < F(15435, 10 ** 6), "c_A = 0.015434")
    # reproduce the merged values at k <= 16, target delta/(4k) and delta/(8k)
    X4 = add(add(scal(3, LN2), ln_int(64)), const(F(1, 2)))
    g4 = div(LN2, add(scal(4 * F(225, 98), X4), const(F(1, 2))))
    ok(b, g4[0] >= F(111, 10000), "Theorem G floor 0.0111 C at delta/(4k), k<=16")
    ok(b, G0_over_C(16)[0] >= F(100, 10000), "G0' >= 0.0100 C at delta/(8k), k=16")
    ok(b, QLC_over_C(16)[0] >= F(385, 10 ** 6), "Q_LC' >= 3.85e-4 C at k=16")
    ok(b, rho_times_C(16)[1] <= F(4001, 100), "rho_LC' <= 40.01/C at k=16")
    # at k = 128 the merged k<=16 numbers are no longer valid (R-LK-2)
    ok(b, G0_over_C(128)[1] < mut(F(100, 10000), F(1, 10000)), "G0'(128) < 0.0100 C")
    ok(b, F(789, 100000) <= G0_over_C(128)[0] and G0_over_C(128)[1] < F(790, 100000), "G0'(128) = 0.00789 C")
    ok(b, QLC_over_C(128)[1] < F(386, 10 ** 6), "Q_LC'(128) < 3.86e-4 C")
    ok(b, F(296, 10 ** 6) <= QLC_over_C(128)[0] and QLC_over_C(128)[1] < F(297, 10 ** 6), "Q_LC'(128) = 2.96e-4 C")
    ok(b, rho_times_C(128)[0] > F(4001, 100), "rho_LC'(128) > 40.01/C")
    ok(b, rho_times_C(128)[1] <= F(5201, 100), "rho_LC'(128) <= 52.01/C")
    # monotone in k: the k = 128 values bound every k <= 128
    for k in range(2, 128):
        ok(b, G0_over_C(k)[0] >= G0_over_C(128)[1] and QLC_over_C(k)[0] >= QLC_over_C(128)[1]
           and rho_times_C(k)[1] <= rho_times_C(128)[0] + F(1, 10 ** 20), "monotone in k, k=%d" % k)
    ok(b, QB_at(128, 3 * 10 ** 14) >= F(146, 10) * 10 ** 6, "Q_B'(128) >= 1.46e7 at C = 3e14")
    ok(b, QB_at(128, 3 * 10 ** 14) < F(19, 10) * 10 ** 7 * mut(1, F(1, 100)), "Q_B'(128) < 1.9e7 (moved)")
    # Corollary CF1: 0.25 (1 - 5.4e-6)^m >= rho'(k)/C for m <= 5.2e6, every k <= 128, every
    # C >= C_LO(k) >= 3e14 a*(k)/4.52 (any K_M).  (1-x)^m >= exp(-m x/(1-x)).
    x = F(54, 10 ** 7)
    m = mut(52 * 10 ** 5, 60 * 10 ** 5)
    y = m * x / (1 - x)
    ehi = exp_br(y)[1]
    lhs = F(1, 4) / ehi
    worst = max(rho_times_C(k)[1] / (F(3 * 10 ** 14) * a_star_lo(k) / F(452, 100)) for k in range(2, 129))
    ok(b, lhs >= worst, "CF1 range m <= 5.2e6 holds for k <= 128 (lhs %.4e, worst %.4e)" % (float(lhs), float(worst)))


# ------------------------------------------------------------------ [T] aborts, K(L)
def Kexact(L):
    num = L * L * 3307 ** L
    den = 3136 ** L
    K = isqrt(num // den)
    while K * K * den < num:
        K += 1
    while K > 1 and (K - 1) * (K - 1) * den >= num:
        K -= 1
    return K


def block_T():
    b = "T"
    # n_2/|S| > 1e9 t at |S| > L: n_2 >= n/2 >= C c_B |S|^4 t/(2L), |S| >= L + 1 >= 3, C >= 3e14
    ok(b, F(3 * 10 ** 14) * CB_LB * 9 / 2 > 10 ** 9, "n_2/|S| > 1e9 t")
    for k in (2, 16, 125, 128):
        for t in (3, 10, 1000):
            # step 3b abort exp(-0.11 n_2/|S|) <= delta/(16 k^2)
            ok(b, F(11, 100) * 10 ** 9 * t >= t * LN2[1] + ln_int(16 * k * k)[1], "3b abort k=%d t=%d" % (k, t))
            # DP abort exp(-n_2/(3(log2(2|S|)+1))), |S| = 3 worst (n_2 >= 1e9 t |S|)
            ok(b, F(10 ** 9) * t * 3 / (3 * (F(2585, 1000) + 1)) >= t * LN2[1] + ln_int(16 * k * k)[1],
               "DP abort k=%d t=%d" % (k, t))
    # K(L) = ceil(L sqrt(V^L)) > 2.494e13 exactly from L = 906; L^2 V^L increasing, so K is
    # nondecreasing in L and the bound holds for every L >= 906
    hm = 2494 * 10 ** 10
    ok(b, Kexact(905) <= hm < Kexact(mut(906, 905)), "K(905) <= 2.494e13 < K(906)")
    ks = [Kexact(L) for L in range(900, 1001)]
    ok(b, all(ks[i] <= ks[i + 1] for i in range(len(ks) - 1)), "K nondecreasing 900..1000")


# ------------------------------------------------------------------ [F] family count
def block_F():
    b = "F"
    # H7^Q of x7-q3-506.md Sec. 2: (C_Q): |P| <= Q and every p in P has 4p + 2 <= L.
    # (C_Q) implies (C_{Q+1}), so H7^Q is nondecreasing in Q; the arms are added inside the same
    # extended branch (x7-residual Theorem 2.5, x7-tail Sec. 1).  Exhaustive small check:
    import itertools
    for L in range(6, 30):
        for size in range(0, 5):
            for Pset in itertools.combinations(range(1, 9), size):
                for Q in range(1, 6):
                    cq = len(Pset) <= Q and all(4 * p + 2 <= L for p in Pset)
                    cq1 = len(Pset) <= Q + 1 and all(4 * p + 2 <= L for p in Pset)
                    ok(b, (not cq) or cq1, "C_Q => C_{Q+1}")
    base = 30
    per_q = 5          # out_7^(Q) with four arms, counted separately as in the map's section 3.6
    k_map = base + per_q * 19
    ok(b, k_map == 125, "map count 30 + 5 x 19 = 125")
    ok(b, base + per_q * 20 > 128, "per-Q schedule: Q7 = 19 is the largest with k <= 128")
    # one extended branch at a single design value Q7 covers every H7^Q, Q <= Q7:
    for Q7 in (19, 100, 1021, 10 ** 6):
        k_single = base + mut(per_q, per_q * Q7)
        ok(b, k_single == 35 and k_single <= 128, "single-schedule family k = 35 at Q7 = %d" % Q7)


# ------------------------------------------------------------------ [L] list-size limit
def block_L():
    b = "L"
    # With Q = 2^(s+10) fixed in the code, the exact-phase soundness (k-1)/1024 does not depend
    # on C: LO-F fails its budget from k = 211 and LO-P from k = 130 at every C.  So "the
    # needed constant grows like log2 k" is not the binding obstruction.
    for k in (211, 300, 1000):
        # every term of the budget is independent of C
        ok(b, lof_budget(k) > mut(1, 10), "LO-F impossible at k=%d" % k)
    for k in (130, 200):
        ok(b, (k - 1) * (F(1, 1024) + F(1, 8 * k)) >= F(1, 4), "LO-P stated split fails at k=%d" % k)
    # LO-P's total budget 1/2 + (k-1)(1/1024 + 1/(8k)) <= 1 holds exactly up to k = 385, for every C
    lop_total = max(k for k in range(2, 2000) if F(1, 2) + (k - 1) * (F(1, 1024) + F(1, 8 * k)) <= 1)
    ok(b, lop_total == mut(385, 400), "LO-P total budget <= 1 exactly up to k = %d" % lop_total)
    # with Q_k = 2^(s+10+ceil(log2 k)) the exact soundness is <= delta/(1024 k) and the
    # exact-phase constant is 52 + 6 log2 k (limit t -> 3+ with s + 10 + log2 k):
    for j in range(1, 12):
        k = 2 ** j
        val = 4 * (F(4 + 10 + j, 2) + 3 + j + 3)
        ok(b, val == 52 + 6 * j, "modified-Q exact constant at k=2^%d" % j)


def main():
    blocks = [("B", block_B), ("A", block_A), ("K", block_K), ("G", block_G), ("R", block_R),
              ("C", block_C), ("M", block_M), ("T", block_T), ("F", block_F), ("L", block_L)]
    for name, fn in blocks:
        fn()
    if MUTATE:
        failed_blocks = sorted(set(f[1] for f in FAILS))
        print("mutations: %d failed checks of %d; blocks with failures: %s"
              % (len(FAILS), COUNT, "".join(failed_blocks)))
        print("FAIL (as intended under --mutate)")
        sys.exit(1)
    if FAILS:
        for f in FAILS[:40]:
            print("FAIL", f)
        print("FAILED: %d of %d checks" % (len(FAILS), COUNT))
        sys.exit(1)
    print("OK: %d checks passed (budget(128)=%.4f, <=1 up to k=210; a_c(128)=%.4f; R(128)=%.4f; "
          "R_3b(128)=%.2f; G0'(128)=%.5f C; Q_LC'(128)=%.3e C; rho'(128)=%.2f/C; family k=35 at any fixed Q7)"
          % (COUNT, float(lof_budget(128)), float(a_c(128)[0]), float(R_table(128)[0]),
             float(R_3b(128)[0]), float(G0_over_C(128)[0]), float(QLC_over_C(128)[0]),
             float(rho_times_C(128)[0])))


if __name__ == "__main__":
    main()
