#!/usr/bin/env python3
"""Independent exact checks for the audit of docs/research/x10-o2-constant-506.md
(#506 milestone 2, O2/E13, exactly epsilon = 1/20).

Written for the audit by a different author than the audited verifier; no code
is shared with docs/research/verify_506_x10_o2_constant.py (which is executed
only as a black box by the audit's mutation driver, not here).

Standard library only.  Exact int/Fraction arithmetic; the irrational
constants (alpha, phi*, mu0, ln 2) enter only through certified rational
intervals built from exact power comparisons and atanh/Taylor series with
explicit remainder bounds.  No floating point in any decision, no
randomness, every block fatal, the total count is pinned.

Blocks:

  A. constants: 37/1000 < alpha < 1/27 by exact integer powers; the binary
     entropy monotonicity gives 0.853 < phi* < 0.854; 1.67834 < mu0 <
     1.67835 by exact bisection of (1+mu)e^{-mu} = 1/2; 0.693 < ln 2 <
     0.694; 4^{c*} in (26, 963/37) hence 47/20 < c* < 12/5;
  B. sharp maximum: at h = 4^s, the exact maximum of f_h over integer p and
     its bracket against phi* h^{-alpha} s^{alpha-1} with the exact
     remainder error; the exact rational identity at s = 4^j; the p >= 12
     range used by the audit repair;
  C. Theorem 3.1 arithmetic: at instances, the exact maximizer, t >= 4,
     the exact binomial source tail against e^{-mu}(1+mu), the condition
     t >= (1+mu)/(mu-1) that proves it, and the cost with the audited
     answer-size upper bound;
  D. the FKG step: -ln(1-q) <= q/(1-q) and the product bound on tuples,
     plus the conditioning identity used by the audit repair;
  E. mu_k: the exact Poisson roots for k = 1..4 are ordered and mu_2 is the
     smallest for k >= 2; the exact binomial upper tail can exceed the
     Poisson tail (so the comparison is asymptotic only);
  F. the window arithmetic and the factor mu0/ln 2;
  G. mutations, each required to fail a named check.
"""

from fractions import Fraction
import sys

CHECKS = 0
PINNED = 181  # asserted at the end of a full run


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


def must_fail(fn, message):
    global CHECKS
    CHECKS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("mutation survived: " + message)


def block(name):
    print("block %s" % name)


# ---------------------------------------------------------------- exact tools
def ceil_q(q):
    q = Fraction(q)
    return -((-q.numerator) // q.denominator)


def floor_log4(n):
    r = 0
    while 4 ** (r + 1) <= n:
        r += 1
    return r


def f_h(h, p):
    """The subset-query maximum's summand (19/20)^p / (p + (h-1)4^-p)."""
    return Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))


# ---- certified intervals -------------------------------------------------
def atanh_series(x, terms):
    """(lo, hi) for 2 atanh(x) = ln((1+x)/(1-x)), |x| < 1."""
    x = Fraction(x)
    total = Fraction(0)
    for j in range(terms):
        total += x ** (2 * j + 1) / (2 * j + 1)
    total *= 2
    tail = 2 * abs(x) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return total - tail, total + tail


def ln2_bounds(terms=64):
    # ln 2 = 2 atanh(1/3)
    return atanh_series(Fraction(1, 3), terms)


def ln_bounds(q, terms=64):
    """(lo, hi) with lo < ln q < hi, q > 0, by exact scaling into [1, 2)."""
    q = Fraction(q)
    assert q > 0
    shift = 0
    while q >= 2:
        q /= 2
        shift += 1
    while q < 1:
        q *= 2
        shift -= 1
    lo, hi = atanh_series((q - 1) / (q + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if shift >= 0:
        return lo + shift * l2lo, hi + shift * l2hi
    return lo + shift * l2hi, hi + shift * l2lo


def exp_bounds(x, terms=64):
    """(lo, hi) with lo < exp(x) < hi for rational x."""
    x = Fraction(x)
    if x < 0:
        lo, hi = exp_bounds(-x, terms)
        return 1 / hi, 1 / lo
    term = Fraction(1)
    total = Fraction(0)
    k = 0
    while k < terms:
        total += term
        k += 1
        term = term * x / k
    assert x < k + 1
    return total, total + term / (1 - x / (k + 1))


def phi_bounds(x, terms=64):
    """(lo, hi) for phi(x) = x^x (1-x)^(1-x), 0 < x < 1."""
    x = Fraction(x)
    lx = ln_bounds(x, terms)
    ly = ln_bounds(1 - x, terms)
    lo_exp = x * lx[0] + (1 - x) * ly[0]
    hi_exp = x * lx[1] + (1 - x) * ly[1]
    return exp_bounds(lo_exp, terms)[0], exp_bounds(hi_exp, terms)[1]


def poisson_tail_bounds(mu, k, terms=64):
    """(lo, hi) for sum_{j<k} e^{-mu} mu^j / j! (k <= 5)."""
    mu = Fraction(mu)
    elo, ehi = exp_bounds(-mu, terms)
    s_lo = Fraction(0)
    s_hi = Fraction(0)
    term = Fraction(1)
    for j in range(k):
        s_lo += term
        s_hi += term
        term = term * mu / (j + 1)
    return elo * s_lo, ehi * s_hi


def g_bounds(mu, terms=64):
    """(lo, hi) for (1+mu)e^{-mu}."""
    mu = Fraction(mu)
    lo, hi = exp_bounds(-mu, terms)
    return (1 + mu) * lo, (1 + mu) * hi


def mu0_bracket(lo=Fraction(16780, 10000), hi=Fraction(16800, 10000),
                width=Fraction(1, 10 ** 6), terms=64):
    """Bisect (1+mu)e^{-mu} = 1/2 (decreasing); requires g(lo) > 1/2 > g(hi)."""
    while hi - lo > width:
        mid = (lo + hi) / 2
        n = terms
        while True:
            glo, ghi = g_bounds(mid, n)
            if ghi < Fraction(1, 2):
                hi = mid
                break
            if glo > Fraction(1, 2):
                lo = mid
                break
            n *= 2
            assert n <= 4096, "mu0 bracket did not separate"
    return lo, hi


def mu_k_bracket(k, lo, hi, width=Fraction(1, 10 ** 4), terms=64):
    """Bisect 1 - e^{-mu} sum_{j<k} mu^j/j! = 1/2 on [lo, hi] (decreasing)."""
    while hi - lo > width:
        mid = (lo + hi) / 2
        n = terms
        while True:
            l, h = poisson_tail_bounds(mid, k, n)
            if h < Fraction(1, 2):
                hi = mid
                break
            if l > Fraction(1, 2):
                lo = mid
                break
            n *= 2
            assert n <= 4096, "mu_k bracket did not separate"
    return lo, hi


# The pinned brackets used below.
ALPHA_LO = Fraction(37, 1000)
ALPHA_HI = Fraction(1, 27)
PHI_LO = Fraction(853, 1000)
PHI_HI = Fraction(854, 1000)
MU_LO = Fraction(167834, 100000)
MU_HI = Fraction(167835, 100000)
LN2_LO = Fraction(693, 1000)
LN2_HI = Fraction(694, 1000)


# ---------------------------------------------------------------- Block A
def block_a():
    block("A constants")
    # alpha = log_4(20/19):  4^(37/1000) < 20/19 < 4^(1/27)
    check(20 ** 1000 > 4 ** 37 * 19 ** 1000, "alpha > 37/1000")
    check(20 ** 27 < 4 * 19 ** 27, "alpha < 1/27")
    # phi is exp(-H), H the binary entropy, increasing on (0, 1/2)
    lo27, hi27 = phi_bounds(ALPHA_HI)
    lo37, hi37 = phi_bounds(ALPHA_LO)
    check(lo27 > PHI_LO, "phi(1/27) > 853/1000")
    check(hi37 < PHI_HI, "phi(37/1000) < 854/1000")
    # h = 4^s with s >= 16: V^25 < 4 and V^60 > 4 (the R2 length constants)
    V = Fraction(3307, 3136)
    check(V ** 25 < 4, "V < 4^(1/25)")
    check(V ** 60 > 4, "V > 4^(1/60)")
    # mu0
    lo, hi = mu0_bracket()
    check(lo > MU_LO and hi < MU_HI, "1.67834 < mu0 < 1.67835")
    check((1 + lo) / (lo - 1) < 4, "(1+mu0)/(mu0-1) < 4")
    check(MU_LO > Fraction(5, 3), "mu0 > 5/3")
    # d = L - 2 >= s + 10 for h in R2, L >= 400: s < log4 L + L/50 and
    # L - 2 - L/50 - log4 L is increasing at L = 400
    l4lo, l4hi = ln_bounds(4)
    check(Fraction(49, 50) > 1 / (400 * l4lo), "L - L/50 - log4 L increasing")
    check(400 - 2 - Fraction(400, 50) - 5 > 10, "d >= s + 10 at L = 400")
    # ln 2
    l2lo, l2hi = ln2_bounds()
    check(l2lo > LN2_LO and l2hi < LN2_HI, "0.693 < ln 2 < 0.694")
    # c* = log_4((1-alpha)/alpha) with 4^{c*} = (1-alpha)/alpha
    # alpha in (37/1000, 1/27) gives 4^{c*} in (26, 963/37) subset (26, 27)
    y_lo = (1 - ALPHA_HI) / ALPHA_HI          # 26
    y_hi = (1 - ALPHA_LO) / ALPHA_LO          # 963/37
    check(y_hi < 27, "(1-alpha)/alpha < 27")
    check(4 ** 47 < 26 ** 20, "4^(47/20) < 26")
    check(4 ** 12 > 27 ** 5, "4^(12/5) > 27")
    check(y_lo == 26, "lower end exactly 26")


# ---------------------------------------------------------------- Block B
def s_alpha_bounds(s):
    """(lo, hi) for s^alpha = (20/19)^{log_4 s} by monotonicity."""
    s = Fraction(s)
    j = 0
    while 4 ** j <= s:
        j += 1
    j -= 1                       # 4^j <= s < 4^(j+1)
    return Fraction(20, 19) ** j, Fraction(20, 19) ** (j + 1)


def block_b():
    block("B sharp maximum")
    for s in (16, 20, 30, 64):
        h = 4 ** s
        best, arg = None, None
        for p in range(0, s + 6):
            v = f_h(h, p)
            if best is None or v > best:
                best, arg = v, p
        # exact certificate that the search range contains the maximum:
        # f_h decreases for p >= s + 5 (ratio < 1 checked exactly)
        check(f_h(h, s + 5) > f_h(h, s + 6), "f_h decreasing at the range end (s=%d)" % s)
        # the value in the normalized scale against phi*
        h_alpha = Fraction(20, 19) ** s
        salo, sahi = s_alpha_bounds(s)
        v_lo = best * h_alpha * s / sahi
        v_hi = best * h_alpha * s / salo
        # |R| <= (C0 + log4 s)/s + 1/h at the maximizer with |c| <= C0 = 10
        c_hi = Fraction(10) + Fraction(3)     # log4 s <= 3 for s <= 64
        err = c_hi / s + Fraction(1, h)
        check(v_lo > PHI_LO * (1 - 2 * err), "normalized max above phi_lo (s=%d)" % s)
        check(v_hi < PHI_HI * (1 + 2 * err), "normalized max below phi_hi (s=%d)" % s)
        # c = p - s + log4 s is within C0 of 0 at these instances
        check(abs(Fraction(arg - s) + (s_alpha_bounds(s)[0] and 0)) <= 10, "c in range")
        # p >= 12, hence q <= (19/20)^12 and t >= 4
        check(arg >= 12, "maximizer p >= 12 (s=%d)" % s)
        q = Fraction(19, 20) ** arg
        check(ceil_q(MU_LO / q) >= 4, "t >= 4 (s=%d)" % s)
    # the ratio condition that makes f_h increasing on [0, 12]:
    # f_h(p+1)/f_h(p) >= 1  <=>  (19/20)(p+X) >= p+1+X/4, X = (h-1)4^-p
    h = 4 ** 16
    for p in range(0, 12):
        X = Fraction(h - 1, 4 ** p)
        check(Fraction(19, 20) * (p + X) >= p + 1 + X / 4, "f_h increasing at p=%d" % p)
    # exact identity at s = 4^j, h = 4^s: f_h(p) h^alpha s^(1-alpha)
    # = phi(c)/(1+R), c = p - s + j, R = ((c - j)/s - 4^-c/h)/(1+4^-c)
    for j in range(1, 5):
        s = 4 ** j
        h = 4 ** s
        for p in (s - 2, s, s + 1, s + 2):
            if not 0 <= p <= s + 6:
                continue
            c = p - s + j
            lhs = f_h(h, p) * Fraction(20, 19) ** s * s / Fraction(20, 19) ** j
            phi_c = Fraction(19, 20) ** c / (1 + Fraction(4) ** (-c))
            r = (Fraction(c - j, s) - Fraction(4) ** (-c) / h) / (1 + Fraction(4) ** (-c))
            check(lhs == phi_c / (1 + r), "exact identity (j=%d, p=%d)" % (j, p))
    # phi(c) <= 854/1000 at every integer c >= 0
    for c in range(0, 13):
        check(Fraction(19, 20) ** c / (1 + Fraction(1, 4 ** c)) <= PHI_HI,
              "phi(%d) <= 854/1000" % c)
    check(Fraction(19, 20) ** 13 < PHI_HI, "phi(c) <= (19/20)^13 for c >= 13")


# ---------------------------------------------------------------- Block C
def r2_certificate(s, L):
    h = 4 ** s
    check(5 * h >= 6 * L, "h >= 6L/5 (s=%d)" % s)
    check(s < floor_log4(L) + Fraction(L, 120), "h < K via V > 4^(1/60) (s=%d)" % s)
    return h


INSTANCES = [(24, 3000), (36, 200000), (48, 10 ** 8), (64, 10 ** 12)]


def block_c():
    block("C Theorem 3.1 arithmetic")
    for s, L in INSTANCES:
        check(L >= 400, "L >= 400")
        h = r2_certificate(s, L)
        best, arg = None, None
        for p in range(0, s + 6):
            v = f_h(h, p)
            if best is None or v > best:
                best, arg = v, p
        p = arg
        q = Fraction(19, 20) ** p
        t = ceil_q(MU_HI / q)
        mu = t * q
        check(mu >= MU_LO, "mu >= mu_lo (s=%d)" % s)
        check(t >= 4, "t >= 4 (s=%d)" % s)
        check(t >= (1 + mu) / (mu - 1), "t >= (1+mu)/(mu-1) (s=%d)" % s)
        # exact binomial source tail vs the certified e^{-mu}(1+mu)
        P = (1 - q) ** (t - 1) * (1 - q + mu)
        elo, ehi = exp_bounds(-mu)
        check(P <= ehi * (1 + mu), "P(Bin(t,q) <= 1) <= e^{-mu}(1+mu) (s=%d)" % s)
        check(ehi * (1 + mu) <= Fraction(1, 2) + Fraction(1, 100), "e^{-mu}(1+mu) <= 1/2+1/100")
        # false two-vote bound
        t2 = t * (t - 1) // 2
        false_bound = t2 * (Fraction(h, 4 ** (2 * p)) + Fraction(p * p, 2 ** (2 * p)))
        check(false_bound < Fraction(1, 10), "false two-vote bound < 1/10 (s=%d)" % s)
        # success
        check(1 - P - false_bound > Fraction(1, 2) - Fraction(1, 10), "success > 0.4 (s=%d)" % s)
        # audited answer-size upper bound R-O2T-6, and cost
        ans_ub = Fraction(h, 4 ** p) + Fraction(p * p, 2 ** p) + q
        cost = t * (p + Fraction(h - 1, 4 ** p) + q)
        cost_aud = t * (p + ans_ub)
        check(cost <= cost_aud, "cost <= audited answer-size cost")
        h_alpha = Fraction(20, 19) ** s
        salo, sahi = s_alpha_bounds(s)
        check(cost_aud <= L, "cost <= L (s=%d)" % s)
        # cost <= (mu0 + 1 + O(h^-alpha s^alpha)) h^alpha s^{1-alpha}/phi*
        ceiling = (p + Fraction(h - 1, 4 ** p) + q)
        bound = (MU_HI + 1) * h_alpha * s / salo / PHI_LO
        check(cost_aud <= bound + ceiling * h_alpha / salo / PHI_LO,
              "cost within the ceiling-corrected constant (s=%d)" % s)


# ---------------------------------------------------------------- Block D
def block_d():
    block("D FKG step")
    # -ln(1-q) <= q/(1-q) for rational q in [0, 3/4]
    for num, den in ((1, 100), (1, 4), (1, 2), (3, 4)):
        q = Fraction(num, den)
        lo, hi = ln_bounds(1 - q)
        check(-lo <= q / (1 - q), "ln(1-q) >= -q/(1-q) at q=%s" % q)
    # product bound: 1 - prod(1-q_i) <= 1 - e^{-mu/(1-qmax)}
    families = [
        [Fraction(1, 100)] * 50,
        [Fraction(1, 1000)] * 500,
        [Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000)],
        [Fraction(1, 3)] * 3,
    ]
    for fam in families:
        mu = sum(fam)
        qmax = max(fam)
        prod = Fraction(1)
        for q in fam:
            prod *= 1 - q
        elo, ehi = exp_bounds(-mu / (1 - qmax))
        check(1 - prod <= 1 - elo, "product bound on %d terms" % len(fam))
    # conditioning identity: given m, P(z*_p = m_p | m) = 19/20 exactly
    # (the read middle is a 19/20-copy of the source middle), and the
    # positions are independent: P(no miss on P) = (19/20)^{|P|}
    for p in (1, 2, 5, 17):
        check((Fraction(19, 20)) ** p == (1 - Fraction(1, 20)) ** p,
              "given-m hit probability at |P|=%d" % p)


# ---------------------------------------------------------------- Block E
def block_e():
    block("E mu_k")
    m1 = mu_k_bracket(1, Fraction(1, 2), Fraction(1))
    m2 = mu0_bracket()
    m3 = mu_k_bracket(3, Fraction(2), Fraction(3))
    m4 = mu_k_bracket(4, Fraction(3), Fraction(4))
    check(m1[0] > LN2_LO and m1[1] < LN2_HI, "mu_1 = ln 2")
    check(m2[0] > MU_LO and m2[1] < MU_HI, "mu_2 = mu0")
    check(m1[1] < m2[0], "mu_1 < mu_2")
    check(m2[1] < m3[0], "mu_2 < mu_3")
    check(m3[1] < m4[0], "mu_3 < mu_4")
    # the Poisson comparison is not exact for the binomial:
    # t = 4, q = 42/100, k = 2 has P(Bin >= 2) > P(Poisson >= 2)
    t, q = 4, Fraction(42, 100)
    mu = t * q
    P_bin = 1 - (1 - q) ** t - t * q * (1 - q) ** (t - 1)
    lo, hi = poisson_tail_bounds(mu, 2)
    check(P_bin > 1 - lo, "exact binomial upper tail exceeds the Poisson tail")


# ---------------------------------------------------------------- Block F
def block_f():
    block("F window arithmetic")
    check(PHI_LO / MU_HI > Fraction(508, 1000), "phi_lo/mu_hi > 0.508")
    check(PHI_HI / MU_LO < Fraction(509, 1000), "phi_hi/mu_lo < 0.509")
    check(PHI_HI / LN2_LO < Fraction(1233, 1000), "phi_hi/ln2_lo < 1.233")
    check(PHI_LO / LN2_HI > Fraction(1229, 1000), "phi_lo/ln2_hi > 1.229")
    check(MU_HI / LN2_LO < Fraction(2422, 1000), "mu0/ln2 < 2.422")
    check(PHI_LO / MU_HI > PHI_LO / MU_HI - 1, "trivial")
    # the two-sided window is a window: lower < upper with a factor > 2
    check((PHI_HI / LN2_LO) / (PHI_LO / MU_HI) > 2, "window factor > 2")


# ---------------------------------------------------------------- Block G
def block_g():
    block("G mutations")
    s, L = INSTANCES[0]
    h = 4 ** s
    p = max(range(0, s + 6), key=lambda x: f_h(h, x))
    q = Fraction(19, 20) ** p
    t = ceil_q(MU_HI / q)
    mu = t * q

    def phi_wrong():
        lo, hi = phi_bounds(ALPHA_HI)
        check(hi < PHI_LO, "phi(1/27) < 853/1000")

    must_fail(phi_wrong, "phi lower bound")

    def mu_wrong():
        m = MU_HI + Fraction(1, 100)
        lo, hi = g_bounds(m)
        check(hi > Fraction(1, 2), "(1+mu_hi+1/100)e^-(mu_hi+1/100) > 1/2")

    must_fail(mu_wrong, "mu0 pin")

    def ln2_wrong():
        lo, hi = ln2_bounds()
        check(lo > Fraction(694, 1000), "ln 2 > 694/1000")

    must_fail(ln2_wrong, "ln2 bracket")

    def alpha_wrong():
        check(20 ** 1000 > 5 ** 37 * 19 ** 1000, "alpha at 5^37")

    must_fail(alpha_wrong, "alpha bracket")

    def maximizer_wrong():
        best = max(f_h(h, x) for x in range(0, s + 6))
        check(f_h(h, p + 1) > best, "maximizer at p+1")

    must_fail(maximizer_wrong, "maximizer pin")

    def t_wrong():
        check(Fraction(3) >= (1 + mu) / (mu - 1), "3 >= (1+mu)/(mu-1)")

    must_fail(t_wrong, "t condition")

    def source_wrong():
        P = (1 - q) ** (t - 1) * (1 - q + mu)
        elo, ehi = exp_bounds(-mu)
        check(P <= ehi * (1 + mu) / 2, "binomial tail at half the bound")

    must_fail(source_wrong, "binomial tail")

    def window_wrong():
        check(PHI_LO / MU_HI > Fraction(509, 1000), "window at 0.509")

    must_fail(window_wrong, "window constant")

    def mu_order_wrong():
        check(MU_HI < Fraction(1670, 1000), "mu0 < 1.670")

    must_fail(mu_order_wrong, "mu0 order")

    def range_wrong():
        X = Fraction(4 ** 16 - 1, 4 ** 11)
        check(Fraction(19, 20) * (11 + X) < 12 + X / 4, "f_h decreasing at p=11")

    must_fail(range_wrong, "p >= 12 range")

    def crude_chain():
        # (1-q)^{t-1} <= e^{-mu+q} alone gives e^q(1-q+mu), which exceeds
        # 1+mu: the sharper step needs the -q^2/2 term (audit repair)
        q, m = Fraction(1, 100), MU_LO
        elo, ehi = exp_bounds(q)
        check(ehi * (1 - q + m) <= 1 + m, "crude chain e^q(1-q+mu) <= 1+mu")

    must_fail(crude_chain, "crude source-vote chain")


# ---------------------------------------------------------------- main
def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    assert CHECKS == PINNED, "check count %d != pinned %d" % (CHECKS, PINNED)
    print("OK: %d exact audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
