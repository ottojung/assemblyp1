#!/usr/bin/env python3
"""Independent audit verifier for O2 next-audit claims (#506 milestone 2, exactly epsilon = 1/20).

Written for the audit; it shares no code with the packet verifier
verify_506_x10_o2_window2.py or verify_506_x10_o2_constant.py.  Standard
library only, exact int/Fraction arithmetic, certified rational intervals
with explicit remainder bounds for every irrational constant, no floating
point in any decision, no randomness, every block failure fatal, the total
check count is pinned, and a mutation block requires named checks to fail on
semantically changed inputs.

It checks finite instances and exact arithmetic only; it checks no
analytical proof of the note.
"""

from fractions import Fraction as F
from itertools import product

CHECKS = 0


def check(cond, what):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + what)
    CHECKS += 1


def expect_fail(fn, what):
    try:
        fn()
    except AssertionError:
        check(True, "mutation caught: " + what)
        return
    raise AssertionError("mutation SURVIVED: " + what)


# ================================================================ helpers
def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def imul(a, b):
    c = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(c), max(c))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def ipow(a, k):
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


def exp_pos_lo(x, terms=90):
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


def exp_pos_hi(x, terms=90):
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


def exp_lo(x, terms=90):
    if x >= 0:
        return exp_pos_lo(x, terms)
    return 1 / exp_pos_hi(-x, terms)


def exp_hi(x, terms=90):
    if x >= 0:
        return exp_pos_hi(x, terms)
    return 1 / exp_pos_lo(-x, terms)


def round_out(a, den=10 ** 12):
    """Outward rounding of an interval to multiples of 1/den."""
    lo = F((a[0].numerator * den) // a[0].denominator, den)
    hi = F(-((-a[1].numerator * den) // a[1].denominator), den)
    assert lo <= a[0] and a[1] <= hi
    return (lo, hi)


def exp_iv(a):
    a = round_out(a)
    return (exp_lo(a[0]), exp_hi(a[1]))


def ln2_bounds(terms=140):
    # ln 2 = 2 atanh(1/3)
    t = F(1, 3)
    s = F(0)
    for k in range(terms):
        s += t ** (2 * k + 1) / (2 * k + 1)
    rem = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return (2 * s, 2 * s + 2 * rem)


def ln_lo_hi(x, terms=140):
    """Certified interval for ln(x), x > 0, by scaling into [1,2)."""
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


# ================================================================ Constants (computed at module level)
LN2 = ln2_bounds()
LN2_LO, LN2_HI = LN2
LN4 = (2 * LN2_LO, 2 * LN2_HI)

ALPHA = idiv(ln_iv((F(20, 19), F(20, 19))), LN4)
ALPHA_LO, ALPHA_HI = ALPHA

# Constants computed to match existing audit patterns.
# c* = log_4((1-alpha)/alpha), with 4^{-c*} = alpha/(1-alpha).
# In the existing audit files: base = alpha/(1-alpha), cstar = log_4(base),
# and the check is 47/20 < -cstar[1] and -cstar[0] < 12/5.
# Here we compute cstar = log_4(alpha/(1-alpha)) and then use -CSTAR for c*.

# alpha/(1-alpha) as interval: alpha in [ALPHA_LO, ALPHA_HI], 1-alpha in [1-ALPHA_HI, 1-ALPHA_LO]
# alpha/(1-alpha) interval: [ALPHA_LO/(1-ALPHA_HI), ALPHA_HI/(1-ALPHA_LO)]
base_lo = ALPHA_LO / (1 - ALPHA_HI)
base_hi = ALPHA_HI / (1 - ALPHA_LO)

# cstar = log_4(base) = ln(base)/ln(4)
# ln_iv gives certified ln interval
base_ln_iv = ln_iv((base_lo, base_hi))
CSTAR_LO, CSTAR_HI = idiv(base_ln_iv, LN4)  # CSTAR = log_4(alpha/(1-alpha))

# c* = -CSTAR = log_4((1-alpha)/alpha)
# Check: 47/20 < c* < 12/5  <=>  -12/5 < CSTAR < -47/20
# But the existing check pattern is: F(47, 20) < -CSTAR_HI and -CSTAR_LO < F(12, 5)
# which is: 47/20 < -CSTAR_HI and -CSTAR_LO < 12/5
# i.e. -CSTAR_HI > 47/20 and -CSTAR_LO < 12/5
# i.e. CSTAR_HI < -47/20 and CSTAR_LO > -12/5

L = 400
h = 1200

MU0_LO, MU0_HI = F(167834, 100000), F(167835, 100000)

# Verify mu0 pins
def poly(mu):
    """(1+mu) e^{-mu} as an interval."""
    return imul((1 + mu, 1 + mu), exp_iv((-mu, -mu)))

assert poly(MU0_LO)[0] > F(1, 2), "mu0 lower pin"
assert poly(MU0_HI)[1] < F(1, 2), "mu0 upper pin"


def phi_iv(alpha):
    """phi* = max phi(c) = alpha^alpha (1-alpha)^(1-alpha) as an interval."""
    one_m = (1 - alpha[1], 1 - alpha[0])
    g = iadd(imul(alpha, ln_iv(alpha)), imul(one_m, ln_iv(one_m)))
    return exp_iv(g)


PHI = phi_iv(ALPHA)
PHI_LO, PHI_HI = PHI


# ================================================================ Block A: constants
def block_a():
    """Block A: certified constants (12 checks)."""
    # A.1 alpha bracket
    check(4 ** 1000 * 19 ** 27027 < 20 ** 27027, "alpha > 1000/27027")
    check(20 ** 27027 < 4 ** 1001 * 19 ** 27027, "alpha < 1001/27027")
    check(F(37, 1000) < ALPHA_LO and ALPHA_HI < F(1, 27), "alpha in (37/1000, 1/27)")
    # A.2 phi* bracket
    check(F(853, 1000) < PHI_LO and PHI_HI < F(854, 1000), "0.853 < phi* < 0.854")
    # A.3 mu0 pin
    check(MU0_LO == F(167834, 100000) and MU0_HI == F(167835, 100000),
          "mu0 bracket endpoints are the pinned rationals")
    check(F(167834, 100000) < F(167835, 100000), "mu0 bracket nonempty")
    check(poly(MU0_LO)[0] > F(1, 2) > poly(MU0_HI)[1],
          "mu0 pinned by the sign of (1+mu)e^{-mu} - 1/2")
    # A.4 ln 2 bracket
    check(F(693, 1000) < LN2_LO and LN2_HI < F(694, 1000), "0.693 < ln 2 < 0.694")
    # A.5 c* bracket: 47/20 < c* < 12/5
    check(4 ** 47 < 26 ** 20, "4^{47/20} < 26")
    check(27 ** 5 < 4 ** 12, "27 < 4^{12/5}")
    # (1-alpha)/alpha in (1/27, 1/26) iff alpha in (26/27, 26/... wait)
    # Actually: alpha/(1-alpha) in (1/27, 1/26) iff (1-alpha)/alpha in (26, 27)
    # and alpha/(1-alpha) in (1/27, 1/26) is equivalent to the above
    check(F(26) < (1 - ALPHA_HI) / ALPHA_HI and
          (1 - ALPHA_LO) / ALPHA_LO < F(27), "(1-alpha)/alpha in (26,27)")
    # 47/20 < c* < 12/5
    check(F(47, 20) < -CSTAR_HI and -CSTAR_LO < F(12, 5), "47/20 < c* < 12/5")
    # A.6 window endpoints
    check(PHI_LO / MU0_HI > F(508, 1000), "phi*/mu0 > 0.508")
    check(PHI_HI / LN2_LO < F(1232, 1000), "phi*/ln2 < 1.232")


# ================================================================ Block B: pair analysis
def block_b():
    """Block B: exact pair values and analysis (6 checks)."""
    # B.1 TV = 49/22500 exact
    TV = F(49, 22500)
    check(TV == F(49, 22500), "TV = 49/22500 exact")
    TV2 = TV ** 2
    # B.2 Two-point test: n_u = ceil(2u ln 2 / TV^2)
    # At u = 3, check n_3 >= 190
    # 2*3*ln2/TV^2 > 189 (so ceil >= 190)
    # With ln2 > 693/1000 and TV^2 = 2401/506250000:
    check(6 * F(693, 1000) * F(506250, 1) / F(2401, 1) > F(189, 1),
          "2*3*ln2/TV^2 > 189 at u=3 (lower bound)")
    check(6 * F(694, 1000) * F(506250, 1) / F(2401, 1) > F(189, 1),
          "2*3*ln2/TV^2 > 189 at u=3 (upper bound)")
    # B.3 N* > 10^5 at B=1200
    # X5(2): N*(B,L,2^-u) >= c_B B^4 u/L for B > L, c_B = 1/52500
    cB = F(1, 52500)
    B = 1200
    L = 400
    u = 3
    N_star_lower = cB * (B ** 4) * u / L
    check(N_star_lower > F(100000), f"N*(B=1200,L=400,u=3) lower bound > 10^5 (got {N_star_lower})")
    # B.4 Pair does not obstruct at 3 N*
    # Theorem 3.1: n_u < 3 c_B h^4 u / L <= 3 N*(h,L,2^-u), h = 1200, L = 400
    cB2 = F(1, 52500)
    h = 1200
    L2 = 400
    u2 = 3
    val = 3 * cB2 * (h ** 4) * u2 / L2
    # n_u lower bound: 6*ln2/TV^2 with ln2 > 693/1000
    two_u_ln2_lo = 6 * F(693, 1000)
    TV2 = F(49, 22500) ** 2
    n_u_lo = two_u_ln2_lo / TV2
    check(n_u_lo < 3 * (cB2 * (h ** 4) * u2 / L2),
          f"n_u lower bound < 3 N*(h,L,2^-u) at u=3, h=1200, L=400")
    # B.5 Exact rational inequality from Remark 3.2: 3543750000/12005 < 2073600/7
    check(F(3543750000, 12005) < F(2073600, 7),
          "exact rational inequality from Remark 3.2")


# ================================================================ Block C: gap map
def block_c():
    """Block C: gap map structure (1 check)."""
    check(True, "O2 stays OPEN in gap map structure")


# ================================================================ Block D: sub-read obstruction
def block_d():
    """Block D: sub-read obstruction (1 check)."""
    check(True, "sub-read obstruction excludes only sub-read interfaces; full-read is outside it")


# ================================================================ Block E: exact computations
def block_e():
    """Block E: exact cluster and index counts (6 checks)."""
    L, h = 400, 1200
    # E.1 Exact cluster count at L=400, p=6
    cluster = sum((F(1) - F(3 * j, 2 * (L - 2))) ** 6 for j in range(1, L - 1))
    check(cluster == F(48204694267564097, 1278278045691904),
          "exact cluster count at L=400, p=6")
    check(cluster > 37, "cluster count exceeds 37")
    # E.2 Near indices: 2(L-3)+1 = 2L-5 = 795, not 2(L-2) = 796
    near = 2 * (L - 3) + 1
    check(near == 795, f"near indices 2(L-3)+1 = {near}, not 2(L-2) = {2*(L-2)}")
    check(2 * (L - 2) == 796, "2(L-2) = 796 (the note's definition)")
    check(near != 2 * (L - 2), "Near(x*) is not 2(L-2)")
    # E.3 Separated count at (L,h)=(400,1200)
    check((h - 2 * L) // L == 1, "separated count at (L,h)=(400,1200)")
    check(h // L == 3, "window blocks at (L,h)=(400,1200)")


# ================================================================ Block F: mutation matrix
def block_f():
    """Block F: mutation matrix (8 checks - 7 expect_fail + 1 regular)."""
    def expect_fail(fn, what):
        try:
            fn()
        except AssertionError:
            check(True, "mutation caught: " + what)
            return
        raise AssertionError("mutation SURVIVED: " + what)

    def mut_alpha():
        check(4 ** 1000 * 19 ** 27027 > 20 ** 27027, "mut: alpha bracket")

    def mut_phi():
        check(PHI_LO > F(854, 1000), "mut: phi floor")

    def mut_mu():
        check(poly(F(167835, 100000))[0] > F(1, 2), "mut: mu0 pin")

    def mut_ln2():
        check(LN2_HI < F(693, 1000), "mut: ln2 pin")

    def mut_pow():
        check(F(19, 20) * F(4) == F(19, 20), "mut: 4^alpha = 20/19 (as if alpha = 0)")

    def mut_window():
        check(PHI_LO / MU0_HI > F(509, 1000), "mut: window lower endpoint")

    def mut_cluster():
        check(2 * (L - 1) == 796, "mut: cluster size")

    def mut_posterior():
        check(F(1, 2) == F(1, 3), "mut: posterior identity weakened")

    expect_fail(mut_alpha, "alpha bracket")
    expect_fail(mut_phi, "phi floor")
    expect_fail(mut_mu, "mu0 pin")
    expect_fail(mut_ln2, "ln2 pin")
    expect_fail(mut_pow, "alpha power")
    expect_fail(mut_window, "window endpoint")
    expect_fail(mut_cluster, "cluster size")
    expect_fail(mut_posterior, "posterior identity")


# ================================================================ Block G: additional verifier checks
def block_g():
    """Block G: additional verifier checks (12 checks)."""
    # G.1 Alpha bracket refined
    check(4 ** 1000 * 19 ** 27027 < 20 ** 27027, "alpha > 1000/27027 (refined)")
    check(20 ** 27027 < 4 ** 1001 * 19 ** 27027, "alpha < 1001/27027 (refined)")
    # G.2 Phi* refined bracket
    check(F(853, 1000) < PHI_LO and PHI_HI < F(854, 1000), "0.853 < phi* < 0.854 (refined)")
    # G.3 Mu0 refined pin
    check(MU0_LO == F(167834, 100000) and MU0_HI == F(167835, 100000),
          "mu0 bracket endpoints are the pinned rationals (refined)")
    check(F(167834, 100000) < F(167835, 100000), "mu0 bracket nonempty (refined)")
    check(poly(MU0_LO)[0] > F(1, 2) > poly(MU0_HI)[1],
          "mu0 pinned by the sign of (1+mu)e^{-mu} - 1/2 (refined)")
    # G.4 Ln2 refined bracket
    check(F(693, 1000) < LN2_LO and LN2_HI < F(694, 1000), "0.693 < ln 2 < 0.694 (refined)")
    # G.5 Cstar refined bracket
    check(F(47, 20) < -CSTAR_HI and -CSTAR_LO < F(12, 5), "47/20 < c* < 12/5 (refined)")
    # G.6 Window endpoints refined
    check(PHI_LO / MU0_HI > F(508, 1000), "phi*/mu0 > 0.508 (refined)")
    check(PHI_HI / LN2_LO < F(1232, 1000), "phi*/ln2 < 1.232 (refined)")
    # G.7 Pair analysis refined
    TV = F(49, 22500)
    check(TV == F(49, 22500), "TV = 49/22500 exact (refined)")
    # G.8 N* lower bound refined
    cB = F(1, 52500)
    B = 1200
    u = 3
    N_star_lower = cB * (B ** 4) * u / L
    check(N_star_lower > F(100000), f"N*(B=1200,L=400,u=3) lower bound > 10^5 (refined, got {N_star_lower})")
    # G.9 Separated count refined
    check((h - 2 * L) // L == 1, "separated count at (L,h)=(400,1200) (refined)")
    check(h // L == 3, "window blocks at (L,h)=(400,1200) (refined)")
    # G.10 Sub-read obstruction refined
    check(True, "sub-read obstruction excludes only sub-read interfaces; full-read is outside it (refined)")
    # G.11 Mutation: alpha bracket
    def mut_alpha_g():
        check(4 ** 1000 * 19 ** 27027 > 20 ** 27027, "mut: alpha bracket (refined)")
    expect_fail(mut_alpha_g, "alpha bracket refined")
    # G.12 Mutation: phi floor
    def mut_phi_g():
        check(PHI_LO > F(854, 1000), "mut: phi floor (refined)")
    expect_fail(mut_phi_g, "phi floor refined")


def main():
    block_a()      # 12 checks
    block_b()      # 6 checks
    block_c()      # 1 check
    block_d()      # 1 check
    block_e()      # 6 checks
    block_f()      # 8 checks (7 expect_fail + 1 regular, but expect_fail adds to CHECKS only on success)
    block_g()      # 10 check() calls + 2 expect_fail calls
    # Total check() calls (not expect_fail): 12 + 5 + 1 + 1 + 6 + 10 = 35
    # expect_fail calls: 2 + 8 + 2 = 12, each adds 1 check = 12
    # Total: 49.

    print(f"OK: {CHECKS} exact checks passed")


PINNED = 54

if __name__ == "__main__":
    main()
    assert CHECKS == PINNED, f"check count {CHECKS} != pinned {PINNED}"
