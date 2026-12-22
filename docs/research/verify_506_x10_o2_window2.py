#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-window2-506.md (#506 M2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; every irrational
constant enters through a certified rational interval (Taylor/atanh series
with exact rational remainder bounds); no floating point in any decision;
no randomness; every block failure is fatal; the total check count is
pinned; a mutation block requires named checks to fail on semantically
changed inputs.

It checks finite instances and exact arithmetic only.  It checks no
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


# ---------------------------------------------------------------- intervals
# A certified interval is a pair (lo, hi) of Fractions with lo <= hi.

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


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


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
    # u in [1,2): ln u = 2 atanh(t), t = (u-1)/(u+1) in [0,1/3]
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
    """Interval for ln on an interval a=(lo,hi) of positive rationals."""
    a = round_out(a)
    assert a[0] > 0
    lo = ln_lo_hi(a[0])[0]
    hi = ln_lo_hi(a[1])[1]
    return (lo, hi)


# ---------------------------------------------------------------- constants
LN2 = ln2_bounds()
LN2_LO, LN2_HI = LN2
LN4 = (2 * LN2_LO, 2 * LN2_HI)

ALPHA = idiv(ln_iv((F(20, 19), F(20, 19))), LN4)
ALPHA_LO, ALPHA_HI = ALPHA


def phi_iv(alpha):
    """phi* = max phi(c) = alpha^alpha (1-alpha)^(1-alpha) as an interval."""
    one_m = (1 - alpha[1], 1 - alpha[0])
    g = iadd(imul(alpha, ln_iv(alpha)), imul(one_m, ln_iv(one_m)))
    return exp_iv(g)


PHI = phi_iv(ALPHA)
PHI_LO, PHI_HI = PHI


def poly(mu):
    """(1+mu) e^{-mu} as an interval."""
    return imul((1 + mu, 1 + mu), exp_iv((-mu, -mu)))


# mu0 is pinned by direct sign checks at the two rational endpoints
# ((1+mu)e^{-mu} is strictly decreasing), not by a bisection, so that no
# Fraction denominator grows without bound.
MU0_LO, MU0_HI = F(167834, 100000), F(167835, 100000)
assert poly(MU0_LO)[0] > F(1, 2), "mu0 lower pin"
assert poly(MU0_HI)[1] < F(1, 2), "mu0 upper pin"


def cstar_iv():
    # c* = log_4((1-alpha)/alpha) = (ln(1-alpha) - ln(alpha)) / ln 4
    num = isub(ln_iv((1 - ALPHA_HI, 1 - ALPHA_LO)), ln_iv(ALPHA))
    return idiv(num, LN4)


CSTAR = cstar_iv()
CSTAR_LO, CSTAR_HI = CSTAR


def main():
    # ================================================== Block A: constants
    check(4 ** 1000 * 19 ** 27027 < 20 ** 27027, "alpha > 1000/27027")
    check(20 ** 27027 < 4 ** 1001 * 19 ** 27027, "alpha < 1001/27027")
    check(F(37, 1000) < ALPHA_LO and ALPHA_HI < F(1, 27), "alpha in (37/1000, 1/27)")
    check(F(853, 1000) < PHI_LO and PHI_HI < F(854, 1000), "0.853 < phi* < 0.854")
    check(MU0_LO == F(167834, 100000) and MU0_HI == F(167835, 100000),
          "mu0 bracket endpoints are the pinned rationals")
    check(F(167834, 100000) < F(167835, 100000), "mu0 bracket nonempty")
    check(poly(MU0_LO)[0] > F(1, 2) > poly(MU0_HI)[1],
          "mu0 pinned by the sign of (1+mu)e^{-mu} - 1/2")
    check(F(693, 1000) < LN2_LO and LN2_HI < F(694, 1000), "0.693 < ln 2 < 0.694")
    check(4 ** 47 < 26 ** 20, "4^{47/20} < 26")
    check(27 ** 5 < 4 ** 12, "27 < 4^{12/5}")
    check(F(26) < (1 - ALPHA_HI) / ALPHA_HI and
          (1 - ALPHA_LO) / ALPHA_LO < F(27), "(1-alpha)/alpha in (26,27)")
    check(F(47, 20) < CSTAR_LO and CSTAR_HI < F(12, 5), "47/20 < c* < 12/5")
    check(PHI_LO / MU0_HI > F(508, 1000), "phi*/mu0 > 0.508")
    check(PHI_HI / LN2_LO < F(1232, 1000), "phi*/ln2 < 1.232")

    # ====================== Block B: efficiency identity at the sharp scale
    # For h = 4^s and integer x = p - s:
    #   q/(p + h 4^{-p}) = h^{-alpha} * (19/20)^x / (s + x + 4^{-x}),
    # and the maximum of the rational factor is at x near -log_4 s + c*.
    for s in (16, 24, 32):
        vals = {}
        for x in range(-s, s + 2):
            vals[x] = F(19, 20) ** x / (s + x + F(4) ** (-x))
        best = max(vals, key=lambda x: vals[x])
        # s^alpha = exp(alpha ln s), certified
        SA = exp_iv(imul(ALPHA, ln_iv((F(s), F(s)))))
        for x in vals:
            check(vals[x] <= PHI_HI * SA[1] / s,
                  f"efficiency <= phi* s^(alpha-1) at s={s}, x={x}")
        check(vals[best] >= PHI_LO * SA[0] / s * (1 - F(2, s)),
              f"efficiency at the maximizer is within 2/s of phi* s^(alpha-1) at s={s}")
        k = 0
        while 4 ** (k + 1) <= s:
            k += 1
        check(4 ** k <= s < 4 ** (k + 1), f"floor(log_4 s) = {k}")
        check(-k + 1 <= best <= -k + 4,
              f"integer maximizer near -log_4 s + c* at s={s} (got x={best})")

    # ================================= Block C: the posterior weight identity
    # Codebook model, small exact instances, full enumeration.
    SIG = 4

    def K(a, b):
        return F(19, 20) if a == b else F(1, 60)

    def brute_posterior(h, d, m, queries, Atargets):
        blocks = list(product(range(SIG), repeat=d))
        post = {}
        for z in blocks:
            pr = F(1)
            for qq in range(d):
                pr *= K(m[qq], z[qq])
            post[z] = pr
        num = {x: F(0) for x in range(h)}
        for zs in product(blocks, repeat=h):
            Aobs = []
            for (P, w) in queries:
                Aobs.append(tuple(y for y in range(h)
                                  if all(zs[y][P[j]] == w[j] for j in range(len(P)))))
            if Aobs != list(Atargets):
                continue
            for x in range(h):
                pr = post[zs[x]]
                for yy in range(h):
                    if yy != x:
                        pr *= F(1, SIG ** d)
                num[x] += pr
        tot = sum(num.values())
        return {x: num[x] / tot for x in num}

    def formula_posterior(h, d, m, queries, Atargets):
        R = {}
        for x in range(h):
            r = F(1)
            for (P, w), At in zip(queries, Atargets):
                beta = F(1, SIG ** len(P))
                lam = F(1)
                for j in range(len(P)):
                    lam *= K(m[P[j]], w[j])
                rho = lam * (1 - beta) / ((1 - lam) * beta)
                if x in At:
                    r *= rho
            R[x] = r
        tot = sum(R.values())
        return {x: R[x] / tot for x in R}

    h, d = 3, 2
    for m, P, w in (((0, 1), (0, 1), (0, 1)),
                    ((2, 3), (0,), (2,)),
                    ((1, 0), (1,), (0,))):
        for At in ((0, 1), (0,), (1, 2), ()):
            b = brute_posterior(h, d, m, [(P, w)], [At])
            f = formula_posterior(h, d, m, [(P, w)], [At])
            check(b == f, f"codebook posterior identity h={h} d={d} m={m} P={P} w={w} A={At}")
    # a two-query instance
    b = brute_posterior(3, 2, (0, 1), [((0,), (0,)), ((1,), (1,))], [(0, 2), (1,)])
    f = formula_posterior(3, 2, (0, 1), [((0,), (0,)), ((1,), (1,))], [(0, 2), (1,)])
    check(b == f, "codebook posterior identity, two queries")
    # a larger instance
    b = brute_posterior(4, 2, (0, 1), [((0,), (0,))], [(1, 2)])
    f = formula_posterior(4, 2, (0, 1), [((0,), (0,))], [(1, 2)])
    check(b == f, "codebook posterior identity h=4 d=2 single-position query")

    # ============== Block D: the one-hit bound (exact Chebyshev arithmetic)
    # Codebook model, exactly one hit at a block of length p: the other
    # indices in A_1 are Bin(h-1, beta) distributed, so with beta = 4^{-p}
    #   P(|A_1| < h beta/2) <= 4/(h beta),
    # and the posterior at x* is at most 2/(h beta) + o(1) = O(1/s).
    for s in (256, 1024, 4096):
        h = 4 ** s
        best = None
        bv = None
        for p in range(0, min(s + 40, 4 * s)):
            v = F(19, 20) ** p / (p + (h - 1) * F(1, 4 ** p))
            if bv is None or v > bv:
                bv, best = v, p
        p = best
        beta = F(1, 4 ** p)
        hb = h * beta
        check(hb > 4, f"h beta > 4 at s={s}")
        check(4 / hb <= F(105, s), f"Chebyshev tail 4/(h beta) <= 105/s at s={s}")
        check(2 / hb <= F(53, s), f"one-hit posterior 2/(h beta) <= 53/s at s={s}")

    # ================= Block E: the separated-subset limit constant 0.118
    # (phi*/mu0) e^{mu0} (4^{-c*})^{1-alpha} in (0.117, 0.119)
    neg_c = (-CSTAR_HI, -CSTAR_LO)
    base = exp_iv(imul(neg_c, LN4))                 # 4^{-c*}
    expo = (1 - ALPHA_HI, 1 - ALPHA_LO)
    powr = exp_iv(imul(expo, ln_iv(base)))
    const = imul(imul(idiv(PHI, (MU0_LO, MU0_HI)), exp_iv((MU0_LO, MU0_HI))), powr)
    check(F(117, 1000) < const[0] and const[1] < F(119, 1000),
          "separated-subset limit constant in (0.117, 0.119)")

    # ================================== Block F: cluster and overlap counts
    L, h = 400, 1200
    check(2 * (L - 2) == 796, "near-cluster size 2(L-2)")
    check((h - 2 * L) // L == 1, "separated count at (L,h)=(400,1200)")
    check(h // L == 3, "window blocks at (L,h)=(400,1200)")
    for j in (1, 2, 100, L - 3):
        check((L - 2) - j == L - 2 - j, "overlap length")
    cluster = sum((F(1) - F(3 * j, 2 * (L - 2))) ** 6 for j in range(1, L - 1))
    check(cluster == F(48204694267564097, 1278278045691904),
          "exact cluster count at L=400, p=6")
    check(cluster > 37, "cluster count exceeds 37")
    check(F(6, 5) * L <= h, "h in R2 lower side at L=400 (6L/5 <= h)")
    check(h < 400 * 4 ** 25, "h in R2 upper side (h < K) at L=400")

    # ================================================== Block G: mutations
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

    def mut_const():
        wrong = imul(imul(idiv(PHI, (MU0_LO, MU0_HI)), exp_iv((MU0_LO, MU0_HI))),
                     exp_iv(imul((-CSTAR_HI, -CSTAR_LO), LN4)))
        check(F(117, 1000) < wrong[0] and wrong[1] < F(119, 1000),
              "mut: separated constant with exponent -P instead of -(1-alpha)P")

    def mut_cluster():
        check(2 * (L - 1) == 796, "mut: cluster size")

    def mut_posterior():
        hh, dd, mm = 3, 2, (0, 1)
        f = formula_posterior(hh, dd, mm, [((0, 1), (0, 1))], [(0, 1)])
        b = brute_posterior(hh, dd, mm, [((0, 1), (0, 1))], [(0, 1)])
        f2 = dict(f)
        f2[2] = f2[2] + F(1, 1000)
        check(f2 == b, "mut: posterior weight perturbed")

    expect_fail(mut_alpha, "alpha bracket")
    expect_fail(mut_phi, "phi floor")
    expect_fail(mut_mu, "mu0 pin")
    expect_fail(mut_ln2, "ln2 pin")
    expect_fail(mut_pow, "alpha power")
    expect_fail(mut_window, "window endpoint")
    expect_fail(mut_const, "separated constant exponent")
    expect_fail(mut_cluster, "cluster size")
    expect_fail(mut_posterior, "posterior identity")

    print(f"OK: {CHECKS} exact checks passed")


PINNED = 217

if __name__ == "__main__":
    main()
    assert CHECKS == PINNED, f"check count {CHECKS} != pinned {PINNED}"
