#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-weightI-506.md (#506, O2/E13).

Standard library only; exact int/Fraction arithmetic; every logarithm is a
rational bracket from the atanh series after a power-of-two reduction, with a
geometric remainder.  No floating point is used in any decision, no
randomness, every block is fatal, and a mutation block requires real checks
to fail on semantically changed inputs.

It checks the finite arithmetic of the note (pins, the band, the boundary and
the reference-scale instance); it checks no analytical proof.
"""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    assert cond, msg
    CHECKS += 1


# ----------------------------------------------------------------------
# Rational logarithm brackets: ln x = k ln 2 + ln y, y in [1,2),
# ln y = 2 atanh((y-1)/(y+1)), remainder 2 z^(2T+1)/((2T+1)(1-z^2)).
# ----------------------------------------------------------------------
def _ln_unit(y, terms):
    assert 1 <= y <= 2
    z = (y - 1) / (y + 1)
    s = F(0)
    p = z
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= z * z
    lo = 2 * s
    rem = 2 * p / ((2 * terms + 1) * (1 - z * z))
    return lo, lo + rem


def ln_bounds(x, terms=60):
    assert x > 0
    if x == 1:
        return F(0), F(0)
    if x < 1:
        lo, hi = ln_bounds(1 / x, terms)
        return -hi, -lo
    k = x.numerator.bit_length() - x.denominator.bit_length()
    while F(2) ** k > x:
        k -= 1
    while F(2) ** (k + 1) <= x:
        k += 1
    y = x / F(2) ** k
    l2 = _ln_unit(F(2), terms)
    ly = _ln_unit(y, terms)
    if k >= 0:
        return k * l2[0] + ly[0], k * l2[1] + ly[1]
    return k * l2[1] + ly[0], k * l2[0] + ly[1]


PREC = 10 ** 25


def sqrt_bracket(x):
    """Return (lo, hi) with lo^2 <= x <= hi^2 and hi - lo = 1/PREC."""
    assert x >= 0
    n = isqrt(x.numerator * PREC * PREC // x.denominator)
    return F(n, PREC), F(n + 1, PREC)


# ----------------------------------------------------------------------
# The envelope.  Kguard(L) = L 2^ceil(L/25) + L is the imported audited cap
# (K <= Kguard); the procedure's m is min(floor(n_b/U), 60 L Kguard), the
# component total multiplicity is M_G <= h, and Bcap_eff >= h on R2.
# ----------------------------------------------------------------------
def Kguard(L):
    return L * 2 ** ((L + 24) // 25) + L


def cap(L):
    return 60 * L * Kguard(L)


def hmin(L):
    return (6 * L + 4) // 5


def R_bracket(L, h, m, Mh, B, tri=True, epsC=F(1, 1000), epsA=F(1, 1000),
              terms=60):
    """Bracket of (t_C + k t_T) / Delta at (m, M_G, Bcap_eff), Delta=1/(2hB)."""
    lC = ln_bounds(F(4 * h) / epsC, terms)
    lA = ln_bounds(F(8 if tri else 4) * h * L / epsA, terms)
    k = F(3) if tri else F(1)
    s1 = sqrt_bracket(lC[0] / (2 * m))
    s2 = sqrt_bracket(lA[0] * h / (m * Mh))
    lo = 2 * h * B * (s1[0] + k * F(15, 14) * s2[0])
    s1u = sqrt_bracket(lC[1] / (2 * m))
    s2u = sqrt_bracket(lA[1] * h / (m * Mh))
    hi = 2 * h * B * (s1u[1] + k * F(15, 14) * s2u[1])
    return lo, hi


def m_ref(L, B, u=3):
    """The exact m of the procedure at n = 30000 B^4 u / L."""
    n = 30000 * B ** 4 * u // L
    nb = n // (u + 1)
    U = isqrt(isqrt(nb * L // 192))
    while (U + 1) ** 4 <= nb * L // 192:
        U += 1
    while U ** 4 > nb * L // 192:
        U -= 1
    return min(nb // U, cap(L))


def pinned_551(epsC=F(1, 1000), epsA=F(1, 1000), factor=3, L=551, h=662,
               m=None):
    if m is None:
        m = cap(L)
    lC = ln_bounds(F(4 * h) / epsC)
    lA = ln_bounds(F(8) * h * L / epsA)
    s1 = sqrt_bracket(lC[0] / (2 * m))
    s2 = sqrt_bracket(lA[0] * h / (m * h))
    lo = 2 * h * h * (s1[0] + F(factor) * F(15, 14) * s2[0])
    s1u = sqrt_bracket(lC[1] / (2 * m))
    s2u = sqrt_bracket(lA[1] * h / (m * h))
    hi = 2 * h * h * (s1u[1] + F(factor) * F(15, 14) * s2u[1])
    return F(12567, 10000) < lo and hi < F(12568, 10000)


# ----------------------------------------------------------------------
# Blocks
# ----------------------------------------------------------------------
def block_a():
    lo, hi = ln_bounds(F(2))
    ok(F(2, 3) <= lo and hi <= F(7, 10), "A: ln2 contains [2/3,7/10]")
    ok(hi - lo < F(1, 10 ** 50), "A: ln2 bracket width")
    l10 = ln_bounds(F(10))
    l6 = ln_bounds(F(10 ** 6))
    ok(l6[0] <= 6 * l10[1] and 6 * l10[0] <= l6[1],
       "A: ln(10^6) and 6 ln 10 brackets intersect")
    for x, y in [(F(3), F(5)), (F(7, 2), F(4)), (F(100), F(101))]:
        lx, ly = ln_bounds(x), ln_bounds(y)
        ok(lx[0] < ly[1], "A: monotone ln %s < ln %s" % (x, y))
    lx = ln_bounds(F(1, 1000))
    ok(lx[1] < 0, "A: ln(1/1000) < 0")


def block_b():
    ok(Kguard(400) == 26214800, "B: Kguard(400)")
    ok(cap(400) == 629155200000, "B: 60 L Kguard(400)")
    ok(Kguard(551) == 4622123559, "B: Kguard(551)")
    ok(cap(551) == 152807404860540, "B: cap(551)")
    ok(Kguard(576) == 9663676992, "B: Kguard(576)")
    ok(cap(576) == 333976676843520, "B: cap(576)")
    ok(hmin(400) == 480 and hmin(551) == 662 and hmin(576) == 692,
       "B: hmin")
    ok(6 * 400 <= 5 * 480, "B: h=480 is in R2 at L=400")


def block_c():
    """The uniform band: R(L,hmin) > 1 for 400 <= L <= 575."""
    band = 0
    for L in range(400, 576):
        h = hmin(L)
        lo, _ = R_bracket(L, h, cap(L), h, h)
        ok(lo > 1, "C: band L=%d" % L)
        band += 1
    ok(band == 176, "C: band length is 176")
    # the exact minimum of the band is at L=551, h=662
    ok(pinned_551(), "C: R(551,662) in (1.2567,1.2568)")
    for L in range(400, 576):
        if L == 551:
            continue
        h = hmin(L)
        lo, _ = R_bracket(L, h, cap(L), h, h)
        ok(lo > F(12568, 10000), "C: band value above the pin at L=%d" % L)


def block_d():
    """The boundary and monotonicity in h."""
    L, h = 576, 692
    _, hi = R_bracket(L, h, cap(L), h, h)
    ok(hi < F(9308, 10000), "D: R(576,692) < 0.9308")
    L, h = 551, 662
    lo1, _ = R_bracket(L, h, cap(L), h, h)
    lo2, _ = R_bracket(L, h + 1, cap(L), h + 1, h + 1)
    ok(lo1 < lo2, "D: R increasing in h at (551,662)")
    lo3, _ = R_bracket(L, h, cap(L), h, h - 1)
    ok(lo3 < lo1, "D: R increasing in Bcap_eff")
    lo4, _ = R_bracket(L, h, cap(L) - 1, h, h)
    ok(lo4 > lo1, "D: R decreasing in m")
    lo5, _ = R_bracket(L, h, cap(L), h - 1, h)
    ok(lo5 > lo1, "D: R decreasing in M_G")


def block_e():
    """The reference-scale instance and the uniform lower bound."""
    ok(m_ref(400, 480) == 1891060164, "E: exact m at L=400, h=480")
    # m <= C_m h^3 / L with C_m^4 = 16*22500^3*192 < 13680^4
    ok(16 * 22500 ** 3 * 192 < 13680 ** 4, "E: C_m < 13680")
    for L in [400, 401, 500, 551, 575, 576, 1000]:
        h = hmin(L)
        m = m_ref(L, h)
        ok(F(m) <= F(13680) * h ** 3 / L, "E: m bound L=%d" % L)
    # mass term^2 / Delta^2 >= (2/13680) h L ln(4000h)
    #                              >= (12/(5*13680)) L^2 ln(4800L)
    c0 = F(12, 5 * 13680)
    for L in [400, 500, 1000, 4000]:
        h = hmin(L)
        lC = ln_bounds(F(4000 * h))
        lb = c0 * L * L * lC[0]
        ok(lb > 1, "E: mass lower bound > 1 at L=%d" % L)
    lb400 = c0 * 400 ** 2 * ln_bounds(F(4000 * 480))[0]
    ok(lb400 > 406, "E: mass lower bound > 406 at L=400")
    # exact obstruction at L=400: R in (185.14, 185.15)
    m = m_ref(400, 480)
    lo, hi = R_bracket(400, 480, m, 480, 480)
    ok(F(18514, 100) < lo and hi < F(18515, 100), "E: R(400,480,m_ref)")
    # consistency with the audited support Theorem 6.1: mass-only ratio^2
    # at h=800, m=cap is 19.50...
    lC = ln_bounds(F(4000 * 800))
    sq = 2 * 800 ** 4 * lC[0] / F(cap(400))
    ok(F(1950, 100) < sq, "E: support 19.5 reproduced")
    sqh = 2 * 800 ** 4 * ln_bounds(F(4000 * 800))[1] / F(cap(400))
    ok(sqh < F(1951, 100), "E: support 19.5 reproduced, upper")


def block_f():
    """Mutations: each is a semantic change and a real check must fail."""
    ok(pinned_551(), "F: base pin")
    ok(not pinned_551(epsC=F(1, 100)), "F: eps_C mutation caught")
    ok(not pinned_551(epsA=F(1, 100)), "F: eps_A mutation caught")
    ok(not pinned_551(factor=1), "F: pair-factor mutation caught")
    ok(not pinned_551(L=576, h=692), "F: L mutation caught")
    ok(not pinned_551(h=661), "F: h mutation caught")
    ok(not pinned_551(m=cap(551) - 10 ** 12), "F: m mutation caught")
    # a wrong Kguard exponent changes the cap; the pinned value then fails
    def wrong_cap(L):
        return 60 * L * (L * 2 ** ((L + 23) // 25) + L)
    ok(not pinned_551(m=wrong_cap(551)), "F: Kguard-exponent mutation caught")
    # a wrong m-bound constant is caught by the exact m
    ok(F(m_ref(400, 480)) > F(6000) * 480 ** 3 / 400,
       "F: C_m too small is caught")


def block_g():
    """Statement fidelity: (I) appears verbatim in r2-sup3 and in the note."""
    here = Path(__file__).resolve().parent
    def norm(s):
        return " ".join(s.split())
    src = norm((here / "r2-sup3-506.md").read_text())
    note = norm((here / "x10-o2-weightI-506.md").read_text())
    frags = [
        "sqrt(ln(4h/eps_C)/(2m))",
        "(15/14) sqrt(ln(4hL/eps_A) h/(m M_G))",
        "3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G))",
        "1/(2hBcap_eff)",
    ]
    for fr in frags:
        ok(fr in src, "G: %s in r2-sup3" % fr)
        ok(fr in note, "G: %s in the note" % fr)


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    assert CHECKS == 407, CHECKS
    print("OK: %d exact checks passed (x10-o2-weightI-506)" % CHECKS)


if __name__ == "__main__":
    main()
