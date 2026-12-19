#!/usr/bin/env python3
"""Independent verifier for x10-o4-law10-506.md (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O4, the B = L information slice, e = L/4).

Written from the definitions by the independent audit; it shares no code with
the author's verify_506_x10_o4_law10.py.  Everything is exact integer or
Fraction arithmetic.  Standard library only.

Blocks:
  [A] the two m = 4 bulk laws from 4^4 enumeration of the substitution model,
      the cumulants from the raw moments
  [B] the moment polynomials E[X^s](N) by exact interpolation (not the mgf
      series), cross-checked against the exact power law
  [C] the exact first-order term g(k) of the Riccati chain, its exact limit
      as N -> infinity (leading coefficients of a rational function), and
      the failure of Lemma 10.6 with the note's g
  [D] the Bernstein certificates: h_5 <= g_note and h_5 <= g_true on [0,1/8]
  [E] the 1/(1-x)^2 truncation identity
  [F] the constants G, Gc, q and the majorant constants at the mean
  [G] the final polynomial certificate: the note's h reproduces the
      coefficientwise nonnegativity, the true h makes the leading
      coefficient negative; the identity G(N) = N^18 (1 + 1224/N - F(N))
      at sample N with F evaluated from the interpolated moments
  [H] the exact S_1 table on [3,40], the supremum, b_1 = 35,
      Var_1 <= b_1^2/N, and the 2 p_2^N correction
  [I] the tail exponent and its base case
  [J] exact text pins of the note (regular expressions, numeric comparison)
  [K] mutation tests (--mutations) of this verifier
  [L] --long: the exact S_1(4001) bracket from the forward recurrence,
      O(1) memory

Usage:
  python3 verify_506_x10_o4_law10_audit.py            # default run
  python3 verify_506_x10_o4_law10_audit.py --mutations
  python3 verify_506_x10_o4_law10_audit.py --long     # adds the N = 4001 bracket
"""
import sys, os, re, math, subprocess

from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, 'x10-o4-law10-506.md')
DEN = 60 ** 4
XMAX = F(1, 8)
N0 = 4001
CHECKS = [0]


def check(cond, name):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError('FAILED: ' + name)


# ---------------------------------------------------------------- [A] the laws
def substitution_K():
    K = [[F(19, 20) if i == j else F(1, 60) for j in range(4)] for i in range(4)]
    return K


def chain_law(truth):
    """Exact law of the number of (T,C) edges in one length-4 residue chain.

    Letters 0 = A, 1 = T, 2 = C, 3 = G.  The truth is a 4-letter word; the
    noisy word y is read with the per-letter substitution K(y_i, truth_i) and
    we count i with (y_i, y_{i+1}) = (T, C)."""
    K = substitution_K()
    law = [F(0), F(0), F(0)]
    for y0 in range(4):
        for y1 in range(4):
            for y2 in range(4):
                for y3 in range(4):
                    w = K[y0][truth[0]] * K[y1][truth[1]] * K[y2][truth[2]] * K[y3][truth[3]]
                    suc = (1 if (y0, y1) == (1, 2) else 0) + (1 if (y1, y2) == (1, 2) else 0) + (1 if (y2, y3) == (1, 2) else 0)
                    law[suc] += w
    return law


def raw_moments(law, n):
    return [sum(law[k] * F(k) ** r for k in range(len(law))) for r in range(n + 1)]


def cumulants_from_moments(m, n):
    """kappa_r from the raw moments by the standard recursion
    m_r = sum_{l=1}^{r} binom(r-1,l-1) kappa_l m_{r-l}."""
    kap = [F(0)] * (n + 1)
    for r in range(1, n + 1):
        s = m[r]
        for l in range(1, r):
            s -= F(math.comb(r - 1, l - 1)) * kap[l] * m[r - l]
        kap[r] = s
    return kap


GA = None
GT = None
KAPPA_A = None


def block_A():
    global GA, GT, KAPPA_A
    ga = chain_law((0, 0, 0, 0))
    gt = chain_law((1, 1, 1, 1))
    GA, GT = tuple(ga), tuple(gt)
    check(tuple(ga) == (F(12949201, DEN), F(10798, DEN), F(1, DEN)), 'A: gA_4 = (12949201,10798,1)/60^4')
    check(tuple(gt) == (F(12347649, DEN), F(609102, DEN), F(3249, DEN)), 'A: gT_4 = (12347649,609102,3249)/60^4')
    check(sum(ga) == 1, 'A: gA_4 is a probability law')
    check(sum(gt) == 1, 'A: gT_4 is a probability law')
    check(all(v > 0 for v in ga) and all(v > 0 for v in gt), 'A: all atoms positive')
    ma = raw_moments(ga, 6)
    ka = cumulants_from_moments(ma, 6)
    KAPPA_A = ka
    check(ka[1] == F(1, 1200), 'A: kappa_1 = 1/1200')
    check(ka[2] == F(10793, 12960000), 'A: kappa_2 = 10793/12960000')
    check(ka[3] == F(1077901, 1296000000), 'A: kappa_3 = 1077901/1296000000')
    check(ka[4] == F(23222289553, 27993600000000), 'A: kappa_4 = 23222289553/27993600000000')
    check(F(1) / ka[2] == F(12960000, 10793), 'A: 1/kappa_2 = 12960000/10793')
    check(F(1200778, 1000) < 1 / ka[2] < F(1200779, 1000), 'A: 1200.778 < 1/kappa_2 < 1200.779')
    check(ma[1] == F(1, 1200), 'A: mu = E[gA_4] = 1/1200')
    mt = raw_moments(gt, 2)
    check(mt[1] == F(19, 400), 'A: E[gT_4] = 19/400')
    check(mt[2] == F(622098, 12960000), 'A: E[gT_4^2] = 622098/12960000')
    check(mt[2] - mt[1] ** 2 == F(65873, 1440000), 'A: Var(gT_4) = 65873/1440000')


# --------------------------------------- [Q] Lemma 10.1 at small N, exactly
def block_Q():
    for name, p in (('gA', GA), ('gT', GT)):
        p0, p1, p2 = p
        for N in range(2, 41):
            A = pow_law(p, N)
            rho = [None] + [A[k - 1] / A[k] for k in range(1, 2 * N + 1)]
            def rhoB(j):
                return F(j * p0, p1 * (N - j + 1)) if j >= 1 else F(0)
            K0 = N // 8
            l = {0: F(0), 1: rho[1]}
            check(rho[1] == F(p0, N * p1), 'Q: %s rho(1) = p_0/(N p_1) at N=%d' % (name, N))
            for k in range(2, K0 + 1):
                l[k - 1] = F((k - 1) * p0) / (p1 * (N - k + 2) + p2 * (2 * N - k + 3) * rhoB(k - 2))
            for k in range(1, K0 + 1):
                U = F(k * p0) / (p1 * (N - k + 1) + p2 * (2 * N - k + 2) * l[k - 1])
                check(rho[k] <= U, 'Q: %s rho(k) <= U(k) at N=%d k=%d' % (name, N, k))
            for k in range(1, N + 1):
                check(rho[k] <= rhoB(k), 'Q: %s rho(k) <= rhoB(k) at N=%d k=%d' % (name, N, k))


# ------------------------------------------------- [B] the moment polynomials
def pow_law(p, N):
    a = [F(1)]
    for _ in range(N):
        r = [F(0)] * (len(a) + 2)
        for i, ai in enumerate(a):
            r[i] += ai * p[0]
            r[i + 1] += ai * p[1]
            r[i + 2] += ai * p[2]
        a = r
    return a


def exact_moment(p, N, s):
    a = pow_law(p, N)
    return sum(a[k] * F(k) ** s for k in range(len(a)))


def interpolate(xs, ys):
    """Lagrange interpolation over the rationals, returns the coefficient list."""
    n = len(xs)
    out = [F(0)] * n
    for i in range(n):
        # basis polynomial prod_{j != i} (x - x_j)/(x_i - x_j)
        num = [F(1)]
        for j in range(n):
            if j == i:
                continue
            new = [F(0)] * (len(num) + 1)
            for d, c in enumerate(num):
                new[d] -= c * xs[j]
                new[d + 1] += c
            num = new
        den = F(1)
        for j in range(n):
            if j != i:
                den *= (xs[i] - xs[j])
        for d, c in enumerate(num):
            out[d] += ys[i] * c / den
    return out


def moment_polys(p, smax):
    """E[X^s](N) for s <= smax by exact interpolation at N = 1..s+1."""
    out = []
    for s in range(smax + 1):
        xs = [F(N) for N in range(1, s + 2)]
        ys = [exact_moment(p, N, s) for N in range(1, s + 2)]
        out.append(interpolate(xs, ys))
    return out


def block_B():
    for name, p in (('gA', GA), ('gT', GT)):
        mom = moment_polys(p, 8)
        for N in (9, 10, 12):
            for s in range(0, 9):
                v = sum(c * F(N) ** i for i, c in enumerate(mom[s]))
                check(v == exact_moment(p, N, s), 'B: %s E[X^%d] at N=%d by interpolation' % (name, s, N))
        mu = p[1] + 2 * p[2]
        check(mom[1] == [F(0), mu], 'B: %s E[X] = N (p_1+2 p_2)' % name)
        check(mom[2] == [F(0), (p[1] + 4 * p[2]) - mu ** 2, mu ** 2],
              'B: %s E[X^2] = N (p_1+4 p_2) + N(N-1) mu^2' % name)


# --------------------------------------------- [C] the first-order chain term
P0A, P1A, P2A = GA if GA else (None, None, None)


def g_true(N, k, p):
    """The exact g(k) of Lemma 10.1: p_2 (2N-k+2) l(k-1) / (p_1 (N-k+1))."""
    p0, p1, p2 = p
    if k == 1:
        return F(0)
    rhoB = F((k - 2) * p0, p1 * (N - k + 3)) if k >= 3 else F(0)
    l = F((k - 1) * p0) / (p1 * (N - k + 2) + p2 * (2 * N - k + 3) * rhoB)
    return p2 * (2 * N - k + 2) * l / (p1 * (N - k + 1))


def g_note(x, p):
    p0, p1, p2 = p
    return p2 * p0 * x * (2 - x) / (p1 * p1 * (1 - x) ** 2 + 2 * p2 * p0 * x * x)


def g_limit_closed(x, p):
    p0, p1, p2 = p
    return p2 * p0 * x * (2 - x) / (p1 * p1 * (1 - x) ** 2 + p2 * p0 * x * (2 - x))


def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] += ai * bj
    return r


def padd(a, b):
    n = max(len(a), len(b))
    r = [F(0)] * n
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += v
    return r


def series_of(num, den, order):
    e = [F(0)] * (order + 1)
    e[0] = 1 / den[0]
    for k in range(1, order + 1):
        s = F(0)
        for i in range(1, min(k, len(den) - 1) + 1):
            s += den[i] * e[k - i]
        e[k] = -s / den[0]
    c = [F(0)] * (order + 1)
    for k in range(1, order + 1):
        for i in range(1, min(k, len(num) - 1) + 1):
            c[k] += num[i] * e[k - i]
    return c


def g_limit_exact(u, p):
    """lim_{N} g(uN) as the ratio of the leading coefficients of a rational
    function of N (exact, no floating point)."""
    p0, p1, p2 = p
    def lin(a, b):
        return [F(a), F(b)]       # a + b N
    def const(a):
        return [F(a)]
    # N(2-u)+2 etc. with k = u N
    A1 = [F(2), F(2 - u)]          # 2N - kN + 2
    A2 = [F(-1), u]               # kN - 1
    A3 = [F(3), F(1 - u)]         # N - kN + 3
    A4 = [F(1), F(1 - u)]         # N - kN + 1
    A5 = [F(2), F(1 - u)]         # N - kN + 2
    A6 = [F(3), F(2 - u)]         # 2N - kN + 3
    A7 = [F(-2), u]              # kN - 2
    num = pmul(pmul(pmul(pmul([p2], A1), [p0]), A2), pmul([p1], A3))
    inner = padd(pmul(pmul([p1], A5), pmul([p1], A3)), pmul(pmul([p2], A6), pmul([p0], A7)))
    den = pmul(pmul([p1], A4), inner)
    return num[-1] / den[-1]


def block_C():
    q = F(1, 2)
    for name, p in (('gA', GA), ('gT', GT)):
        # the exact limit agrees with the closed form at three points
        for u in (F(1, 8), F(1, 4), F(1, 2)):
            check(g_limit_exact(u, p) == g_limit_closed(u, p),
                  'C: %s exact limit of g(k) at u=%s is p_2p_0x(2-x)/(p_1^2(1-x)^2+p_2p_0x(2-x))' % (name, u))
        # ... and the note's g is strictly larger
        for u in (F(1, 8), F(1, 4), F(1, 2)):
            check(g_note(u, p) > g_limit_closed(u, p), 'C: %s the note g(%s) exceeds the true limit' % (name, u))
        # the exact g(k) approaches the limit
        u = F(1, 8)
        N = 10 ** 8
        k = int(u * N)
        v = g_true(N, k, p)
        check(abs(v - g_limit_closed(F(k, N), p)) < F(1, 1000),
              'C: %s exact g(10^8/8) within 1e-3 of the limit' % name)
        # Lemma 10.6 fails with the note's g: h_5(x) - q/N > g(k)
        hs = h_series(p, gnote=True)
        for (N2, k2) in ((4001, 500), (10 ** 4, 1250), (10 ** 6, 125000)):
            x = F(k2, N2)
            hv = sum(hs[r] * x ** r for r in range(len(hs)))
            check(hv - q / N2 > g_true(N2, k2, p),
                  'C: %s Lemma 10.6 is FALSE with the note g at N=%d k=%d (h_5 - q/N > g(k))' % (name, N2, k2))
        # ... while the exact g's Taylor majorant is below g(k) there
        hs2 = h_series(p, gnote=False)
        for (N2, k2) in ((4001, 500), (10 ** 4, 1250)):
            x = F(k2, N2)
            hv = sum(hs2[r] * x ** r for r in range(len(hs2)))
            check(hv - q / N2 <= g_true(N2, k2, p),
                  'C: %s with the true g, h_5 - q/N <= g(k) at N=%d k=%d' % (name, N2, k2))
        # the note's g overestimates by more than 3% at x = 1/8
        check(g_note(F(1, 8), p) > g_limit_closed(F(1, 8), p) * F(102, 100),
              'C: %s the note g(1/8) exceeds the true limit by more than 2%%' % name)


def h_series(p, gnote):
    p0, p1, p2 = p
    num = [F(0), 2 * p2 * p0, -p2 * p0]
    if gnote:
        den = [p1 * p1, -2 * p1 * p1, p1 * p1 + 2 * p2 * p0]
    else:
        den = [p1 * p1, -2 * p1 * p1 + 2 * p2 * p0, p1 * p1 - p2 * p0]
    c = series_of(num, den, 5)
    return [F(0)] + c[1:6]


def bernstein(a, xmax):
    n = len(a) - 1
    t = [a[j] * xmax ** j for j in range(n + 1)]
    beta = []
    for i in range(n + 1):
        s = F(0)
        for j in range(i + 1):
            s += t[j] * F(math.comb(i, j), math.comb(n, j))
        beta.append(s)
    return beta


def block_D():
    for name, p in (('gA', GA), ('gT', GT)):
        p0, p1, p2 = p
        num = [F(0), 2 * p2 * p0, -p2 * p0]
        for gnote in (True, False):
            den = [p1 * p1, -2 * p1 * p1 + (2 * p2 * p0 if not gnote else 0), p1 * p1 - (p2 * p0 if not gnote else -2 * p2 * p0)]
            h = h_series(p, gnote=gnote)
            beta = bernstein(padd(num, [-v for v in pmul(h, den)]), XMAX)
            check(all(b >= 0 for b in beta),
                  'D: %s Bernstein certificate h_5 <= %s on [0,1/8]' % (name, 'g_note' if gnote else 'g_true'))
            check(beta[0] == 0 and beta[1] == 0, 'D: %s double zero at x = 0' % name)
            first = next((b for b in beta if b != 0), F(0))
            check(first > 0, 'D: %s the first nonzero Bernstein coefficient is positive' % name)
            check(beta[-1] > 0, 'D: %s h_5 != g' % name)
            check(all(sum(beta[i] * F(math.comb(len(beta) - 1, i)) * XMAX ** i * (1 - XMAX) ** (len(beta) - 1 - i) for i in range(len(beta))) >= 0 for _ in [0]),
                  'D: %s the Bernstein form is nonnegative at x = 1/8' % name)


def block_E():
    d = 4
    T = [F(r + 1) for r in range(d + 1)]
    one = [F(1)]
    omx = [F(1), F(-1)]
    lhs = padd(one, [-v for v in pmul(pmul(omx, omx), T)])
    rhs = pmul([F(0)] * (d + 1) + [F(1)], [F(d + 2), F(-d - 2 + 1)])
    check(lhs == rhs, 'E: 1 - (1-x)^2 T(x) = x^5 (6 - 5x) exactly')
    R = F(d + 2) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2
    check(R == F(344, 49), 'E: R = 344/49 = 7.0204...')
    # (1-2z+3z^2)(1+z)^2 = 1 + 4z^3 + 3z^4
    lhs2 = pmul([F(1), F(-2), F(3)], pmul([F(1), F(1)], [F(1), F(1)]))
    check(lhs2 == [F(1), F(0), F(0), F(4), F(3)], 'E: (1-2z+3z^2)(1+z)^2 = 1+4z^3+3z^4')


def block_F():
    q = F(1, 2)
    for name, p in (('gA', GA), ('gT', GT)):
        p0, p1, p2 = p
        Gbound = (p2 * p0 / p1 ** 2) * 2 / (1 - XMAX) ** 2
        check(Gbound <= F(2903, 10000), 'F: %s g/x <= 0.2903' % name)
        check(Gbound * XMAX <= F(363, 10000), 'F: %s g <= 0.0363 on [0,c]' % name)
        check(q >= Gbound + F(35, 10) * Gbound * XMAX, 'F: %s q = 1/2 >= G + 3.5 Gc' % name)
        check(Gbound <= q, 'F: %s the k = 1, 2 line needs only g(u) <= G u <= G/N <= q/N' % name)
        mu = p1 + 2 * p2
        T = [F(r + 1) for r in range(5)] + [F(6) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2]
        x2T = pmul([F(0), F(0), F(1)], T)
        c2 = (p0 / p1) ** 2
        for gnote in (True, False):
            h = h_series(p, gnote=gnote)
            hm = sum(h[r] * mu ** r for r in range(len(h)))
            om = 1 - 2 * hm + 3 * hm * hm
            Tm = sum(T[r] * mu ** r for r in range(len(T)))
            lead = 1 - c2 * mu * mu * Tm * om
            if gnote:
                if name == 'gA':
                    check(lead > 0 and F(6857, 10 ** 11) < lead < F(6858, 10 ** 11),
                          'F: gA the note majorant constant is 0.999999931426... (1 - 6.857430e-8)')
                else:
                    check(lead > 0 and F(2191, 10 ** 7) < lead < F(2192, 10 ** 7),
                          'F: gT the note majorant constant is 0.9997808... (1 - 2.191467e-4)')
            else:
                check(lead < 0, 'F: %s with the TRUE g the leading coefficient 1-P(mu) is NEGATIVE' % name)
                if name == 'gA':
                    check(F(-3817206687, 10 ** 20) < lead < F(-3817206686, 10 ** 20),
                          'F: gA the true leading coefficient is -3.817206686e-11')
                else:
                    check(F(-79791, 10 ** 10) < lead < F(-79790, 10 ** 10),
                          'F: gT the true leading coefficient is -7.9790e-6')
        # the exact 1/(1+g)^2 limit at the mean is above 1 for gA
        if name == 'gA':
            gm = g_limit_closed(mu, p)
            ex = c2 * mu * mu / (1 - mu) ** 2 / (1 + gm) ** 2
            check(ex > 1, 'F: gA the exact-majorant limit at the mean is above 1')
            check(ex - 1 == F(59947241682698622457324185801593, 4712994476475497483564199358654942584326416),
                  'F: gA exact-majorant limit excess is 1.2719565e-11')


# ----------------------------------------- [G] the final polynomial certificate
def pshift(a, x0):
    n = len(a) - 1
    out = [F(0)] * (n + 1)
    for j, c in enumerate(a):
        if c:
            for i in range(j + 1):
                out[i] += c * F(math.comb(j, i)) * x0 ** (j - i)
    return out


def peval(a, x):
    s = F(0)
    for c in reversed(a):
        s = s * x + c
    return s


def build_certificate(p, h, q, C, mom):
    p0, p1, p2 = p
    T = [F(r + 1) for r in range(5)] + [F(6) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2]
    x2T = pmul([F(0), F(0), F(1)], T)
    c2 = (p0 / p1) ** 2
    om = padd(padd([F(1)], [-2 * v for v in h]), [3 * v for v in pmul(h, h)])
    P0 = pmul([c2 * v for v in x2T], om)
    P1 = [2 * q * c2 * v for v in pmul(x2T, padd([F(1)], [-3 * v for v in h]))]
    P2 = [3 * q * q * c2 * v for v in x2T]
    deg = max(len(P0), len(P1), len(P2)) - 1
    Fnum = [F(0)] * (deg + 1)
    for r, Pc in enumerate((P0, P1, P2)):
        for s, Ps in enumerate(Pc):
            if not Ps:
                continue
            for i, coef in enumerate(mom[s]):
                if coef:
                    expo = i - s - r + deg
                    check(expo >= 0, 'G: exponent nonnegative (s=%d r=%d i=%d)' % (s, r, i))
                    Fnum[expo] += Ps * coef
    G = [F(0)] * (deg + 2)
    for i, v in enumerate(Fnum):
        G[i + 1] -= v
    G[deg + 1] += F(1)
    G[deg] += F(C)
    return Fnum, deg, G


def block_G():
    q = F(1, 2)
    for name, p in (('gA', GA), ('gT', GT)):
        mom = moment_polys(p, 17)
        h = h_series(p, gnote=True)
        Fnum, deg, G = build_certificate(p, h, q, F(1224), mom)
        check(deg == 17, 'G: %s the certificate degree is 17' % name)
        Gs = pshift(G, F(N0))
        check(all(v >= 0 for v in Gs), 'G: %s every coefficient of G(4001+u) is >= 0 for the note h' % name)
        check(Gs[-1] > 0, 'G: %s the leading coefficient is positive for the note h' % name)
        # the identity G(N) = N^18 (1 + 1224/N - F(N)) at sample N
        for N in (4001, 4002, 10 ** 4, 10 ** 6, 57402):
            Fv = sum(c * F(N) ** (i - deg) for i, c in enumerate(Fnum))
            check(peval(G, F(N)) == F(N) ** (deg + 1) * (1 + F(1224) / F(N) - Fv),
                  'G: %s identity G(N) = N^18(1+1224/N-F(N)) at N=%d' % (name, N))
        # the leading coefficient is exactly 1 - P(mu)
        mu = p[1] + 2 * p[2]
        T = [F(r + 1) for r in range(5)] + [F(6) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2]
        x2T = pmul([F(0), F(0), F(1)], T)
        c2 = (p[0] / p[1]) ** 2
        hm = sum(h[r] * mu ** r for r in range(len(h)))
        Pmu = c2 * mu * mu * sum(T[r] * mu ** r for r in range(len(T))) * (1 - 2 * hm + 3 * hm * hm)
        check(Gs[-1] == 1 - Pmu, 'G: %s the leading coefficient is exactly 1 - P(mu)' % name)
        # with the true h the leading coefficient is negative
        h2 = h_series(p, gnote=False)
        Fnum2, deg2, G2 = build_certificate(p, h2, q, F(1224), mom)
        Gs2 = pshift(G2, F(N0))
        check(Gs2[-1] < 0, 'G: %s with the TRUE h the leading coefficient is NEGATIVE' % name)
        check(not all(v >= 0 for v in Gs2), 'G: %s with the TRUE h the certificate FAILS' % name)
        if name == 'gA':
            check(F(-3817206687, 10 ** 20) < Gs2[-1] < F(-3817206686, 10 ** 20),
                  'G: gA the true certificate leading coefficient is -3.817206686e-11')


def block_H():
    for name, p in (('gA', GA), ('gT', GT)):
        sup = F(0)
        for N in range(3, 41):
            A = pow_law(p, N)
            M = 2 * N
            S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, M + 1))
            check(S1 <= 1 + F(1225, N), 'H: %s S_1(N) <= 1+1225/N at N=%d' % (name, N))
            tau1 = A[M]
            var1 = S1 - (1 - tau1) ** 2
            check(var1 <= F(35 ** 2, N), 'H: %s Var_1 <= b_1^2/N at N=%d' % (name, N))
            check(2 * tau1 <= F(1, N), 'H: %s 2 p_2^N <= 1/N at N=%d' % (name, N))
            sup = max(sup, N * (S1 - 1))
        if name == 'gA':
            check(F(120132, 100) < sup < F(120133, 100), 'H: gA sup_{3<=N<=40} N(S_1-1) = 1201.323686...')
            check(35 == math.ceil(math.sqrt(float(sup))), 'H: b_1 = 35 = ceil(sqrt(sup))')
            check(34 ** 2 < sup, 'H: (b_1-1)^2 < sup')
            check(sup == 3 * (sum(pow_law(p, 3)[k - 1] ** 2 / pow_law(p, 3)[k] for k in range(1, 7)) - 1),
                  'H: the supremum is at N = 3')
        else:
            check(sup < F(2250, 100), 'H: gT sup is far smaller (22.46...)')


def block_I():
    p = GA
    p0, p1, p2 = p
    # rational upper bounds for e^s (my own: the 6-term Taylor sums plus a geometric tail)
    def exp_upper(s, terms=8):
        tot = F(0)
        for r in range(terms):
            tot += s ** r / F(math.factorial(r))
        rest = s ** terms / F(math.factorial(terms))
        return tot + rest / (1 - s / F(terms + 1))
    best = F(0)
    for s in (F(1, 4), F(1), F(4)):
        psi = p0 + p1 * exp_upper(s) + p2 * exp_upper(2 * s)
        cand = s * XMAX - (psi - 1)
        best = max(best, cand)
    check(best > F(1, 40), 'I: lam = max_s (s c - (psi_hi(s)-1)) > 1/40')
    lam = best
    check(4 / lam < 200, 'I: 4/lam < 200')
    check(4 / lam < N0, 'I: 4/lam < 4001 (monotonicity applies from N0)')
    a2 = (p1 / p2) ** 2
    R = 100
    x = lam * N0
    check(x ** R / F(math.factorial(R)) >= 3 * a2 * N0 ** 4,
          'I: (lam N0)^100/100! >= 3 (p_1/p_2)^2 N0^4 (the tail base case)')
    # gT
    p0, p1, p2 = GT
    best = F(0)
    for s in (F(1, 4), F(1), F(4)):
        psi = p0 + p1 * exp_upper(s) + p2 * exp_upper(2 * s)
        best = max(best, s * XMAX - (psi - 1))
    check(best > F(1, 40), 'I: gT lam > 1/40')
    check(4 / best < N0, 'I: gT 4/lam < 4001')
    check((best * N0) ** R / F(math.factorial(R)) >= 3 * (p1 / p2) ** 2 * N0 ** 4,
          'I: gT tail base case')


def block_J():
    text = open(NOTE, encoding='utf-8').read()
    def num(pattern):
        m = re.search(pattern, text)
        check(m is not None, 'J: the note contains %r' % pattern)
        return F(m.group(1))
    check(num(r'`(0\.999999931426)\.\.\.`') == F(999999931426, 10 ** 12), 'J: the note pins 0.999999931426...')
    check(num(r'`(6\.857430)\.\.\.\*10\^\{-8\}`') == F(6857430, 10 ** 6), 'J: the note pins 6.857430...*10^-8')
    check(num(r'`(2\.19146)\.\.\.\*10\^\{-4\}`') == F(219146, 10 ** 5), 'J: the note pins 2.19146...*10^-4')
    check(num(r'`(1201\.323686)\.\.\.`') == F(1201323686, 10 ** 6), 'J: the note pins 1201.323686...')
    check(num(r'(1200\.778282)\.\.\.') == F(1200778282, 10 ** 6), 'J: the note pins 1200.778282...')
    check('O4 stays **OPEN**' in text, 'J: O4 stays OPEN')
    check('`(Info-Upper)` stays a **conjecture**' in text, 'J: (Info-Upper) stays a conjecture')
    check('is **not** proved' in text, 'J: (MI) is not proved')
    check('N >= 4001' in text, 'J: the claimed range starts at 4001')
    check('nonincreasing' not in text, 'J: the repaired rho direction is not reintroduced')
    check('1/Var(gA_4) = 1200 ' not in text and '1/Var(gA_4) = 1200.' not in text,
          'J: the removed claim 1/Var = 1200 is not reintroduced')
    for bad in ('sorry', 'admit', 'axiom'):
        check(re.search(r'\b%s\b' % bad, text) is None, 'J: no %r introduced' % bad)
    check('eps = 1/20' in text or 'epsilon = 1/20' in text, 'J: exactly eps = 1/20')
    check('milestone 2' in text or 'M2' in text, 'J: the milestone is named')
    check('O4 stays **OPEN**' in text and 'conjecture' in text, 'J: no leaf upgraded')


def block_L():
    """Exact S_1 bracket at N = 4001 by the forward recurrence, O(1) memory."""
    N = 4001
    a, b, c = 12949201, 10798, 1
    bm2 = pow(a, N)
    bm1 = N * b * pow(a, N - 1)
    lo = 0
    hi = 0
    lo += (bm2 * bm2) // bm1
    hi += (bm2 * bm2) // bm1 + 1
    prev2, prev1 = bm2, bm1
    for k in range(1, 2 * N):
        num = b * (N - k) * prev1 + (2 * N - k + 1) * prev2
        den = (k + 1) * a
        q, r = divmod(num, den)
        check(r == 0, 'L: the forward Riccati division is exact at k=%d' % k)
        cur = q
        if k >= 1:
            lo += (prev1 * prev1) // cur
            hi += (prev1 * prev1) // cur + 1
        prev2, prev1 = prev1, cur
    D = DEN ** N
    check(lo <= (F(1) + F(1225, N)) * D and hi <= (F(1) + F(1225, N)) * D,
          'L: S_1(4001) <= 1 + 1225/4001 exactly (integer bracket over 60^16004)')
    check(F(1300119, 10 ** 6) < F((lo + hi), 2) / D < F(1300120, 10 ** 6),
          'L: S_1(4001) in (1.300119, 1.300120)')


# ------------------------------------------------------------ [K] mutations
MUTATIONS = [
    ('statement: b_1 = 35 -> 34',
     "check(35 == math.ceil(math.sqrt(float(sup))), 'H: b_1 = 35 = ceil(sqrt(sup))')",
     "check(34 == math.ceil(math.sqrt(float(sup))), 'H: b_1 = 34 = ceil(sqrt(sup))')"),
    ('statement: the note g replaced by the true g in the limit check',
     "check(g_note(u, p) > g_limit_closed(u, p), 'C: %s the note g(%s) exceeds the true limit' % (name, u))",
     "check(g_note(u, p) < g_limit_closed(u, p), 'C: %s the note g(%s) exceeds the true limit' % (name, u))"),
    ('discrete correction: q = 1/2 -> 1/10',
     "q = F(1, 2)\n    for name, p in (('gA', GA), ('gT', GT)):\n        p0, p1, p2 = p\n        Gbound",
     "q = F(1, 10)\n    for name, p in (('gA', GA), ('gT', GT)):\n        p0, p1, p2 = p\n        Gbound"),
    ('moment: interpolation nodes shifted by one',
     "xs = [F(N) for N in range(1, s + 2)]",
     "xs = [F(N) for N in range(2, s + 3)]"),
    ('target: 1224 -> 1200 (stronger than the certificate)',
     "Fnum, deg, G = build_certificate(p, h, q, F(1224), mom)",
     "Fnum, deg, G = build_certificate(p, h, q, F(1200), mom)"),
    ('chain law: 19/20 -> 18/20',
     "F(19, 20) if i == j else F(1, 60)", "F(18, 20) if i == j else F(1, 60)"),
    ('T truncation: the remainder dropped',
     "T = [F(r + 1) for r in range(5)] + [F(6) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2]",
     "T = [F(r + 1) for r in range(5)] + [F(0)]"),
    ('Bernstein: strict instead of non-strict',
     "check(all(b >= 0 for b in beta),", "check(all(b > 0 for b in beta),"),
    ('text pin: 1201.323686 -> 1201.323687',
     "F(1201323686, 10 ** 6)", "F(1201323687, 10 ** 6)"),
]


def run_mutations():
    src = open(os.path.abspath(__file__), encoding='utf-8').read()
    caught = 0
    for desc, old, new in MUTATIONS:
        if old not in src:
            print('   [K] NOT APPLICABLE (stale): %s' % desc)
            continue
        mutant = src.replace(old, new, 1)
        path = os.path.join(HERE, '.mutant_law10_audit.py')
        with open(path, 'w', encoding='utf-8') as f:
            f.write(mutant)
        try:
            r = subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=900)
            dead = (r.returncode != 0)
        finally:
            os.unlink(path)
        print('   [K] %-4s %s' % ('caught' if dead else 'SURVIVED', desc))
        caught += 1 if dead else 0
    print('mutation summary: %d of %d caught' % (caught, len(MUTATIONS)))
    check(caught == len(MUTATIONS), 'K: all mutations caught')


def main():
    if '--mutations' in sys.argv:
        run_mutations()
        print('OK: mutations')
        return
    block_A()
    block_Q()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    block_J()
    if '--long' in sys.argv:
        block_L()
    print('OK: %d exact checks passed' % CHECKS[0])


if __name__ == '__main__':
    main()
