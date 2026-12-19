#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law13-506.md.

The touching majorant at the mean for the B = L information slice, e = L/4
(m = 4, N = e - 3), exactly eps = 1/20: the comparison G_k vs G_inf, the
touching polynomial Q0, and the Laurent certificate for j = 1..9.

What is checked (exact integer / Fraction arithmetic unless labelled):

  [A] the two bulk one-read count laws gA_4, gT_4 (nonnegative, sum 60^4,
      direct expansion at N = 2), their cumulants kappa_1..kappa_? pinned at
      low order, and the moment-cumulant recursion;
  [B] the exact identities at the mean mu: W(mu) = rhoB(mu)(rhoB(mu)-1),
      f(mu) = 1, f'(mu) = 1/kappa_2;
  [C] the rational bounds for sqrt(Q(x)) on [0,c]: the alternating series of
      sqrt(1+u), u = c2 x^2/A^2, with A = 1+(4a-1)x;
  [D] the comparison constants: g'(x) + 0.776 g(x) <= 3/5 on [0, 26/100]
      (Bernstein), which is what Lemma 13.2 (the two-sided invariant
      -C/N <= G_k - G_inf(k/N) <= 0) needs;
  [E] the touching majorant Q0 = T_11(f at mu) + lam (x-mu)^12: Q0 >= f on
      [1/N0, c] (Bernstein with the rational sqrt bound), Q0 >= 0 on
      [c, 2+1/N0];
  [F] the Laurent coefficients of E[prod_i Q0((X+i)/N)] - 1 for j = 1..9:
      c_0 = 0 exactly, c_1, K <= K_ub, and the certificate
      c_1 + K_ub/N0 + T_0' <= b_j^2 (no N_max, all N);
  [G] the tail: the two-piece Markov bound dominates the exact tail, the
      monotone-tail conditions at N0, T_0' = e^{3/2} T_0;
  [H] the base range 3 <= N <= 199: exact S_j and tau_j for N <= 40, exact
      fixed-point integers with an explicit truncation bound for 41 <= N
      <= 199, and Var_j <= b_j^2/N;
  [I] the exact all-pairs (MI) table at N = 3..8 with the b_j;
  [J] text pins of the note, parsed exactly;
  [K] mutation mode.

Standard library only.  Default runtime: a few minutes.
"""

import functools
import hashlib
import math
import os
import re
import subprocess
import sys
from fractions import Fraction as F

CHECK = []
NAMES = set()


def check(name, cond):
    if name in NAMES:
        raise AssertionError('duplicate check name: %s' % name)
    NAMES.add(name)
    CHECK.append((name, bool(cond)))
    if not cond:
        raise AssertionError('FAILED: %s' % name)


# ----------------------------------------------------------------------------
# polynomial helpers (coefficients in Q)

def poly_mul(A, B):
    R = [F(0)]*(len(A)+len(B)-1)
    for i, ai in enumerate(A):
        if ai:
            for j, bj in enumerate(B):
                if bj:
                    R[i+j] += ai*bj
    return R


def poly_add(A, B):
    n = max(len(A), len(B))
    R = [F(0)]*n
    for i, v in enumerate(A):
        R[i] += v
    for i, v in enumerate(B):
        R[i] += v
    return R


def poly_sub(A, B):
    n = max(len(A), len(B))
    R = [F(0)]*n
    for i, v in enumerate(A):
        R[i] += v
    for i, v in enumerate(B):
        R[i] -= v
    return R


def poly_scale(A, s):
    return [s*v for v in A]


def poly_eval(Q, x):
    s = F(0)
    for r in range(len(Q)-1, -1, -1):
        s = s*x + Q[r]
    return s


def poly_shift(Q, a):
    """Coefficients of Q(x+a)."""
    R = [F(0)]
    for coef in reversed(Q):
        R = poly_mul(R, [a, F(1)])
        R[0] += coef
    return R


def bernstein(coef, a, b):
    """Bernstein coefficients of sum coef[r] x^r on [a,b] (exact)."""
    n = len(coef)-1
    poly = [F(0)]*(n+1)
    for r, c in enumerate(coef):
        if c == 0:
            continue
        for u in range(r+1):
            poly[u] += c*F(math.comb(r, u))*F(a)**(r-u)*F(b-a)**u
    bern = [F(0)]*(n+1)
    for u in range(n+1):
        if poly[u] == 0:
            continue
        for i in range(u, n+1):
            bern[i] += poly[u]*F(math.comb(i, u), math.comb(n, u))
    return bern


# ----------------------------------------------------------------------------
# the bulk laws

H = 60**4
LAWS = {'gA': (12949201, 10798, 1), 'gT': (12347649, 609102, 3249)}
BJ = {0: 1, 1: 35, 2: 1145, 3: 56595, 4: 4243763, 5: 491171278,
      6: 80608723056, 7: 1960195539707, 8: 334804958323590,
      9: 8068046294131618}

C = F(1, 4)        # the bulk cutoff
N0 = 200          # the analytic threshold
XMAX = F(26, 100)  # the comparison range
CRM = F(3, 5)      # the invariant constant C of Lemma 13.2


def setup(name):
    return tuple(F(v, H) for v in LAWS[name])


@functools.lru_cache(maxsize=16)
def coeffs_int(N, q):
    a = [1]
    for _ in range(N):
        b = [0]*(len(a)+2)
        for i, v in enumerate(a):
            b[i] += v*q[0]
            b[i+1] += v*q[1]
            b[i+2] += v*q[2]
        a = b
    return a


def cumulants(p, rmax):
    p0, p1, p2 = p
    n = rmax+1
    fact = [1]*(n+1)
    for i in range(1, n+1):
        fact[i] = fact[i-1]*i
    u = [F(0)]*n
    for r in range(1, n):
        u[r] = (p1 + F(2)**r*p2)/p0/fact[r]
    v = [F(0)]*n
    kap = [F(0)]*n
    for r in range(1, n):
        s = sum(F(i)*v[i]*u[r-i] for i in range(1, r))
        v[r] = (u[r] - s/F(r))*p0
        kap[r] = v[r]*fact[r]
    return kap


def moment_polys(kap, rmax):
    """E[X^r] as a polynomial in N (list of coefficients), r <= rmax."""
    E = [[F(1)]]
    for r in range(1, rmax+1):
        poly = [F(0)]*(r+1)
        for i in range(1, r+1):
            coef = F(math.comb(r-1, i-1))*kap[i]
            prev = E[r-i]
            for m, val in enumerate(prev):
                if val:
                    poly[m+1] += coef*val
        E.append(poly)
    return E


# ----------------------------------------------------------------------------
# f_inf and its series

def W_of(x, p):
    return p[2]*p[0]*x*(2-x)/(p[1]**2*(1-x)**2)


def Q_of(x, p):
    a = p[2]*p[0]/p[1]**2
    return (1-x)**2 + 4*a*x*(2-x)


def Asqrt_data(p):
    """Q = A^2 + c2 x^2 with A = 1+(4a-1)x, c2 = 4a(1-4a)."""
    a = p[2]*p[0]/p[1]**2
    return a, [F(1), 4*a-1], 4*a*(1-4*a)


def sqrtQ_bounds(x, p):
    """Rational lower/upper bounds of sqrt(Q(x)) via the alternating series.

    the alternating series of sqrt(1+u): S6 <= sqrt(1+u) <= S5, where
    S5 = 1+u/2-u^2/8+u^3/16-5u^4/128 and S6 = S5+7u^5/256 (for 0<=u<=1).
    """
    a, A, c2 = Asqrt_data(p)
    Av = poly_eval(A, x)
    u = c2*x*x/(Av*Av)
    def S(m):
        # coefficients of sqrt(1+u) up to u^m
        s = F(0)
        coef = F(1)
        for n in range(m+1):
            s += coef*u**n
            coef = coef*F(1-2*n, 2*(n+1))
        return s
    return Av*S(6), Av*S(5), u


def f_bounds(x, p):
    """Rational lower/upper bounds of f_inf(x) for 0 <= x <= c."""
    slo, shi, u = sqrtQ_bounds(x, p)
    return 2*p[0]/p[1]*x/(1-x+shi), 2*p[0]/p[1]*x/(1-x+slo)


def G_bounds(x, p):
    slo, shi, u = sqrtQ_bounds(x, p)
    return (slo/(1-x)-1)/2, (shi/(1-x)-1)/2


def series_rat(num, den, D, x0):
    Np = poly_shift(num, x0)
    Dp = poly_shift(den, x0)
    q = []
    d0 = Dp[0]
    for n in range(D):
        s = Np[n] if n < len(Np) else F(0)
        for i in range(1, n+1):
            if i < len(Dp):
                s -= Dp[i]*q[n-i]
        q.append(s/d0)
    return q


def series_to_poly(ser, x0, D):
    """Convert a series in u = x-x0 to a polynomial of degree < D in x."""
    out = [F(0)]*D
    for r in range(min(D, len(ser))):
        term = [F(1)]
        for _ in range(r):
            term = poly_mul(term, [-x0, F(1)])
        for i, v in enumerate(term):
            out[i] += ser[r]*v
    return out


def f_series(p, mu, D):
    """Taylor coefficients of f_inf at mu, up to D-1, exactly."""
    a, A, c2 = Asqrt_data(p)
    Qpoly = [F(1), F(8)*a-2, F(1)-4*a]
    Qs = series_rat(Qpoly, [F(1)], D+1, mu)
    qmu = Qs[0]
    s0 = F(math.isqrt(qmu.numerator), math.isqrt(qmu.denominator))
    assert s0*s0 == qmu
    s = [s0]
    for n in range(1, D+1):
        acc = Qs[n]
        for i in range(1, n):
            acc -= s[i]*s[n-i]
        s.append(acc/(2*s0))
    s_poly = series_to_poly(s, mu, D+1)
    den = poly_add([F(1), F(-1)], s_poly)
    num = [F(0), 2*p[0]/p[1]]
    return series_rat(num, den, D, mu)


DT0 = 11          # Taylor degree of Q0
DC0 = 12          # correction power of Q0 (even)
DT1 = 8          # Taylor degree of Q1
LAM0 = F(10)**10  # correction coefficient of Q0 (at power DC0)
BETA1 = F(200)    # correction coefficient of Q1 (at x)


def build_Q(p):
    mu = p[1]+2*p[2]
    p0, p1 = p[0], p[1]
    a, A, c2 = Asqrt_data(p)
    fs = f_series(p, mu, DT0+3)
    Q0 = poly_add(series_to_poly(fs[:DT0], mu, DT0),
                  series_to_poly([F(0)]*DC0+[LAM0], mu, DC0+1))
    # f_1 = f(1/x + E/(1+g)), E = 1/4 + 6x/5:
    # f = 2(p0/p1)x/(1-x+s), 1+g = (1+s-x)/(2(1-x)),
    # f_1 = 2(p0/p1)/(1+s-x) + 4(p0/p1) x E (1-x)/(1+s-x)^2.
    D = DT1+3
    Qpoly = [F(1), F(8)*a-2, F(1)-4*a]
    Qs = series_rat(Qpoly, [F(1)], D+1, mu)
    qmu = Qs[0]
    s0 = F(math.isqrt(qmu.numerator), math.isqrt(qmu.denominator))
    assert s0*s0 == qmu
    s = [s0]
    for n in range(1, D+1):
        acc = Qs[n]
        for i in range(1, n):
            acc -= s[i]*s[n-i]
        s.append(acc/(2*s0))
    # series of 1/(1+s-x) at mu: den = (1-mu)+s_0 + (s_1-1)u + s_2u^2 + ...
    denser = [(F(1)-mu + s[0])] + [s[n] - (F(1) if n == 1 else F(0)) for n in range(1, D)]
    invden = series_rat([F(1)], denser, D, 0)
    omx = [F(1)-mu, F(-1)]
    omxser = [omx[n] if n < 2 else F(0) for n in range(D)]
    f = fs
    f1 = [F(0)]*D
    Eser = [F(1, 4)+F(6, 5)*mu, F(6, 5)]
    for n in range(D):
        # 2(p0/p1)*invden
        f1[n] += 2*p0/p1*invden[n]
        # 4(p0/p1) * [x E (1-x)] series * invden^2
        xE = poly_mul([mu, F(1)], Eser)
        xEomx = poly_mul(xE, omxser)
        acc = sum(xEomx[i]*invden[n-i] for i in range(min(n+1, len(xEomx))))
        # invden^2
        invden2 = [sum(invden[i]*invden[m] for i in range(m+1)) for m in range(D)]
        acc = sum(xEomx[i]*invden2[n-i] for i in range(min(n+1, len(xEomx))))
        f1[n] += 4*p0/p1*acc
    Q1 = [F(0)]
    Q2 = [F_2_bound(p, mu)]
    return Q0, Q1, Q2, fs, f1, mu


def series_sqrt(u, m):
    """Truncated alternating series of sqrt(1+u) at a rational u."""
    coef = F(1)
    s = F(0)
    for n in range(m+1):
        s += coef*u**n
        coef = coef*F(1-2*n, 2*(n+1))
    return s


def poly_pow(A, n):
    R = [F(1)]
    for _ in range(n):
        R = poly_mul(R, A)
    return R


def poly_sqrt_trunc(m):
    coef = F(1)
    out = [F(1)]
    for n in range(1, m+1):
        coef = coef*F(1-2*(n-1), 2*n)
        out.append(coef)
    return out


def A_of(p):
    a = p[2]*p[0]/p[1]**2
    return [F(1), 4*a-1]


def c2_of(p):
    a = p[2]*p[0]/p[1]**2
    return 4*a*(1-4*a)


def F_2_bound(p, mu):
    """Rational upper bound of F_2 = f[3E^2/(1+g)^2 + E_2/(1+g) + 1/(1-x)^2]

    on [1/N0, c], E = 1/4+6x/5, E_2 = 3 (the second-order invariant from
    g''/2 <= 3, block D).  This bounds the exact 1/N^2 coefficient of
    rho(k+1)/f_inf(y), y = (k+1)/N, under -E/N-E_2/N^2 <= d <= 0 and
    F_1 = E/(1+g) - 1/(1-y) <= -1/4.  Rounded up to a multiple of 1/100.
    """
    SUB = 64
    best = F(0)
    A = A_of(p)
    c2 = c2_of(p)
    for i in range(SUB):
        lo = F(1, N0) + (C-F(1, N0))*F(i, SUB)
        hi = F(1, N0) + (C-F(1, N0))*F(i+1, SUB)
        uhi = c2*hi*hi/poly_eval(A, hi)**2
        fhi = 2*p[0]/p[1]*hi/(1-lo + poly_eval(A, lo)*series_sqrt(uhi, 6))
        Emax = F(1, 4)+F(6, 5)*hi
        val = fhi*(3*Emax*Emax + F(3) + F(1)/(1-hi)**2)
        if val > best:
            best = val
    return F(math.ceil(best*100), 100)


def bernstein_sub(poly, lo, hi, SUB=128):
    """True if every Bernstein coefficient on each subinterval is >= 0."""
    for i in range(SUB):
        a = lo + (hi-lo)*F(i, SUB)
        b = lo + (hi-lo)*F(i+1, SUB)
        bc = bernstein(poly, a, b)
        if not all(v >= 0 for v in bc):
            return False
    return True


def block_A():
    for name, q in LAWS.items():
        check('A: %s entries nonnegative' % name, all(v >= 0 for v in q))
        check('A: %s sums to 60^4' % name, sum(q) == H)
        a = coeffs_int(2, q)
        check('A: %s N=2 direct expansion' % name,
              a == [q[0]**2, 2*q[0]*q[1], q[1]**2+2*q[0]*q[2], 2*q[1]*q[2], q[2]**2])
    kapA = cumulants(setup('gA'), 12)
    kapT = cumulants(setup('gT'), 12)
    check('A: gA kappa_1 = 1/1200', kapA[1] == F(1, 1200))
    check('A: gA kappa_2 = 10793/12960000', kapA[2] == F(10793, 12960000))
    check('A: gA kappa_3 = 1077901/1296000000', kapA[3] == F(1077901, 1296000000))
    check('A: gA kappa_4 pinned', kapA[4] == F(23222289553, 27993600000000))
    check('A: gA kappa_5 pinned', kapA[5] == F(6930521859041, 8398080000000000))
    check('A: gT kappa_1 = 19/400', kapT[1] == F(19, 400))
    check('A: gT kappa_2 = 65873/1440000', kapT[2] == F(65873, 1440000))
    check('A: gT kappa_3 pinned', kapT[3] == F(678053, 16000000))
    check('A: gT kappa_4 pinned', kapT[4] == F(12460823713, 345600000000))
    for name, p, kap in (('gA', setup('gA'), kapA), ('gT', setup('gT'), kapT)):
        m = lambda r: F(1) if r == 0 else p[1] + F(2)**r*p[2]
        check('A: %s moment-cumulant recursion' % name,
              all(m(r) == sum(F(math.comb(r-1, i-1))*kap[i]*m(r-i)
                              for i in range(1, r+1)) for r in range(1, 9)))
    check('A: 1/kappa_2 = 12960000/10793', 1/kapA[2] == F(12960000, 10793))


# ----------------------------------------------------------------------------
# [B] exact identities at the mean

def block_B():
    for name in LAWS:
        p = setup(name)
        mu = p[1]+2*p[2]
        a = p[2]*p[0]/p[1]**2
        W = W_of(mu, p)
        rhoB = p[0]/p[1]*mu/(1-mu)
        check('B: %s W(mu) = rhoB(rhoB-1)' % name, W == rhoB*(rhoB-1))
        fs = f_series(p, mu, 6)
        check('B: %s f(mu) = 1' % name, fs[0] == 1)
        kap2 = p[1]+4*p[2]-mu*mu
        check('B: %s f\'(mu) = 1/kappa_2' % name, fs[1] == 1/kap2)
        # Q(mu) is a rational square
        qmu = Q_of(mu, p)
        s0 = F(math.isqrt(qmu.numerator), math.isqrt(qmu.denominator))
        check('B: %s Q(mu) square' % name, s0*s0 == qmu)


# ----------------------------------------------------------------------------
# [C] the rational sqrt bounds

def block_C():
    for name in LAWS:
        p = setup(name)
        a, A, c2 = Asqrt_data(p)
        # u <= 1/8 on [0, c]
        # u = c2 x^2 / A^2 <= 1/8  <=>  c2 x^2 <= A^2/8 on [0,c]
        lhs = [F(0), F(0), c2]
        rhs = poly_scale(poly_mul(A, A), F(1, 8))
        bc = bernstein(poly_sub(rhs, lhs), F(0), C)
        check('C: %s u <= 1/8 on [0,c]' % name, all(v >= 0 for v in bc))
        # alternating series: S6^2 >= 1+u >= S5^2 on [0,1/8]
        def S(m):
            coef = F(1)
            out = [F(1)]
            for n in range(1, m+1):
                coef = coef*F(1-2*(n-1), 2*n)
                out.append(coef)
            return out
        S5 = S(5)
        S6 = S(6)
        oneu = [F(1), F(1)]
        diff6 = poly_sub(poly_mul(S6, S6), oneu)     # >= 0 on [0,1/8]
        diff5 = poly_sub(oneu, poly_mul(S5, S5))     # >= 0 on [0,1/8]
        for tag, d in (('S5^2 >= 1+u', poly_sub(poly_mul(S5, S5), oneu)),
                       ('S6^2 <= 1+u', poly_sub(oneu, poly_mul(S6, S6)))):
            bc = bernstein(d, F(0), F(1, 8))
            check('C: %s %s on [0,1/8]' % (name, tag), all(v >= 0 for v in bc))
        # Q = A^2 + c2 x^2 exactly
        check('C: %s Q = A^2+c2x^2' % name,
              all(v == 0 for v in poly_sub(Q_ofx(p), poly_add(poly_mul(A, A), [F(0), F(0), c2]))))


def Q_ofx(p):
    a = p[2]*p[0]/p[1]**2
    return [F(1), F(8)*a-2, F(1)-4*a]


# ----------------------------------------------------------------------------
# [D] the comparison constants

def block_D():
    """The comparison constants of Lemma 13.2.

    Invariant: -E(x_k)/N - E_2/N^2 <= G_k - G_inf(x_k) <= 0, with
    E(x) = 1/4 + 6x/5 and E_2 = 3.  With x' = x+1/N, a_1 = 1/((1-x)(2-x)):

    upper step (d' <= 0): N eta_k >= a_1, and it suffices that
        E/(1+g) + 2E^2/(N(1+g)^2) <= N eta_k,
    checked coarsely as Emax + 2Emax^2/N0 <= 97/125 <= N eta_k (97/125 is
    a lower bound of N eta_k for k <= XMAX N).

    lower step (d' >= -E/N - E_2/N^2): it suffices that
        g'(1 - a_1/N) + g a_1 >= g E/(1+g) + 2g E^2/(N(1+g)^2)
    for x <= X1 = c+1/N0, since g and a_1 are increasing.  Both sides are
    evaluated at X1 with constant bounds q_min <= sqrt Q, gmax >= g.

    base: N g(1/N) <= N W(1/N) <= 2a/(1-1/N0)^2 <= E(1/N).
    """
    X1 = C + F(1, N0)
    for name in LAWS:
        p = setup(name)
        a, A, c2 = Asqrt_data(p)
        # sqrt(Q) >= A(X1) * S6(u(X1)) on [0, X1] (A, sqrt increasing in x)
        qmin = poly_eval(A, X1)*series_sqrt(c2*X1*X1/poly_eval(A, X1)**2, 6)
        rmax = poly_eval(A, F(0))*series_sqrt(c2*X1*X1/poly_eval(A, F(0))**2, 5)
        gmax = (rmax/(1-X1)-1)/2
        a1max = F(1, (1-X1)*(2-X1))
        Emax = F(1, 4)+F(6, 5)*X1
        # upper step
        check('D1: %s upper step constant' % name,
              Emax + 2*Emax*Emax/F(N0) <= F(97, 125))
        # lower step at X1
        lhs = (2*a*(1-a1max/F(N0))/(1-X1)**2/qmin + gmax*a1max)*(1+gmax)
        rhs = gmax*Emax + 2*gmax*Emax*Emax/(F(N0)*(1+gmax))
        check('D2: %s lower step constant' % name, lhs >= rhs)
        # base
        check('D3: %s base' % name,
              2*a/(1-F(1, N0))**2 <= F(1, 4))
        # g''/2 <= 3: g'' = (W''-2 g'^2)/(1+2g) <= W'' <= 6a/(1-c)^4
        check('D4: %s g\'\' bound' % name,
              F(6)*p[2]*p[0]/p[1]**2/F(3, 4)**4 <= F(3))
        # u <= 1/8 on [0, X1] (for the alternating series)
        lhs = [F(0), F(0), c2]
        rhs = poly_scale(poly_mul(A, A), F(1, 8))
        bc = bernstein(poly_sub(rhs, lhs), F(0), X1)
        check('D5: %s u <= 1/8 on [0,X1]' % name, all(v >= 0 for v in bc))
        # S5 is increasing on [0, 1/8]
        S5 = poly_sqrt_trunc(5)
        dS5 = [F(r)*S5[r] for r in range(1, len(S5))]
        bc = bernstein(dS5, F(0), F(1, 8))
        check('D6: %s S5 increasing on [0,1/8]' % name, all(v >= 0 for v in bc))
    check('D7: 97/125 <= 1/((1-XMAX)(2-XMAX))',
          F(97, 125) <= 1/((1-XMAX)*(2-XMAX)))


def bernstein_sub(poly, lo, hi, SUB=128):
    """True if every Bernstein coefficient on each subinterval is >= 0."""
    for i in range(SUB):
        a = lo + (hi-lo)*F(i, SUB)
        b = lo + (hi-lo)*F(i+1, SUB)
        bc = bernstein(poly, a, b)
        if not all(v >= 0 for v in bc):
            return False
    return True


def block_A():
    for name, q in LAWS.items():
        check('A: %s entries nonnegative' % name, all(v >= 0 for v in q))
        check('A: %s sums to 60^4' % name, sum(q) == H)
        a = coeffs_int(2, q)
        check('A: %s N=2 direct expansion' % name,
              a == [q[0]**2, 2*q[0]*q[1], q[1]**2+2*q[0]*q[2], 2*q[1]*q[2], q[2]**2])
    kapA = cumulants(setup('gA'), 12)
    kapT = cumulants(setup('gT'), 12)
    check('A: gA kappa_1 = 1/1200', kapA[1] == F(1, 1200))
    check('A: gA kappa_2 = 10793/12960000', kapA[2] == F(10793, 12960000))
    check('A: gA kappa_3 = 1077901/1296000000', kapA[3] == F(1077901, 1296000000))
    check('A: gA kappa_4 pinned', kapA[4] == F(23222289553, 27993600000000))
    check('A: gA kappa_5 pinned', kapA[5] == F(6930521859041, 8398080000000000))
    check('A: gT kappa_1 = 19/400', kapT[1] == F(19, 400))
    check('A: gT kappa_2 = 65873/1440000', kapT[2] == F(65873, 1440000))
    check('A: gT kappa_3 pinned', kapT[3] == F(678053, 16000000))
    check('A: gT kappa_4 pinned', kapT[4] == F(12460823713, 345600000000))
    for name, p, kap in (('gA', setup('gA'), kapA), ('gT', setup('gT'), kapT)):
        m = lambda r: F(1) if r == 0 else p[1] + F(2)**r*p[2]
        check('A: %s moment-cumulant recursion' % name,
              all(m(r) == sum(F(math.comb(r-1, i-1))*kap[i]*m(r-i)
                              for i in range(1, r+1)) for r in range(1, 9)))
    check('A: 1/kappa_2 = 12960000/10793', 1/kapA[2] == F(12960000, 10793))


# ----------------------------------------------------------------------------
# [B] exact identities at the mean

def block_B():
    for name in LAWS:
        p = setup(name)
        mu = p[1]+2*p[2]
        a = p[2]*p[0]/p[1]**2
        W = W_of(mu, p)
        rhoB = p[0]/p[1]*mu/(1-mu)
        check('B: %s W(mu) = rhoB(rhoB-1)' % name, W == rhoB*(rhoB-1))
        fs = f_series(p, mu, 6)
        check('B: %s f(mu) = 1' % name, fs[0] == 1)
        kap2 = p[1]+4*p[2]-mu*mu
        check('B: %s f\'(mu) = 1/kappa_2' % name, fs[1] == 1/kap2)
        # Q(mu) is a rational square
        qmu = Q_of(mu, p)
        s0 = F(math.isqrt(qmu.numerator), math.isqrt(qmu.denominator))
        check('B: %s Q(mu) square' % name, s0*s0 == qmu)


# ----------------------------------------------------------------------------
# [C] the rational sqrt bounds

def block_C():
    for name in LAWS:
        p = setup(name)
        a, A, c2 = Asqrt_data(p)
        # u <= 1/8 on [0, c]
        # u = c2 x^2 / A^2 <= 1/8  <=>  c2 x^2 <= A^2/8 on [0,c]
        lhs = [F(0), F(0), c2]
        rhs = poly_scale(poly_mul(A, A), F(1, 8))
        bc = bernstein(poly_sub(rhs, lhs), F(0), C)
        check('C: %s u <= 1/8 on [0,c]' % name, all(v >= 0 for v in bc))
        # alternating series: S6^2 >= 1+u >= S5^2 on [0,1/8]
        def S(m):
            coef = F(1)
            out = [F(1)]
            for n in range(1, m+1):
                coef = coef*F(1-2*(n-1), 2*n)
                out.append(coef)
            return out
        S5 = S(5)
        S6 = S(6)
        oneu = [F(1), F(1)]
        diff6 = poly_sub(poly_mul(S6, S6), oneu)     # >= 0 on [0,1/8]
        diff5 = poly_sub(oneu, poly_mul(S5, S5))     # >= 0 on [0,1/8]
        for tag, d in (('S5^2 >= 1+u', poly_sub(poly_mul(S5, S5), oneu)),
                       ('S6^2 <= 1+u', poly_sub(oneu, poly_mul(S6, S6)))):
            bc = bernstein(d, F(0), F(1, 8))
            check('C: %s %s on [0,1/8]' % (name, tag), all(v >= 0 for v in bc))
        # Q = A^2 + c2 x^2 exactly
        check('C: %s Q = A^2+c2x^2' % name,
              all(v == 0 for v in poly_sub(Q_ofx(p), poly_add(poly_mul(A, A), [F(0), F(0), c2]))))


def Q_ofx(p):
    a = p[2]*p[0]/p[1]**2
    return [F(1), F(8)*a-2, F(1)-4*a]


# ----------------------------------------------------------------------------
# [D] the comparison constants

def block_D():
    """The comparison constants of Lemma 13.2.

    The invariant is -E(x_k)/N <= G_k - G_inf(x_k) <= 0, E(x) = 1/4 + 6x/5.
    The induction step needs
        E(x') (1+2g(x'))/(1+g(x')) >= 2a/((1-x')^2 q(x')) + g(x') a_1(x')
                                   + (1/N)[ g a_1 E/(1+g) + g''/2 ],
    x' = x-1/N, a_1 = 1/((1-x')(2-x')), q = sqrt Q.
    Since (1+2g)/(1+g) >= 1 and the last bracket is at most 1.2 (so its
    (1/N) term is at most 1/100 for N >= 200), the sufficient polynomial
    condition checked here on [0, c] is
        (CMP) E(x) >= 2a/((1-x)^2 q) + g_hi(x) a_1(x) + 1/100,
    with q = A(hi) S6(uhi) and g_hi = (r/(1-hi)-1)/2, r = A(lo) S5(uhi).
    """
    SUB = 64
    for name in LAWS:
        p = setup(name)
        a, A, c2 = Asqrt_data(p)
        ok = True
        for i in range(SUB):
            lo = C*F(i, SUB)
            hi = C*F(i+1, SUB)
            Alo = poly_eval(A, lo)
            Ahi = poly_eval(A, hi)
            uhi = c2*hi*hi/(Ahi*Ahi)
            q = Ahi*series_sqrt(uhi, 6)
            r = Alo*series_sqrt(uhi, 5)
            ghi = max(F(0), (r/(1-hi)-1)/2)
            E = [F(1, 4), F(6, 5)]
            lhs = poly_mul(E, poly_mul(poly_mul([F(1), F(-2), F(1)], [q]), [F(2), F(-1)]))
            rhs = poly_scale([F(2), F(-1)], 2*a)
            rhs = poly_add(rhs, poly_scale(poly_mul([q], [F(1), F(-1)]), ghi))
            rhsp = poly_mul([F(1), F(-2), F(1)], poly_mul([q], [F(2), F(-1)]))
            rhs = poly_add(rhs, poly_scale(rhsp, F(1, 100)))
            bc = bernstein(poly_sub(lhs, rhs), lo, hi)
            if not all(v >= 0 for v in bc):
                ok = False
                break
        check('D: %s comparison constant (CMP)' % name, ok)
        lhs = [F(0), F(0), c2]
        rhs = poly_scale(poly_mul(A, A), F(1, 8))
        bc = bernstein(poly_sub(rhs, lhs), F(0), C)
        check('D: %s u <= 1/8 on [0,c]' % name, all(v >= 0 for v in bc))
        S5 = poly_sqrt_trunc(5)
        dS5 = [F(r)*S5[r] for r in range(1, len(S5))]
        bc = bernstein(dS5, F(0), F(1, 8))
        check('D: %s S5 increasing on [0,1/8]' % name, all(v >= 0 for v in bc))
        check('D: %s g\'\' bound' % name,
              F(6)*p[2]*p[0]/p[1]**2/F(3, 4)**4 <= F(3))


def block_E():
    for name in LAWS:
        p = setup(name)
        Q0, Q1, Q2, fs, f1s, mu = build_Q(p)
        check('E: %s Q0(mu) = 1' % name, poly_eval(Q0, mu) == 1)
        d1 = [F(r)*Q0[r] for r in range(1, len(Q0))]
        check('E: %s Q0\'(mu) = f\'(mu)' % name, poly_eval(d1, mu) == fs[1])
        d2 = [F(r*(r-1))*Q0[r] for r in range(2, len(Q0))]
        check('E: %s Q0\'\'(mu) = f\'\'(mu)' % name, poly_eval(d2, mu) == 2*fs[2])
        check('E: %s Q1 = 0' % name, Q1 == [F(0)])
        a, A, c2 = Asqrt_data(p)
        # Q0 >= f on [1/N0, c]:
        # A^6[(1-x)Q0 - 2(p0/p1)x] + Q0 A^7 S6(u) >= 0
        s6 = poly_sqrt_trunc(6)
        q6 = [F(0)]
        for n, cn in enumerate(s6):
            q6 = poly_add(q6, poly_scale(poly_mul([F(0)]*(2*n)+[c2**n],
                                                  poly_pow(A, 7-2*n)), cn))
        A6 = poly_pow(A, 6)
        first = poly_mul(Q0, poly_mul(A6, [F(1), F(-1)]))
        second = poly_mul(Q0, q6)
        third = poly_mul(poly_scale([F(0), F(1)], 2*p[0]/p[1]*(1-F(1, 4*N0))), A6)
        poly = poly_sub(poly_add(first, second), third)
        check('E: %s Q0 >= f(1-1/(4N0)) on [1/N0, c+1/N0]' % name,
              bernstein_sub(poly, F(1, N0), C+F(1, N0)))
        # the F_1 gap: F_1 = E/(1+g) - 1/(1-y) <= -1/4, since
        # E(y) <= 1/4+6/5 (c+1/N0) <= 3/4 <= (3/4)(1+g(y)) and 1/(1-y) >= 1
        check('E: %s F_1 <= -1/4' % name,
              F(1, 4)+F(6, 5)*(C+F(1, N0)) <= F(3, 4))
        # Q2 >= F_2 on [1/N0, c], F_2 = f [3E^2/(1+g)^2 + E_2/(1+g) + 1/(1-x)^2]
        SUB = 64
        ok = True
        for i in range(SUB):
            lo = F(1, N0) + (C-F(1, N0))*F(i, SUB)
            hi = F(1, N0) + (C-F(1, N0))*F(i+1, SUB)
            Av = poly_eval(A, hi)
            uhi = c2*hi*hi/(Av*Av)
            fh = 2*p[0]/p[1]*hi/(1-lo + poly_eval(A, lo)*series_sqrt(uhi, 6))
            Emax = F(1, 4)+F(6, 5)*hi
            F2 = fh*(3*Emax*Emax + F(3) + F(1)/(1-hi)**2)
            if poly_eval(Q2, hi) < F2:
                ok = False
                break
        check('E: %s Q2 >= F_2 on [1/N0, c]' % name, ok)
        # Poly >= 0 on [c, 2+1/N0] at N = N0 (the smallest N)
        PolyN = poly_add(poly_add(Q0, poly_scale(Q1, F(1, N0))),
                         poly_scale(Q2, F(1, N0)**2))
        check('E: %s Q0 >= 0 on [c, 2+1/N0]' % name,
              bernstein_sub(Q0, C, 2+F(1, N0), SUB=32))
        check('E: %s Poly(N0) >= 0 on [c, 2+1/N0]' % name,
              bernstein_sub(PolyN, C, 2+F(1, N0), SUB=32))


def bivar_product(PolyQs, j):
    """prod_{i=1..j} (sum_l Q_l(x+(i-1)/N) N^{-l}) = sum_q P[q](x) N^{-q}."""
    P = {0: [F(1)]}
    for i in range(1, j+1):
        u = i
        fac = {}
        for l, Ql in enumerate(PolyQs):
            for r, co in enumerate(Ql):
                if co == 0:
                    continue
                for t in range(r+1):
                    q = l+t
                    deg = r-t
                    if q not in fac:
                        fac[q] = [F(0)]*(deg+1)
                    if len(fac[q]) < deg+1:
                        fac[q] += [F(0)]*(deg+1-len(fac[q]))
                    fac[q][deg] += co*math.comb(r, t)*F(u)**t
        newP = {}
        for q1, A in P.items():
            for q2, B in fac.items():
                pr = poly_mul(A, B)
                q = q1+q2
                if q not in newP:
                    newP[q] = [F(0)]*len(pr)
                if len(newP[q]) < len(pr):
                    newP[q] += [F(0)]*(len(pr)-len(newP[q]))
                for t, v in enumerate(pr):
                    newP[q][t] += v
        P = {q: v for q, v in newP.items() if any(v)}
    return P


def laurent_of_product(Q0, mms, j):
    P = bivar_product([Q0] if not isinstance(Q0, list) else Q0, j)
    res = {}
    for qq, Q in P.items():
        for r in range(len(Q)):
            if Q[r] == 0:
                continue
            for m, cd in enumerate(mms[r]):
                if cd == 0:
                    continue
                idx = r+qq-m
                res[idx] = res.get(idx, F(0)) + Q[r]*cd
    res[0] = res.get(0, F(0)) - 1
    return {k: v for k, v in res.items() if v != 0}


def eval_lau(lau, N):
    return sum(v*F(N)**(-k) for k, v in lau.items())


# tail data
S_TAIL = {'gA': 2, 'gT': 2}
E2 = F(739, 100)   # e^2 <= 7.39
E4 = F(546, 10)    # e^4 <= 54.6
E8 = F(2981)       # e^8 <= 2981


def phi_of(name, p):
    s = S_TAIL[name]
    return p[0] + p[1]*E2 + p[2]*E4


CERT = {}


def certificate(name, j, Q0, mms):
    p = setup(name)
    mu = p[1]+2*p[2]
    kap2 = p[1]+4*p[2]-mu*mu
    phi = phi_of(name, p)
    Q0v, Q1v, Q2v = Q0
    lau = laurent_of_product(Q0, mms, j)
    c0 = lau.get(0, F(0))
    c1 = lau.get(1, F(0))
    K = sum(max(v, F(0))/F(N0)**(q-2) for q, v in lau.items() if q >= 2)
    # closed forms: P_0 = Q0^j,
    # P_1 = j Q1 Q0^(j-1) + (j(j+1)/2) Q0^(j-1) Q0'  (the shift is i = 1..j)
    Q0j = poly_pow(Q0v, j)
    dQ0 = [F(r)*Q0v[r] for r in range(1, len(Q0v))]
    Q0j1 = poly_pow(Q0v, j-1)
    P1 = poly_add(poly_scale(poly_mul(Q1v, Q0j1), F(j)),
                  poly_scale(poly_mul(Q0j1, dQ0), F(j*(j+1), 2)))
    d2Q0j = [F(r*(r-1))*Q0j[r] for r in range(2, len(Q0j))]
    c0cf = poly_eval(Q0v, mu)**j - 1
    c1cf = poly_eval(P1, mu) + kap2*poly_eval(d2Q0j, mu)/2
    # tail
    K0j = N0//4 - j + 1
    K1 = N0//2
    rhoB1 = F(K1+j)*p[0]/(p[1]*(N0-K1-j+1))
    T1 = N0*rhoB1**j/F(739, 100)**(K0j+1)*phi**N0
    T2 = N0*(F(N0)*p[1]/p[2])**j/F(739, 100)**(K1+1)*phi**N0
    T0p = F(449, 100)*(T1+T2)
    CERT[(name, j)] = dict(c0=c0, c0cf=c0cf, c1=c1, c1cf=c1cf, K=K, T0p=T0p,
                          lau=lau)
    return CERT[(name, j)]


def block_F(fast):
    for name in LAWS:
        p = setup(name)
        Q0, Q1, Q2, fs, f1s, _ = build_Q(p)
        jmax = 4 if fast else 9
        rmax = max(DT1, DC0)*jmax+2
        kap = cumulants(p, rmax)
        mms = moment_polys(kap, rmax)
        for j in range(1, jmax+1):
            d = certificate(name, j, [Q0, Q1, Q2], mms)
            check('F: %s j=%d c0 = 0 (Laurent)' % (name, j), d['c0'] == 0)
            check('F: %s j=%d c0 closed form' % (name, j),
                  d['c0cf'] == 0 and d['c0'] == d['c0cf'])
            check('F: %s j=%d c1 closed form' % (name, j), d['c1'] == d['c1cf'])
            check('F: %s j=%d certificate' % (name, j),
                  d['c1'] + d['K']/F(N0) + d['T0p'] <= F(BJ[j]**2))
            r8 = (p[0] + p[1]*F(2980) + p[2]*F(2980)**2)/F(2980)**2
            check('F: %s j=%d tau slack' % (name, j),
                  F(2*N0)*E8**(j-1)*r8**N0 <= F(BJ[j]**2) - d['c1'] - d['K']/F(N0) - d['T0p'])


# ----------------------------------------------------------------------------
# [E2] end-to-end pointwise cross-check of the polynomial majorant

def block_E2():
    for name in LAWS:
        p = setup(name)
        Q0, Q1, Q2, fs, f1s, mu = build_Q(p)
        for N in (200, 201, 250, 400):
            a = coeffs_int(N, LAWS[name])
            for j in (1, 2, 5, 9):
                K0 = N//4 - j + 1
                for k in range(0, K0+1, max(1, K0//50)):
                    rn = 1
                    mn = 1
                    for i in range(1, j+1):
                        rn *= a[k+i-1]
                        mn *= a[k+i]
                    qn = 1
                    for i in range(1, j+1):
                        qn *= poly_eval(Q0, F(k+i, N))
                    qn += poly_eval(Q2, F(k, N))/F(N)**2
                    check('E2: %s majorant j=%d N=%d k=%d' % (name, j, N, k),
                          F(qn) >= F(rn, mn))


# ----------------------------------------------------------------------------
# [G] the tail

def block_G():
    for name in LAWS:
        p = setup(name)
        s = S_TAIL[name]
        phi = phi_of(name, p)
        rho0 = phi*F(608, 1000)   # e^{-1/2} <= 608/1000 (s = 2)
        check('G: %s rho0 < 1' % name, rho0 < 1)
        check('G: %s N rho0^N decreasing at N0' % name, F(N0+1, N0)*rho0 <= 1)
        r2 = phi/F(2718, 1000)     # e >= 2.718
        check('G: %s N^10 r2^N decreasing at N0' % name, F(N0+1, N0)**10*r2 <= 1)
        check('G: %s e^{3/2} <= 4.49' % name, F(449, 100) >= F(1)+F(3,2)+F(9,8)+F(27,48))
        for N in (200, 201, 400):
            a = coeffs_int(N, LAWS[name])
            tot = sum(a)
            for j in range(1, 10):
                K0 = N//4 - j + 1
                if K0 < 0:
                    continue
                scale = 10**30
                ssum = sum((a[k]*a[k]*scale)//a[k+j] for k in range(K0+1, 2*N-j+1))
                exact_tail = F(ssum + (2*N-j-K0), scale*tot)
                bound = (F(N)*p[1]/p[2])**j/F(739, 100)**(K0+1)*phi**N
                check('G: %s exact tail <= Markov j=%d N=%d' % (name, j, N),
                      exact_tail <= bound)


# ----------------------------------------------------------------------------
# [H] the base range 3 <= N <= 199

def fixed_upper(a, j, prec):
    M = len(a)-1
    scale = 10**prec
    s = 0
    for k in range(j, M+1):
        s += (a[k-j]*a[k-j]*scale)//a[k]
    return s, M-j+1


def block_H(fast):
    prec = 60
    scale = 10**prec
    for name in LAWS:
        p = setup(name)
        q = LAWS[name]
        r8 = (p[0] + p[1]*F(2980) + p[2]*F(2980)**2)/F(2980)**2
        nex = 0
        nfp = 0
        for N in range(3, 11 if fast else 41):
            nex += 1
            a = coeffs_int(N, q)
            tot = 60**(4*N)
            M = 2*N
            for j in range(1, 10):
                if j > M:
                    Sj = F(0)
                    tau = F(1)
                else:
                    Sj = sum(F(a[k-j]**2, a[k]) for k in range(j, M+1))/F(tot)
                    tau = F(sum(a[M-j+1:]), tot) if j < M else F(1)
                Var = Sj - (1-tau)**2
                check('H: %s exact Var_j<=b_j^2/N j=%d N=%d' % (name, j, N),
                      Var <= F(BJ[j]**2, N))
        for N in range(41, 51 if fast else 200):
            nfp += 1
            a = coeffs_int(N, q)
            M = 2*N
            tot = 60**(4*N)
            for j in range(1, 10):
                if j > M:
                    continue
                s_, cnt = fixed_upper(a, j, prec)
                target = F(BJ[j]**2, N) + 1 - F(2*N)*E8**(j-1)*r8**N
                check('H: %s certified Var_j<=b_j^2/N j=%d N=%d' % (name, j, N),
                      F(s_+cnt, scale*tot) <= target)
        check('H: %s exact base count' % name, nex == (8 if fast else 38))
        check('H: %s fixed base count' % name, nfp == (10 if fast else 159))


# ----------------------------------------------------------------------------
# [I] the exact all-pairs (MI) table at small N

def block_I():
    for name in LAWS:
        q = LAWS[name]
        for N in range(3, 7):
            a = coeffs_int(N, q)
            M = 2*N
            for j in range(0, 10):
                for jp in range(0, 10):
                    if j > M or jp > M:
                        continue
                    T = sum(F(a[k-j]*a[k-jp], a[k])
                            for k in range(max(j, jp), M+1))/F(60**(4*N))
                    check('I: %s |T-1|<=b b/N j=%d jp=%d N=%d' % (name, j, jp, N),
                          abs(T-1) <= F(BJ[j]*BJ[jp], N))


# ----------------------------------------------------------------------------
# [J] text pins

NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'x10-o4-law13-506.md')


def note_text():
    with open(NOTE) as fh:
        return fh.read()


def pin_rational(text, key):
    idx = text.find(key)
    if idx < 0:
        raise AssertionError('pin key not found: %s' % key)
    rest = text[idx+len(key):]
    m = re.search(r'-?\d+(?:\.\d+)?(?:/\d+)?(?:e[+-]?\d+)?', rest)
    if not m:
        raise AssertionError('no number after %s' % key)
    tok = m.group(0)
    if 'e' in tok:
        mant, ex = tok.split('e')
        ex = int(ex)
        if '.' in mant:
            ip, fp = mant.split('.')
            val = F(int(ip+fp), 10**len(fp))
        else:
            val = F(int(mant))
        val = val*F(10)**ex
    elif '/' in tok:
        aa, bb = tok.split('/')
        val = F(int(aa), int(bb))
    elif '.' in tok:
        ip, fp = tok.split('.')
        val = F(int(ip+fp), 10**len(fp))
    else:
        val = F(int(tok))
    return val, tok


def token_window(tok):
    ex = 0
    mant = tok
    if 'e' in tok:
        mant, e = tok.split('e')
        ex = int(e)
    d = len(mant.split('.')[1]) if '.' in mant else 0
    return F(10)**ex*F(1, 10**d)


def block_J():
    text = note_text()
    ntext = re.sub(r'\s+', ' ', text)
    for name in LAWS:
        tag = 'gA' if name == 'gA' else 'gT'
        for j in range(1, 10):
            d = CERT[(name, j)]
            val, tok = pin_rational(text, 'c_1(%s,%d) =' % (tag, j))
            check('J: c_1(%s,%d) pin' % (tag, j), abs(val-d['c1']) <= token_window(tok))
            val, tok = pin_rational(text, 'K(%s,%d) =' % (tag, j))
            check('J: K(%s,%d) pin' % (tag, j), abs(val-d['K']) <= token_window(tok))
    check('J: (MI) range pin', '(MI) for every pair for all `N >= 3`' in ntext)
    check('J: O4 OPEN pin', 'O4 stays **OPEN**' in ntext)
    check('J: no sorry', 'sorry' not in text)
    check('J: no admit', 'admit' not in text)
    check('J: no axiom', 'axiom' not in text)
    check('J: no removed 0.999999931426 claim', '0.999999931426' not in text)
    check('J: no removed 2.191457 claim', '2.191457' not in text)
    check('J: no removed nonincreasing claim', 'nonincreasing' not in text)


# ----------------------------------------------------------------------------
# mutation mode

MUTATIONS = [
    ('comparison constant weakened', "F(97, 125)", "F(1, 2)"),
    ('comparison range extended', "XMAX = F(26, 100)", "XMAX = F(30, 100)"),
    ('N0 lowered', "N0 = 200", "N0 = 100"),
    ('mean changed', "mu = p[1]+2*p[2]", "mu = p[1]+p[2]"),
    ('touching weakened', "poly_eval(Q0, mu) == 1", "poly_eval(Q0, mu) != 0"),
    ('correction degree', "DC0 = 12", "DC0 = 10"),
    ('correction size', "LAM0 = F(10)**10", "LAM0 = F(1)"),
    ('certificate comparison flipped',
     "d['c1'] + d['K']/F(N0) + d['T0p'] <= F(BJ[j]**2)",
     "d['c1'] + d['K']/F(N0) + d['T0p'] >= F(BJ[j]**2)"),
    ('b_j changed', "BJ = {0: 1, 1: 35,", "BJ = {0: 1, 1: 36,"),
    ('tail tilt changed', "S_TAIL = {'gA': 2, 'gT': 2}", "S_TAIL = {'gA': 1, 'gT': 2}"),
    ('base range shortened', "for N in range(41, 51 if fast else 200):",
     "for N in range(41, 45 if fast else 200):"),
    ('moment shift removed', "poly[m+1] += coef*val", "poly[m] += coef*val"),
    ('Laurent shift dropped', "                    q = l+t", "                    q = l"),
]


def _limit():
    try:
        import resource
        resource.setrlimit(resource.RLIMIT_AS, (1400*1024*1024, 1400*1024*1024))
    except Exception:
        pass


def mutate():
    r0 = subprocess.run([sys.executable, os.path.abspath(__file__), '--quick', '--fast',
                         '--manifest'],
                        capture_output=True, timeout=1800, preexec_fn=_limit)
    if r0.returncode != 0:
        raise AssertionError('baseline run failed: %s' % r0.stderr.decode()[-2000:])
    BASE_MANIFEST = [ln for ln in r0.stdout.decode().splitlines()
                     if ln.startswith('MANIFEST ')][0]
    print('  baseline manifest %s' % BASE_MANIFEST[9:25])
    src = open(os.path.abspath(__file__)).read()
    cut = src.index('MUTATIONS = [')
    body, rest = src[:cut], src[cut:]
    tmpdir = os.path.dirname(os.path.abspath(__file__))
    caught = 0
    for i, (name, old, new) in enumerate(MUTATIONS):
        if body.count(old) != 1:
            raise AssertionError('mutation %r: anchor count %d' % (name, body.count(old)))
        path = os.path.join(tmpdir, '.mutant_%d.py' % i)
        with open(path, 'w') as fh:
            fh.write(body.replace(old, new) + rest)
        try:
            r = subprocess.run([sys.executable, path, '--quick', '--fast',
                                '--manifest'],
                               capture_output=True, timeout=1800, preexec_fn=_limit)
            ok = (r.returncode != 0)
            if not ok:
                out = r.stdout.decode()
                man = [ln for ln in out.splitlines() if ln.startswith('MANIFEST ')]
                ok = (not man) or (man[0] != BASE_MANIFEST)
        finally:
            os.unlink(path)
        print('  mutation %2d %-32s %s' % (i, name, 'caught' if ok else 'SURVIVED'))
        if not ok:
            raise AssertionError('mutation survived: %s' % name)
        caught += 1
    print('OK: %d of %d mutations caught' % (caught, len(MUTATIONS)))


def main():
    fast = '--fast' in sys.argv
    quick = '--quick' in sys.argv
    if '--mutations' in sys.argv:
        mutate()
        return
    print('verify_506_x10_o4_law13: exact checks')
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_E2()
    block_F(fast)
    block_G()
    block_H(fast)
    block_I()
    if '--nonote' not in sys.argv and not quick:
        block_J()
    print('OK: %d exact checks passed' % len(CHECK))
    if '--manifest' in sys.argv:
        man = hashlib.sha256('\n'.join(n for n, _ in CHECK).encode()).hexdigest()
        print('MANIFEST %s' % man)


if __name__ == '__main__':
    main()
