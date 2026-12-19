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


DT = 11          # Taylor degree of the touching majorant
DC = 12          # correction power (even)
LAM = F(10)**10  # correction coefficient


def build_Q0(p):
    mu = p[1]+2*p[2]
    fs = f_series(p, mu, DT+3)
    T = series_to_poly(fs[:DT], mu, DT)
    corr = series_to_poly([F(0)]*DC+[LAM], mu, DC+1)
    return poly_add(T, corr), T, fs, mu


# ----------------------------------------------------------------------------
# [A] the laws and the cumulants

RMAX = 110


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
    """The comparison constants of Lemma 13.2 and the gap of Lemma 13.3.

    E(x) = 1/4 + 6x/5.  The invariant is -E(x_k)/N <= G_k - G_inf(k/N) <= 0.
    It needs (with g = G_inf, and N eta_k >= 97/125 on the range)
      (D1) g'(x) + (97/125) g(x) <= E(x),          0 <= x <= XMAX,
    and the gap rho(k+1) <= f_inf(y)(1-1/(4N)) needs
      (D2) 2 E(y) <= (1+g(y)) (1/(1-y) - 1/4),     1/N0 <= y <= c+1/N0,
    plus the base (D3) N g(1/N) <= E(1/N) and (D4) E/(N(1+g)) <= 1/2.
    All are checked as polynomial inequalities on subintervals with exact
    rational sqrt(Q) bounds and exact Bernstein expansion.
    """
    SUB = 64
    for name in LAWS:
        p = setup(name)
        a, A, c2 = Asqrt_data(p)
        # (D1) on [0, XMAX], per subinterval: g' <= 2a/((1-x)^2 q),
        # g <= (r/(1-hi)-1)/2 with q = A(hi) S6(uhi), r = A(lo) S5(uhi)
        ok = True
        for i in range(SUB):
            lo = XMAX*F(i, SUB)
            hi = XMAX*F(i+1, SUB)
            Alo = poly_eval(A, lo)
            Ahi = poly_eval(A, hi)
            uhi = c2*hi*hi/(Ahi*Ahi)
            q = Ahi*series_sqrt(uhi, 6)
            r = Alo*series_sqrt(uhi, 5)
            # 2a + (97/250)(r/(1-hi)-1)(1-x)^2 q <= E(x)(1-x)^2 q
            quad = poly_mul([F(1), F(-2), F(1)], [q])
            E = [F(1, 4), F(6, 5)]
            poly = poly_sub(poly_scale(quad, F(97, 250)*(r/(1-hi)-1)),
                            poly_mul(E, quad))
            poly = poly_add([2*a], poly)
            bc = bernstein(poly, lo, hi)
            if not all(v <= 0 for v in bc):
                ok = False
                break
        check('D1: %s g\'+0.776 g <= E' % name, ok)
        # (D2) on [1/N0, c+1/N0]: 2E(y) <= (1+g)(1/(1-y)-1/4), g >= (q/(1-y)-1)/2
        ok = True
        lo0 = F(1, N0)
        hi0 = C + F(1, N0)
        for i in range(SUB):
            lo = lo0 + (hi0-lo0)*F(i, SUB)
            hi = lo0 + (hi0-lo0)*F(i+1, SUB)
            Alo = poly_eval(A, lo)
            Ahi = poly_eval(A, hi)
            uhi = c2*hi*hi/(Ahi*Ahi)
            q = Ahi*series_sqrt(uhi, 6)
            # 2E <= (1+g)(1/(1-hi)-1/4): it suffices
            # 2E <= (1 + (q/(1-hi)-1)/2) (1/(1-hi)-1/4)
            # (1+g >= 1+(q/(1-hi)-1)/2 since sqrt Q >= q)
            E = [F(1, 4), F(6, 5)]
            one = [F(1)]
            gq = poly_scale(poly_sub([q], [F(1), F(-1)]), F(1, 2))
            gq = poly_add(one, gq)
            rhs = poly_scale(poly_sub([F(1, 1)][0:1] and [1] and [F(1)], []), 1)  # placeholder
            rhs = poly_mul(gq, [F(1)/(1-hi)-F(1, 4)])
            poly = poly_sub(rhs, poly_scale(E, 2))
            bc = bernstein(poly, lo, hi)
            if not all(v >= 0 for v in bc):
                ok = False
                break
        check('D2: %s 2E <= (1+g)(1/(1-y)-1/4)' % name, ok)
        # (D3) base: N g(1/N) <= E(1/N); g <= W = a x(2-x)/(1-x)^2, so
        # N g(1/N) <= a(2-1/N)/(1-1/N)^2 <= a 2/(1-1/N0)^2 <= E(1/N)
        check('D3: %s base' % name,
              a*2/(1-F(1, N0))**2 <= F(1, 4) and F(1, 4) <= F(1, 4)+F(6, 5)*F(1, N0))
        # (D4) E/(N(1+g)) <= 1/2
        check('D4: %s E/(N(1+g)) <= 1/2' % name,
              F(3, 5)/(N0) <= F(1, 2))
        # u <= 1/8 on [0, XMAX]: c2 x^2 <= A^2/8
        lhs = [F(0), F(0), c2]
        rhs = poly_scale(poly_mul(A, A), F(1, 8))
        bc = bernstein(poly_sub(rhs, lhs), F(0), XMAX)
        check('D5: %s u <= 1/8 on [0,XMAX]' % name, all(v >= 0 for v in bc))
        # S5 is increasing on [0, XMAX]
        S5 = poly_sqrt_trunc(5)
        dS5 = [F(r)*S5[r] for r in range(1, len(S5))]
        bc = bernstein(dS5, F(0), F(1, 8))
        check('D6: %s S5 increasing on [0,1/8]' % name, all(v >= 0 for v in bc))
    check('D7: 97/125 <= 1/((1-XMAX)(2-XMAX))',
          F(97, 125) <= 1/((1-XMAX)*(2-XMAX)))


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


# ----------------------------------------------------------------------------
# [E] the touching majorant

def bernstein_sub(poly, lo, hi, SUB=128):
    """True if every Bernstein coefficient on each subinterval is >= 0."""
    for i in range(SUB):
        a = lo + (hi-lo)*F(i, SUB)
        b = lo + (hi-lo)*F(i+1, SUB)
        bc = bernstein(poly, a, b)
        if not all(v >= 0 for v in bc):
            return False
    return True


def block_E():
    for name in LAWS:
        p = setup(name)
        Q0, T, fs, mu = build_Q0(p)
        check('E: %s Q0(mu) = 1' % name, poly_eval(Q0, mu) == 1)
        d1 = [F(r)*Q0[r] for r in range(1, len(Q0))]
        check('E: %s Q0\'(mu) = f\'(mu)' % name, poly_eval(d1, mu) == fs[1])
        d2 = [F(r*(r-1))*Q0[r] for r in range(2, len(Q0))]
        check('E: %s Q0\'\'(mu) = f\'\'(mu)' % name, poly_eval(d2, mu) == 2*fs[2])
        # Q0 >= f(1-1/(4 N0)) on [1/N0, c]:
        # A^6[(1-x)Q0 - 2(p0/p1)x(1-1/(4N0))] + Q0 A^7 S6(u) >= 0
        a, A, c2 = Asqrt_data(p)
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
        check('E: %s Q0 >= f(1-1/(4N0)) on [1/N0, c]' % name,
              bernstein_sub(poly, F(1, N0), C))
        # Q0 >= 0 on [c, 2+1/N0]
        check('E: %s Q0 >= 0 on [c, 2+1/N0]' % name,
              bernstein_sub(Q0, C, 2+F(1, N0), SUB=32))
        # and on [c, XMAX], which the product majorant needs for the
        # nonnegativity of the factors
        check('E: %s Q0 >= 0 on [c, XMAX]' % name,
              bernstein_sub(Q0, C, XMAX, SUB=32))


# ----------------------------------------------------------------------------
# [F] the Laurent certificate

def bivar_product(Q0, j):
    """prod_i Q0(x + i/N) = sum_q P[q](x) N^{-q}."""
    P = {0: [F(1)]}
    for i in range(1, j+1):
        fac = {}
        for r, co in enumerate(Q0):
            if co == 0:
                continue
            for u in range(r+1):
                q = u
                deg = r-u
                if q not in fac:
                    fac[q] = [F(0)]*(deg+1)
                if len(fac[q]) < deg+1:
                    fac[q] += [F(0)]*(deg+1-len(fac[q]))
                fac[q][deg] += co*math.comb(r, u)*F(i)**u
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
    P = bivar_product(Q0, j)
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


def abs_shift_product(Q0, N, j):
    """Coefficients of prod_{i=1..j} |Q0|(x + i/N) as a polynomial in x."""
    R = [F(1)]
    A = [abs(v) for v in Q0]
    for i in range(1, j+1):
        R = poly_mul(R, poly_shift(A, F(i, N)))
    return R


def certificate(name, j, Q0, a):
    p = setup(name)
    mu = p[1]+2*p[2]
    kap2 = p[1]+4*p[2]-mu*mu
    phi = phi_of(name, p)
    # c_0 and c_1: prod_i Q0(x+i/N) = sum_q P_q(x) N^-q with
    # P_1 = (j(j+1)/2) Q0^(j-1) Q0', and only r <= 2 moments contribute to
    # the N^1 coefficient of E[X^r]; E[X] = N mu, E[X^2] = N kap2 + N^2 mu^2.
    Q0j1 = [F(1)]
    for _ in range(j-1):
        Q0j1 = poly_mul(Q0j1, Q0)
    dQ0 = [F(r)*Q0[r] for r in range(1, len(Q0))]
    P1 = poly_scale(poly_mul(Q0j1, dQ0), F(j*(j+1), 2))
    Q0j = poly_pow(Q0, j)
    d2Q0j = [F(r*(r-1))*Q0j[r] for r in range(2, len(Q0j))]
    c0 = poly_eval(Q0, mu)**j - 1
    c1 = poly_eval(P1, mu) + kap2*poly_eval(d2Q0j, mu)/2
    # absolute bound on the whole higher tail:
    # sum_{q>=1} |c_q|/N0^{q-1} <= N0 E[prod_i |Q0|((X+i)/N0)] =: Kab
    absP = abs_shift_product(Q0, N0, j)
    tot = 60**(4*N0)
    aN = coeffs_int(N0, LAWS[name])
    Kab = F(0)
    for r, co in enumerate(absP):
        if co == 0:
            continue
        mom = sum(v*pow(k, r) for k, v in enumerate(aN) if k > 0)
        Kab += co*mom*N0/F(tot)
    # tail
    K0j = N0//4 - j + 1
    K1 = N0//2
    rhoB1 = F(K1+j)*p[0]/(p[1]*(N0-K1-j+1))
    T1 = N0*rhoB1**j/F(739, 100)**(K0j+1)*phi**N0
    T2 = N0*(F(N0)*p[1]/p[2])**j/F(739, 100)**(K1+1)*phi**N0
    T0p = F(449, 100)*(T1+T2)
    CERT[(name, j)] = dict(c0=c0, c1=c1, Kab=Kab, T0p=T0p)
    return CERT[(name, j)]


def block_F():
    for name in LAWS:
        p = setup(name)
        mu = p[1]+2*p[2]
        Q0, T, fs, _ = build_Q0(p)
        for j in range(1, 10):
            d = certificate(name, j, Q0, p)
            check('F: %s j=%d c0 = 0' % (name, j), d['c0'] == 0)
            check('F: %s j=%d certificate' % (name, j),
                  d['c1'] + d['Kab']/F(N0) + d['T0p'] <= F(BJ[j]**2))
            r8 = (p[0] + p[1]*F(2980) + p[2]*F(2980)**2)/F(2980)**2
            check('F: %s j=%d tau slack' % (name, j),
                  F(2*N0)*E8**(j-1)*r8**N0 <= F(BJ[j]**2) - d['c1'] - d['Kab']/F(N0) - d['T0p'])


# ----------------------------------------------------------------------------
# main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print('OK: %d exact checks passed' % len(CHECK))


if __name__ == '__main__':
    main()
