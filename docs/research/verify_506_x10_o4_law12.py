#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law12-506.md.

The weighted identity for R_j = A_{k-j}/A_k and the diagonal bound
S_j = T_{j,j} for j = 2..9, at the B = L information slice, e = L/4
(m = 4, N = e - 3), exactly eps = 1/20.

What is checked (exact integer / Fraction arithmetic unless labelled):

  [A] the two bulk one-read count laws gA_4, gT_4 (nonnegative, sum 60^4,
      direct expansion at N = 2) and their cumulants kappa_1..kappa_5,
      pinned; the moment-cumulant recursion;
  [B] the raw moment polynomials E[X^r] at N = 1, 2, 3, 5 against the
      exact power p^N, for every r <= RMAX;
  [C] the chain facts behind the shifted majorant (w_k increasing,
      t_2 <= G, the exact ratio identity, the geometric and W majorants);
  [D] the weighted identity for R_j, both forms, exactly, for j = 1..9
      and small N;
  [E] the product majorant prod_i rho(k+i) <= prod_i Poly_1((k+i-1)/N)
      for every k <= K0j, sampled N >= 200, j = 2..9, both laws;
  [F] the end-to-end inequality S_j - 1 <= E[Poly_j] - 1 + Tail_j at
      exact N;
  [G] the tail facts: R_j(k+j) increasing in k, the two-piece Markov
      bound dominates the exact tail, N*Tail_j(N) decreasing;
  [H] the j = 1 cross-check against the audited law11 note: the exact
      Laurent coefficients and the exact range endpoints
      N_max = 107994201411 (gA_4) and 33670873 (gT_4);
  [I] the j = 2..9 certificate: c_0 = Q_0(mu)^j - 1 > 0, c_1, the exact
      signed and absolute N0-sums, the crude K_ub, the tail T_0, the exact
      endpoint N_max(j), the certificate holding at N_max and failing at
      N_max+1, the exact scaled Laurent bound at sampled N, the tail
      decrease, the tau bound and the Var_j endpoint;
  [J] the base range 3 <= N <= 199: exact S_j for N <= 40, exact
      fixed-point integers with an explicit truncation bound for
      41 <= N <= 199, and Var_j <= b_j^2/N;
  [K] the exact all-pairs (MI) table at N = 3..8 with the b_j;
  [L] text pins of the note, parsed exactly;
  [M] mutation mode.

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
        if ai == 0:
            continue
        for j, bj in enumerate(B):
            if bj != 0:
                R[i+j] += ai*bj
    return R


def poly_eval(Q, x):
    s = F(0)
    for r in range(len(Q)-1, -1, -1):
        s = s*x + Q[r]
    return s


def poly_der(Q):
    return [F(r)*Q[r] for r in range(1, len(Q))]


def poly_d2(Q):
    return [F(r*(r-1))*Q[r] for r in range(2, len(Q))]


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
# the bulk laws and the chain

H = 60**4
LAWS = {'gA': (12949201, 10798, 1), 'gT': (12347649, 609102, 3249)}
BJ = {0: 1, 1: 35, 2: 1145, 3: 56595, 4: 4243763, 5: 491171278,
      6: 80608723056, 7: 1960195539707, 8: 334804958323590,
      9: 8068046294131618}


def setup(name):
    return tuple(F(v, H) for v in LAWS[name])


@functools.lru_cache(maxsize=48)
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


C = F(1, 4)
MGEO = 3
MW = 4


def build_Q(p):
    p0, p1, p2 = p
    a = p2*p0/p1**2
    Geo = [F(1)]*MGEO + [F(1)/(1-C)]
    Wc = [F(0)] + [a*(r+1) for r in range(1, MW+1)]
    rest = a*(F(MW+2, 1)/(1-C) + C/(1-C)**2)
    Wu = Wc + [rest]
    Wsq = poly_mul(Wu, Wu)
    A0 = [F(0)]*len(Wsq)
    A0[0] += 1
    for i in range(len(Wc)):
        A0[i] -= Wc[i]
    for i in range(len(Wsq)):
        A0[i] += 2*Wsq[i]
    B1 = [4*v/(1-C)**2 for v in Wu]
    A0B1 = poly_mul(A0, B1)
    A1 = [F(0)]*max(len(A0), len(A0B1)+1)
    for i in range(len(A0)):
        A1[i] += A0[i]
    for i in range(len(A0B1)):
        A1[i+1] += A0B1[i]
    Q0 = [F(0)] + [p0/p1*v for v in poly_mul(Geo, A0)]
    Q1 = [p0/p1*v for v in poly_mul(Geo, A1)]
    Q2 = [p0/p1*v for v in poly_mul(Geo, A0B1)]
    return Q0, Q1, Q2


def Poly1(x, N, Qs):
    return sum(poly_eval(Qs[l], x)/F(N)**l for l in range(3))


def Polyj(x, N, Qs, j):
    v = F(1)
    for i in range(1, j+1):
        v *= Poly1(x + F(i-1, N), N, Qs)
    return v


def AbsPolyj(x, N, Qs, j):
    v = F(1)
    for i in range(1, j+1):
        y = x + F(i-1, N)
        v *= abs(poly_eval(Qs[0], y)) + abs(poly_eval(Qs[1], y))/N \
            + abs(poly_eval(Qs[2], y))/N**2
    return v


def W_of(x, p):
    p0, p1, p2 = p
    return p2*p0*x*(2-x)/(p1**2*(1-x)**2)


def w_of(N, k, p):
    p0, p1, p2 = p
    if k <= 1:
        return F(0)
    return p2*(2*N-k+2)*(k-1)*p0/(p1**2*(N-k+1)*(N-k+2))


def t2_of(N, k, p):
    return w_of(N, k, p)/(1+w_of(N, k-1, p))


def K0j(N, j):
    """largest k with k + j - 1 <= floor(cN)."""
    return N//4 - j + 1


def S_j_exact(N, q, j):
    a = coeffs_int(N, q)
    M = 2*N
    return sum(F(a[k-j]**2, a[k]) for k in range(j, M+1))/F(60**(4*N))


def fixed_upper(a, j, prec):
    """Upper bound on sum_{k=j}^{M} a_{k-j}^2/a_k / 60^{4N} by fixed point."""
    M = len(a)-1
    scale = 10**prec
    s = 0
    for k in range(j, M+1):
        s += (a[k-j]*a[k-j]*scale)//a[k]
    return s, M-j+1


def tau_j_exact(a, j):
    M = len(a)-1
    if j >= M:
        return F(1)
    return F(sum(a[M-j+1:]), 60**(4*(M//2)))


def E_poly_exact(N, q, Qs, j):
    """E[Poly_j(X/N)] exactly, by integer products over a common denominator."""
    a = coeffs_int(N, q)
    tot = sum(a)
    data = majorant_data(Qs)
    pnum = [p1_numden(t, N, data)[0] for t in range(2*N+10)]
    DEN = p1_numden(0, N, data)[1]
    num = 0
    for k, v in enumerate(a):
        cur = 1
        for i in range(1, j+1):
            cur *= pnum[k+i-1]
        num += v*cur
    return F(num, tot*DEN**j)


def A_poly_exact(N, q, Qs, j):
    """Upper bound on sum_q |P_q|(X/N)/N^q in expectation, exactly."""
    a = coeffs_int(N, q)
    tot = sum(a)
    data = majorant_data(Qs)
    ints, D, dg = data
    GEN = D*N**(dg+2)
    gn = []
    for t in range(2*N+10):
        v = 0
        for l in range(3):
            s = 0
            tp = 1
            for r in range(len(ints[l])):
                s += ints[l][r]*tp*N**(dg-r)
                tp *= t
            v += abs(s)*N**(2-l)
        gn.append(v)
    num = 0
    for k, v in enumerate(a):
        cur = 1
        for i in range(1, j+1):
            cur *= gn[k+i-1]
        num += v*cur
    return F(num, tot*GEN**j)


# rational bounds for exp
E1 = F(272, 100)      # e <= 2.72
E2 = F(739, 100)      # e^2 <= 7.39
E4 = F(546, 10)       # e^4 <= 54.6
E8 = F(2981)          # e^8 <= 2981
EMQ = F(608, 1000)    # e^{-1/2} <= 608/1000 (e^{1/2} >= 1.6487 > 1000/608)
EMQ1 = F(1000, 1284)   # e^{-1/4} <= 1000/1284 (the audited law11 tail bound)

S_TAIL = {'gA': 2, 'gT': 2}
N0 = 200


def Es(s):
    return E2 if s == 2 else E1


def Es2(s):
    return E4 if s == 2 else E2


def phi_of(name, p):
    s = S_TAIL[name]
    return p[0] + p[1]*Es(s) + p[2]*Es2(s)


def rho0_of(name, p):
    return phi_of(name, p)*EMQ


# ----------------------------------------------------------------------------
# [A] the laws and the cumulants

def block_A():
    for name, q in LAWS.items():
        check('A: %s entries nonnegative' % name, all(v >= 0 for v in q))
        check('A: %s sums to 60^4' % name, sum(q) == H)
        a = coeffs_int(2, q)
        check('A: %s N=2 direct expansion' % name,
              a == [q[0]**2, 2*q[0]*q[1], q[1]**2+2*q[0]*q[2], 2*q[1]*q[2], q[2]**2])
    kapA = cumulants(setup('gA'), 8)
    kapT = cumulants(setup('gT'), 8)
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
                              for i in range(1, r+1)) for r in range(1, 7)))
    check('A: 1/kappa_2 = 12960000/10793', 1/kapA[2] == F(12960000, 10793))


# ----------------------------------------------------------------------------
# [B] the moment polynomials

RMAX = 24


def block_B():
    for name in LAWS:
        p = setup(name)
        kap = cumulants(p, RMAX)
        mms = moment_polys(kap, RMAX)
        for N in (1, 2, 3, 5):
            a = coeffs_int(N, LAWS[name])
            tot = sum(a)
            for r in range(RMAX+1):
                direct = sum(F(v, tot)*F(k)**r for k, v in enumerate(a))
                check('B: %s E[X^%d] at N=%d' % (name, r, N),
                      poly_eval(mms[r], N) == direct)
        check('B: %s E[X^0] = 1' % name, mms[0] == [F(1)])
        mu = p[1] + 2*p[2]
        kap2 = p[1] + 4*p[2] - mu*mu
        check('B: %s E[X] = N kappa_1' % name, mms[1] == [F(0), kap[1]])
        check('B: %s E[X^2] = N kappa_2 + N^2 kappa_1^2' % name,
              mms[2] == [F(0), kap2, mu*mu])


# ----------------------------------------------------------------------------
# [C] the chain facts

def block_C():
    for name in LAWS:
        p = setup(name)
        for N in (3, 5, 10, 40, 100):
            ws = [w_of(N, k, p) for k in range(1, N+1)]
            check('C1: %s w increasing N=%d' % (name, N),
                  all(ws[i] < ws[i+1] for i in range(len(ws)-1)))
        for N in (3, 5, 10, 40, 100):
            a = coeffs_int(N, LAWS[name])
            K0 = N//4
            for k in range(1, K0+2):
                G = F(k)*p[0]/(p[1]*(N-k+1)) / F(a[k-1], a[k]) - 1
                check('C2: %s t2<=G N=%d k=%d' % (name, N, k),
                      t2_of(N, k, p) <= G)
        for N in (3, 10, 100, 1000):
            for k in range(0, N//4+1):
                x = F(k, N)
                Wx = W_of(x, p)
                if Wx == 0:
                    check('C3: %s zero W N=%d k=%d' % (name, N, k),
                          w_of(N, k+1, p) == 0)
                else:
                    lhs = w_of(N, k+1, p)/Wx
                    check('C3: %s ratio N=%d k=%d' % (name, N, k),
                          lhs == 1 - F(N, (N-k+1)*(2*N-k)))
                    check('C3: %s ratio bound N=%d k=%d' % (name, N, k),
                          lhs >= 1 - F(1, (1-C)**2*N))
        for x in (F(1, 100), F(1, 8), C):
            W = W_of(x, p)
            check('C4: %s identity x=%s' % (name, x),
                  (1-W+2*W*W)*(1+2*W) == 1+W+4*W**3)
        for r in range(0, 9):
            x = F(r, 8)*C
            Geo = sum(x**i for i in range(MGEO)) + x**MGEO/(1-C)
            check('C5: %s geo x=%s' % (name, x), Geo*(1-x) >= 1)
        a_ = p[2]*p[0]/p[1]**2
        Wc = [F(0)] + [a_*(r+1) for r in range(1, MW+1)]
        rest = a_*(F(MW+2, 1)/(1-C) + C/(1-C)**2)
        Wu = Wc + [rest]
        for i in range(0, 33):
            x = F(i, 32)*C
            check('C6: %s Wu>=W x=%s' % (name, x),
                  sum(Wu[r]*x**r for r in range(len(Wu))) >= W_of(x, p))
        for tag, Q in zip(('Q0', 'Q1', 'Q2'), build_Q(p)):
            Bcoef = bernstein(Q, F(0), F(2))
            check('C7: %s %s Bernstein >= 0 on [0,2]' % (name, tag),
                  all(b >= 0 for b in Bcoef))
            n = len(Q)-1
            t = F(1, 3)
            back = sum(Bcoef[i]*F(math.comb(n, i))*t**i*(1-t)**(n-i) for i in range(n+1))
            direct = sum(Q[r]*(2*t)**r for r in range(n+1))
            check('C7: %s %s Bernstein form exact' % (name, tag), back == direct)


# ----------------------------------------------------------------------------
# [D] the weighted identity for R_j

def block_D():
    for name in LAWS:
        q = LAWS[name]
        for N in range(1, 7):
            a = coeffs_int(N, q)
            M = 2*N
            tot = 60**(4*N)
            rho = [F(0)]*(M+1)
            for k in range(1, M+1):
                rho[k] = F(a[k-1], a[k])
            for j in range(1, 10):
                if j > M:
                    continue
                Sj = sum(F(a[k-j]**2, a[k]) for k in range(j, M+1))/F(tot)
                rhs = sum(F(a[k], tot)*F(a[k], a[k+j]) for k in range(0, M-j+1))
                check('D: %s identity j=%d N=%d' % (name, j, N), Sj == rhs)
                top = sum(F(a[k], tot) for k in range(M-j+1, M+1))
                acc = F(0)
                for k in range(0, M-j+1):
                    Rj = F(1)
                    for i in range(1, j+1):
                        Rj *= rho[k+i]
                    acc += F(a[k], tot)*(Rj-1)
                check('D: %s second form j=%d N=%d' % (name, j, N),
                      Sj-1 == acc-top)


# ----------------------------------------------------------------------------
# [E] the product majorant

def majorant_data(Qs):
    """Integer form: Poly_1(t/N) = p1num[t] / DEN with DEN = D*N^{2+dg}."""
    D = 1
    for Q in Qs:
        for c in Q:
            D = math.lcm(D, c.denominator)
    ints = [[int(c*D) for c in Q] for Q in Qs]
    dg = max(len(Q)-1 for Q in Qs)
    return ints, D, dg


def p1_numden(t, N, data):
    ints, D, dg = data
    num = 0
    for l in range(3):
        s = 0
        tp = 1
        for r in range(len(ints[l])):
            s += ints[l][r]*tp*N**(dg-r)
            tp *= t
        num += s*N**(2-l)
    return num, D*N**(2+dg)


def block_E(fast):
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        Ns = (200, 250) if fast else (200, 201, 250, 400)
        data = majorant_data(Qs)
        for N in Ns:
            a = coeffs_int(N, LAWS[name])
            kmax = K0j(N, 9)
            pnum = [p1_numden(t, N, data)[0] for t in range(kmax+10)]
            DEN = p1_numden(0, N, data)[1]
            for k in range(0, kmax+1):
                rn = 1
                rd = 1
                mn = 1
                for i in range(1, 10):
                    rn *= a[k+i-1]
                    rd *= a[k+i]
                    mn *= pnum[k+i-1]
                    if i >= 2:
                        check('E: %s prod majorant j=%d N=%d k=%d' % (name, i, N, k),
                              rn*DEN**i <= mn*rd)


# ----------------------------------------------------------------------------
# [F] the end-to-end inequality at exact N

def block_F(fast):
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        rho0 = rho0_of(name, p)
        s = S_TAIL[name]
        data = majorant_data(Qs)
        for N in ((200, 250) if fast else (200, 201, 250)):
            a = coeffs_int(N, LAWS[name])
            tot = sum(a)
            pnum = [p1_numden(t, N, data)[0] for t in range(2*N+10)]
            DEN = p1_numden(0, N, data)[1]
            Enum = {j: 0 for j in range(2, 10)}
            for k in range(0, N+1):
                cur = 1
                for i in range(1, 10):
                    cur *= pnum[k+i-1]
                    if i >= 2:
                        Enum[i] += a[k]*cur
            P2max = Poly1(F(41, 20), N, Qs)
            rest = Es(s)**(-(N+1))*phi_of(name, p)**N
            for j in range(2, 10):
                su, cnt = fixed_upper(a, j, 60)
                Sj = F(su+cnt, 10**60*tot)
                Epj = F(Enum[j], tot*DEN**j) + P2max**j*rest
                K0 = K0j(N, j)
                tail = (F(N)*p[1]/p[2])**j * phi_of(name, p)**N / Es(s)**(K0+1)
                check('F: %s S_j-1 <= E-1+tail j=%d N=%d' % (name, j, N),
                      Sj-1 <= Epj-1+tail)


# ----------------------------------------------------------------------------
# [G] the tail facts

def block_G(fast):
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        s = S_TAIL[name]
        phi = phi_of(name, p)
        for N in (5, 10, 20):
            a = coeffs_int(N, LAWS[name])
            M = 2*N
            for j in range(1, min(9, M)+1):
                seq = [F(a[k], a[k+j]) for k in range(0, M-j+1)]
                check('G1: %s R_j(k+j) increasing j=%d N=%d' % (name, j, N),
                      all(seq[i] <= seq[i+1] for i in range(len(seq)-1)))
        for N in ((200, 400) if fast else (200, 201, 400)):
            a = coeffs_int(N, LAWS[name])
            tot = sum(a)
            for j in range(2, 10):
                K0 = K0j(N, j)
                scale = 10**40
                ssum = sum((a[k]*a[k]*scale)//a[k+j]
                           for k in range(K0+1, 2*N-j+1))
                exact_tail = F(ssum + (2*N-j-K0), scale*tot)
                bound = (F(N)*p[1]/p[2])**j/Es(s)**(K0+1)*phi**N
                check('G3: %s exact tail <= Markov bound j=%d N=%d' % (name, j, N),
                      exact_tail <= bound)
        rho0 = rho0_of(name, p)
        check('G4: %s rho0 < 1' % name, rho0 < 1)
        check('G4: %s N rho0^N decreasing at N0' % name,
              F(N0+1, N0)*rho0 <= 1)
        r2 = phi/Es(s)
        check('G4: %s N^10 r2^N decreasing at N0' % name,
              F(N0+1, N0)**10*r2 <= 1)


# ----------------------------------------------------------------------------
# exact Laurent coefficients for one j via the bivariate expansion

def bivar_product(Qs, j):
    """P[q](x) with prod_i Poly_1(x+(i-1)/N;N) = sum_q P[q](x) N^{-q}."""
    P = {0: [F(1)]}
    for i in range(1, j+1):
        fac = {}
        for l in range(3):
            Q = Qs[l]
            for r, c in enumerate(Q):
                if c == 0:
                    continue
                for u in range(r+1):
                    q = l+u
                    deg = r-u
                    if q not in fac:
                        fac[q] = [F(0)]*(deg+1)
                    if len(fac[q]) < deg+1:
                        fac[q] += [F(0)]*(deg+1-len(fac[q]))
                    fac[q][deg] += c*math.comb(r, u)*F(i-1)**u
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


def laurent_exact(Qs, mms, j):
    P = bivar_product(Qs, j)
    res = {}
    for qq, Q in P.items():
        for r in range(len(Q)):
            if Q[r] == 0:
                continue
            for m, cd in enumerate(mms[r]):
                if cd == 0:
                    continue
                k = r+qq-m
                res[k] = res.get(k, F(0)) + Q[r]*cd
    res[0] = res.get(0, F(0)) - 1
    return {k: v for k, v in res.items() if v != 0}


def eval_lau(lau, N):
    return sum(v*F(N)**(-k) for k, v in lau.items())


# ----------------------------------------------------------------------------
# [H] the j = 1 cross-check against law11

def block_H():
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        kap = cumulants(p, RMAX)
        mms = moment_polys(kap, RMAX)
        lau = laurent_exact(Qs, mms, 1)
        c0 = lau.get(0, F(0))
        c1 = lau.get(1, F(0))
        K = sum(max(v, F(0))/F(N0)**(q-2) for q, v in lau.items() if q >= 2)
        s = 2 if name == 'gA' else 1
        rho0 = (p[0] + p[1]*Es(s) + p[2]*Es2(s))*EMQ1
        T0 = N0*(F(N0)*p[1]/p[2])*rho0**N0
        Nmax = int((F(BJ[1]**2)-c1-K/F(N0)-T0)/c0)
        if name == 'gA':
            check('H: gA c0 window',
                  F(224076272646843, 10**24) <= c0 <= F(224076272646844, 10**24))
            check('H: gA c1 window',
                  F(1200779550501967, 10**12) <= c1 <= F(1200779550501968, 10**12))
            check('H: gA K window',
                  F(43022756686, 10**10) <= K <= F(43022756688, 10**10))
            check('H: gA j=1 N_max = 107994201411', Nmax == 107994201411)
        else:
            check('H: gT c0 window',
                  F(357292422978468, 10**19) <= c0 <= F(357292422978470, 10**19))
            check('H: gT c1 window',
                  F(219404954727513, 10**13) <= c1 <= F(219404954727515, 10**13))
            check('H: gT K window',
                  F(49440031369, 10**10) <= K <= F(49440031371, 10**10))
            check('H: gT j=1 N_max = 33670873', Nmax == 33670873)
        check('H: %s c0 = Q_0(mu)-1' % name,
              c0 == poly_eval(Qs[0], p[1]+2*p[2])-1)


# ----------------------------------------------------------------------------
# [H2] the j = 2 exact Laurent: the closed forms of Section 5

def block_H2():
    R = 40
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        kap = cumulants(p, R)
        mms = moment_polys(kap, R)
        lau = laurent_exact(Qs, mms, 2)
        d = certificate(name, 2)
        check('H2: %s c_0 closed form' % name, lau.get(0, F(0)) == d['c0'])
        check('H2: %s c_1 closed form' % name, lau.get(1, F(0)) == d['c1'])
        Ssum = sum(v/F(N0)**(q-1) for q, v in lau.items() if q >= 2)
        check('H2: %s signed N0-sum exact' % name, Ssum == d['Signed'])
        K = sum(max(v, F(0))/F(N0)**(q-2) for q, v in lau.items() if q >= 2)
        check('H2: %s K <= K_ub' % name, K <= d['Kub'])
        Asum = sum(abs(v)/F(N0)**(q-1) for q, v in lau.items() if q >= 2)
        check('H2: %s |c| N0-sum <= Abs' % name, Asum <= d['Abs'])


# ----------------------------------------------------------------------------
# [I] the certificate for j = 2..9

CERT = {}


def certificate(name, j):
    p = setup(name)
    Qs = build_Q(p)
    mu = p[1] + 2*p[2]
    kap2 = p[1] + 4*p[2] - mu*mu
    s = S_TAIL[name]
    phi = phi_of(name, p)
    rho0 = rho0_of(name, p)
    Q0j = [F(1)]
    for _ in range(j):
        Q0j = poly_mul(Q0j, Qs[0])
    c0 = poly_eval(Q0j, mu) - 1
    d2 = poly_eval(poly_d2(Q0j), mu)
    Q0jm1 = [F(1)]
    for _ in range(j-1):
        Q0jm1 = poly_mul(Q0jm1, Qs[0])
    P1a = poly_mul(Qs[1], Q0jm1)
    P1b = poly_mul(poly_der(Qs[0]), Q0jm1)
    c1 = j*poly_eval(P1a, mu) + F(j*(j-1), 2)*poly_eval(P1b, mu) + kap2*d2/2
    EP = E_poly_exact(N0, LAWS[name], Qs, j)
    AP = A_poly_exact(N0, LAWS[name], Qs, j)
    # sum_{q>=2} c_q/N0^{q-1} = N0*(E[Poly](N0)-1-c_0) - c_1
    Signed = F(N0)*(EP - 1 - c0) - c1
    Abs = N0*AP
    Kub = N0*(Abs + Signed)/2
    K0 = K0j(N0, j)
    K1 = N0//2
    rhoB1 = F(K1+j)*p[0]/(p[1]*(N0-K1-j+1))
    T1 = N0*rhoB1**j/Es(s)**(K0+1)*phi**N0
    T2 = N0*(F(N0)*p[1]/p[2])**j/Es(s)**(K1+1)*phi**N0
    T0 = T1 + T2
    B2 = F(BJ[j])**2
    Nmax = int((B2 - c1 - Kub/F(N0) - T0)/c0)
    r8 = (p[0] + p[1]*F(2980) + p[2]*F(2980)**2)/F(2980)**2
    tau_at_N0 = F(2*N0)*E8**(j-1)*r8**N0
    CERT[(name, j)] = dict(c0=c0, c1=c1, Signed=Signed, Abs=Abs, Kub=Kub,
                          T0=T0, Nmax=Nmax, Pmax=Poly1(C, N0, Qs),
                          rho0=rho0, Q0j=Q0j, r8=r8,
                          tau_at_N0=tau_at_N0)
    return CERT[(name, j)]


def block_I(fast):
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        mu = p[1] + 2*p[2]
        Q0mu = poly_eval(Qs[0], mu)
        for j in range(2, 10):
            d = certificate(name, j)
            check('I: %s j=%d c0 > 0' % (name, j), d['c0'] > 0)
            check('I: %s j=%d c0 = Q_0(mu)^j - 1' % (name, j),
                  d['c0'] == Q0mu**j - 1)
            check('I: %s j=%d Kub >= 0' % (name, j), d['Kub'] >= 0)
            check('I: %s j=%d certificate at N_max' % (name, j),
                  d['c0']*d['Nmax'] + d['c1'] + d['Kub']/F(N0) + d['T0'] <= F(BJ[j]**2))
            check('I: %s j=%d certificate fails at N_max+1' % (name, j),
                  d['c0']*(d['Nmax']+1) + d['c1'] + d['Kub']/F(N0) + d['T0'] > F(BJ[j]**2))
            check('I: %s j=%d N_max exceeds the law11 all-pairs range' % (name, j),
                  d['Nmax'] >= 33670873)
            check('I: %s j=%d tau at N0 <= c0' % (name, j),
                  d['tau_at_N0'] <= d['c0'])
            # r_2 = phi(2) e^{-1}: the upper bound needs e >= 2.718
            # (R-O4L12-2), not e^2 <= 7.39.
            r2 = phi_of(name, p)/F(2718, 1000)
            check('I: %s j=%d tail pieces decrease' % (name, j),
                  F(N0+1, N0)*d['rho0'] <= 1 and F(N0+1, N0)**(j+1)*r2 <= 1)
            if not fast:
                s = S_TAIL[name]
                phi = phi_of(name, p)
                data = majorant_data(Qs)
                for N in (200, 201, 207, 250, 400):
                    a = coeffs_int(N, LAWS[name])
                    tot = sum(a)
                    pnum = [p1_numden(t, N, data)[0] for t in range(N+10)]
                    DEN = p1_numden(0, N, data)[1]
                    num = 0
                    for k in range(0, N+1):
                        cur = 1
                        for i in range(1, j+1):
                            cur *= pnum[k+i-1]
                        num += a[k]*cur
                    P2max = Poly1(F(41, 20), N, Qs)
                    val = F(num, tot*DEN**j) + P2max**j * Es(s)**(-(N+1))*phi**N
                    check('I: %s j=%d scaled Laurent at N=%d' % (name, j, N),
                          N*(val-1) <= d['c0']*N + d['c1'] + d['Kub']/F(N0))


# ----------------------------------------------------------------------------
# [J] the base range 3 <= N <= 199

def block_J(fast):
    prec = 60
    scale = 10**prec
    for name in LAWS:
        p = setup(name)
        q = LAWS[name]
        s = S_TAIL[name]
        phi = phi_of(name, p)
        # r_8 = r(e^8) with r(E) = p_0/E^2 + p_1/E + p_2 decreasing in E:
        # an upper bound needs e^8 >= 2980 (R-O4L12-2), not e^8 <= 2981.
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
                check('J: %s exact Var_j<=b_j^2/N j=%d N=%d' % (name, j, N),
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
                # sum a_{k-j}^2/a_k <= (s_ + cnt) / scale
                # need S_j - 1 + 2 tau_up <= b^2/N, tau_up = E8^{j-1} r8^N
                # cross-multiplied with denominator scale*tot:
                lhs = (s_ + cnt)*N + 2*N*BJ[j]**0  # placeholder replaced below
                # N*(S_j - 1) <= N*(s_+cnt)/(scale*tot) - N
                # 2N tau_up <= 2N E8^{j-1} r8^N (real, bounded below)
                # use: need s_+cnt <= (b^2/N + 1 - 2 tau_up) * scale * tot
                target = F(BJ[j]**2, N) + 1 - F(2*N)*E8**(j-1)*r8**N
                check('J: %s certified Var_j<=b_j^2/N j=%d N=%d' % (name, j, N),
                      F(s_+cnt, scale*tot) <= target)
        check('J: %s exact base count' % name, nex == (8 if fast else 38))
        check('J: %s fixed base count' % name, nfp == (10 if fast else 159))


# ----------------------------------------------------------------------------
# [K] the exact all-pairs (MI) table at small N

def block_K():
    for name in LAWS:
        q = LAWS[name]
        for N in range(3, 9):
            a = coeffs_int(N, q)
            M = 2*N
            for j in range(0, 10):
                for jp in range(0, 10):
                    if j > M or jp > M:
                        continue
                    T = sum(F(a[k-j]*a[k-jp], a[k])
                            for k in range(max(j, jp), M+1))/F(60**(4*N))
                    check('K: %s |T-1|<=b b/N j=%d jp=%d N=%d' % (name, j, jp, N),
                          abs(T-1) <= F(BJ[j]*BJ[jp], N))


# ----------------------------------------------------------------------------
# [L] text pins

NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'x10-o4-law12-506.md')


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
        a, b = tok.split('/')
        val = F(int(a), int(b))
    elif '.' in tok:
        ip, fp = tok.split('.')
        val = F(int(ip+fp), 10**len(fp))
    else:
        val = F(int(tok))
    return val, tok


def token_window(tok):
    """Half a unit in the last displayed digit of tok (scientific allowed)."""
    ex = 0
    mant = tok
    if 'e' in tok:
        mant, e = tok.split('e')
        ex = int(e)
    d = len(mant.split('.')[1]) if '.' in mant else 0
    return F(10)**ex*F(1, 10**d)


def block_L():
    text = note_text()
    ntext = re.sub(r'\s+', ' ', text)
    for name in LAWS:
        p = setup(name)
        Qs = build_Q(p)
        mu = p[1]+2*p[2]
        tag = 'gA' if name == 'gA' else 'gT'
        for j in range(2, 10):
            d = CERT[(name, j)]
            val, tok = pin_rational(text, 'c_0(%s,%d) =' % (tag, j))
            check('L: c_0(%s,%d) pin' % (tag, j), abs(val-d['c0']) <= token_window(tok))
            val, tok = pin_rational(text, 'K_ub(%s,%d) =' % (tag, j))
            check('L: K_ub(%s,%d) pin' % (tag, j), abs(val-d['Kub']) <= token_window(tok))
            val, tok = pin_rational(text, 'N_max(%s,%d) =' % (tag, j))
            check('L: N_max(%s,%d) pin' % (tag, j), val == d['Nmax'])
        val, tok = pin_rational(text, 'c_0(%s,1) =' % tag)
        check('L: c_0(%s,1) pin' % tag,
              abs(val-(poly_eval(Qs[0], mu)-1)) <= token_window(tok))
    check('L: (MI) range pin', '(MI) on `[3, 33670873]`' in ntext)
    check('L: O4 OPEN pin', 'O4 stays **OPEN**' in ntext)
    check('L: no sorry', 'sorry' not in text)
    check('L: no admit', 'admit' not in text)
    check('L: no axiom', 'axiom' not in text)
    check('L: largest j is 9 pin', 'largest `j` reached is `9`' in ntext)
    check('L: no removed 0.999999931426 claim', '0.999999931426' not in text)
    check('L: no removed 2.191457 claim', '2.191457' not in text)
    check('L: no removed nonincreasing claim', 'nonincreasing' not in text)


# ----------------------------------------------------------------------------
# mutation mode

MUTATIONS = [
    ('target weakened', "BJ = {0: 1, 1: 35,", "BJ = {0: 1, 1: 36,"),
    ('comparison flipped', "d['c0']*d['Nmax'] + d['c1'] + d['Kub']/F(N0) + d['T0'] <= F(BJ[j]**2)",
     "d['c0']*d['Nmax'] + d['c1'] + d['Kub']/F(N0) + d['T0'] >= F(BJ[j]**2)"),
    ('c changed', "C = F(1, 4)", "C = F(1, 8)"),
    ('K0j enlarged', "return N//4 - j + 1", "return N//4 + j + 1"),
    ('tail tilt gA', "S_TAIL = {'gA': 2, 'gT': 2}", "S_TAIL = {'gA': 1, 'gT': 2}"),
    ('c0 formula slackened', "c0 = poly_eval(Q0j, mu) - 1", "c0 = poly_eval(Q0j, mu) - 2"),
    ('weighted identity broken',
     "rhs = sum(F(a[k], tot)*F(a[k], a[k+j]) for k in range(0, M-j+1))",
     "rhs = sum(F(a[k], tot)*F(a[k], a[k+j]) for k in range(0, M-j))"),
    ('base range shortened', "for N in range(41, 51 if fast else 200):",
     "for N in range(41, 45 if fast else 200):"),
    ('moment shift removed', "poly[m+1] += coef*val", "poly[m] += coef*val"),
    ('tail tilt gT', "S_TAIL = {'gA': 2, 'gT': 2}", "S_TAIL = {'gA': 2, 'gT': 1}"),
    ('N0 lowered', "N0 = 200", "N0 = 100"),
]


def _limit():
    try:
        import resource
        resource.setrlimit(resource.RLIMIT_AS, (1536*1024*1024, 1536*1024*1024))
    except Exception:
        pass


def mutate():
    r0 = subprocess.run([sys.executable, os.path.abspath(__file__), '--quick', '--fast',
                         '--manifest'],
                        capture_output=True, timeout=1200, preexec_fn=_limit)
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
                               capture_output=True, timeout=1200, preexec_fn=_limit)
            ok = (r.returncode != 0)
            if not ok:
                out = r.stdout.decode()
                man = [ln for ln in out.splitlines() if ln.startswith('MANIFEST ')]
                ok = (not man) or (man[0] != BASE_MANIFEST)
        finally:
            os.unlink(path)
        print('  mutation %2d %-28s %s' % (i, name, 'caught' if ok else 'SURVIVED'))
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
    print('verify_506_x10_o4_law12: exact checks')
    block_A()
    if not quick:
        block_B()
    block_C()
    block_D()
    block_E(fast)
    block_F(fast)
    block_G(fast)
    block_H()
    block_H2()
    block_I(fast)
    block_J(fast)
    block_K()
    if '--nonote' not in sys.argv:
        block_L()
    print('OK: %d exact checks passed' % len(CHECK))
    if '--manifest' in sys.argv:
        man = hashlib.sha256('\n'.join(n for n, _ in CHECK).encode()).hexdigest()
        print('MANIFEST %s' % man)


if __name__ == '__main__':
    main()
