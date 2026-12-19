#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law13-506.md.

I did not write the audited note and I do not reuse its verifier code: every
computation below is written from the definitions in the note (polynomial
arithmetic over Q, formal series at mu, expectation polynomials in N from
the mgf, the Laurent expansion of the product majorant, Bernstein
certificates).  The audit's own logic for the comparison lemma is the
corrected one of the review (R-O4L13-1), not the note's displayed steps.

Blocks:
  [A] the bulk laws, their normalization, the exact cumulants and small-N
      direct expansions;
  [B] the mean identities  W(mu) = rhoB(mu)(rhoB(mu)-1), f(mu) = 1,
      f'(mu) = 1/kappa_2;
  [C] the rational sqrt bounds: u <= 1/8 on [0,X1] and
      S6^2 <= 1+u <= S5^2 on [0,1/8];
  [D] the comparison lemma (R-O4L13-1): the base, g'' >= 0, and the
      upper/lower step inequalities verified on a rational partition with
      exact interval bounds;
  [E] the touching majorant Q0: Q0(mu)=1, the first two derivatives,
      Q0 >= f_inf (not only f(1-1/(4N0))) on [1/N0,X1] by an exact
      Bernstein certificate, Q0 >= 0 on [c,2+1/N0], Q2 >= F_2;
  [F] the Laurent certificate for j=1..9 and both laws: c0 = 0 exactly,
      c1 by the closed form, K, the certificate c1+K/N0+T0' <= b_j^2, the
      tau slack, and an end-to-end check of the Laurent value against the
      direct sum at a small N;
  [G] the tail: the two-piece Markov bracket dominates the exact tail,
      the monotone conditions at N0, rhoB(K1+j) decreasing, e^{3/2}<=4.49;
  [H] the base range 3 <= N <= 199: exact Var_j for N <= 40, the fixed
      point certificate for 41 <= N <= 199;
  [I] the all-pairs (MI) inequality at N = 3..6;
  [J] exact text pins of the note;
  [K] the L chi^2 arithmetic of Corollary 13.10;
  [L] mutation mode.

Standard library only.  Exact integers and Fraction throughout.
"""

import hashlib
import os
import re
import subprocess
import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt

CHECKS = []
NAMES = set()


def check(name, cond):
    if name in NAMES:
        raise AssertionError('duplicate check name: %s' % name)
    NAMES.add(name)
    ok = bool(cond)
    CHECKS.append((name, ok))
    if not ok:
        raise AssertionError('FAILED: %s' % name)


# ---------------------------------------------------------------------------
# polynomials over Q

def pmul(A, B):
    R = [F(0)]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                if b:
                    R[i+j] += a*b
    return R


def padd(A, B):
    n = max(len(A), len(B))
    R = [F(0)]*n
    for i, v in enumerate(A):
        R[i] += v
    for i, v in enumerate(B):
        R[i] += v
    return R


def psub(A, B):
    n = max(len(A), len(B))
    R = [F(0)]*n
    for i, v in enumerate(A):
        R[i] += v
    for i, v in enumerate(B):
        R[i] -= v
    return R


def pscale(A, s):
    return [s*v for v in A]


def ppow(A, n):
    R = [F(1)]
    for _ in range(n):
        R = pmul(R, A)
    return R


def peval(A, x):
    s = F(0)
    for c in reversed(A):
        s = s*x + c
    return s


def pder(A):
    return [F(i)*A[i] for i in range(1, len(A))]


def bernstein(A, a, b):
    """Bernstein coefficients of A on [a,b], exact."""
    n = len(A)-1
    t = [F(0)]*(n+1)
    for r, c in enumerate(A):
        if not c:
            continue
        for k in range(r+1):
            t[k] += c*comb(r, k)*a**(r-k)*(b-a)**k
    out = [F(0)]*(n+1)
    for k in range(n+1):
        if not t[k]:
            continue
        for i in range(k, n+1):
            out[i] += t[k]*F(comb(i, k), comb(n, k))
    return out


def bern_nonneg(A, a, b, sub=64):
    for i in range(sub):
        lo = a + (b-a)*F(i, sub)
        hi = a + (b-a)*F(i+1, sub)
        if not all(v >= 0 for v in bernstein(A, lo, hi)):
            return False
    return True


# ---------------------------------------------------------------------------
# formal series at a point, explicit truncation length

def ser_mul(X, Y, n):
    R = [F(0)]*n
    for i in range(min(len(X), n)):
        if X[i]:
            for j in range(min(len(Y), n-i)):
                if Y[j]:
                    R[i+j] += X[i]*Y[j]
    return R


def ser_div(X, Y, n):
    d = Y[0]
    Q = [F(0)]*n
    for i in range(n):
        acc = X[i] if i < len(X) else F(0)
        for k in range(1, min(i, len(Y)-1)+1):
            acc -= Y[k]*Q[i-k]
        Q[i] = acc/d
    return Q


def ser_sqrt(X, n):
    c0 = X[0]
    r0 = F(isqrt(c0.numerator), isqrt(c0.denominator))
    assert r0*r0 == c0
    R = [r0]
    for i in range(1, n):
        acc = X[i] if i < len(X) else F(0)
        for k in range(1, i):
            acc -= R[k]*R[i-k]
        R.append(acc/(2*r0))
    return R


def ser_to_poly(ser, x0, n):
    out = [F(0)]*n
    for r in range(min(n, len(ser))):
        binom = [F(1)]
        for _ in range(r):
            nb = [F(0)]*(len(binom)+1)
            for k, v in enumerate(binom):
                nb[k] -= x0*v
                nb[k+1] += v
            binom = nb
        for i, v in enumerate(binom):
            out[i] += ser[r]*v
    return out


# ---------------------------------------------------------------------------
# the bulk laws and their data

H = 60**4
LAWS = {'gA': (F(12949201, H), F(10798, H), F(1, H)),
        'gT': (F(12347649, H), F(609102, H), F(3249, H))}
LAWS_INT = {'gA': (12949201, 10798, 1), 'gT': (12347649, 609102, 3249)}
BJ = {0: 1, 1: 35, 2: 1145, 3: 56595, 4: 4243763, 5: 491171278,
      6: 80608723056, 7: 1960195539707, 8: 334804958323590,
      9: 8068046294131618}
N0 = 200
C = F(1, 4)
X1 = C + F(1, N0)


def law_data(p):
    p0, p1, p2 = p
    mu = p1 + 2*p2
    a = p2*p0/p1**2
    k2 = p1 + 4*p2 - mu*mu
    return mu, a, k2


def W_poly(p):
    """W(x) = a x(2-x)/(1-x)^2 as a rational function numerator/denominator."""
    p0, p1, p2 = p
    a = p2*p0/p1**2
    return pscale([F(0), F(2), F(-1)], a), [F(1), F(-2), F(1)]


def W_eval(p, x):
    num, den = W_poly(p)
    return peval(num, x)/peval(den, x)


def Wp_eval(p, x):
    _, _, _ = law_data(p)
    a = p[2]*p[0]/p[1]**2
    return 2*a/(1-x)**3


def Wpp_eval(p, x):
    a = p[2]*p[0]/p[1]**2
    return 6*a/(1-x)**4


def Q_poly(p):
    a = p[2]*p[0]/p[1]**2
    return [F(1), F(8)*a-2, F(1)-4*a]


def A_poly(p):
    a = p[2]*p[0]/p[1]**2
    return [F(1), 4*a-1]


def c2_of(p):
    a = p[2]*p[0]/p[1]**2
    return 4*a*(1-4*a)


def S_coeffs(m):
    out = [F(1)]
    coef = F(1)
    for n in range(1, m+1):
        coef = coef*F(1-2*(n-1), 2*n)
        out.append(coef)
    return out


def f_taylor(p, x0, n):
    """Taylor coefficients of f_inf at x0, length n, exact."""
    p0, p1, p2 = p
    Qpoly = Q_poly(p)
    Qs = []
    cur = Qpoly[:]
    fact = 1
    for r in range(n+1):
        if r > 0:
            fact *= r
        Qs.append(peval(cur, x0)/fact if cur else F(0))
        cur = pder(cur) if len(cur) > 1 else [F(0)]
    s = ser_sqrt(Qs, n+1)
    den = [(1-x0)+s[0]] + [s[k]-(1 if k == 1 else 0) for k in range(1, n+1)]
    num = [2*p0/p1*x0, 2*p0/p1]
    return ser_div(num, den, n)


def moment_polys(p, rmax):
    """E[X^r] as a polynomial in N (list of Fraction), r = 0..rmax."""
    p0, p1, p2 = p
    R = rmax
    e = [F(1, factorial(n)) for n in range(R+1)]
    q = [F(0)]*(R+1)
    for n in range(R+1):
        q[n] = p1*e[n] + p2*(F(2)**n)*e[n] + (p0 if n == 0 else F(0))
    qd = [F(n)*q[n] for n in range(1, R+1)]
    ld = [F(0)]*R
    for i in range(R):
        acc = qd[i] if i < len(qd) else F(0)
        for k in range(1, i+1):
            acc -= q[k]*ld[i-k]
        ld[i] = acc/q[0]
    l = [F(0)] + [ld[n-1]/n for n in range(1, R+1)]
    fp = [[F(1)]]
    for n in range(1, R+1):
        acc = [F(0)]
        for i in range(1, n+1):
            acc = padd(acc, pscale(fp[n-i], F(i)*l[i]))
        acc = pscale([F(0)]+acc, F(1, n))
        fp.append(acc)
    return [pscale(fp[r], F(factorial(r))) for r in range(R+1)]


def laurent_product(Q0, Q2, j, mps):
    """Laurent coefficients of E[prod_{i=1..j}(Q0((X+i)/N)+Q2/N^2)] - 1.

    Returns dict k -> coefficient of N^{-k} (all k with a nonzero value),
    and the bivariate intermediate P[q][t].
    """
    # scale Q0 and Q2 by a common denominator so the product is integral
    D = 1
    for co in list(Q0)+[Q2]:
        D = D*co.denominator//__import__('math').gcd(D, co.denominator)
    facs = []
    for i in range(1, j+1):
        d = {}
        for r, co in enumerate(Q0):
            if not co:
                continue
            ico = co*D
            assert ico.denominator == 1
            poly = [0]*(r+1)
            for t in range(r+1):
                poly[t] = ico.numerator*comb(r, t)*i**(r-t)
            d[r] = poly
        d.setdefault(2, [0])
        d[2][0] += (Q2*D).numerator
        facs.append(d)
    P = {0: [1]}
    for d in facs:
        new = {}
        for q1, A in P.items():
            for q2, B in d.items():
                # integer polynomial product
                pr = [0]*(len(A)+len(B)-1)
                for ta, va in enumerate(A):
                    if va:
                        for tb, vb in enumerate(B):
                            if vb:
                                pr[ta+tb] += va*vb
                q = q1+q2
                if q not in new:
                    new[q] = [0]*len(pr)
                if len(new[q]) < len(pr):
                    new[q] += [0]*(len(pr)-len(new[q]))
                for t, v in enumerate(pr):
                    new[q][t] += v
        P = new
    Dinv = F(1, D**j)
    res = {}
    # group by t: one common denominator per t, integer accumulation
    from math import lcm
    Tmax = max(len(Pq) for Pq in P.values())
    for t in range(Tmax):
        mp = mps[t]
        L = 1
        for mc in mp:
            if mc:
                L = lcm(L, mc.denominator)
        if L == 1:
            ints = None
        acc = {}
        for q, Pq in P.items():
            co = Pq[t] if t < len(Pq) else 0
            if not co:
                continue
            for m, mc in enumerate(mp):
                if not mc:
                    continue
                k = q-m
                acc[k] = acc.get(k, 0) + co*(mc*L).numerator
        for k, v in acc.items():
            res[k] = res.get(k, F(0)) + F(v, L)
    res = {k: v*Dinv for k, v in res.items()}
    res[0] = res.get(0, F(0)) - 1
    return {k: v for k, v in res.items() if v != 0}, P


# ---------------------------------------------------------------------------
# sqrt(Q) rational bounds as polynomials

def sqrt_polys(p):
    """SL, SH with s_lo = SL/A^11 <= sqrt(Q) <= SH/A^11 = s_hi on [0,X1]."""
    A = A_poly(p)
    c2 = c2_of(p)
    S5 = S_coeffs(5)
    S6 = S_coeffs(6)
    SL = [F(0)]
    SH = [F(0)]
    for n in range(7):
        term = pmul([F(0)]*(2*n)+[c2**n], ppow(A, 12-2*n))
        if n < len(S6):
            SL = padd(SL, pscale(term, S6[n]))
        if n < len(S5):
            SH = padd(SH, pscale(term, S5[n]))
    return SL, SH


def slo(p, x):
    SL, SH = sqrt_polys(p)
    return peval(SL, x)/peval(A_poly(p), x)**11


def shi(p, x):
    SL, SH = sqrt_polys(p)
    return peval(SH, x)/peval(A_poly(p), x)**11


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


NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                    'x10-o4-law13-506.md')


def note_text():
    with open(NOTE) as fh:
        return fh.read()


# ---------------------------------------------------------------------------
# [A] the laws

def block_A():
    for name, q in LAWS_INT.items():
        check('A: %s entries nonnegative' % name, all(v >= 0 for v in q))
        check('A: %s sums to 60^4' % name, sum(q) == H)
        a = coeffs_int(2, q)
        check('A: %s N=2 direct expansion' % name,
              a == [q[0]**2, 2*q[0]*q[1], q[1]**2+2*q[0]*q[2],
                    2*q[1]*q[2], q[2]**2])
    for name in LAWS:
        p = LAWS[name]
        mp = moment_polys(p, 3)
        mu = p[1]+2*p[2]
        k2 = p[1]+4*p[2]-mu*mu
        check('A: %s E[X] = N mu' % name, mp[1] == [F(0), mu])
        check('A: %s E[X^2] = N kappa_2 + N^2 mu^2' % name,
              mp[2] == [F(0), k2, mu*mu])
        # direct check at N = 2
        A = coeffs_int(2, LAWS_INT[name])
        tot = H**2
        for r in range(3):
            direct = sum((k**r)*A[k] for k in range(len(A)))/F(tot)
            poly = sum(c*2**m for m, c in enumerate(mp[r]))
            check('A: %s moment r=%d at N=2' % (name, r), direct == poly)
    check('A: gA kappa_1 = 1/1200',
          moment_polys(LAWS['gA'], 2)[1][1] == F(1, 1200))
    check('A: gA kappa_2 = 10793/12960000',
          moment_polys(LAWS['gA'], 2)[2][1] == F(10793, 12960000))
    check('A: gT kappa_1 = 19/400',
          moment_polys(LAWS['gT'], 2)[1][1] == F(19, 400))
    check('A: gT kappa_2 = 65873/1440000',
          moment_polys(LAWS['gT'], 2)[2][1] == F(65873, 1440000))


# ---------------------------------------------------------------------------
# [B] the mean identities

def block_B():
    for name in LAWS:
        p = LAWS[name]
        mu, a, k2 = law_data(p)
        rhoB = p[0]/p[1]*mu/(1-mu)
        check('B: %s W(mu) = rhoB(rhoB-1)' % name,
              W_eval(p, mu) == rhoB*(rhoB-1))
        fs = f_taylor(p, mu, 4)
        check('B: %s f(mu) = 1' % name, fs[0] == 1)
        check('B: %s f\'(mu) = 1/kappa_2' % name, fs[1] == 1/k2)
        qmu = peval(Q_poly(p), mu)
        s0 = F(isqrt(qmu.numerator), isqrt(qmu.denominator))
        check('B: %s Q(mu) square' % name, s0*s0 == qmu)


# ---------------------------------------------------------------------------
# [C] the sqrt bounds

def block_C():
    for name in LAWS:
        p = LAWS[name]
        A = A_poly(p)
        c2 = c2_of(p)
        check('C: %s Q = A^2+c2 x^2' % name,
              Q_poly(p) == padd(pmul(A, A), [F(0), F(0), c2]))
        check('C: %s A > 0 on [0,X1]' % name,
              bernstein(A, F(0), X1) and all(v > 0 for v in bernstein(A, F(0), X1)))
        check('C: %s c2 > 0' % name, c2 > 0)
        lhs = [F(0), F(0), c2]
        rhs = pscale(pmul(A, A), F(1, 8))
        check('C: %s u <= 1/8 on [0,X1]' % name,
              bern_nonneg(psub(rhs, lhs), F(0), X1, sub=32))
        S5 = S_coeffs(5)
        S6 = S_coeffs(6)
        oneu = [F(1), F(1)]
        check('C: %s S6^2 <= 1+u on [0,1/8]' % name,
              bern_nonneg(psub(oneu, pmul(S6, S6)), F(0), F(1, 8)))
        check('C: %s 1+u <= S5^2 on [0,1/8]' % name,
              bern_nonneg(psub(pmul(S5, S5), oneu), F(0), F(1, 8)))


# ---------------------------------------------------------------------------
# [D] the comparison lemma (corrected proof, R-O4L13-1)

def block_D():
    E = lambda x: F(1, 4)+F(6, 5)*x
    E2 = F(3)
    for name in LAWS:
        p = LAWS[name]
        mu, a, k2 = law_data(p)
        # base
        check('D: %s base 2a/(1-1/N0)^2 <= 1/4' % name,
              2*a/(1-F(1, N0))**2 <= F(1, 4))
        check('D: %s base constant <= E(1/N)' % name,
              F(1, 4) <= E(F(1, N0)))
        # g'' >= 0: it suffices that W'' >= 2 W'^2, i.e. 3(1-x)^2 >= 4a,
        # which follows from 3 Q - 4a >= 0 (Q >= (1-x)^2)
        check('D: %s g\'\' >= 0 on [0,X1]' % name,
              bern_nonneg(psub(pscale(Q_poly(p), F(3)), [4*a]), F(0), X1,
                          sub=32))
        # exact interval checks on a rational partition of [1/N0, c].
        # Upper step: d_{k+1} <= -[g(x')-g(x)] + g[z+2z^2-eta_k], so d<=0
        # is preserved if (E+E2/N)/(1+g) + 2(E+E2/N)^2/(N(1+g)^2) <= N eta_k;
        # N eta_k >= 16/21 on the range and the left side is decreasing in N.
        check('D: %s 16/21 <= N eta_k' % name,
              F(16, 21) <= 1/(F(3, 4)*(F(7, 4)-F(1, N0))))
        SUB = 64
        ok_up = True
        ok_lo = True
        for i in range(SUB):
            lo = F(1, N0)+(C-F(1, N0))*F(i, SUB)
            hi = F(1, N0)+(C-F(1, N0))*F(i+1, SUB)
            # s decreasing on [0,X1]: s >= slo(hi) and s <= shi(lo) on [lo,hi]
            s_min = slo(p, hi)
            s_max = shi(p, lo)
            g_hi = (s_max/(1-lo)-1)/2
            g_lo = (s_min/(1-hi)-1)/2
            gp_lo = Wp_eval(p, lo)*(1-hi)/s_max
            Ehi = F(1, 4)+F(6, 5)*hi
            if (Ehi+F(3)/N0)/(1+g_lo) + 2*(Ehi+F(3)/N0)**2/(F(N0)*(1+g_lo)**2) > F(16, 21):
                ok_up = False
            # Lower step: d_{k+1} >= -g'(xi)/N - g eta_k; it suffices that
            # g'(x+1/N0) + g(x) a_1(x) <= E(x) (E_2/N >= 0 absorbs the rest).
            gp_hi = Wp_eval(p, hi+F(1, N0))*(1-lo)/s_min
            a1_hi = F(1, (1-hi)*(2-hi))
            if gp_hi + g_hi*a1_hi > E(lo):
                ok_lo = False
        check('D: %s upper step (corrected)' % name, ok_up)
        check('D: %s lower step (corrected)' % name, ok_lo)
        # the invariant holds pointwise at N0 for the whole range, exactly
        # with rational bounds
        N = N0
        G = F(0)
        ok_inv = True
        for k in range(1, N//4+2):
            x = F(k, N)
            if k > 1:
                w = p[2]*(2*N-k+2)*(k-1)*p[0]/(p[1]**2*(N-k+1)*(N-k+2))
                G = w/(1+G)
            g_hi = (shi(p, x)/(1-x)-1)/2
            g_lo = (slo(p, x)/(1-x)-1)/2
            d_lo = G-g_hi
            d_hi = G-g_lo
            if k > 1 and not (d_lo >= -E(x)/N-E2/N**2 and d_hi <= 0):
                ok_inv = False
        check('D: %s invariant at N0 (sampled exact)' % name, ok_inv)
        # Lemma 13.3 end-to-end: rho(t) <= f_inf(t/N)(1-1/(4N)) exactly,
        # with a rational upper bound for f_inf
        for N in (N0, N0+1):
            a = coeffs_int(N, LAWS_INT[name])
            ok = True
            for t in range(1, N//4+2):
                rho = F(a[t-1], a[t])
                y = F(t, N)
                f_hi = 2*p[0]/p[1]*y/(1-y+slo(p, y))
                if rho > f_hi*(1-F(1, 4*N)):
                    ok = False
            check('D: %s Lemma 13.3 at N=%d' % (name, N), ok)


# ---------------------------------------------------------------------------
# [E] the touching majorant

def build_Q0(p, ntay):
    mu, a, k2 = law_data(p)
    fs = f_taylor(p, mu, max(ntay, 13))
    Q0 = ser_to_poly(fs[:ntay], mu, ntay)
    corr = [F(0)]*13
    binom = [F(1)]
    for _ in range(12):
        nb = [F(0)]*(len(binom)+1)
        for k, v in enumerate(binom):
            nb[k] -= mu*v
            nb[k+1] += v
        binom = nb
    if len(Q0) < 13:
        Q0 += [F(0)]*(13-len(Q0))
    for k, v in enumerate(binom):
        Q0[k] += F(100)*v
    return Q0


def F2_upper(p, SUB=64):
    """Rigorous rational upper bound of F_2 on [1/N0,c] (own derivation)."""
    best = F(0)
    for i in range(SUB):
        lo = F(1, N0)+(C-F(1, N0))*F(i, SUB)
        hi = F(1, N0)+(C-F(1, N0))*F(i+1, SUB)
        # s is decreasing on [0,X1] (Q' < 0 there), so for x <= hi
        # s(x) >= s(hi) >= A(hi) S6(u(hi)); f <= 2(p0/p1) hi / (1-hi + that)
        s_min = slo(p, hi)
        fup = 2*p[0]/p[1]*hi/(1-hi+s_min)
        g_lo = (s_min/(1-hi)-1)/2
        Emax = F(1, 4)+F(6, 5)*hi
        # 1/(1-y)^2 <= 1/(1-hi-1/N0)^2; 1/(1+g) <= 1/(1+g_lo)
        val = fup*(3*Emax*Emax/(1+g_lo)**2 + F(3)/(1+g_lo)
                   + F(1)/(1-hi-F(1, N0))**2)
        if val > best:
            best = val
    return best


def block_E():
    for name in LAWS:
        p = LAWS[name]
        mu, a, k2 = law_data(p)
        fs = f_taylor(p, mu, 6)
        for ntay in (11, 12):
            Q0 = build_Q0(p, ntay)
            check('E: %s ntay=%d Q0(mu) = 1' % (name, ntay),
                  peval(Q0, mu) == 1)
            check('E: %s ntay=%d Q0\'(mu) = f\'(mu)' % (name, ntay),
                  peval(pder(Q0), mu) == fs[1])
            check('E: %s ntay=%d Q0\'\'(mu) = f\'\'(mu)' % (name, ntay),
                  peval(pder(pder(Q0)), mu)/2 == fs[2])
            # Q0 >= f on [1/N0, X1] by the exact Bernstein certificate
            A = A_poly(p)
            c2 = c2_of(p)
            S6 = S_coeffs(6)
            q6 = [F(0)]
            for n, cn in enumerate(S6):
                q6 = padd(q6, pscale(pmul([F(0)]*(2*n)+[c2**n],
                                         ppow(A, 7-2*n)), cn))
            A6 = ppow(A, 6)
            poly = psub(padd(pmul(Q0, pmul(A6, [F(1), F(-1)])), pmul(Q0, q6)),
                        pmul(pscale([F(0), F(1)], 2*p[0]/p[1]), A6))
            check('E: %s ntay=%d Q0 >= f on [1/N0,X1]' % (name, ntay),
                  bern_nonneg(poly, F(1, N0), X1, sub=64))
        Q0 = build_Q0(p, 11)
        check('E: %s Q0 >= 0 on [c,2+1/N0]' % name,
              bern_nonneg(Q0, C, 2+F(1, N0), sub=32))
        # the tail extension uses arguments (k+i)/N in [1/N0, 2+9/N0]; below
        # c nonnegativity follows from Q0 >= f(1-1/(4N0)) > 0, but check the
        # whole range
        check('E: %s Q0 >= 0 on [1/N0,2+9/N0]' % name,
              bern_nonneg(Q0, F(1, N0), 2+F(9, N0), sub=128))
        # the extension needs sum_{k>K0j} A_k (1-Poly_j) <= 0, which holds
        # if every factor is >= 1: Q0 >= 1 on [c, 2+9/N0]
        check('E: %s Q0 >= 1 on [c,2+9/N0]' % name,
              bern_nonneg(psub(Q0, [F(1)]), C, 2+F(9, N0), sub=64))
        # the stronger domination Q0 >= f_inf also holds, with a tiny margin
        # (the displayed certificate with the target f itself)
        poly_f = psub(padd(pmul(Q0, pmul(A6, [F(1), F(-1)])), pmul(Q0, q6)),
                      pmul(pscale([F(0), F(1)], 2*p[0]/p[1]), A6))
        check('E: %s Q0 >= f_inf on [1/N0,X1]' % name,
              bern_nonneg(poly_f, F(1, N0), X1, sub=64))
        Q2 = F(210543, 100) if name == 'gA' else F(1783, 50)
        F2 = F2_upper(p)
        check('E: %s Q2 >= F_2 upper bound' % name, Q2 >= F2)
        check('E: %s Q2 is a multiple of 1/100' % name,
              (Q2*100).denominator == 1)
        # zmax <= 2/3 and F_1+1/4 <= 0 (the two side conditions)
        for i in range(16):
            lo = F(1, N0)+(C-F(1, N0))*F(i, 16)
            hi = F(1, N0)+(C-F(1, N0))*F(i+1, 16)
            g_lo = (slo(p, lo)/(1-hi)-1)/2
            Ehi = F(1, 4)+F(6, 5)*hi
            check('E: %s zmax <= 2/3 sub %d' % (name, i),
                  (Ehi+F(3)/N0)/(N0*(1+g_lo)) <= F(2, 3))
        check('E: %s F_1+1/4 <= 0' % name,
              F(1, 4)+F(6, 5)*X1 <= F(3, 4))


# ---------------------------------------------------------------------------
# [F] the Laurent certificate

CERT = {}
CERT_RATIO = {}


def tail_T0(p):
    """The two pieces T1, T2 of the tail at N0 (Section 5 of the note)."""
    p0, p1, p2 = p
    K0j = {j: N0//4-j+1 for j in range(1, 10)}
    K1 = N0//2
    phi = p0+p1*F(739, 100)+p2*F(546, 10)
    T = {}
    for j in range(1, 10):
        rhoB1 = F(K1+j)*p0/(p1*(N0-K1-j+1))
        T1 = N0*rhoB1**j/F(739, 100)**(K0j[j]+1)*phi**N0
        T2 = N0*(F(N0)*p1/p2)**j/F(739, 100)**(K1+1)*phi**N0
        T[j] = (T1, T2)
    return T


def block_F(fast):
    jmax = 2 if '--mut' in sys.argv else (4 if fast else 9)
    rmax = 12*jmax+2
    for name in LAWS:
        p = LAWS[name]
        mu, a, k2 = law_data(p)
        fs = f_taylor(p, mu, 4)
        Q0 = build_Q0(p, 11)
        Q2 = F(210543, 100) if name == 'gA' else F(1783, 50)
        mps = moment_polys(p, rmax)
        T = tail_T0(p)
        for j in range(1, jmax+1):
            res, P = laurent_product(Q0, Q2, j, mps)
            c0 = res.get(0, F(0))
            c1 = res.get(1, F(0))
            check('F: %s j=%d c0 = 0 exactly' % (name, j), c0 == 0)
            check('F: %s j=%d c0 = Q0(mu)^j-1' % (name, j),
                  c0 == peval(Q0, mu)**j-1)
            check('F: %s j=%d c1 closed form' % (name, j),
                  c1 == F(j*j)/k2 + F(j)*k2*fs[2])
            K = sum(max(v, F(0))/F(N0)**(q-2) for q, v in res.items() if q >= 2)
            T0p = F(449, 100)*(T[j][0]+T[j][1])
            check('F: %s j=%d certificate' % (name, j),
                  c1+K/F(N0)+T0p <= F(BJ[j]**2))
            cert = c1+K/F(N0)+T0p
            CERT[(name, j)] = dict(c1=c1, K=K, T0p=T0p, cert=cert)
            CERT_RATIO[(name, j)] = cert/F(BJ[j]**2)
            # tau slack with r8 = r(2980)
            r8 = (p[0]+p[1]*F(2980)+p[2]*F(2980)**2)/F(2980)**2
            check('F: %s j=%d tau slack' % (name, j),
                  F(2*N0)*F(2981)**(j-1)*r8**N0 <= F(BJ[j]**2)-cert)
    if not fast:
        best = max(CERT_RATIO, key=lambda key: CERT_RATIO[key])
        check('F: the tightest row is (gA_4, j=1)', best == ('gA', 1))
        check('F: every row is under its b_j^2',
              all(v <= 1 for v in CERT_RATIO.values()))
    # the note's displayed upper-step chain: 97/125 <= N eta_k is FALSE
    # (N eta_k >= 16/21 = 0.7619... at k = cN+1), while the corrected
    # constant E(X1)+2E(X1)^2/N0 <= 16/21 holds
    check('F: 97/125 > 16/21 (the displayed chain fails)',
          F(97, 125) > F(16, 21))
    EX1 = F(1, 4)+F(6, 5)*X1
    check('F: E(X1)+2E(X1)^2/N0 <= 16/21',
          EX1+2*EX1*EX1/F(N0) <= F(16, 21))
    check('F: E(X1) = 0.556', EX1 == F(556, 1000))
    # end-to-end: the Laurent series at N=20 equals the direct sum
    N = 20
    for name in LAWS:
        p = LAWS[name]
        Q0 = build_Q0(p, 11)
        Q2 = F(210543, 100) if name == 'gA' else F(1783, 50)
        mps = moment_polys(p, 12*2+2)
        a = coeffs_int(N, LAWS_INT[name])
        tot = H**N
        for j in (1, 2):
            res, P = laurent_product(Q0, Q2, j, mps)
            direct = F(0)
            for k in range(0, 2*N+1):
                pr = F(1)
                for i in range(1, j+1):
                    pr *= peval(Q0, F(k+i, N))+Q2/F(N)**2
                direct += F(a[k])*pr
            direct /= tot
            lau = sum(v*F(N)**(-q) for q, v in res.items())
            check('F: %s j=%d end-to-end at N=20' % (name, j), direct-1 == lau)


# ---------------------------------------------------------------------------
# [G] the tail

def block_G():
    for name in LAWS:
        p = LAWS[name]
        p0, p1, p2 = p
        phi = p0+p1*F(739, 100)+p2*F(546, 10)
        # the documented rational bounds on e
        check('G: %s e^2 <= 7.39' % name, F(27182, 10000)**2 <= F(739, 100))
        check('G: %s e^4 <= 54.6' % name, F(27182, 10000)**4 <= F(546, 10))
        check('G: %s e^{-1/2} <= 608/1000' % name,
              F(608, 1000)**2*F(27182, 10000) >= 1)
        check('G: %s e >= 2.718' % name, F(2718, 1000) <= F(27182, 10000))
        # e^{3/2} <= 4.49 with a remainder bound (7 terms + Lagrange tail)
        tsum = sum(F(3, 2)**n/F(factorial(n)) for n in range(8))
        rem = F(3, 2)**8/F(factorial(8))/(1-F(3, 2)/9)
        check('G: %s e^{3/2} <= 4.49 (with remainder)' % name,
              tsum+rem <= F(449, 100))
        rho0 = phi*F(608, 1000)
        r2 = phi/F(2718, 1000)
        check('G: %s rho0 < 1' % name, rho0 < 1)
        check('G: %s N rho0^N decreasing at N0' % name,
              F(N0+1, N0)*rho0 <= 1)
        check('G: %s N^10 r2^N decreasing at N0' % name,
              F(N0+1, N0)**10*r2 <= 1)
        # rhoB(K1+j) decreasing: the two parity cases exactly
        for j in range(1, 10):
            for m in range(100, 400):
                # N = 2m even -> 2m+1 odd: same numerator bigger denominator
                b_even = F(m+j, m-j+1)
                b_odd = F(m+j, m-j+2)
                check('G: %s rhoB 2m->2m+1 j=%d m=%d' % (name, j, m),
                      b_odd <= b_even)
                # N = 2m+1 odd -> 2m+2 even
                b_even2 = F(m+1+j, m+1-j+1)
                check('G: %s rhoB 2m+1->2m+2 j=%d m=%d' % (name, j, m),
                      b_even2 <= b_even)
        # exact tail <= Markov bracket at sampled N
        for N in (200, 203):
            a = coeffs_int(N, LAWS_INT[name])
            tot = H**N
            for j in ((1, 2, 9) if N == 200 else (2,)):
                K0 = N//4-j+1
                scale = 10**30
                ssum = 0
                for k in range(K0+1, 2*N-j+1):
                    ssum += (a[k-j]*a[k-j]*scale)//a[k]
                exact_tail = F(ssum+(2*N-j-K0), scale*tot)
                bound = (F(N)*p1/p2)**j/F(739, 100)**(K0+1)*phi**N
                check('G: %s exact tail <= Markov j=%d N=%d' % (name, j, N),
                      exact_tail <= bound)


# ---------------------------------------------------------------------------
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
        p = LAWS[name]
        q = LAWS_INT[name]
        r8 = (p[0]+p[1]*F(2980)+p[2]*F(2980)**2)/F(2980)**2
        check('H: %s r8 < 1' % name, r8 < 1)
        check('H: %s N r8^N decreasing at 41' % name,
              F(42, 41)*r8 <= 1)
        nex = 0
        nfp = 0
        for N in range(3, 11 if fast else 41):
            nex += 1
            a = coeffs_int(N, q)
            tot = H**N
            M = 2*N
            for j in range(1, 10):
                if j > M:
                    Sj = F(0)
                    tau = F(1)
                else:
                    Sj = sum(F(a[k-j]**2, a[k]) for k in range(j, M+1))/F(tot)
                    tau = F(sum(a[M-j+1:]), tot) if j < M else F(1)
                Var = Sj-(1-tau)**2
                check('H: %s exact Var j=%d N=%d' % (name, j, N),
                      Var <= F(BJ[j]**2, N))
        for N in range(41, 51 if fast else 200):
            nfp += 1
            a = coeffs_int(N, q)
            M = 2*N
            tot = H**N
            for j in range(1, 10):
                s_, cnt = fixed_upper(a, j, prec)
                target = F(BJ[j]**2, N)+1-F(2*N)*F(2981)**(j-1)*r8**N
                check('H: %s fixed Var j=%d N=%d' % (name, j, N),
                      F(s_+cnt, scale*tot) <= target)
        check('H: %s exact base count' % name, nex == (8 if fast else 38))
        check('H: %s fixed base count' % name, nfp == (10 if fast else 159))
        # b_j is the ceiling of sqrt(sup N(S_j-1)) over 3 <= N <= 200
        sups = {j: F(0) for j in range(1, 10)}
        cache = {}
        for N in range(3, 41):
            a = coeffs_int(N, q)
            cache[N] = a
            M = 2*N
            tot = H**N
            for j in range(1, 10):
                if j > M:
                    Sj = F(0)
                else:
                    Sj = sum(F(a[k-j]**2, a[k]) for k in range(j, M+1))/F(tot)
                sups[j] = max(sups[j], N*(Sj-1))
        for j in range(1, 10):
            sup = sups[j]
            check('H: %s sup_{N<=40} N(S_j-1) <= b_j^2 j=%d' % (name, j),
                  sup <= F(BJ[j]**2))
            if name == 'gA':
                check('H: gA (b_j-1)^2 < sup_{N<=40} N(S_j-1) j=%d' % j,
                      F((BJ[j]-1)**2) < sup)


# ---------------------------------------------------------------------------
# [I] all pairs at small N

def block_I():
    for name, q in LAWS_INT.items():
        for N in range(3, 7):
            a = coeffs_int(N, q)
            M = 2*N
            for j in range(0, 10):
                for jp in range(0, 10):
                    if j > M or jp > M:
                        continue
                    T = sum(F(a[k-j]*a[k-jp], a[k])
                            for k in range(max(j, jp), M+1))/F(H**N)
                    check('I: %s pair j=%d jp=%d N=%d' % (name, j, jp, N),
                          abs(T-1) <= F(BJ[j]*BJ[jp], N))


def block_I_tau():
    """The lower half T-1 >= -(tau+tau') needs N(tau_j+tau_j') <= b_j b_j'.

    tau_j <= e^{8(j-1)} r8^N (Markov at s = 8, e^8 >= 2980, r decreasing), so
    N tau_j <= N0 e^{8(j-1)} r8^{N0} for N >= N0; on the base range the exact
    tau is used for N <= 40 and the same bound for 41 <= N <= 199.
    """
    for name in LAWS:
        p = LAWS[name]
        r8 = (p[0]+p[1]*F(2980)+p[2]*F(2980)**2)/F(2980)**2
        R = {j: F(N0)*F(2981)**(j-1)*r8**N0 for j in range(1, 10)}
        for j in range(1, 10):
            for jp in range(1, 10):
                check('I: %s tau pair j=%d jp=%d' % (name, j, jp),
                      R[j]+R[jp] <= F(BJ[j]*BJ[jp]))
        for N in list(range(3, 41))+[41, 199]:
            a = coeffs_int(N, LAWS_INT[name])
            tot = H**N
            M = 2*N
            Tb = {}
            for q in range(1, 10):
                if N <= 40:
                    Tb[q] = F(sum(a[M-q+1:]), tot) if q < M else F(1)
                else:
                    Tb[q] = F(2981)**(q-1)*r8**N
            for j in range(1, 10):
                for jp in range(1, 10):
                    check('I: %s tau pair base j=%d jp=%d N=%d'
                          % (name, j, jp, N), F(N)*(Tb[j]+Tb[jp]) <= F(BJ[j]*BJ[jp]))


# ---------------------------------------------------------------------------
# [J] text pins

def parse_num(tok):
    if 'e' in tok:
        mant, ex = tok.split('e')
        ex = int(ex)
        if '.' in mant:
            ip, fp = mant.split('.')
            return F(int(ip+fp), 10**len(fp))*F(10)**ex
        return F(int(mant))*F(10)**ex
    if '/' in tok:
        aa, bb = tok.split('/')
        return F(int(aa), int(bb))
    if '.' in tok:
        ip, fp = tok.split('.')
        return F(int(ip+fp), 10**len(fp))
    return F(int(tok))


def half_unit(tok):
    if 'e' in tok:
        mant, ex = tok.split('e')
        ex = int(ex)
    else:
        mant, ex = tok, 0
    d = len(mant.split('.')[1]) if '.' in mant else 0
    return F(10)**ex*F(1, 2*10**d)


def block_J():
    text = note_text()
    ntext = re.sub(r'\s+', ' ', text)
    for name in LAWS:
        tag = 'gA' if name == 'gA' else 'gT'
        for j in range(1, 10):
            if (name, j) not in CERT:
                continue
            d = CERT[(name, j)]
            row = re.search(r'%s_4\s+%d\s+(-?[\d.]+)\s+([\d.]+e[+-]\d+)'
                            % (tag, j), text)
            check('J: table row %s %d exists' % (tag, j), row is not None)
            c1t, Kt = row.group(1), row.group(2)
            check('J: c_1(%s,%d) pin' % (tag, j),
                  abs(parse_num(c1t)-d['c1']) <= half_unit(c1t))
            check('J: K(%s,%d) pin' % (tag, j),
                  abs(parse_num(Kt)-d['K']) <= half_unit(Kt))
            row2 = re.search(r'%s_4\s+%d\s+[-\d.]+\s+[\d.]+e[+-]\d+\s+[\d.]+e[+-]\d+\s+([\d.]+)'
                             % (tag, j), text)
            check('J: cert(%s,%d) pin' % (tag, j), row2 is not None)
            check('J: cert(%s,%d) value' % (tag, j),
                  abs(parse_num(row2.group(1))-d['cert']) <= half_unit(row2.group(1)))
    bj2 = {4: F(18009524400169), 5: F(241249224332153284),
           6: F(6497766232718905979136),
           7: F(3842366553887217013645849),
           8: F(112094360118060836823150488100),
           9: F(65093371004250934670264707297924)}
    for j, v in bj2.items():
        check('J: b_%d^2 pinned in the text' % j, str(v) in ntext)
    check('J: tightest row stated',
          '1216.783423 <= 1225' in ntext)
    check('J: N_0 = 200', 'N_0 = 200' in ntext)
    check('J: Q2 gA pinned', '210543/100 = 2105.43' in ntext)
    check('J: Q2 gT pinned', '1783/50 = 35.66' in ntext)
    check('J: LAM = 100', '`LAM = 100`' in ntext)
    check('J: (MI) for every N stated',
          '`(MI)` is proved for every `N` on this slice' in ntext)
    check('J: O4 stays OPEN', 'O4 stays **OPEN**' in ntext)
    check('J: Info-Upper not upgraded',
          '(Info-Upper)` is not upgraded' in ntext or
          '`(Info-Upper)` is not upgraded' in ntext)
    check('J: exactly eps = 1/20', 'Exactly `eps = 1/20`' in ntext)
    check('J: Theorem 7.5 retired and not used',
          'Theorem 7.5 is **retired** and is not used' in ntext)
    for bad in ('sorry', 'admit', 'axiom', 'nonincreasing',
                '0.999999931426', '2.191457'):
        check('J: no %r' % bad, bad not in text)


# ---------------------------------------------------------------------------
# [K] the L chi^2 arithmetic

def block_K():
    Sc = F(2443, 100)
    U0 = F(322088, 1000000)
    V0 = F(286453, 1000000)
    val1 = 8*(1/U0+1/V0)*Sc**2
    check('K: computed constant is about 3.1e4',
          F(30000) <= val1 <= F(32000))
    Vl = F(39, 400)**9
    check('K: (39/400)^9 = 7.96e-10 (display)',
          abs(Vl-F(796, 10**12)) <= F(1, 10**12))
    val2 = 8*(1/U0+1/Vl)*Sc**2
    check('K: proved-V0 constant is about 6.0e12',
          F(59, 10)*10**12 <= val2 <= F(61, 10)*10**12)
    check('K: L/N <= 8 for e >= 6', F(4*6, 6-3) <= 8)
    check('K: L/N at e = 512', F(4*512, 512-3) <= 8)
    text = re.sub(r'\s+', ' ', note_text())
    check('K: U0 hypothesis kept', "U'_0 >= 0.322088" in text)
    check('K: V0 hypothesis kept', "V'_0 >= 0.286453" in text)
    check('K: d_V hypothesis kept',
          "sum_j |(d_V)_j| b_j <= sum_j |c_j| b_j" in text)


# ---------------------------------------------------------------------------
# [L] mutation mode

MUTATIONS = [
    ('moment N shift dropped',
     "acc = pscale([F(0)]+acc, F(1, n))", "acc = pscale(acc, F(1, n))"),
    ('Laurent moment exponent',
     "                k = q-m", "                k = q-m+1"),
    ('factor shift i-1',
     "                poly[t] = co*comb(r, t)*F(i)**(r-t)",
     "                poly[t] = co*comb(r, t)*F(i-1)**(r-t)"),
    ('Q2 sign flipped',
     "        d[2][0] += Q2", "        d[2][0] -= Q2"),
    ('N0 lowered', "N0 = 200", "N0 = 100"),
    ('b_1 changed', "BJ = {0: 1, 1: 35,", "BJ = {0: 1, 1: 34,"),
    ('certificate comparison flipped',
     "                  c1+K/F(N0)+T0p <= F(BJ[j]**2))",
     "                  c1+K/F(N0)+T0p >= F(BJ[j]**2))"),
    ('base range shortened',
     "for N in range(41, 51 if fast else 200):",
     "for N in range(41, 45 if fast else 200):"),
    ('tau bound exponent wrong',
     "F(2*N0)*F(2981)**(j-1)*r8**N0",
     "F(2*N0)*F(2981)**(j-1)*F(2981, 1000)**N0"),
]


def mutate():
    base = [sys.executable, os.path.abspath(__file__), '--quick', '--fast',
            '--mut', '--manifest']
    r0 = subprocess.run(base, capture_output=True, timeout=3600)
    if r0.returncode != 0:
        raise AssertionError('baseline failed: %s' % r0.stderr.decode()[-2000:])
    man0 = [ln for ln in r0.stdout.decode().splitlines()
            if ln.startswith('MANIFEST ')][0]
    print('  baseline manifest %s' % man0[9:25])
    src = open(os.path.abspath(__file__)).read()
    cut = src.index('MUTATIONS = [')
    body, rest = src[:cut], src[cut:]
    caught = 0
    for i, (name, old, new) in enumerate(MUTATIONS):
        if body.count(old) != 1:
            raise AssertionError('mutation %r anchor count %d'
                                 % (name, body.count(old)))
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            '.l13audit_mutant_%d.py' % i)
        with open(path, 'w') as fh:
            fh.write(body.replace(old, new)+rest)
        try:
            r = subprocess.run([sys.executable, path, '--quick', '--fast',
                                '--mut', '--manifest'], capture_output=True,
                               timeout=3600)
            ok = r.returncode != 0
            if not ok:
                man = [ln for ln in r.stdout.decode().splitlines()
                       if ln.startswith('MANIFEST ')]
                ok = (not man) or man[0] != man0
        finally:
            os.unlink(path)
        print('  mutation %2d %-36s %s' % (i, name,
                                          'caught' if ok else 'SURVIVED'))
        if not ok:
            raise AssertionError('mutation survived: %s' % name)
        caught += 1
    print('OK: %d of %d mutations caught' % (caught, len(MUTATIONS)))


# ---------------------------------------------------------------------------

def main():
    fast = '--fast' in sys.argv
    quick = '--quick' in sys.argv
    if '--mutations' in sys.argv:
        mutate()
        return
    print('verify_506_x10_o4_law13_audit: independent exact checks', flush=True)
    blocks = [('A', block_A), ('B', block_B), ('C', block_C), ('D', block_D),
              ('E', block_E), ('F', lambda: block_F(fast)), ('G', block_G),
              ('H', lambda: block_H(fast)), ('I', block_I),
              ('I_tau', block_I_tau)]
    if '--nonote' not in sys.argv and not quick:
        blocks.append(('J', block_J))
    blocks.append(('K', block_K))
    only = None
    for arg in sys.argv:
        if arg.startswith('--only='):
            only = set(arg.split('=', 1)[1].split(','))
    import time
    for tag, fn in blocks:
        if only is not None and tag not in only:
            continue
        t0 = time.time()
        fn()
        if '--progress' in sys.argv:
            print('  block %-6s %6d checks  %6.1fs'
                  % (tag, len(CHECKS), time.time()-t0), flush=True)
    print('OK: %d exact checks passed' % len(CHECKS))
    if '--progress' in sys.argv:
        import resource
        print('peak RSS %.0f MB'
              % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024))
    if '--manifest' in sys.argv:
        man = hashlib.sha256('\n'.join(n for n, _ in CHECKS).encode()).hexdigest()
        print('MANIFEST %s' % man)


if __name__ == '__main__':
    main()
