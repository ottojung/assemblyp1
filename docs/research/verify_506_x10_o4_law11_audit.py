#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law11-506.md.

Written from the definitions of the note, sharing no code with
verify_506_x10_o4_law11.py.  Exact integer / Fraction arithmetic throughout.

Blocks: [A] the bulk laws and cumulants; [B] moment polynomials; [C] the
weighted identity of Lemma 11.1; [D] the chain facts of Lemma 11.2 and the
Riccati chain; [E] the majorant of Lemma 11.3; [F] the Bernstein certificate
of Lemma 11.5; [G] the Laurent certificate, N_max and the tail; [H] the base
range; [I] end-to-end at small N; [J] S_1 at sampled large N; [K] the
negative statement; [L] elementary bounds on e; [P] exact text pins of the
note; [M] mutation mode (--mutations).
"""

import math
import os
import re
import subprocess
import sys
from fractions import Fraction as Fr
from itertools import product

CHECKS = []
QUICK = False


def ck(tag, cond):
    CHECKS.append((tag, bool(cond)))
    if not cond:
        raise AssertionError('FAILED: %s' % tag)


# ---------------------------------------------------------------- series in t
# A series is a list of Fractions, coefficient of t^i at index i.


def s_mul(a, b, n):
    out = [Fr(0)] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if i + j >= n:
                break
            if bj:
                out[i + j] += ai * bj
    return out



def s_add(a, b, n):
    return [(a[i] if i < len(a) else Fr(0)) + (b[i] if i < len(b) else Fr(0))
            for i in range(n)]



def s_scale(a, c, n):
    return [x * c for x in a[:n]] + [Fr(0)] * max(0, n - len(a))



def s_log1p(u, n):
    """log(1+u) for u(0) = 0, to order n."""
    lg = [Fr(0)] * n
    pw = [Fr(1)] + [Fr(0)] * (n - 1)
    for m in range(1, n):
        pw = s_mul(pw, u, n)
        sgn = Fr(1, m) if m % 2 else Fr(-1, m)
        lg = s_add(lg, s_scale(pw, sgn, n), n)
    return lg



def s_exp0(u, n):
    """exp(u) for u(0) = 0."""
    e = [Fr(1)] + [Fr(0)] * (n - 1)
    pw = [Fr(1)] + [Fr(0)] * (n - 1)
    fact = 1
    for m in range(1, n):
        pw = s_mul(pw, u, n)
        fact *= m
        e = s_add(e, s_scale(pw, Fr(1, fact), n), n)
    return e


# ------------------------------------------------------- polynomials in N
# A polynomial in N is a list of Fractions, coefficient of N^d at index d.


def pn_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] += ai * bj
    return out



def pn_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fr(0)) + (b[i] if i < len(b) else Fr(0))
            for i in range(n)]



def pn_scale(a, c):
    return [x * c for x in a]



def pn_eval(a, N):
    s = Fr(0)
    for x in reversed(a):
        s = s * N + x
    return s



def pn_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


# ---------------------------------------------------------------- the laws
H = 60 ** 4
PINNED_LAWS = {'gA_4': (12949201, 10798, 1), 'gT_4': (12347649, 609102, 3249)}



def subst(x, y):
    return Fr(19, 20) if x == y else Fr(1, 60)



def bulk_law(truth):
    """One-read count law of the number of (T,C) edges inside a 4-window."""
    tally = [Fr(0), Fr(0), Fr(0)]
    for obs in product(range(4), repeat=4):
        wt = Fr(1)
        for i in range(4):
            wt *= subst(truth[i], obs[i])
        k = sum(1 for i in range(3) if obs[i] == 0 and obs[i + 1] == 1)
        tally[k] += wt
    return tuple(tally)


LAWS = {}



def build_laws():
    if LAWS:
        return
    # letters: T = 0, C = 1, G = 2, A = 3
    LAWS['gA_4'] = bulk_law((3, 3, 3, 3))
    LAWS['gT_4'] = bulk_law((0, 0, 0, 0))



def cumulants(p, rmax):
    """kappa_1..kappa_rmax of p on {0,1,2} from log(p_0+p_1 e^t+p_2 e^{2t})."""
    p0, p1, p2 = p
    n = rmax + 1
    fact = [1]
    for i in range(1, n):
        fact.append(fact[-1] * i)
    u = [Fr(0)] * n
    for r in range(n):
        u[r] = (p1 + p2 * Fr(2 ** r)) / (p0 * fact[r])
    # log p(e^t) = log p0 + log(1+u), u(0) = (p1+p2)/p0
    # log(1+u) with u(0) != 0: log(1+u0) + log(1 + (u-u0)/(1+u0))
    u0 = u[0]
    v = [Fr(0)] * n
    v[0] = Fr(0)
    for r in range(1, n):
        v[r] = u[r] / (1 + u0)
    lg = s_log1p(v, n)
    out = [Fr(0)] * (rmax + 1)
    for r in range(1, n):
        out[r] = lg[r] * fact[r]
    return out



def moment_polys(kap, rmax):
    """E[X^r] for X ~ p^N as polynomials in N, from the cumulant recursion."""
    m = [[Fr(1)]]
    for r in range(1, rmax + 1):
        acc = [Fr(0)]
        for i in range(1, r + 1):
            # N * kappa_i times m[r-i]
            term = pn_mul([Fr(0), kap[i]], m[r - i])
            term = pn_scale(term, Fr(math.comb(r - 1, i - 1)))
            acc = pn_add(acc, term)
        m.append(pn_trim(acc))
    return m



def coeffs(N, q):
    a = [1]
    for _ in range(N):
        b = [0] * (len(a) + 2)
        for i, v in enumerate(a):
            b[i] += v * q[0]
            b[i + 1] += v * q[1]
            b[i + 2] += v * q[2]
        a = b
    return a



def S1_exact(N, q):
    a = coeffs(N, q)
    return sum(Fr(a[k - 1] ** 2, a[k]) for k in range(1, 2 * N + 1)) / Fr(60 ** (4 * N))


# ---------------------------------------------------------------- block A


def block_A():
    build_laws()
    for name, q in LAWS.items():
        ck('A %s sums to 1' % name, sum(q) == 1)
        ck('A %s equals the pinned triple' % name,
           tuple(v * H for v in q) == PINNED_LAWS[name])
    kap = cumulants(LAWS['gA_4'], 24)
    ck('A gA kappa_1', kap[1] == Fr(1, 1200))
    ck('A gA kappa_2', kap[2] == Fr(10793, 12960000))
    ck('A gA kappa_3', kap[3] == Fr(1077901, 1296000000))
    ck('A gA kappa_4', kap[4] == Fr(23222289553, 27993600000000))
    ck('A gA 1/kappa_2', 1 / kap[2] == Fr(12960000, 10793))
    kt = cumulants(LAWS['gT_4'], 24)
    ck('A gT kappa_1', kt[1] == Fr(19, 400))
    ck('A gT kappa_2', kt[2] == Fr(65873, 1440000))
    # moment-cumulant recursion against direct exact moments at N = 1, 2, 3
    for name in LAWS:
        p = LAWS[name]
        k = cumulants(p, 8)
        m = moment_polys(k, 8)
        for N in ((1, 2) if QUICK else (1, 2, 3)):
            a = coeffs(N, tuple(v * H for v in p))
            tot = sum(a)
            for r in range(9):
                ck('A %s moment-cumulant r=%d N=%d' % (name, r, N),
                   pn_eval(m[r], N) == sum(Fr(v, tot) * Fr(x) ** r for x, v in enumerate(a)))


# ---------------------------------------------------------------- block B


def block_B():
    for name in LAWS:
        p = LAWS[name]
        q = tuple(v * H for v in p)
        kap = cumulants(p, 24)
        m = moment_polys(kap, 24)
        for N in ((1, 2) if QUICK else (1, 2, 3, 5)):
            a = coeffs(N, q)
            tot = sum(a)
            for r in range(25):
                ck('B %s E[X^%d] N=%d' % (name, r, N),
                   pn_eval(m[r], N) == sum(Fr(v, tot) * Fr(x) ** r for x, v in enumerate(a)))
        ck('B %s E[X^0] = 1' % name, m[0] == [Fr(1)])
        ck('B %s deg E[X^r] = r' % name, all(len(m[r]) == r + 1 for r in range(25)))


# ---------------------------------------------------------------- block C


def block_C():
    for name in LAWS:
        q = tuple(v * H for v in LAWS[name])
        for N in range(1, 5 if QUICK else 13):
            a = coeffs(N, q)
            M = 2 * N
            rho = [None] * (M + 1)
            for k in range(1, M + 1):
                rho[k] = Fr(a[k - 1], a[k])
            S1 = sum(Fr(a[k - 1] ** 2, a[k]) for k in range(1, M + 1)) / Fr(60 ** (4 * N))
            ck('C %s weighted identity N=%d' % (name, N),
               S1 == sum(Fr(a[k], 60 ** (4 * N)) * rho[k + 1] for k in range(0, M)))
            ck('C %s weighted increment form N=%d' % (name, N),
               S1 - 1 == -Fr(a[M], 60 ** (4 * N))
               + sum(Fr(a[k], 60 ** (4 * N)) * (rho[k + 1] - 1) for k in range(0, M)))


# ---------------------------------------------------------------- block D


def W_of(x, p):
    return p[2] * p[0] * x * (2 - x) / (p[1] ** 2 * (1 - x) ** 2)



def w_of(N, k, p):
    if k <= 1:
        return Fr(0)
    return p[2] * (2 * N - k + 2) * (k - 1) * p[0] / (p[1] ** 2 * (N - k + 1) * (N - k + 2))



def t2_of(N, k, p):
    return w_of(N, k, p) / (1 + w_of(N, k - 1, p))



def T_exact(N, p):
    """T^(N-1)_N by expanding the recurrence down to k = 1 (G_1 = 0)."""
    T = Fr(0)
    for k in range(2, N + 1):
        T = w_of(N, k, p) / (1 + T)
    return T


def block_D():
    C = Fr(1, 4)
    for name in LAWS:
        p = LAWS[name]
        # the exact Riccati chain G_k = w_k/(1+G_{k-1}) and the alternating
        # truncations of Lemma 10.3: with T[0][l] = 0 and
        # T[j][l] = w_l/(1+T[j-1][l-1]), T[j][k] alternates around G_k,
        # even j increasing, odd j decreasing, and T[k-1][k] = G_k
        for N in ((5, 10) if QUICK else (3, 4, 5, 8, 10, 20, 40)):
            q = tuple(v * H for v in p)
            aa = coeffs(N, q)
            G = {1: Fr(0)}
            ck('D %s G_1 = 0 N=%d' % (name, N),
               Fr(1) * p[0] / (p[1] * N) / Fr(aa[0], aa[1]) - 1 == 0)
            for k in range(2, N + 1):
                G[k] = Fr(k) * p[0] / (p[1] * (N - k + 1)) / Fr(aa[k - 1], aa[k]) - 1
                ck('D %s chain N=%d k=%d' % (name, N, k),
                   G[k] == w_of(N, k, p) / (1 + G[k - 1]))
            arr = {0: {l: Fr(0) for l in range(1, N + 1)}}
            for j in range(1, N):
                arr[j] = {1: Fr(0)}
                for l in range(2, N + 1):
                    arr[j][l] = w_of(N, l, p) / (1 + arr[j - 1][l - 1])
            for k in range(1, N + 1):
                for j in range(0, k):
                    ck('D %s alternating N=%d k=%d j=%d' % (name, N, k, j),
                       (arr[j][k] <= G[k]) if j % 2 == 0 else (arr[j][k] >= G[k]))
                    if j >= 2:
                        ck('D %s depth monotone N=%d k=%d j=%d' % (name, N, k, j),
                           (arr[j][k] >= arr[j - 2][k]) if j % 2 == 0
                           else (arr[j][k] <= arr[j - 2][k]))
                ck('D %s termination N=%d k=%d' % (name, N, k), arr[k - 1][k] == G[k])
                ck('D %s t2 = second even N=%d k=%d' % (name, N, k), t2_of(N, k, p) == arr[2][k])
        # (i) w_k increasing on 1 <= k <= N
        for N in ([2, 5] if QUICK else list(range(2, 21)) + [50, 200, 1000]):
            ws = [w_of(N, k, p) for k in range(1, N + 1)]
            ck('D %s w increasing N=%d' % (name, N),
               all(ws[i] < ws[i + 1] for i in range(len(ws) - 1)))
        # (ii) the ratio identity as an exact identity in N and k:
        # w_{k+1} * (N-k+1)(2N-k) == W(k/N) * ((N-k+1)(2N-k) - N)
        # with W(k/N) = p2 p0 k (2N-k) / (p1^2 (N-k)^2).
        a = p[2] * p[0]
        b = p[1] ** 2
        for N in range(2, 30):
            for k in range(0, N):
                lhs = w_of(N, k + 1, p) * (N - k + 1) * (2 * N - k)
                W = W_of(Fr(k, N), p)
                rhs = W * ((N - k + 1) * (2 * N - k) - N)
                ck('D %s ratio identity N=%d k=%d' % (name, N, k), lhs == rhs)
                if W != 0:
                    ck('D %s ratio display N=%d k=%d' % (name, N, k),
                       w_of(N, k + 1, p) / W == 1 - Fr(N, (N - k + 1) * (2 * N - k)))
                else:
                    ck('D %s ratio display N=%d k=%d (W=0)' % (name, N, k),
                       w_of(N, k + 1, p) == 0)
                if 0 <= Fr(k, N) <= C:
                    ck('D %s ratio lower bound N=%d k=%d' % (name, N, k),
                       w_of(N, k + 1, p) >= W * (1 - Fr(1, (1 - C) ** 2 * N)))
        # rho nondecreasing (the imported log-concavity fact) and
        # rho(M) = N p_1/p_2 (the imported Lemma Z0 fact) - used by the tail
        for N in ([3, 5] if QUICK else [3, 5, 10, 40]):
            q = tuple(v * H for v in p)
            aa = coeffs(N, q)
            rr = [Fr(aa[k - 1], aa[k]) for k in range(1, 2 * N + 1)]
            ck('D %s rho nondecreasing N=%d' % (name, N),
               all(rr[i] <= rr[i + 1] for i in range(len(rr) - 1)))
            ck('D %s rho(M) = N p1/p2 N=%d' % (name, N), rr[-1] == N * p[1] / p[2])
        # (iii) t_2 <= G at every k <= K0+1, from exact coefficients
        for N in list(range(3, 21)) + [50, 100, 200]:
            q = tuple(v * H for v in p)
            aa = coeffs(N, q)
            for k in range(1, N // 4 + 2):
                G = Fr(k) * p[0] / (p[1] * (N - k + 1)) / Fr(aa[k - 1], aa[k]) - 1
                ck('D %s t2<=G N=%d k=%d' % (name, N, k), t2_of(N, k, p) <= G)


# ------------------------------------------------------- polynomials in x
# A polynomial in x is a list of Fractions, coefficient of x^r at index r.


def px_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] += ai * bj
    return out



def px_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fr(0)) + (b[i] if i < len(b) else Fr(0))
            for i in range(n)]



def px_scale(a, c):
    return [x * c for x in a]



def px_eval(a, x):
    s = Fr(0)
    for v in reversed(a):
        s = s * x + v
    return s



def px_shift(a):
    """x * a."""
    return [Fr(0)] + list(a)


C = Fr(1, 4)



def majorant_polys(p):
    p0, p1, p2 = p
    aa = p2 * p0 / p1 ** 2
    geo = [Fr(1), Fr(1), Fr(1), Fr(1) / (1 - C)]
    Wc = [Fr(0)] + [aa * (r + 1) for r in range(1, 5)]
    rest = aa * (Fr(6) / (1 - C) + C / (1 - C) ** 2)
    Wu = Wc + [rest]
    A0 = px_add(px_add([Fr(1)], px_scale(Wc, Fr(-1))), px_scale(px_mul(Wu, Wu), Fr(2)))
    B1 = px_scale(Wu, Fr(4) / (1 - C) ** 2)
    A0B1 = px_mul(A0, B1)
    A1 = px_add(A0, px_shift(A0B1))
    Q0 = px_scale(px_mul(geo, px_shift(A0)), p0 / p1)
    Q1 = px_scale(px_mul(geo, A1), p0 / p1)
    Q2 = px_scale(px_mul(geo, A0B1), p0 / p1)
    return Q0, Q1, Q2, geo, Wc, Wu



def _A0_of(p):
    p0, p1, p2 = p
    aa = p2 * p0 / p1 ** 2
    Wc = [Fr(0)] + [aa * (r + 1) for r in range(1, 5)]
    rest = aa * (Fr(6) / (1 - C) + C / (1 - C) ** 2)
    Wu = Wc + [rest]
    return px_add(px_add([Fr(1)], px_scale(Wc, Fr(-1))), px_scale(px_mul(Wu, Wu), Fr(2)))


def _B1_of(p):
    p0, p1, p2 = p
    aa = p2 * p0 / p1 ** 2
    Wc = [Fr(0)] + [aa * (r + 1) for r in range(1, 5)]
    rest = aa * (Fr(6) / (1 - C) + C / (1 - C) ** 2)
    Wu = Wc + [rest]
    return px_scale(Wu, Fr(4) / (1 - C) ** 2)


def poly_at(x, N, Qs):
    tot = Fr(0)
    for q, Q in enumerate(Qs):
        tot += px_eval(Q, x) / N ** q
    return tot



def bernstein_coeffs(coef, a, b):
    """Bernstein coefficients on [a,b] of the polynomial sum coef[r] x^r."""
    n = len(coef) - 1
    # power basis in t after x = a + (b-a) t
    pow_t = [Fr(0)] * (n + 1)
    for r, c in enumerate(coef):
        if c == 0:
            continue
        for u in range(r + 1):
            pow_t[u] += c * Fr(math.comb(r, u)) * Fr(a) ** (r - u) * Fr(b - a) ** u
    bern = [Fr(0)] * (n + 1)
    for u in range(n + 1):
        if pow_t[u] == 0:
            continue
        for i in range(u, n + 1):
            bern[i] += pow_t[u] * Fr(math.comb(i, u), math.comb(n, u))
    return bern


# ---------------------------------------------------------------- block E


def block_E():
    for name in LAWS:
        p = LAWS[name]
        Q0, Q1, Q2, geo, Wc, Wu = majorant_polys(p)
        Qs = (Q0, Q1, Q2)
        # algebraic steps of the proof
        for x in [Fr(0), Fr(1, 100), C]:
            W = W_of(x, p)
            ck('E %s (1-W+2W^2)(1+2W) = 1+W+4W^3 x=%s' % (name, x),
               (1 - W + 2 * W * W) * (1 + 2 * W) == 1 + W + 4 * W ** 3)
            ck('E %s Geo(1-x)(1-c) = (1-c)+x^3(c-x) x=%s' % (name, x),
               (1 - x) * px_eval(geo, x) * (1 - C) == (1 - C) + x ** 3 * (C - x))
            ck('E %s Wc <= W x=%s' % (name, x), px_eval(Wc, x) <= W)
            ck('E %s W <= Wu x=%s' % (name, x), W <= px_eval(Wu, x))
        # the exact assembly identity
        # Poly(x) = (p0/p1) Geo(x) (x+1/N) (A0(x) + A0(x) B1(x)/N)
        # (the two factors (1+4Wy) <= (1+B1/N) and (1+W)/(1+2W) <= A0 are
        # bounded separately, so the second factor is A0 B1, not B1)
        for N in [200, 201]:
            x = Fr(1, 7)
            ck('E %s assembly N=%d' % (name, N),
               poly_at(x, N, Qs) == (p[0] / p[1]) * px_eval(geo, x)
               * (x + Fr(1, N)) * (px_eval(_A0_of(p), x)
                                  + px_eval(_A0_of(p), x) * px_eval(_B1_of(p), x) / N))
        # the W_u tail inequality, as the exact polynomial identity
        # (6-5c)(1-x)^2 - (6-5x)(1-c)^2 = (c-x)(7 - 6(x+c) + 5xc) >= 0 on [0,c]
        for i in range(0, 65):
            x = C * Fr(i, 64)
            ck('E %s Wu tail identity x=%d' % (name, i),
               (6 - 5 * C) * (1 - x) ** 2 - (6 - 5 * x) * (1 - C) ** 2
               == (C - x) * (7 - 6 * (x + C) + 5 * x * C))
            ck('E %s Wu tail sign x=%d' % (name, i),
               (C - x) * (7 - 6 * (x + C) + 5 * x * C) >= 0)
        # the 1/(1-z) <= 1+2z step needs 2 W y <= 1/2 + W at N = 200
        Wc_ = px_eval(Wu, C)
        y = Fr(1, (1 - C) ** 2 * 200)
        ck('E %s z <= 1/2 at N=200' % name, 2 * Wc_ * y <= Fr(1, 2) * (1 + 2 * Wc_))
        # the pointwise majorant, every k <= K0
        for N in ([200] if QUICK else [200, 201, 250, 400, 1000]):
            q = tuple(v * H for v in p)
            a = coeffs(N, q)
            K0 = N // 4
            for k in range(0, K0 + 1):
                x = Fr(k, N)
                rho = Fr(a[k], a[k + 1])
                f = (k + 1) * p[0] / (p[1] * (N - k)) / (1 + t2_of(N, k + 1, p))
                ck('E1 %s rho<=f N=%d k=%d' % (name, N, k), rho <= f)
                ck('E2 %s f<=Poly N=%d k=%d' % (name, N, k), f <= poly_at(x, N, Qs))
                # the comparison steps of the proof at this k
                W = W_of(x, p)
                u = W * (1 - y)
                ck('E3 %s 1/(1+t2) <= (1+u)/(1+2u) N=%d k=%d' % (name, N, k),
                   Fr(1) / (1 + t2_of(N, k + 1, p)) <= (1 + u) / (1 + 2 * u))
                ck('E4 %s (1+u)/(1+2u) <= ((1+W)/(1+2W))(1+4Wy) N=%d k=%d' % (name, N, k),
                   (1 + u) / (1 + 2 * u)
                   <= ((1 + W) / (1 + 2 * W)) * (1 + 4 * W * y))
                ck('E5 %s 2Wy/(1+2W) <= 1/2 N=%d k=%d' % (name, N, k),
                   2 * W * y <= Fr(1, 2) * (1 + 2 * W))


# ---------------------------------------------------------------- block F


def block_F():
    for name in LAWS:
        p = LAWS[name]
        Q0, Q1, Q2, _, _, _ = majorant_polys(p)
        for tag, Q in [('Q0', Q0), ('Q1', Q1), ('Q2', Q2)]:
            B = bernstein_coeffs(Q, Fr(0), Fr(2))
            ck('F %s %s Bernstein >= 0' % (name, tag), all(b >= 0 for b in B))
            # the Bernstein form is exactly Q: convert back (t = x/2)
            n = len(Q) - 1
            back_t = [Fr(0)] * (n + 1)
            for i in range(n + 1):
                for j in range(n - i + 1):
                    back_t[i + j] += (B[i] * Fr(math.comb(n, i))
                                      * Fr(math.comb(n - i, j)) * Fr((-1) ** j))
            back = [back_t[u] / Fr(2) ** u for u in range(n + 1)]
            ck('F %s %s Bernstein reproduces Q' % (name, tag), back == Q)
        # a strictly positive coefficient exists (the certificate is not the zero polynomial)
        ck('F %s Q0 not zero' % name, any(v != 0 for v in Q0))


# ---------------------------------------------------------------- block G


def parse_decimal(tok):
    """Exact Fraction of a decimal literal (no exponent)."""
    tok = tok.rstrip('.')
    if '.' in tok:
        ip, fp = tok.split('.')
        return Fr(int(ip + fp), 10 ** len(fp))
    return Fr(int(tok))



def within_ulp(value, dec):
    """The displayed decimal is within one unit of its last digit."""
    ulp = Fr(1, 10 ** (len(dec.split('.')[1]) if '.' in dec else 0))
    return abs(value - parse_decimal(dec)) <= ulp



def laurent_of(Qs, moments):
    res = {}
    for q, Q in enumerate(Qs):
        for r, qr in enumerate(Q):
            if qr == 0:
                continue
            for d, md in enumerate(moments[r]):
                if md == 0:
                    continue
                e = d - r - q
                res[e] = res.get(e, Fr(0)) + qr * md
    res[0] = res.get(0, Fr(0)) - 1
    return {e: v for e, v in res.items() if v != 0}



def lau_eval(lau, N):
    return sum(v * Fr(N) ** e for e, v in lau.items())



def lau_int(lau):
    """Integer form of a Laurent polynomial: (nums, D, shift) with
    lau(N) = sum_e nums[e] N^(e+shift) / (D N^shift)."""
    D = 1
    for v in lau.values():
        D = D * v.denominator // math.gcd(D, v.denominator)
    nums = {e: v.numerator * (D // v.denominator) for e, v in lau.items()}
    shift = max(0, -min(nums))
    return nums, D, shift



def lau_int_eval(form, N):
    nums, D, shift = form
    return sum(v * N ** (e + shift) for e, v in nums.items()), D * N ** shift


S_TILT = {'gA_4': 2, 'gT_4': 1}
E_UP = {1: Fr(272, 100), 2: Fr(739, 100), 4: Fr(546, 10)}
EMQ = Fr(1000, 1284)



def tail_bound(N, p, s):
    Es = E_UP[s]
    Es2 = E_UP[2 * s]
    phi = p[0] + p[1] * Es + p[2] * Es2
    rho0 = phi * EMQ ** s
    return (N * p[1] / p[2]) * Es * rho0 ** N, rho0



def block_G():
    N0 = 200
    target = Fr(1225)
    for name in LAWS:
        p = LAWS[name]
        Q0, Q1, Q2, _, _, _ = majorant_polys(p)
        Qs = (Q0, Q1, Q2)
        kap = cumulants(p, 24)
        m = moment_polys(kap, 24)
        lau = laurent_of(Qs, m)
        mu = p[1] + 2 * p[2]
        c0 = lau.get(0, Fr(0))
        c1 = lau.get(-1, Fr(0))
        c2 = lau.get(-2, Fr(0))
        # c_0 is exactly Q_0(mu) - 1
        ck('G %s c0 = Q0(mu)-1' % name, c0 == px_eval(Q0, mu) - 1)
        ck('G %s c0 > 0' % name, c0 > 0)
        ck('G %s c1 > 0' % name, c1 > 0)
        # E[Poly]-1 has no positive powers of N
        ck('G %s exponents <= 0' % name, all(e <= 0 for e in lau))
        ck('G %s has an N^0 term' % name, lau.get(0, Fr(0)) != 0)
        K = sum(max(v, Fr(0)) / N0 ** (-e - 2) for e, v in lau.items() if e <= -2)
        tb0, rho0 = tail_bound(N0, p, S_TILT[name])
        T0 = N0 * tb0
        ck('G %s rho0 < 1' % name, rho0 < 1)
        ck('G %s tail ratio < 1' % name, Fr(201, 200) ** 2 * rho0 < 1)
        quot = (target - c1 - K / N0 - T0) / c0
        NMAX = quot.numerator // quot.denominator
        ck('G %s N_max = %d' % (name, NMAX), NMAX == (107994201411 if name == 'gA_4' else 33670873))
        ck('G %s monotone certificate at N_max' % name,
           c0 * NMAX + c1 + K / N0 + T0 <= target)
        ck('G %s monotone certificate fails at N_max+1' % name,
           c0 * (NMAX + 1) + c1 + K / N0 + T0 > target)
        # slack at N_max, to see whether the +1 e^s slack of the theorem's
        # displayed tail could move N_max
        slack = target - (c0 * NMAX + c1 + K / N0 + T0)
        ck('G %s slack exceeds one unit of e^s tail' % name,
           slack > E_UP[S_TILT[name]] * rho0 ** N0)
        # the exact N-scaled Laurent plus the monotone tail bound at every
        # N in [200, 4000] and at N_max: N*lau(N) + T0 <= 1225 (T(N) <= T0)
        form = lau_int(lau)
        for N in range(N0, 401 if QUICK else 4001):
            num, den = lau_int_eval(form, N)
            ck('G %s exact N*lau+T0 N=%d' % (name, N),
               N * num + T0 * den <= target * den)
        num, den = lau_int_eval(form, NMAX)
        ck('G %s exact N*lau+T0 at N_max' % name,
           NMAX * num + T0 * den <= target * den)
        # the exact tail is dominated by the rational tail bound, sampled;
        # exact_tail = sum_k a_k^2 / (a_{k+1} 60^{4N}) is compared by exact
        # integer interval arithmetic (floor divisions plus a scaled remainder)
        for N in [200, 201, 300, 500]:
            q = tuple(v * H for v in p)
            a = coeffs(N, q)
            K0 = N // 4
            # exact tail numerator: sum_{k>K0} a_k^2/a_{k+1}
            fl, rem = 0, 0
            for k in range(K0 + 1, 2 * N):
                fl += a[k] * a[k] // a[k + 1]
                rem += a[k] * a[k] % a[k + 1]
            # (a) exact tail <= (N p1/p2) P(X>K0): cross-multiplied by p2
            Pnum = sum(a[k] for k in range(K0 + 1, 2 * N + 1))
            ck('G %s exact tail <= (Np1/p2) P N=%d' % (name, N),
               (fl + rem) * p[2] <= N * p[1] * Pnum)
            # (b) P(X>K0) <= rho0^N, cross-multiplied exactly
            _, rho0 = tail_bound(N, p, S_TILT[name])
            pr, qr = rho0.numerator, rho0.denominator
            ck('G %s P <= rho0^N N=%d' % (name, N),
               Pnum * qr ** N <= pr ** N * 60 ** (4 * N))
        # displayed values
        if name == 'gA_4':
            ck('G gA c0 window', within_ulp(c0, '0.000000000224076272'))
            ck('G gA c1 window', within_ulp(c1, '1200.779550501967916764'))
            ck('G gA c2 window', within_ulp(c2, '4.258652'))
        else:
            ck('G gT c0 window', within_ulp(c0, '0.000035729242297846'))
            ck('G gT c1 window', within_ulp(c1, '21.940495472751398661'))
        print('  [G] %s: N_max = %d, c0 = %.20e, c1 = %.15f, K = %.10f'
              % (name, NMAX, float(c0), float(c1), float(K)))


# ---------------------------------------------------------------- block H


def block_H():
    target = Fr(1225)
    sups = {}
    for name in LAWS:
        p = LAWS[name]
        q = tuple(v * H for v in p)
        table = {}
        for N in range(3, 11 if QUICK else 41):
            table[N] = S1_exact(N, q)
            ck('H %s exact N=%d' % (name, N), table[N] <= 1 + target / N)
        sup = max(N * (table[N] - 1) for N in table)
        sups[name] = sup
        scale = 10 ** 60
        for N in range(41, 61 if QUICK else 200):
            a = coeffs(N, q)
            M = 2 * N
            s = sum((a[k - 1] * a[k - 1] * scale) // a[k] for k in range(1, M + 1))
            upper = Fr(s + (M + 1), scale * 60 ** (4 * N))
            ck('H %s certified N=%d' % (name, N), upper <= 1 + target / N)
            if N <= 45:
                exact = table.get(N, S1_exact(N, q))
                ck('H %s fixed point >= exact N=%d' % (name, N), upper >= exact)
                ck('H %s fixed point tight N=%d' % (name, N),
                   upper - exact <= Fr(2 * M + 1, scale * 60 ** (4 * N)))
    ck('H gA sup window', within_ulp(sups['gA_4'], '1201.323686'))
    ck('H gT sup window', within_ulp(sups['gT_4'], '22.462879'))
    sup = sups['gA_4']
    ck('H b_1 = 35', sup <= 35 ** 2 and sup > 34 ** 2)


# ---------------------------------------------------------------- block I


def block_I():
    for name in LAWS:
        p = LAWS[name]
        q = tuple(v * H for v in p)
        Qs = majorant_polys(p)[:3]
        m = moment_polys(cumulants(p, 24), 24)
        for N in [3, 4, 5, 6, 8, 10, 12, 16, 20]:
            a = coeffs(N, q)
            M = 2 * N
            S1 = sum(Fr(a[k - 1] ** 2, a[k]) for k in range(1, M + 1)) / Fr(60 ** (4 * N))
            Eb = sum(Qs[qq][r] * pn_eval(m[r], N) / Fr(N) ** (r + qq)
                     for qq in range(3) for r in range(len(Qs[qq])))
            tb, _ = tail_bound(N, p, S_TILT[name])
            ck('I %s S1-1 <= E-1+tail N=%d' % (name, N), S1 - 1 <= Eb - 1 + tb)


# ---------------------------------------------------------------- block J


def S1_upper(N, q, prec=60):
    """Rigorous upper bound for S_1(N) by exact fixed point integers."""
    a = coeffs(N, q)
    M = 2 * N
    scale = 10 ** prec
    s = sum((a[k - 1] * a[k - 1] * scale) // a[k] for k in range(1, M + 1))
    return Fr(s + M, scale * 60 ** (4 * N))



def block_J(long=False):
    target = Fr(1225)
    points = ([200] if QUICK else [200, 201, 250, 400, 1000] + ([2000, 4000] if long else []))
    for name in LAWS:
        q = tuple(v * H for v in LAWS[name])
        for N in points:
            up = S1_upper(N, q)
            ck('J %s S1 <= 1+1225/N N=%d' % (name, N), up <= 1 + target / N)
            print('  [J] %s N=%d N(S1-1) <= %.9f' % (name, N, float(N * (up - 1))))


# ---------------------------------------------------------------- block K


def block_K():
    for name in LAWS:
        p = LAWS[name]
        mu = p[1] + 2 * p[2]
        Q0, Q1, Q2, geo, Wc, Wu = majorant_polys(p)
        rhoB = mu * p[0] / (p[1] * (1 - mu))
        W = W_of(mu, p)
        ck('K %s W(mu) = rhoB(rhoB-1)' % name, W == rhoB * (rhoB - 1))
        ck('K %s G_inf = rhoB-1 is the fixed point' % name,
           (rhoB - 1) * (1 + (rhoB - 1)) == W)
        ck('K %s f_inf(mu) = 1' % name, rhoB / (1 + (rhoB - 1)) == 1)
        ck('K %s Geo slack strict at mu' % name, (1 - mu) * px_eval(geo, mu) > 1)
        ck('K %s W_u slack strict at mu' % name, px_eval(Wu, mu) > W)
        ck('K %s 4W^3 > 0' % name, 4 * W ** 3 > 0)
        ck('K %s Q0(mu) > 1' % name, px_eval(Q0, mu) > 1)
        t2_inf = W / (1 + W)
        ck('K %s t2_inf < G_inf' % name, t2_inf * (1 + t2_inf) < W)
        # Q_0 >= f_inf on [0,c] sampled exactly: with G(1+G) = W,
        # rhoB <= Q0 (1+G) iff (2 rhoB/Q0 - 1)^2 <= 1+4W when 2 rhoB/Q0 > 1
        for i in range(1, 33):
            x = C * Fr(i, 32)
            Wx = W_of(x, p)
            rhoBx = x * p[0] / (p[1] * (1 - x))
            t = 2 * rhoBx / px_eval(Q0, x) - 1
            ck('K %s Q0 >= f_inf x=%d' % (name, i),
               t <= 0 or t * t <= 1 + 4 * Wx)


# ---------------------------------------------------------------- block H


def block_L():
    # e < sum_{n<=20} 1/n! + 1/(21! (1-1/22))
    partial = sum(Fr(1, math.factorial(n)) for n in range(21))
    rem = Fr(1, math.factorial(21)) / (1 - Fr(1, 22))
    e_up = partial + rem
    ck('L e upper is 2.7182818...', Fr(27182818, 10 ** 7) < e_up < Fr(2718281829, 10 ** 9))
    ck('L e^1 <= 2.72', e_up <= Fr(272, 100))
    ck('L e^2 <= 7.39', e_up ** 2 <= Fr(739, 100))
    ck('L e^4 <= 54.6', e_up ** 4 <= Fr(546, 10))
    # e^{1/4} >= sum_{n<=4} (1/4)^n/n! >= 321/250, so e^{-1/4} <= 250/321
    part4 = sum(Fr(1, 4 ** n * math.factorial(n)) for n in range(5))
    ck('L e^{1/4} partial', part4 >= Fr(321, 250))
    ck('L e^{-1/4} <= 1000/1284', Fr(250, 321) == Fr(1000, 1284))


# ---------------------------------------------------------------- block P

NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'x10-o4-law11-506.md')



def note_text():
    with open(NOTE) as fh:
        return fh.read()



def parse_frac(tok):
    if '/' in tok:
        a, b = tok.split('/')
        return Fr(int(a), int(b))
    return parse_decimal(tok)



def pinned(text, pattern, value, tol=None, group=1):
    """Anchored regex; the captured token must parse exactly to value."""
    m = re.search(pattern, text)
    ck('P pin present %s' % pattern, m is not None)
    tok = m.group(group)
    got = parse_frac(tok)
    if tol is None:
        ulp = Fr(1, 10 ** (len(tok.split('.')[1]) if '.' in tok else 0))
        ck('P pin value %s' % pattern, abs(got - value) <= ulp)
    else:
        ck('P pin value %s' % pattern, abs(got - value) <= tol)
    return got



def absent(text, literal):
    ck('P absent %r' % literal, literal not in text)



def block_P():
    text = note_text()
    for name in LAWS:
        p = LAWS[name]
        tag = 'gA' if name == 'gA_4' else 'gT'
        Q0, Q1, Q2, _, _, _ = majorant_polys(p)
        kap = cumulants(p, 24)
        m = moment_polys(kap, 24)
        lau = laurent_of((Q0, Q1, Q2), m)
        c0, c1 = lau[0], lau[-1]
        K = sum(max(v, Fr(0)) / 200 ** (-e - 2) for e, v in lau.items() if e <= -2)
        tb0, _ = tail_bound(200, p, S_TILT[name])
        T0 = 200 * tb0
        pinned(text, r'c_0\(%s\) = ([0-9.]+)' % tag, c0)
        pinned(text, r'c_1\(%s\) = ([0-9.]+)' % tag, c1)
        pinned(text, r'K\(%s\) = ([0-9.]+)' % tag, K)
        pinned(text, r'certificate\(%s\) = ([0-9.]+)' % tag,
               c0 + c1 / 200 + K / 200 ** 2 + T0)
    # base-range suprema
    for tag, name in [('gA', 'gA_4'), ('gT', 'gT_4')]:
        q = tuple(v * H for v in LAWS[name])
        table = {N: S1_exact(N, q) for N in range(3, 41)}
        sup = max(N * (table[N] - 1) for N in table)
        ck('P %s sup at N=3' % tag, max(table, key=lambda N: N * (table[N] - 1)) == 3)
        pinned(text, r'sup\(%s\) = ([0-9.]+)' % tag, sup)
    # displayed constants
    pinned(text, r'`kappa_1 = ([0-9/]+)`, `kappa_2', Fr(1, 1200))
    pinned(text, r'`kappa_2 = ([0-9/]+)` \(computed exact', Fr(10793, 12960000))
    pinned(text, r'for `gT_4`, `kappa_1 = ([0-9/]+)', Fr(19, 400))
    pinned(text, r'for `gT_4`, `kappa_1 = [0-9/]+`, `kappa_2 = ([0-9/]+)`', Fr(65873, 1440000))
    pinned(text, r'`1/kappa_2 = ([0-9.]+)\.\.\.`', Fr(12960000, 10793))
    ck('P b_1 pin', re.search(r'\bb_1 = 35\b', text) is not None)
    ck('P N_max gA pin', re.search(r'107994201411', text) is not None)
    ck('P N_max gT pin', re.search(r'33670873', text) is not None)
    ck('P Theorem 11.7 range gA',
       re.search(r'every\s+`200 <= N <= 107994201411`', text) is not None)
    ck('P Theorem 11.7 range gT',
       re.search(r'every\s+`200 <= N <= 33670873`', text) is not None)
    # scope pins
    ck('P O4 stays OPEN', re.search(r'O4 stays\s+\*\*OPEN\*\*', text) is not None)
    ck('P Info-Upper conjecture', '(Info-Upper)` stays a **conjecture**' in text)
    ck('P no milestone completion', 'no milestone completion' in text)
    ck('P no general lower bound', 'no general lower bound' in text)
    ck('P Theorem 7.5 retired', 'Theorem 7.5 is **retired**' in text)
    ck('P epsilon 1/20', 'Exactly `eps = 1/20`' in text)
    ck('P no sorry', re.search(r'\b(sorry|admit)\b', text) is None)
    ck('P no axiom', re.search(r'\baxiom\b', text) is None)
    # no removed claim reintroduced
    absent(text, '0.999999931426')
    absent(text, '2.191457')
    absent(text, '2.19146')
    absent(text, '1/Var')
    absent(text, 'nonincreasing')
    absent(text, '--long j')
    # the note does not claim (D1) for all N
    ck('P no all-N (D1) claim',
       'for all `N >= 3`' not in text.replace('the target is', '')
       or 'is **open**' in text)


# ---------------------------------------------------------------- mutations

MUTANTS = [
    ('target weakened', '    N0 = 200\n    target = Fr(1225)', '    N0 = 200\n    target = Fr(1230)'),
    ('certificate comparison flipped', 'c0 * NMAX + c1 + K / N0 + T0 <= target',
     'c0 * NMAX + c1 + K / N0 + T0 >= target'),
    ('c changed', '\nC = Fr(1, 4)\n', '\nC = Fr(1, 8)\n'),
    ('B_1 factor halved', 'B1 = px_scale(Wu, Fr(4) / (1 - C) ** 2)',
     'B1 = px_scale(Wu, Fr(2) / (1 - C) ** 2)'),
    ('W_c sign flipped', 'A0 = px_add(px_add([Fr(1)], px_scale(Wc, Fr(-1)))',
     'A0 = px_add(px_add([Fr(1)], px_scale(Wc, Fr(1)))'),
    ('geometric coefficient', 'geo = [Fr(1), Fr(1), Fr(1), Fr(1) / (1 - C)]',
     'geo = [Fr(1), Fr(1), Fr(1), C ** 3 / (1 - C)]'),
    ('kappa_3 pin', 'kap[3] == Fr(1077901, 1296000000)', 'kap[3] == Fr(1077901, 1296000001)'),
    ('weighted identity broken', 'Fr(a[k], 60 ** (4 * N)) * rho[k + 1]',
     'Fr(a[k], 60 ** (4 * N)) * rho[k]'),
    ('base range shortened', 'for N in range(41, 61 if QUICK else 200):',
     'for N in range(41, 50):'),
    ('moment order lowered', 'm = moment_polys(kap, 24)\n        lau = laurent_of(Qs, m)',
     'm = moment_polys(kap, 12)\n        lau = laurent_of(Qs, m)'),
    ('K_0 enlarged', '            K0 = N // 4\n            for k in range(0, K0 + 1):',
     '            K0 = N // 2\n            for k in range(0, K0 + 1):'),
    ('exact ratio identity weakened',
     "ck('D %s ratio identity N=%d k=%d' % (name, N, k), lhs == rhs)",
     "ck('D %s ratio identity N=%d k=%d' % (name, N, k), lhs == rhs + 1)"),
]


def mutate():
    me = os.path.abspath(__file__)
    src = open(me).read()
    cut = src.index('MUTANTS = [')
    body, rest = src[:cut], src[cut:]
    base = subprocess.run([sys.executable, me, '--quick', '--manifest', '--blocks=A,C,D,E,F,G,H'],
                          capture_output=True, timeout=600)
    if base.returncode != 0:
        raise AssertionError('baseline failed')
    base_man = [ln for ln in base.stdout.decode().splitlines() if ln.startswith('MANIFEST')][0]
    caught = 0
    for i, (label, old, new) in enumerate(MUTANTS):
        ck('M anchor unique %d' % i, body.count(old) == 1)
        path = os.path.join(os.path.dirname(me), '.audit_mutant_%d.py' % i)
        with open(path, 'w') as fh:
            fh.write(body.replace(old, new) + rest)
        try:
            r = subprocess.run([sys.executable, path, '--quick', '--manifest',
                                '--blocks=A,C,D,E,F,G,H'], capture_output=True, timeout=600)
            ok = r.returncode != 0
            if not ok:
                man = [ln for ln in r.stdout.decode().splitlines() if ln.startswith('MANIFEST')]
                ok = (not man) or man[0] != base_man
        finally:
            os.unlink(path)
        print('  mutation %2d %-32s %s' % (i, label, 'caught' if ok else 'SURVIVED'))
        ck('M caught %s' % label, ok)
        caught += 1
    print('OK: %d of %d mutations caught' % (caught, len(MUTANTS)))


# ---------------------------------------------------------------- main

BLOCKS = [('A', lambda: block_A()), ('B', lambda: block_B()),
          ('C', lambda: block_C()), ('D', lambda: block_D()),
          ('E', lambda: block_E()), ('F', lambda: block_F()),
          ('G', lambda: block_G()), ('H', lambda: block_H()),
          ('I', lambda: block_I()),
          ('J', lambda: block_J('--long' in sys.argv)), ('K', lambda: block_K()),
          ('L', lambda: block_L()),
          ('P', lambda: block_P())]


def main():
    global QUICK
    QUICK = '--quick' in sys.argv
    print('verify_506_x10_o4_law11_audit: independent exact checks')
    build_laws()
    if '--mutations' in sys.argv:
        mutate()
        return
    only = None
    for arg in sys.argv[1:]:
        if arg.startswith('--blocks='):
            only = set(arg.split('=', 1)[1].split(','))
    for tag, fn in BLOCKS:
        if only is None or tag in only:
            fn()
    print('OK: %d exact checks passed' % len(CHECKS))
    if '--manifest' in sys.argv:
        import hashlib
        print('MANIFEST %s' % hashlib.sha256(
            '\n'.join(t for t, _ in CHECKS).encode()).hexdigest())


if __name__ == '__main__':
    main()
