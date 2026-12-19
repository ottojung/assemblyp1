#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law12-506.md.

Written from the definitions for the audit R-O4L12-1.. ; it shares no code
with verify_506_x10_o4_law12.py.  Standard library only; exact integers and
fractions.Fraction throughout.

What is checked (each check is a real exact computation):

  [A] the two m = 4 chain laws from the substitution model (all 4^4 noisy
      words, matching weight 57 = 19*3, others 1, denominator 60^4), their
      cumulants from the log-mgf series, and the moment polynomials against
      exact powers;
  [B] Lemma 12.1 (weighted identity for R_j), both displayed forms, exactly
      for j = 0..9 and small N;
  [C] the majorant data: w_k increasing, the ratio identity, the alternating
      continued-fraction truncations t_2 <= G, the geometric majorant, the
      W_c <= W <= W_u coefficient identity, and the exact Bernstein
      nonnegativity of Q_0, Q_1, Q_2 on [0,2];
  [D] the shifted one-factor majorant (Lemma 12.2) at every k <= K_0;
  [E] the product majorant (Lemma 12.3) at every k <= K0j for every
      j = 2..9 (the full range, not only the j = 9 one);
  [F] the two-piece tail (Lemma 12.4) dominating the exact tail;
  [G] the monotone tail: the displayed claim is refuted exactly at
      (gT_4, j = 2, N = 203), and the corrected factor e^{3/2} bound;
  [H] the b_j: ceil(sqrt(sup_{3<=N<=200} N(S_j-1))) and the exact (MI)
      pair table at small N;
  [I] the Laurent coefficients of E[Poly_j], the closed forms for c_0 and
      c_1, K <= K_ub for every j, the exact N_max(j) table, the certificate
      holding at N_max(j) and failing at N_max(j)+1 (also with the
      corrected tail factor), and the displayed c_0 / K_ub values;
  [J] the base range 3 <= N <= 199 with the exact tau (the companion
      verifier's tau bound is refuted exactly at (gA_4, j = 9, N = 41));
  [K] exact text pins of the note.

Flags: --fast (smaller samples), --long (more sampled N in [E]).
"""

import math
import os
import re
import sys
from fractions import Fraction as F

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
# dense polynomial helpers (coefficient lists, low degree, exact)

def pm(A, B):
    out = [F(0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                if b:
                    out[i + j] += a * b
    return out


def pa(A, B):
    n = max(len(A), len(B))
    out = [F(0)] * n
    for i in range(n):
        out[i] = (A[i] if i < len(A) else F(0)) + (B[i] if i < len(B) else F(0))
    return out


def ps(A, c):
    return [c * a for a in A]


def pe(A, x):
    s = F(0)
    for a in reversed(A):
        s = s * x + a
    return s


def pd(A):
    return [F(r) * A[r] for r in range(1, len(A))]


def pdd(A):
    return [F(r * (r - 1)) * A[r] for r in range(2, len(A))]


def pshift(A, h):
    """coefficients of A(x + h)."""
    out = [F(0)] * len(A)
    for r, ar in enumerate(A):
        if not ar:
            continue
        for u in range(r + 1):
            out[u] += ar * math.comb(r, u) * h ** (r - u)
    return out


def bernstein_power(coef, a, b):
    """Bernstein coefficients on [a, b] of the power-basis polynomial."""
    n = len(coef) - 1
    # x = a + (b-a) t
    c = [F(0)] * (n + 1)
    for r, ar in enumerate(coef):
        if not ar:
            continue
        for u in range(r + 1):
            c[u] += ar * math.comb(r, u) * F(a) ** (r - u) * F(b - a) ** u
    out = [F(0)] * (n + 1)
    for i in range(n + 1):
        s = F(0)
        for r in range(i + 1):
            s += c[r] * F(math.comb(i, r), math.comb(n, r))
        out[i] = s
    return out


# ---------------------------------------------------------------------------
# the m = 4 chain laws, from the substitution model

ALPHA = 'ACGT'


def chain_law(truth):
    """Exact law of X = #{(T,C) adjacent pairs} on the noisy window."""
    out = [0] * 10
    for code in range(256):
        word = [ALPHA[(code >> (2 * i)) & 3] for i in range(4)]
        weight = 1
        for b, y in zip(truth, word):
            weight *= 57 if y == b else 1
        x = sum(1 for i in range(3) if word[i] == 'T' and word[i + 1] == 'C')
        out[x] += weight
    return out[:max(i for i, v in enumerate(out) if v) + 1]


LAW = {'gA': chain_law('AAAA'), 'gT': chain_law('TTTT')}
DEN = 60 ** 4


def law_frac(name):
    return [F(v, DEN) for v in LAW[name]]


# ---------------------------------------------------------------------------
# cumulants from the log-mgf series (exact power series in t)

def exp_series(phi, R):
    """phi(t) = sum_r phi[r] t^r/r! given as ordinary coefficients -> series."""
    pass


def mgf_series(p, R):
    """coefficients of p_0 + p_1 e^t + p_2 e^{2t} up to t^R (ordinary)."""
    out = [F(0)] * (R + 1)
    for r in range(R + 1):
        out[r] = (p[1] + p[2] * F(2) ** r) / F(math.factorial(r))
    out[0] += p[0]
    return out


def log_series(phi, R):
    """log of a series with positive constant term, by L' = phi'/phi."""
    d = [F(r) * phi[r] for r in range(1, len(phi))]
    # series division d / phi
    q = [F(0)] * (R + 1)
    for n in range(R + 1):
        s = d[n] if n < len(d) else F(0)
        for i in range(1, n + 1):
            s -= phi[i] * q[n - i]
        q[n] = s / phi[0]
    # integrate; log phi(0) = 0 since phi[0] = 1
    out = [F(0)] * (R + 1)
    for r in range(1, R + 1):
        out[r] = q[r - 1] / F(r)
    return out


def cumulants(name, R):
    p = law_frac(name)
    lg = log_series(mgf_series(p, R), R)
    return [F(0)] + [lg[r] * math.factorial(r) for r in range(1, R + 1)]


def moment_polys(kap, R):
    """E[X^r] as a polynomial in N: r m_r = N sum_i C(r-1,i-1) kap_i m_{r-i}."""
    E = [[F(1)]]
    for r in range(1, R + 1):
        poly = [F(0)] * (r + 1)
        for i in range(1, r + 1):
            coef = F(math.comb(r - 1, i - 1)) * kap[i]
            for m, v in enumerate(E[r - i]):
                if v:
                    poly[m + 1] += coef * v
        E.append(poly)
    return E


def coeffs(N, name):
    q = LAW[name]
    a = [1]
    for _ in range(N):
        b = [0] * (len(a) + 2)
        for i, v in enumerate(a):
            b[i] += v * q[0]
            b[i + 1] += v * q[1]
            b[i + 2] += v * q[2]
        a = b
    return a


def block_A():
    check('A: gA_4 from the model', LAW['gA'] == [12949201, 10798, 1])
    check('A: gT_4 from the model', LAW['gT'] == [12347649, 609102, 3249])
    check('A: both laws sum to 60^4',
          sum(LAW['gA']) == DEN and sum(LAW['gT']) == DEN)
    check('A: gA_4 support 0..2', len(LAW['gA']) == 3)
    check('A: gT_4 support 0..2', len(LAW['gT']) == 3)
    kA = cumulants('gA', 8)
    kT = cumulants('gT', 8)
    check('A: gA kappa_1 = 1/1200', kA[1] == F(1, 1200))
    check('A: gA kappa_2 = 10793/12960000', kA[2] == F(10793, 12960000))
    check('A: gT kappa_1 = 19/400', kT[1] == F(19, 400))
    check('A: gT kappa_2 = 65873/1440000', kT[2] == F(65873, 1440000))
    # mu and kappa_2 from the law directly
    for name in LAW:
        p = law_frac(name)
        mu = p[1] + 2 * p[2]
        k2 = p[1] + 4 * p[2] - mu * mu
        check('A: %s kappa_1 = p_1+2p_2' % name, cumulants(name, 2)[1] == mu)
        check('A: %s kappa_2 = Var' % name, cumulants(name, 2)[2] == k2)


def block_B():
    R = 20 if '--fast' in sys.argv else 24
    for name in LAW:
        kap = cumulants(name, R)
        E = moment_polys(kap, R)
        for N in (1, 2, 3):
            a = coeffs(N, name)
            tot = sum(a)
            for r in range(R + 1):
                direct = sum(F(v, tot) * F(k) ** r for k, v in enumerate(a))
                check('B: %s E[X^%d] at N=%d' % (name, r, N),
                      pe(E[r], F(N)) == direct)
        check('B: %s E[X] = N kappa_1' % name,
              E[1] == [F(0), kap[1]])
        check('B: %s E[X^0] = 1' % name, E[0] == [F(1)])


def block_B2():
    """Lemma 12.1, both forms, exactly."""
    for name in LAW:
        for N in range(1, 7 if '--fast' not in sys.argv else 5):
            a = coeffs(N, name)
            M = 2 * N
            tot = DEN ** N
            rho = [F(0)] * (M + 1)
            for k in range(1, M + 1):
                rho[k] = F(a[k - 1], a[k])
            for j in range(0, 10):
                if j > M:
                    continue
                S = sum(F(a[k - j] ** 2, a[k]) for k in range(j, M + 1)) / F(tot)
                if j == 0:
                    check('B2: %s S_0 = 1 N=%d' % (name, N), S == 1)
                    continue
                wsum = sum(F(a[k], tot) * F(a[k], a[k + j])
                           for k in range(0, M - j + 1))
                check('B2: %s first form j=%d N=%d' % (name, j, N), S == wsum)
                topsum = sum(F(a[k], tot) for k in range(M - j + 1, M + 1))
                acc = F(0)
                for k in range(0, M - j + 1):
                    pr = F(1)
                    for i in range(1, j + 1):
                        pr *= rho[k + i]
                    acc += F(a[k], tot) * (pr - 1)
                check('B2: %s second form j=%d N=%d' % (name, j, N),
                      S - 1 == acc - topsum)


# ---------------------------------------------------------------------------
# the majorant data

C = F(1, 4)
MGEO = 3
MW = 4


def W_of(x, p):
    return p[2] * p[0] * x * (2 - x) / (p[1] ** 2 * (1 - x) ** 2)


def w_of(N, k, p):
    if k <= 1:
        return F(0)
    return p[2] * (2 * N - k + 2) * (k - 1) * p[0] / (
        p[1] ** 2 * (N - k + 1) * (N - k + 2))


def t2_of(N, k, p):
    return w_of(N, k, p) / (1 + w_of(N, k - 1, p))


def G_chain(N, kmax, p):
    G = [F(0)] * (kmax + 1)
    for k in range(2, kmax + 1):
        G[k] = w_of(N, k, p) / (1 + G[k - 1])
    return G


def trunc_table(N, kmax, p):
    """T[j][k] = w_k/(1+T[j-1][k-1]), T[0][k] = 0."""
    T = [[F(0)] * (kmax + 1)]
    for j in range(1, kmax + 1):
        row = [F(0)] * (kmax + 1)
        for k in range(1, kmax + 1):
            row[k] = w_of(N, k, p) / (1 + T[j - 1][k - 1])
        T.append(row)
    return T


def majorant_polys(p):
    p0, p1, p2 = p
    a = p2 * p0 / p1 ** 2
    Geo = [F(1)] * MGEO + [F(1) / (1 - C)]
    Wc = [F(0)] + [a * (r + 1) for r in range(1, MW + 1)]
    Wu = Wc + [a * (F(MW + 2) / (1 - C) + C / (1 - C) ** 2)]
    A0 = pa([F(1)] + [F(0)] * (len(Wc) - 1), ps(Wc, F(-1)))
    A0 = pa(A0, ps(pm(Wu, Wu), F(2)))
    B1 = ps(Wu, F(4) / (1 - C) ** 2)
    Q0 = ps(pm(Geo, pm([F(0), F(1)], A0)), p0 / p1)
    A1 = pa(A0, [F(0)] + pm(A0, B1))
    Q1 = ps(pm(Geo, A1), p0 / p1)
    Q2 = ps(pm(Geo, pm(A0, B1)), p0 / p1)
    return Geo, Wc, Wu, A0, B1, Q0, Q1, Q2


def Poly1(x, N, Qs):
    return pe(Qs[0], x) + pe(Qs[1], x) / F(N) + pe(Qs[2], x) / F(N) ** 2


def Polyj(x, N, Qs, j):
    v = F(1)
    for i in range(1, j + 1):
        v *= Poly1(x + F(i - 1, N), N, Qs)
    return v


def K0(N):
    return N // 4


def K0j(N, j):
    return N // 4 - j + 1


def block_C():
    for name in LAW:
        p = law_frac(name)
        Geo, Wc, Wu, A0, B1, Q0, Q1, Q2 = majorant_polys(p)
        for N in (3, 5, 10, 40, 100):
            ws = [w_of(N, k, p) for k in range(1, N + 1)]
            check('C1: %s w increasing N=%d' % (name, N),
                  all(ws[i] < ws[i + 1] for i in range(len(ws) - 1)))
        for N in (3, 5, 10, 40, 100):
            G = G_chain(N, N, p)
            T = trunc_table(N, min(N, 12), p)
            for k in range(1, min(N, 12) + 1):
                for j in range(1, k):
                    if j % 2 == 0:
                        check('C2: %s even truncation <= G N=%d k=%d j=%d' % (name, N, k, j),
                              T[j][k] <= G[k])
                    else:
                        check('C2: %s odd truncation >= G N=%d k=%d j=%d' % (name, N, k, j),
                              T[j][k] >= G[k])
                check('C2: %s t2 <= G N=%d k=%d' % (name, N, k),
                      t2_of(N, k, p) <= G[k])
        for N in (3, 10, 100, 1000):
            for k in range(0, N // 4 + 1):
                x = F(k, N)
                Wx = W_of(x, p)
                if Wx:
                    check('C3: %s ratio identity N=%d k=%d' % (name, N, k),
                          w_of(N, k + 1, p) / Wx == 1 - F(N, (N - k + 1) * (2 * N - k)))
                check('C3: %s ratio lower bound N=%d k=%d' % (name, N, k),
                      w_of(N, k + 1, p) >= Wx * (1 - F(1, (1 - C) ** 2 * N)))
        # (1-x)Geo(x) = 1 + x^3 (c-x)/(1-c)
        for x in (F(1, 7), F(1, 4), F(2, 5)):
            g = sum(x ** i for i in range(MGEO)) + x ** MGEO / (1 - C)
            check('C4: %s geo identity x=%s' % (name, x),
                  (1 - x) * g == 1 + x ** 3 * (C - x) / (1 - C))
            if x <= C:
                check('C4: %s geo >= 1/(1-x) x=%s' % (name, x), g >= 1 / (1 - x))
        # W = sum_{r>=1} a(r+1) x^r, W_c its truncation, W_u >= W on [0,c]
        a = p[2] * p[0] / p[1] ** 2
        for x in (F(1, 9), F(1, 4)):
            check('C5: %s W_c <= W x=%s' % (name, x),
                  sum(Wc[r] * x ** r for r in range(len(Wc))) <= W_of(x, p))
            check('C5: %s W_u >= W x=%s' % (name, x),
                  sum(Wu[r] * x ** r for r in range(len(Wu))) >= W_of(x, p))
        Wcp = Wc + [F(0)] * (len(Wu) - len(Wc))
        check('C5: %s W_u - W_c = the tail at c' % name,
              sum((Wu[r] - Wcp[r]) * C ** r for r in range(len(Wu))) ==
              a * C ** 5 * (6 / (1 - C) + C / (1 - C) ** 2))
        # (1-W+2W^2)(1+2W) = 1+W+4W^3
        for x in (F(1, 11), F(1, 4)):
            W = W_of(x, p)
            check('C6: %s identity x=%s' % (name, x),
                  (1 - W + 2 * W * W) * (1 + 2 * W) == 1 + W + 4 * W ** 3)
        for tag, Q in zip(('Q0', 'Q1', 'Q2'), (Q0, Q1, Q2)):
            Bco = bernstein_power(Q, F(0), F(2))
            check('C7: %s %s Bernstein >= 0 on [0,2]' % (name, tag),
                  all(b >= 0 for b in Bco))
            n = len(Q) - 1
            for t in (F(1, 5), F(1, 2)):
                lhs = sum(Bco[i] * math.comb(n, i) * t ** i * (1 - t) ** (n - i)
                          for i in range(n + 1))
                rhs = pe(Q, 2 * t)
                check('C7: %s %s Bernstein form exact t=%s' % (name, tag, t), lhs == rhs)
        one_m_wc = pa([F(1)], ps(Wc, F(-1)))
        base = pa(pm(one_m_wc, one_m_wc), pa(pm(Wc, Wc), Wc))
        diff = pa(Wu, ps(Wc, F(-1)))
        wsum = pa(Wu, Wc)
        check('C8: %s A0 = base + 2(Wu-Wc)(Wu+Wc)' % name,
              A0 == pa(base, ps(pm(diff, wsum), F(2))))
        check('C8: %s Wu-Wc coefficientwise' % name, all(v >= 0 for v in diff))
        check('C8: %s Wc^2+Wc coefficientwise' % name,
              all(v >= 0 for v in pa(pm(Wc, Wc), Wc)))
        check('C8: %s B1 >= 0 coefficientwise' % name,
              all(v >= 0 for v in B1))
        check('C8: %s W_u >= W_c coefficientwise' % name,
              all(Wu[r] >= Wc[r] for r in range(len(Wc))))


def block_D(fast):
    Ns = (200, 250) if fast else (200, 201, 250, 400)
    for name in LAW:
        p = law_frac(name)
        Qs = majorant_polys(p)[5:]
        for N in Ns:
            a = coeffs(N, name)
            for k in range(0, K0(N) + 1):
                rho = F(a[k], a[k + 1])
                rhoB = F(k + 1) * p[0] / (p[1] * (N - k))
                t2 = t2_of(N, k + 1, p)
                check('D: %s rho <= rhoB/(1+t2) N=%d k=%d' % (name, N, k),
                      rho <= rhoB / (1 + t2))
                check('D: %s rhoB/(1+t2) <= Poly1 N=%d k=%d' % (name, N, k),
                      rhoB / (1 + t2) <= Poly1(F(k, N), N, Qs))


def block_E(fast, long):
    Ns = (200, 250) if fast else (200, 201, 250, 400)
    if long:
        Ns = Ns + (500, 1000)
    for name in LAW:
        p = law_frac(name)
        Qs = majorant_polys(p)[5:]
        for N in Ns:
            a = coeffs(N, name)
            pol = [[Poly1(F(t, N), N, Qs) for t in range(K0(N) + 10)]]
            for j in range(2, 10):
                kmax = K0j(N, j)
                for k in range(0, kmax + 1):
                    rr = F(1)
                    mm = F(1)
                    for i in range(1, j + 1):
                        rr *= F(a[k + i - 1], a[k + i])
                        mm *= pol[0][k + i - 1]
                    check('E: %s product majorant j=%d N=%d k=%d' % (name, j, N, k),
                          rr <= mm)


def block_F(fast):
    Ns = (200, 250) if fast else (200, 201, 250, 400)
    SC = 10 ** 50
    for name in LAW:
        p = law_frac(name)
        s = F(2)
        Ee = F(739, 100)
        phi = p[0] + p[1] * Ee + p[2] * Ee ** 2
        for N in Ns:
            a = coeffs(N, name)
            M = 2 * N
            tot = sum(a)
            K1 = N // 2
            for j in range(2, 10):
                K0jv = K0j(N, j)
                ssum = sum((a[k] * a[k] * SC) // a[k + j]
                           for k in range(K0jv + 1, M - j + 1))
                cnt = M - j - K0jv
                tail_up = F(ssum + cnt, SC * tot)
                rhoB = F(K1 + j) * p[0] / (p[1] * (N - K1 - j + 1))
                bound = (rhoB ** j / Ee ** (K0jv + 1) +
                         (F(N) * p[1] / p[2]) ** j / Ee ** (K1 + 1)) * phi ** N
                check('F: %s two-piece tail >= exact tail j=%d N=%d' % (name, j, N),
                      tail_up <= bound)


# ---------------------------------------------------------------------------
# [G] the monotone tail

E2 = F(739, 100)          # e^2 <= 7.39
E1 = F(272, 100)          # e <= 2.72
EMH = F(608, 1000)        # e^{-1/2} <= 608/1000
N0 = 200


def phi_of(name, s):
    p = law_frac(name)
    if s == 2:
        return p[0] + p[1] * E2 + p[2] * F(546, 10)
    return p[0] + p[1] * E1 + p[2] * E2


def tail_bracket(N, p, j):
    phi = p[0] + p[1] * E2 + p[2] * F(546, 10)
    K1 = N // 2
    K0v = K0j(N, j)
    rhoB = F(K1 + j) * p[0] / (p[1] * (N - K1 - j + 1))
    return (rhoB ** j / E2 ** (K0v + 1) +
            (F(N) * p[1] / p[2]) ** j / E2 ** (K1 + 1)) * phi ** N


def block_G():
    for name in LAW:
        p = law_frac(name)
        phi = p[0] + p[1] * E2 + p[2] * F(546, 10)
        T0 = {j: N0 * tail_bracket(N0, p, j) for j in range(2, 10)}
        # the note's monotone claim N*Tail_j(N) <= T0(j) for every N >= N0
        fails = [(j, N) for j in range(2, 10) for N in range(N0 + 1, N0 + 8)
                 if N * tail_bracket(N, p, j) > T0[j]]
        if name == 'gT':
            check('G1: gT the displayed monotone tail is false',
                  (2, 203) in fails)
        # its corrected form N*Tail_j(N) <= e^{3/2} T0(j):
        # the monotonicity inputs
        check('G2: %s N rho0^N decreasing N=%d' % (name, N0),
              F(N0 + 1, N0) * phi * EMH <= 1)
        r2 = phi / E2
        for j in range(2, 10):
            check('G2: %s N^{j+1} r2^N decreasing j=%d' % (name, j),
                  F(N0 + 1, N0) ** (j + 1) * r2 <= 1)
        # the residue-class derivation, exactly at sampled N
        K1 = N0 // 2
        T1 = N0 * (F(K1 + 2) * p[0] / (p[1] * (N0 - K1 - 1))) ** 2 / \
            E2 ** (K0j(N0, 2) + 1) * phi ** N0
        T2 = N0 * (F(N0) * p[1] / p[2]) ** 2 / E2 ** (K1 + 1) * phi ** N0
        for N in range(N0, N0 + 8):
            K1n = N // 2
            P1 = (F(K1n + 2) * p[0] / (p[1] * (N - K1n - 1))) ** 2 / \
                E2 ** (K0j(N, 2) + 1) * phi ** N
            P2 = (F(N) * p[1] / p[2]) ** 2 / E2 ** (K1n + 1) * phi ** N
            check('G3: %s first piece residue N=%d' % (name, N),
                  N * P1 <= F(449, 100) * T1)
            check('G3: %s second piece residue N=%d' % (name, N),
                  N * P2 <= E1 * T2)
        for j in range(2, 10):
            for N in range(N0, N0 + 8):
                check('G4: %s N*Tail <= e^{3/2} T0 j=%d N=%d' % (name, j, N),
                      N * tail_bracket(N, p, j) <= F(449, 100) * T0[j])


# ---------------------------------------------------------------------------
# [H] the b_j and the small-N pair table

BJ = {0: 1, 1: 35, 2: 1145, 3: 56595, 4: 4243763, 5: 491171278,
      6: 80608723056, 7: 1960195539707, 8: 334804958323590,
      9: 8068046294131618}


def block_H():
    SC = 10 ** 50
    hi = {}
    lo = {}
    for name in LAW:
        for N in range(3, 201):
            a = coeffs(N, name)
            tot = sum(a)
            M = 2 * N
            for j in range(1, 10):
                if j > M:
                    continue
                s = sum((a[k - j] * a[k - j] * SC) // a[k] for k in range(j, M + 1))
                cnt = M - j + 1
                h = F(N) * F(s + cnt, SC * tot) - N
                l = F(N) * F(s, SC * tot) - N
                hi[j] = max(hi.get(j, F(-10 ** 9)), h)
                lo[j] = max(lo.get(j, F(-10 ** 9)), l)
    for j in range(1, 10):
        check('H: b_%d^2 >= sup N(S_j-1)' % j, F(BJ[j]) ** 2 >= hi[j])
        check('H: b_%d is the ceil' % j, F(BJ[j] - 1) ** 2 < lo[j])
    for name in LAW:
        for N in range(3, 9):
            a = coeffs(N, name)
            M = 2 * N
            for j in range(0, 10):
                for jp in range(0, 10):
                    if j > M or jp > M:
                        continue
                    T = sum(F(a[k - j] * a[k - jp], a[k])
                            for k in range(max(j, jp), M + 1)) / F(DEN ** N)
                    check('H2: %s |T-1| <= b b/N j=%d jp=%d N=%d' % (name, j, jp, N),
                          abs(T - 1) <= F(BJ[j] * BJ[jp], N))


# ---------------------------------------------------------------------------
# [I] the Laurent coefficients and the certificate

def bivariate(Qs, j):
    """P_q(x) with prod_{i<=j} Poly_1(x+(i-1)/N) = sum_q P_q(x) N^{-q}."""
    D = 1
    for Q in Qs:
        for c in Q:
            D = D * c.denominator // math.gcd(D, c.denominator)
    ints = [[int(c * D) for c in Q] for Q in Qs]
    FAC = math.factorial(max(len(Q) for Q in ints) - 1)

    def imp(A, B):
        out = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            if a:
                for j, b in enumerate(B):
                    if b:
                        out[i + j] += a * b
        return out

    def ipa(A, B):
        n = max(len(A), len(B))
        return [(A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)
                for i in range(n)]

    P = {0: [1]}
    for i in range(1, j + 1):
        fac = {}
        for l in range(3):
            Q = ints[l]
            Qu = Q
            for u in range(len(Q)):
                if u:
                    Qu = [r * Qu[r] for r in range(1, len(Qu))]
                if not Qu or not any(Qu):
                    continue
                q = l + u
                term = [v * (i - 1) ** u * (FAC // math.factorial(u)) for v in Qu]
                fac[q] = ipa(fac.get(q, []), term)
        new = {}
        for q1, A in P.items():
            for q2, B in fac.items():
                pr = imp(A, B)
                q = q1 + q2
                new[q] = ipa(new.get(q, []), pr)
        P = {q: v for q, v in new.items() if any(v)}
    return {q: [F(v, (D * FAC) ** j) for v in A] for q, A in P.items()}


MOM_CACHE = {}


def moments_cached(name, R):
    key = (name, R)
    if key not in MOM_CACHE:
        MOM_CACHE[key] = moment_polys(cumulants(name, R), R)
    return MOM_CACHE[key]


def laurent(name, j, R):
    E = moments_cached(name, R)
    ED = 1
    for r in range(R + 1):
        for c in E[r]:
            ED = ED * c.denominator // math.gcd(ED, c.denominator)
    Eint = [[int(c * ED) for c in E[r]] for r in range(R + 1)]
    Qs = majorant_polys(law_frac(name))[5:]
    P = bivariate(Qs, j)
    PD = 1
    for A in P.values():
        for c in A:
            PD = PD * c.denominator // math.gcd(PD, c.denominator)
    res = {}
    for q, A in P.items():
        for r, ar in enumerate(A):
            if not ar:
                continue
            if r >= len(E):
                raise AssertionError('Laurent degree %d exceeds the moment range' % r)
            ai = int(ar * PD)
            if r == 0:
                res[q] = res.get(q, 0) + ai * Eint[0][0]
                continue
            for m in range(1, r + 1):
                em = Eint[r][m]
                if em:
                    t = r + q - m
                    res[t] = res.get(t, 0) + ai * em
    res[0] = res.get(0, 0) - PD * ED
    return {t: F(v, PD * ED) for t, v in res.items() if v}


CERT = {}


def certificate(name, j, R=130):
    p = law_frac(name)
    Qs = majorant_polys(p)[5:]
    mu = p[1] + 2 * p[2]
    kap2 = p[1] + 4 * p[2] - mu * mu
    phi = p[0] + p[1] * E2 + p[2] * F(546, 10)
    Q0j = [F(1)]
    for _ in range(j):
        Q0j = pm(Q0j, Qs[0])
    Q0m = [F(1)]
    for _ in range(j - 1):
        Q0m = pm(Q0m, Qs[0])
    c0 = pe(Q0j, mu) - 1
    c1 = (F(j) * pe(pm(Qs[1], Q0m), mu)
          + F(j * (j - 1), 2) * pe(pm(pd(Qs[0]), Q0m), mu)
          + kap2 * pe(pdd(Q0j), mu) / 2)
    lau = laurent(name, j, R)
    check('I: %s j=%d laurent c_0 = closed form' % (name, j),
          lau.get(0, F(0)) == c0)
    check('I: %s j=%d laurent c_1 = closed form' % (name, j),
          lau.get(1, F(0)) == c1)
    a = coeffs(N0, name)
    tot = sum(a)
    Epj = sum(F(a[k], tot) * Polyj(F(k, N0), N0, Qs, j) for k in range(2 * N0 + 1))
    check('I: %s j=%d laurent evaluates to E[Poly_j] at N0' % (name, j),
          Epj == 1 + sum(v / F(N0) ** q for q, v in lau.items()))
    gn = []
    for t in range(2 * N0 + 1):
        y = F(t, N0)
        gn.append(abs(pe(Qs[0], y)) + abs(pe(Qs[1], y)) / N0
                  + abs(pe(Qs[2], y)) / N0 ** 2)
    Apj = sum(F(a[k], tot) * _prod(gn[k:k + j]) for k in range(2 * N0 + 1))
    Signed = F(N0) * (Epj - 1 - c0) - c1
    check('I: %s j=%d signed sum = signed Laurent' % (name, j),
          Signed == sum(v / F(N0) ** (q - 1) for q, v in lau.items() if q >= 2))
    Abs = F(N0) * Apj
    check('I: %s j=%d absolute sum <= A_ub' % (name, j),
          sum(abs(v) / F(N0) ** (q - 1) for q, v in lau.items() if q >= 2) <= Abs)
    K = sum(max(v, F(0)) / F(N0) ** (q - 2) for q, v in lau.items() if q >= 2)
    check('I: %s j=%d c_0 > 0' % (name, j), c0 > 0)
    K1 = N0 // 2
    K0v = K0j(N0, j)
    rhoB1 = F(K1 + j) * p[0] / (p[1] * (N0 - K1 - j + 1))
    T0 = (N0 * rhoB1 ** j / E2 ** (K0v + 1) * phi ** N0
          + N0 * (F(N0) * p[1] / p[2]) ** j / E2 ** (K1 + 1) * phi ** N0)
    B2 = F(BJ[j] ** 2)
    if j == 1:
        # law11 cross-check: the exact K, not the crude K_ub
        Kub = F(N0) * (Abs + Signed) / 2
        Nmax = int((B2 - c1 - K / F(N0) - T0) / c0)
        check('I: %s j=1 K = 4.3022756687...' % name,
              F(43022756686, 10 ** 10) <= K <= F(43022756688, 10 ** 10)
              if name == 'gA' else
              F(49440031369, 10 ** 10) <= K <= F(49440031371, 10 ** 10))
        check('I: %s j=1 N_max = law11' % name,
              Nmax == (107994201411 if name == 'gA' else 33670873))
    else:
        Kub = F(N0) * (Abs + Signed) / 2
        check('I: %s j=%d K_ub >= 0' % (name, j), Kub >= 0)
        check('I: %s j=%d K <= K_ub' % (name, j), K <= Kub)
        Nmax = int((B2 - c1 - Kub / F(N0) - T0) / c0)
        exact_ratio = (B2 - c1 - Kub / F(N0) - T0) / c0
        check('I: %s j=%d N_max is the floor' % (name, j),
              F(Nmax) <= exact_ratio < F(Nmax + 1))
        check('I: %s j=%d certificate at N_max' % (name, j),
              c0 * Nmax + c1 + Kub / F(N0) + T0 <= B2)
        check('I: %s j=%d certificate fails at N_max+1' % (name, j),
              c0 * (Nmax + 1) + c1 + Kub / F(N0) + T0 > B2)
        Nmaxc = int((B2 - c1 - Kub / F(N0) - F(149, 40) * T0) / c0)
        check('I: %s j=%d corrected N_max is the floor' % (name, j),
              F(Nmaxc) <= (B2 - c1 - Kub / F(N0) - F(149, 40) * T0) / c0 < F(Nmaxc + 1))
        check('I: %s j=%d corrected certificate at N_max' % (name, j),
              c0 * Nmaxc + c1 + Kub / F(N0) + F(149, 40) * T0 <= B2)
        check('I: %s j=%d corrected certificate fails at N_max+1' % (name, j),
              c0 * (Nmaxc + 1) + c1 + Kub / F(N0) + F(149, 40) * T0 > B2)
        check('I: %s j=%d corrected N_max >= 33670873' % (name, j),
              Nmaxc >= 33670873)
        r8_bad = (p[0] + p[1] * F(2981) + p[2] * F(2981) ** 2) / F(2981) ** 2
        r8_ok = (p[0] + p[1] * F(2980) + p[2] * F(2980) ** 2) / F(2980) ** 2
        check('I: %s j=%d e^8 <= 2981 gives a smaller r8 than e^8 >= 2980' % (name, j),
              r8_bad < r8_ok)
        tau_ok = F(2 * N0) * F(2981) ** (j - 1) * r8_ok ** N0
        check('I: %s j=%d 2N tau <= c_0 at N0 with the valid r8' % (name, j),
              tau_ok <= c0)
        a = coeffs(N0, name)
        tau_exact = F(sum(a[2 * N0 - j + 1:]), DEN ** N0)
        check('I: %s j=%d tau <= e^{8(j-1)} r8_ok^N at N0' % (name, j),
              tau_exact <= F(2981) ** (j - 1) * r8_ok ** N0)
    check('I: %s j=%d N_max exceeds the law11 range' % (name, j),
          Nmax >= 33670873)
    CERT[(name, j)] = dict(c0=c0, c1=c1, Kub=Kub, T0=T0, Nmax=Nmax, lau=lau, K=K)


def _prod(xs):
    v = F(1)
    for x in xs:
        v *= x
    return v


# ---------------------------------------------------------------------------
# [J] the base range with the exact tau

def block_J(fast):
    SC = 10 ** 60
    E8 = F(2981)
    for name in LAW:
        p = law_frac(name)
        phi = p[0] + p[1] * E2 + p[2] * F(546, 10)
        r8 = phi / E8 ** 2
        for N in range(3, 11 if fast else 41):
            a = coeffs(N, name)
            M = 2 * N
            tot = DEN ** N
            for j in range(1, 10):
                if j > M:
                    Sj = F(0)
                    tau = F(1)
                else:
                    Sj = sum(F(a[k - j] ** 2, a[k]) for k in range(j, M + 1)) / F(tot)
                    tau = F(sum(a[M - j + 1:]), tot)
                check('J: %s exact Var j=%d N=%d' % (name, j, N),
                      Sj - (1 - tau) ** 2 <= F(BJ[j] ** 2, N))
        for N in range(41, 51 if fast else 200):
            a = coeffs(N, name)
            M = 2 * N
            tot = DEN ** N
            for j in range(1, 10):
                s = sum((a[k - j] * a[k - j] * SC) // a[k] for k in range(j, M + 1))
                cnt = M - j + 1
                Sup = F(s + cnt, SC * tot)
                tau = F(sum(a[M - j + 1:]), tot)
                check('J: %s certified Var j=%d N=%d' % (name, j, N),
                      Sup - (1 - tau) ** 2 <= F(BJ[j] ** 2, N))
                if N == 41 and j == 9:
                    tau_used = E8 ** (j - 1) * r8 ** N
                    check('J: %s the companion tau bound is not an upper bound j=9 N=41' % name,
                          tau > tau_used)


# ---------------------------------------------------------------------------
# [K] text pins

NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'x10-o4-law12-506.md')


def note_text():
    with open(NOTE) as fh:
        return fh.read()


def parse_number(text, key):
    idx = text.find(key)
    if idx < 0:
        raise AssertionError('pin not found: %s' % key)
    m = re.search(r'-?\d+(?:\.\d+)?(?:e[+-]?\d+)?', text[idx + len(key):])
    if not m:
        raise AssertionError('no number after %s' % key)
    tok = m.group(0)
    if 'e' in tok:
        mant, ex = tok.split('e')
        ip, fp = mant.split('.')
        val = F(int(ip + fp), 10 ** len(fp)) * F(10) ** int(ex)
        win = F(10) ** int(ex) * F(1, 10 ** len(fp))
    elif '.' in tok:
        ip, fp = tok.split('.')
        val = F(int(ip + fp), 10 ** len(fp))
        win = F(1, 10 ** len(fp))
    else:
        val = F(int(tok))
        win = F(0)
    return val, win


def block_K():
    text = note_text()
    flat = re.sub(r'\s+', ' ', text)
    nmax_vals = []
    for name in LAW:
        tag = 'gA' if name == 'gA' else 'gT'
        for j in range(2, 10):
            val, win = parse_number(text, 'N_max(%s,%d) =' % (tag, j))
            d = CERT[(name, j)]
            check('K: N_max(%s,%d) pin' % (tag, j), val == d['Nmax'])
            nmax_vals.append(d['Nmax'])
            val, win = parse_number(text, 'c_0(%s,%d) =' % (tag, j))
            check('K: c_0(%s,%d) pin' % (tag, j),
                  abs(val - d['c0']) <= win)
            val, win = parse_number(text, 'K_ub(%s,%d) =' % (tag, j))
            check('K: K_ub(%s,%d) pin' % (tag, j),
                  abs(val - d['Kub']) <= win)
        val, win = parse_number(text, 'c_0(%s,1) =' % tag)
        check('K: c_0(%s,1) pin' % tag,
              abs(val - CERT[(name, 1)]['c0']) <= win)
    check('K: smallest N_max pin', min(nmax_vals) == 18343020975)
    check('K: largest N_max pin',
          max(nmax_vals) == 32277387901602820329578717219961366841354)
    for j in range(10):
        m = re.search(r'b_%d = (\d+)' % j, flat)
        check('K: b_%d pin' % j, m is not None and int(m.group(1)) == BJ[j])
    check('K: (MI) range pin', '(MI) on `[3, 33670873]`' in flat)
    check('K: O4 OPEN pin', 'O4 stays **OPEN**' in flat)
    check('K: no sorry', not re.search(r'\bsorry\b', text))
    check('K: no admit', not re.search(r'\badmit\b', text))
    check('K: no axiom', not re.search(r'\baxiom\b', text))
    check('K: no removed 0.999999931426', '0.999999931426' not in text)
    check('K: no removed 2.191457', '2.191457' not in text)
    check('K: no removed 1/Var claim', '1/Var' not in text)
    check('K: no removed nonincreasing claim', 'nonincreasing' not in text)
    occ = [m.start() for m in re.finditer(r'Theorem 7\.5', text)]
    check('K: Theorem 7.5 mentioned only as retired',
          len(occ) >= 1 and all('retired' in text[max(0, i - 200):i + 200].lower()
                               or 'not used' in text[max(0, i - 200):i + 200].lower()
                               for i in occ))
    check('K: exactly eps = 1/20 pinned',
          'Exactly `eps = 1/20`' in flat or 'exactly `eps = 1/20`' in flat)
    check('K: largest j is 9 pin', 'largest `j` reached is `9`' in flat)
    check('K: tail repair pinned', 'e^{3/2}' in flat)
    check('K: r8 repair pinned', 'e^8 >= 2980' in flat)
    check('K: no --long j rows', '--long j' not in text)


# ---------------------------------------------------------------------------
# [M] the structural cap and the corrected tail constants

def block_M():
    for name in LAW:
        p = law_frac(name)
        Qs = majorant_polys(p)[5:]
        mu = p[1] + 2 * p[2]
        rhoB_inf = mu * p[0] / (p[1] * (1 - mu))
        G_inf = rhoB_inf - 1
        check('M: %s G_inf(1+G_inf) = W(mu)' % name,
              G_inf * (1 + G_inf) == W_of(mu, p))
        check('M: %s f_inf(mu) = 1' % name, rhoB_inf / (1 + G_inf) == 1)
        Q0mu = pe(Qs[0], mu)
        check('M: %s Q_0(mu) > 1' % name, Q0mu > 1)
        Qj = [F(1)]
        for j in range(1, 10):
            Qj = pm(Qj, Qs[0])
            check('M: %s c_0(%d) = Q_0(mu)^j - 1 > 0' % (name, j),
                  pe(Qj, mu) - 1 == Q0mu ** j - 1 and Q0mu ** j - 1 > 0)
        # the r_2 direction: r2 = phi(2) e^{-1}, so e >= 2.718 is the needed side
        phi_up = p[0] + p[1] * E2 + p[2] * F(546, 10)
        r2_bad = phi_up / E2
        r2_ok = phi_up / F(2718, 1000)
        check('M: %s r2 with e^2 <= 7.39 is not an upper bound' % name,
              r2_bad < r2_ok)
        for j in range(2, 10):
            check('M: %s N^{j+1} r2^N decreasing j=%d' % (name, j),
                  F(N0 + 1, N0) ** (j + 1) * r2_ok <= 1)
        r8_ok = (p[0] + p[1] * F(2980) + p[2] * F(2980) ** 2) / F(2980) ** 2
        check('M: %s N r8^N decreasing' % name,
              F(N0 + 1, N0) * r8_ok <= 1)
        # N*Tail_j(N) <= e^{3/2} T_0(j), sampled exactly
        for j in (2, 3, 9):
            T0 = N0 * tail_bracket(N0, p, j)
            for N in (N0 + 1, N0 + 2, N0 + 3, N0 + 4, N0 + 5, 250, 400):
                check('M: %s N*Tail <= e^{3/2} T0 j=%d N=%d' % (name, j, N),
                      N * tail_bracket(N, p, j) <= F(449, 100) * T0)


# ---------------------------------------------------------------------------
# main

def main():
    fast = '--fast' in sys.argv
    long = '--long' in sys.argv
    only = None
    for arg in sys.argv:
        if arg.startswith('--blocks='):
            only = set(arg.split('=', 1)[1].split(','))
    print('verify_506_x10_o4_law12_audit: independent exact checks')

    def want(tag):
        return only is None or tag in only

    if want('A'):
        block_A()
    if want('B'):
        block_B()
    if want('B2'):
        block_B2()
    if want('C'):
        block_C()
    if want('D'):
        block_D(fast)
    if want('E'):
        block_E(fast, long)
    if want('F'):
        block_F(fast)
    if want('G'):
        block_G()
    if want('H'):
        block_H()
    if want('I'):
        for name in LAW:
            for j in range(1, 10):
                certificate(name, j, 200)
    if want('J'):
        block_J(fast)
    if want('M'):
        block_M()
    if want('K'):
        block_K()
    if only is None and not fast and not long:
        assert len(CHECKS) == 12359, len(CHECKS)
    print('OK: %d exact checks passed' % len(CHECKS))
    if '--manifest' in sys.argv:
        import hashlib
        print('MANIFEST %s' % hashlib.sha256(
            '\n'.join(n for n, _ in CHECKS).encode()).hexdigest())


if __name__ == '__main__':
    main()
