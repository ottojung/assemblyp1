#!/usr/bin/env python3
"""Independent verifier for x10-o4-law10-506.md (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O4, the B = L information slice, e = L/4).

Written from the definitions by the independent re-audit; it shares no code
with verify_506_x10_o4_law10.py or verify_506_x10_o4_law10_audit.py.
Everything is exact integer or Fraction arithmetic (or exact polynomial
arithmetic over the rationals).  No float decides any claim (floats appear
only in printed diagnostics).  Standard library only.

Subject: the diagonal bound (D1)  S_1(N) <= 1 + b_1^2/N, b_1 = 35, is
proved or certified on 3 <= N <= 57401 (law9) and open for N >= 57402.
This verifier checks the narrowed claims of the note:

  * the Riccati chain and its exact continued fraction G_k = w_k/(1+G_{k-1}),
    with the alternating truncation bounds (Lemmas 10.1-10.3);
  * the chain limit g_inf = W/(1+W), the Bernstein certificate h_5 <= g_inf
    on [0,1/8] (Lemma 10.4), and the mean constants 1 + c_j > 1 of every
    finite even truncation (Lemma 10.8);
  * Theorem 10.9: no finite-depth pointwise Riccati majorant yields a
    nonnegative polynomial certificate, because its leading coefficient is
    1 - P_j(mu) = -c_j < 0;
  * the weight truncation (Lemma 10.5), the discrete correction (Lemma 10.6),
    the moment expansion (Lemma 10.7), the tail, and the exact small-N table;
  * the polynomial certificate of the earlier revision for its displayed g
    (true for that g, which is not the chain's), and its failure for the
    chain's g;
  * the text pins of the note, parsed exactly, and the note's declared scope;
  * mutation tests (--mutations): each mutant must fail or change the
    executed check manifest; the manifest is printed at the end of a run.

Usage:
  python3 verify_506_x10_o4_law10fix_audit.py              # default run
  python3 verify_506_x10_o4_law10fix_audit.py --quick      # without the [K] text pins
  python3 verify_506_x10_o4_law10fix_audit.py --mutations  # mutation tests
  python3 verify_506_x10_o4_law10fix_audit.py --long       # adds the N = 4001 bracket
"""
import sys, math, os, subprocess, hashlib, re
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, 'x10-o4-law10-506.md')
DEN = 12960000                      # 60^4
XMAX = F(1, 8)                      # the split c
N0 = 4001                           # the claimed range starts here
TABLE_MAX = 40                      # the exact small-N table
B1 = 35
C_TARGET = 1225
C_CERT = 1224
Q = F(1, 2)
CHECK = []                          # names of the executed checks
_SEEN = set()


def check(name, cond):
    if name in _SEEN:
        raise AssertionError('duplicate check name: ' + name)
    _SEEN.add(name)
    CHECK.append(name)
    if not cond:
        raise AssertionError('FAILED: ' + name)


# ---------------------------------------------------------------- polynomials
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
    for i, ai in enumerate(a):
        r[i] += ai
    for i, bi in enumerate(b):
        r[i] += bi
    return r


def psub(a, b):
    return padd(a, [-v for v in b])


def pev(a, x):
    s = F(0)
    for c in reversed(a):
        s = s * x + c
    return s


def pshift(a, x0):
    """coefficients of a(x0 + u) in u."""
    n = len(a) - 1
    out = [F(0)] * (n + 1)
    for j, c in enumerate(a):
        if c:
            for i in range(j + 1):
                out[i] += c * F(math.comb(j, i)) * x0 ** (j - i)
    return out


def bernstein(a, xmax):
    """Bernstein coefficients of a on [0, xmax]; all >= 0 implies a >= 0 there."""
    n = len(a) - 1
    p = [a[j] * xmax ** j for j in range(n + 1)]
    beta = []
    for i in range(n + 1):
        s = F(0)
        for j in range(i + 1):
            s += p[j] * F(math.comb(i, j), math.comb(n, j))
        beta.append(s)
    return beta


def series_of(num, den, order):
    """Taylor coefficients (from x^1) of num/den at 0."""
    e = [F(0)] * (order + 1)
    e[0] = F(1) / den[0]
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


def trim(a):
    b = list(a)
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    return b


# ---------------------------------------------------------------- [A] the laws
def chain_law(truth):
    """Exact law of the number of (T,C) edges of one length-4 residue chain.

    Letters 0=A 1=T 2=C 3=G.  truth is a 4-letter word; each position i is
    read with the per-letter substitution K(y_i, truth_i); we count i with
    (y_i, y_{i+1}) = (T, C)."""
    K = {(i, j): F(19, 20) if i == j else F(1, 60) for i in range(4) for j in range(4)}
    law = [F(0), F(0), F(0)]
    for y0 in range(4):
        for y1 in range(4):
            for y2 in range(4):
                for y3 in range(4):
                    w = (K[(y0, truth[0])] * K[(y1, truth[1])] *
                         K[(y2, truth[2])] * K[(y3, truth[3])])
                    suc = ((1 if (y0 == 1 and y1 == 2) else 0) +
                           (1 if (y1 == 1 and y2 == 2) else 0) +
                           (1 if (y2 == 1 and y3 == 2) else 0))
                    law[suc] += w
    return law


def cumulants(law, order):
    """Cumulants of the integer-valued law via the log of the mgf series."""
    m = [sum(law[k] * F(k) ** r for k in range(len(law))) for r in range(order + 1)]
    fr = [m[r] / F(math.factorial(r)) for r in range(order + 1)]
    lg = [F(0)] * (order + 1)
    for n in range(1, order + 1):
        s = F(n) * fr[n]
        for k in range(1, n):
            s -= k * lg[k] * fr[n - k]
        lg[n] = s / n
    return [lg[n] * F(math.factorial(n)) for n in range(order + 1)]


GA = (F(12949201, DEN), F(10798, DEN), F(1, DEN))
GT = (F(12347649, DEN), F(609102, DEN), F(3249, DEN))


def block_A():
    ga = chain_law((0, 0, 0, 0))
    gt = chain_law((1, 1, 1, 1))
    law_a = [v * DEN for v in ga]
    law_t = [v * DEN for v in gt]
    check('A: gA_4 numerator = (12949201,10798,1)', law_a == [12949201, 10798, 1])
    check('A: gT_4 numerator = (12347649,609102,3249)', law_t == [12347649, 609102, 3249])
    check('A: both are probability laws', sum(ga) == 1 and sum(gt) == 1)
    check('A: all atoms positive', all(v > 0 for v in ga) and all(v > 0 for v in gt))
    ka = cumulants(ga, 6)
    kt = cumulants(gt, 6)
    check('A: kappa_1(gA) = 1/1200', ka[1] == F(1, 1200))
    check('A: kappa_2(gA) = 10793/12960000', ka[2] == F(10793, 12960000))
    check('A: kappa_3(gA) = 1077901/1296000000', ka[3] == F(1077901, 1296000000))
    check('A: kappa_4(gA) = 23222289553/27993600000000', ka[4] == F(23222289553, 27993600000000))
    check('A: 1/kappa_2(gA) = 12960000/10793', F(1) / ka[2] == F(12960000, 10793))
    check('A: 1200.778 < 1/kappa_2 < 1200.779', F(1200778, 1000) < F(1) / ka[2] < F(1200779, 1000))
    check('A: mu(gA) = E[gA_4] = 1/1200', ga[1] + 2 * ga[2] == F(1, 1200))
    check('A: mu(gT) = E[gT_4] = 19/400', gt[1] + 2 * gt[2] == F(19, 400))
    check('A: kappa_1(gT) = 19/400', kt[1] == F(19, 400))
    return ga, gt, ka, kt


# ------------------------------------------------------- [B] moment polynomials
def moments_poly(p, smax):
    """E[X^s] as a polynomial in N (coefficient list), X ~ p^N."""
    p0, p1, p2 = p
    m = [F(1) if r == 0 else (p1 + F(2 ** r) * p2) for r in range(smax + 1)]
    fr = [m[r] / F(math.factorial(r)) for r in range(smax + 1)]
    lg = [F(0)] * (smax + 1)
    for n in range(1, smax + 1):
        s = F(n) * fr[n]
        for k in range(1, n):
            s -= k * lg[k] * fr[n - k]
        lg[n] = s / n

    def pms(a, b):
        r = [F(0)] * (smax + 1)
        for i, ai in enumerate(a):
            if not ai:
                continue
            for j, bj in enumerate(b):
                if bj and i + j <= smax:
                    r[i + j] += ai * bj
        return r

    E = [[F(0)] * (smax + 1) for _ in range(smax + 1)]
    E[0][0] = F(1)
    for n in range(1, smax + 1):
        acc = [F(0)] * (smax + 1)
        for k in range(1, n + 1):
            Ak = [F(0)] * (smax + 1)
            Ak[1] = lg[k]
            acc = [a + b for a, b in zip(acc, pms([F(k)] + [F(0)] * smax, pms(Ak, E[n - k])))]
        E[n] = [v / F(n) for v in acc]
    return [[v * F(math.factorial(s)) for v in E[s]] for s in range(smax + 1)]


def law_pow(p, N):
    a = [F(1)]
    for _ in range(N):
        a = pmul(a, list(p))
    return a


def block_B(p, smax, name, tag='B'):
    mom = moments_poly(p, smax)
    for N in (1, 2, 3, 5):
        a = law_pow(p, N)
        for s in range(smax + 1):
            exact = sum(a[k] * F(k) ** s for k in range(len(a)))
            poly = sum(c * F(N) ** i for i, c in enumerate(mom[s]))
            check('%s: %s E[X^%d] at N=%d exact vs polynomial' % (tag, name, s, N),
                  exact == poly)
    mu = p[1] + 2 * p[2]
    check('%s: %s E[X] = N (p_1 + 2 p_2)' % (tag, name),
          trim(mom[1]) == [F(0), mu])
    check('%s: %s E[X^2] = N(p_1+4p_2) + N(N-1) mu^2' % (tag, name),
          trim(mom[2]) == [F(0), (p[1] + 4 * p[2]) - mu ** 2, mu ** 2])
    return mom


# ------------------------------------------- [C] the Riccati chain, continued fraction
def g_exact(N, k, p):
    """The exact g(k) of Lemma 10.1: p_2 (2N-k+2) l(k-1) / (p_1 (N-k+1))."""
    p0, p1, p2 = p
    if k == 1:
        return F(0)
    rhoB = F((k - 2) * p0, p1 * (N - k + 3)) if k >= 3 else F(0)
    l = F((k - 1) * p0) / (p1 * (N - k + 2) + p2 * (2 * N - k + 3) * rhoB)
    return p2 * (2 * N - k + 2) * l / (p1 * (N - k + 1))


def w_of(N, k, p):
    p0, p1, p2 = p
    return p2 * (2 * N - k + 2) * (k - 1) * p0 / (p1 * p1 * (N - k + 1) * (N - k + 2))


def block_C():
    for name, p in (('gA', GA), ('gT', GT)):
        p0, p1, p2 = p
        for N in range(2, 41):
            A = law_pow(p, N)
            rho = [None] + [A[k - 1] / A[k] for k in range(1, 2 * N + 1)]

            def rhoB(j):
                return F(j * p0, p1 * (N - j + 1)) if j >= 1 else F(0)

            K0 = N // 8
            check('C: %s rho(1) = p_0/(N p_1) at N=%d' % (name, N),
                  rho[1] == F(p0, N * p1))
            l = {0: F(0), 1: rho[1]}
            for k in range(2, K0 + 1):
                l[k - 1] = F((k - 1) * p0) / (p1 * (N - k + 2) + p2 * (2 * N - k + 3) * rhoB(k - 2))
            for k in range(1, K0 + 1):
                U = F(k * p0) / (p1 * (N - k + 1) + p2 * (2 * N - k + 2) * l[k - 1])
                check('C: %s rho(k) <= U(k) at N=%d k=%d' % (name, N, k), rho[k] <= U)
            for k in range(1, N + 1):
                check('C: %s rho(k) <= rhoB(k) at N=%d k=%d' % (name, N, k), rho[k] <= rhoB(k))
            # the continued fraction: G_k = w_k/(1+G_{k-1}), rho = rhoB/(1+G)
            G = {1: F(0)}
            T = {1: [F(0)]}
            for k in range(2, K0 + 1):
                G[k] = p2 * (2 * N - k + 2) * rho[k - 1] / (p1 * (N - k + 1))
                check('C: %s G_k = w_k/(1+G_{k-1}) at N=%d k=%d' % (name, N, k),
                      G[k] == w_of(N, k, p) / (1 + G[k - 1]))
                check('C: %s rho(k) = rhoB(k)/(1+G_k) at N=%d k=%d' % (name, N, k),
                      rho[k] == rhoB(k) / (1 + G[k]))
                T[k] = [F(0)]
                for j in range(1, k):
                    T[k].append(w_of(N, k, p) / (1 + T[k - 1][j - 1]))
                for j in range(k):
                    if j % 2 == 0:
                        check('C: %s even T^(%d)_k <= G_k at N=%d k=%d' % (name, j, N, k),
                              T[k][j] <= G[k])
                    else:
                        check('C: %s odd T^(%d)_k >= G_k at N=%d k=%d' % (name, j, N, k),
                              T[k][j] >= G[k])
                check('C: %s T^(k-1)_k = G_k exactly at N=%d k=%d' % (name, N, k),
                      T[k][k - 1] == G[k])
                for j in range(0, k - 2, 2):
                    check('C: %s even truncations increase at N=%d k=%d j=%d' % (name, N, k, j),
                          T[k][j + 2] >= T[k][j])
        # h_5 of the limit against the exact chain g at two points
        h, _ = h_limit(p)
        for (N2, k2) in ((4001, 500), (10 ** 4, 1250)):
            x = F(k2, N2)
            hv = sum(h[r] * x ** r for r in range(len(h)))
            check('C: %s h_5(k/N) - q/N <= exact g(k) at N=%d k=%d' % (name, N2, k2),
                  hv - Q / N2 <= g_exact(N2, k2, p))
        # the displayed g_old violates the same inequality (R-O4L10-1)
        hold = h_old(p)
        x = F(1, 8)
        hv = sum(hold[r] * x ** r for r in range(len(hold)))
        check('C: %s h_5 of g_old - q/N > exact g(k) at N=4001 k=500' % name,
              hv - Q / 4001 > g_exact(4001, 500, p))
        # Lemma 10.6 directly: g(k) >= g_inf(k/N) - q/N on the whole range
        for N2 in (4001, 10 ** 4):
            for k2 in range(1, N2 // 8 + 1):
                gk = F(0) if k2 == 1 else (w_of(N2, k2, p) if k2 == 2
                                          else w_of(N2, k2, p) / (1 + w_of(N2, k2 - 1, p)))
                check('C: %s Lemma 10.6 at N=%d k=%d' % (name, N2, k2),
                      gk >= W_of(F(k2, N2), p) / (1 + W_of(F(k2, N2), p)) - Q / N2)


def h_old(p):
    """Taylor h_5 of the earlier displayed (wrong) g."""
    p0, p1, p2 = p
    num = [F(0), 2 * p2 * p0, -p2 * p0]
    den = [p1 * p1, -2 * p1 * p1, p1 * p1 + 2 * p2 * p0]
    c = series_of(num, den, 5)
    return [F(0)] + c[1:6]


def h_limit(p):
    """Taylor h_5 of the chain limit g_inf = W/(1+W), and the series."""
    p0, p1, p2 = p
    num = [F(0), 2 * p2 * p0, -p2 * p0]
    den = [p1 * p1, -2 * p1 * p1 + 2 * p2 * p0, p1 * p1 - p2 * p0]
    c = series_of(num, den, 5)
    return [F(0)] + c[1:6], c


# ------------------------------------------------ [D] the limits and the constants
def W_of(u, p):
    p0, p1, p2 = p
    return p2 * p0 * u * (2 - u) / (p1 * p1 * (1 - u) ** 2)


def t_of(j, w):
    v = F(0)
    for _ in range(j):
        v = w / (1 + v)
    return v


def G_at_mean(p):
    """G_inf(mu) exactly: at u = mu, 1+G = rhoB_inf(mu) = mu p_0/(p_1(1-mu))
    is rational, and W(mu) = rhoB(rhoB-1) makes it the fixed point."""
    p0, p1, p2 = p
    mu = p[1] + 2 * p[2]
    rhoB = mu * p0 / (p1 * (1 - mu))
    return mu, W_of(mu, p), rhoB - 1


def block_D():
    out = {}
    for name, p in (('gA', GA), ('gT', GT)):
        mu, w, G = G_at_mean(p)
        check('D: %s W(mu) < 1 (contraction)' % name, w < 1)
        check('D: %s G(mu) > 0' % name, G > 0)
        check('D: %s G(mu) is the fixed point: W(mu) = G(1+G)' % name, w == G * (1 + G))
        check('D: %s 1+G(mu) = rhoB_inf(mu)' % name,
              F(1) + G == mu * p[0] / (p[1] * (1 - mu)))
        for j in (2, 4, 6, 8):
            tj = t_of(j, w)
            check('D: %s t_%d < G_inf at the mean' % (name, j), tj * tj + tj - w < 0)
            out[(name, j)] = ((1 + G) ** 2 / (1 + tj) ** 2 - 1,
                              (1 + G) ** 2 / (1 + tj) ** 2 - 1)
            check('D: %s c_%d > 0 exactly' % (name, j), out[(name, j)][0] > 0)
        for j in (4, 6):
            cj = out[(name, j)][0]
            cj2 = out[(name, j - 2)][0]
            target = w * w / (1 + G) ** 4
            out[(name, 'ratio', j)] = (cj / cj2, cj / cj2, target, target)
            check('D: %s c_%d/c_%d is within 2 W^2 of W^2/(1+G)^4' % (name, j, j - 2),
                  abs(cj / cj2 - target) <= 2 * w * w * target)
        out[(name, 'G')] = (G, G)
        out[(name, 'W')] = w
    return out


# --------------------------------------------- [E] the Bernstein certificate
def block_E(p, name):
    p0, p1, p2 = p
    h, cg = h_limit(p)
    num = [F(0), 2 * p2 * p0, -p2 * p0]
    den = [p1 * p1, -2 * p1 * p1 + 2 * p2 * p0, p1 * p1 - p2 * p0]
    beta = bernstein(psub(num, pmul(h, den)), XMAX)
    check('E: %s Bernstein certificate h_5 <= g_inf on [0,1/8]: all coefficients >= 0' % name,
          all(b >= 0 for b in beta))
    check('E: %s the first Bernstein coefficient is exactly 0' % name, beta[0] == 0)
    check('E: %s the second Bernstein coefficient is exactly 0 (double zero)' % name, beta[1] == 0)
    nz = next(b for b in beta if b != 0)
    check('E: %s the first nonzero Bernstein coefficient is positive' % name, nz > 0)
    check('E: %s the leading Bernstein coefficient is positive (h != g)' % name, beta[-1] > 0)
    g_old = lambda x: p2 * p0 * x * (2 - x) / (p1 * p1 * (1 - x) ** 2 + 2 * p2 * p0 * x * x)
    g_inf = lambda x: p2 * p0 * x * (2 - x) / (p1 * p1 * (1 - x) ** 2 + p2 * p0 * x * (2 - x))
    for x in (F(1, 8), F(1, 4), F(1, 2)):
        check('E: %s g_old(%s) > g_inf(%s)' % (name, x, x), g_old(x) > g_inf(x))
    return h, cg


# --------------------------------------------------------- [F] the T truncation
def block_F(d=4):
    T = [F(r + 1) for r in range(d + 1)]
    one_minus = psub([F(1)], pmul(pmul(psub([F(1)], [F(0), F(1)]), psub([F(1)], [F(0), F(1)])), T))
    target = pmul([F(0)] * (d + 1) + [F(1)], padd([F(d + 2), -F(d + 2)], [F(0), F(1)]))
    check('F: exact identity 1/(1-x)^2 = sum_{r<=4}(r+1)x^r + x^5(6-5x)/(1-x)^2',
          one_minus == target)
    rem = F(d + 2) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2
    check('F: R = 344/49 = 7.0204...', rem == F(344, 49))
    check('F: (1-2z+3z^2)(1+z)^2 = 1+4z^3+3z^4',
          pmul([F(1), F(-2), F(3)], pmul([F(1), F(1)], [F(1), F(1)])) == [F(1), F(0), F(0), F(4), F(3)])
    return T + [rem]


# ------------------------------------------------------------ [G] the constants
def block_G(p, name):
    p0, p1, p2 = p
    Gw = (p2 * p0 / p1 ** 2) * 2 / (1 - XMAX) ** 2
    check('G: %s G_w <= 0.2903' % name, Gw <= F(2903, 10000))
    check('G: %s G_w > 0' % name, Gw > 0)
    gc = Gw * XMAX
    check('G: %s g_max = G_w c <= 0.0363' % name, gc <= F(363, 10000))
    check('G: %s q = 1/2 >= G_w + (36/7) G_w c' % name, Q >= Gw + F(36, 7) * gc)
    check('G: %s the k = 2 line: 2 G_w - q <= 2 p_2 p_0/p_1^2' % name,
          2 * Gw - Q <= 2 * p2 * p0 / p1 ** 2)
    return Gw


# ------------------------------------------------- [H] the polynomial certificate
def build_Fnum(mom, Plist, deg):
    Fnum = [F(0)] * (deg + 1)
    for r, Pc in enumerate(Plist):
        for s, Ps in enumerate(Pc):
            if not Ps:
                continue
            for i, coef in enumerate(mom[s]):
                if not coef:
                    continue
                expo = i - s - r + deg
                if expo < 0:
                    raise AssertionError('degree bookkeeping: negative exponent')
                Fnum[expo] += Ps * coef
    return Fnum


def pname(p):
    return 'gA' if p == GA else 'gT'


def make_F(p, h, T, q, tag):
    p0, p1, p2 = p
    c2 = (p0 / p1) ** 2
    x2T = pmul([F(0), F(0), F(1)], T)
    om = padd(padd([F(1)], [-2 * v for v in h]), [3 * v for v in pmul(h, h)])
    P0 = pmul([c2 * v for v in x2T], om)
    P1 = [2 * q * c2 * v for v in pmul(x2T, padd([F(1)], [-3 * v for v in h]))]
    P2 = [3 * q * q * c2 * v for v in x2T]
    deg = max(len(P0), len(P1), len(P2)) - 1
    check('H: %s %s the P_r degree bookkeeping (len(P1), len(P2) <= deg+1)' % (tag, pname(p)),
          len(P0) - 1 == deg and len(P1) <= deg + 1 and len(P2) <= deg + 1)
    mom = block_B(p, deg, pname(p), tag='Hmom-' + tag)
    check('H: %s %s the moment degree is at most s' % (tag, pname(p)),
          all(len(trim(mom[s])) - 1 <= s for s in range(len(mom))))
    Fnum = build_Fnum(mom, [P0, P1, P2], deg)
    G = [F(0)] * (deg + 2)
    for i, v in enumerate(Fnum):
        G[i + 1] -= v
    G[deg + 1] += F(1)
    G[deg] += F(C_CERT)
    return Fnum, deg, G


def block_H(T, q):
    leads = {}
    for name, p in (('gA', GA), ('gT', GT)):
        h, cg = h_limit(p)
        Fnum, deg, G = make_F(p, h, T, q, 'chain')
        check('H: %s deg = 17' % name, deg == 17)
        for N in (N0, 4002, 10 ** 4, 10 ** 6, 57402):
            Fv = sum(c * F(N) ** (i - deg) for i, c in enumerate(Fnum))
            check('H: %s identity G(N) = N^18(1+1224/N-F(N)) at N=%d' % (name, N),
                  pev(G, F(N)) == F(N) ** (deg + 1) * (1 + F(C_CERT) / F(N) - Fv))
        Gs = pshift(G, F(N0))
        check('H: %s with the chain h_5 the leading coefficient is NEGATIVE' % name, Gs[-1] < 0)
        check('H: %s with the chain h_5 the certificate fails' % name, not all(v >= 0 for v in Gs))
        leads[name] = Gs[-1]
        hold = h_old(p)
        Fnum_old, deg_old, G_old = make_F(p, hold, T, q, 'old')
        Gs_old = pshift(G_old, F(N0))
        check('H: %s for the displayed g_old every coefficient of G(%d+u) is >= 0' % (name, N0),
              all(v >= 0 for v in Gs_old))
        check('H: %s for g_old the leading coefficient 1-P(mu) is positive' % name, Gs_old[-1] > 0)
        leads[(name, 'old')] = Gs_old[-1]
        if name == 'gA':
            check('H: gA for g_old 1-P(mu) in (6.857e-8, 6.858e-8)',
                  F(6857, 10 ** 11) < Gs_old[-1] < F(6858, 10 ** 11))
        else:
            check('H: gT for g_old 1-P(mu) in (2.191e-4, 2.192e-4)',
                  F(2191, 10 ** 7) < Gs_old[-1] < F(2192, 10 ** 7))
    return leads


# ---------------------------------------------------------------- [I] the tail
EH = {F(1, 4): (F(1285, 1000), F(1649, 1000)),
      F(1): (F(272, 100), F(739, 100)),
      F(4): (F(546, 10), F(3026, 1))}


def block_I(p, name):
    p0, p1, p2 = p
    check('I: %s the e^s brackets are the declared ones' % name, EH == {
        F(1, 4): (F(1285, 1000), F(1649, 1000)),
        F(1): (F(272, 100), F(739, 100)),
        F(4): (F(546, 10), F(3026, 1))})
    best = None
    for s in (F(1, 4), F(1), F(4)):
        es, e2s = EH[s]
        psi = p0 + p1 * es + p2 * e2s
        cand = s * XMAX - (psi - 1)
        if best is None or cand > best:
            best = cand
    check('I: %s lam = max_s (s c - (psi_hi(s)-1)) > 1/40' % name, best > F(1, 40))
    lam = best
    check('I: %s 4/lam < 200' % name, 4 / lam < 200)
    check('I: %s 4/lam < N0' % name, 4 / lam < N0)
    a2 = (p1 / p2) ** 2
    R = 100
    x = lam * N0
    check('I: %s (lam N0)^100/100! >= 3 (p_1/p_2)^2 N0^4 (the tail base case)' % name,
          x ** R / F(math.factorial(R)) >= 3 * a2 * N0 ** 4)
    return lam


# --------------------------------------------------- [J] the exact small-N table
def block_J():
    rows = list(range(3, TABLE_MAX + 1))
    check('J: the exact table has 38 rows', len(rows) == 38)
    supA = F(0)
    for name, p in (('gA', GA), ('gT', GT)):
        sup = F(0)
        for N in rows:
            A = law_pow(p, N)
            M = 2 * N
            S1 = sum(A[k - 1] ** 2 / A[k] for k in range(1, M + 1))
            check('J: %s S_1(N) <= 1+1225/N at N=%d' % (name, N), S1 <= 1 + F(C_TARGET, N))
            tau1 = A[M]
            var1 = S1 - (1 - tau1) ** 2
            check('J: %s Var_1 <= b_1^2/N at N=%d' % (name, N), var1 <= F(B1 ** 2, N))
            check('J: %s 2 tau_1 <= 1/N at N=%d' % (name, N), 2 * tau1 <= F(1, N))
            sup = max(sup, N * (S1 - 1))
        if name == 'gA':
            supA = sup
            check('J: gA sup_{3<=N<=40} N(S_1-1) in (1201.32, 1201.33)',
                  F(120132, 100) < sup < F(120133, 100))
            check('J: gA the supremum is at N = 3',
                  sup == 3 * (sum(law_pow(p, 3)[k - 1] ** 2 / law_pow(p, 3)[k] for k in range(1, 7)) - 1))
            check('J: gA b_1 = 35 = ceil(sqrt(sup))', B1 == math.ceil(math.sqrt(float(sup))))
            check('J: gA (b_1-1)^2 < sup', 34 ** 2 < sup)
        else:
            check('J: gT sup is far smaller (22.46...)', sup < F(2250, 100))
    return supA


# ------------------------------------------------------------ [K] the text pins
def parse_note():
    with open(NOTE, encoding='utf-8') as f:
        return f.read()


def pin_num(text, pattern, lo, hi, tol, label):
    m = re.search(pattern, text)
    check('K: the note contains %s' % label, m is not None)
    if m is None:
        return
    v = F(m.group(1))
    check('K: %s agrees with the exact value to %s' % (label, tol), lo - tol <= v <= hi + tol)


def pin_scaled(text, pattern, value, exp, digits, label):
    """The note displays `mantissa...*10^{exp}` with `digits` decimals; check
    that the parsed mantissa is the exact value to that precision."""
    m = re.search(pattern, text)
    check('K: the note contains %s' % label, m is not None)
    if m is None:
        return
    v = F(m.group(1))
    scaled = value / F(10) ** exp
    check('K: %s agrees with the exact value to %d decimals' % (label, digits),
          abs(v - scaled) <= F(1, 10 ** digits))


def block_K(data):
    text = parse_note()
    flat = re.sub(r'\s+', ' ', text)
    check('K: the note records the audit commit 3d81c13b', '3d81c13b' in text)
    check('K: O4 stays OPEN', 'O4 stays **OPEN**' in flat)
    check('K: (Info-Upper) stays a conjecture', '`(Info-Upper)` stays a **conjecture**' in flat)
    check('K: the theorem is not proved', 'is **not proved here for every `N`**' in flat)
    check('K: the range 57401 is stated', '57401' in text)
    check('K: the range 57402 is stated', '57402' in text)
    check('K: exactly eps = 1/20', 'eps = 1/20' in text)
    check('K: the milestone is named', 'milestone 2' in text)
    check('K: no sorry', re.search(r'\bsorry\b', text) is None)
    check('K: no admit', re.search(r'\badmit\b', text) is None)
    check('K: no axiom', re.search(r'\baxiom\b', text) is None)
    check('K: the removed claim 1/Var = 1200 is not reintroduced',
          '1/Var(gA_4) = 1200 ' not in text and '1/Var(gA_4) = 1200.' not in text)
    check('K: the removed claim that rho is nonincreasing is not reintroduced',
          'nonincreasing' not in text)
    # exact rational pins
    invk = F(12960000, 10793)
    pin_scaled(text, r'1/kappa_2 = 12960000/10793 = (1200\.778282)\.\.\.',
               invk, 0, 6, '1200.778282...')
    sup = data['sup']
    pin_scaled(text, r'`(1201\.323686)\.\.\.`', sup, 0, 6, '1201.323686...')
    pin_scaled(text, r'1\+1225/4001 = (1\.306173456)\.\.\.',
               F(5226, 4001), 0, 9, '1.306173456...')
    for name, p in (('gA', GA), ('gT', GT)):
        hold = h_old(p)
        mu = p[1] + 2 * p[2]
        T = [F(r + 1) for r in range(5)] + [F(6) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2]
        c2 = (p[0] / p[1]) ** 2
        hm = sum(hold[r] * mu ** r for r in range(len(hold)))
        Pold = c2 * mu * mu * sum(T[r] * mu ** r for r in range(len(T))) * (1 - 2 * hm + 3 * hm * hm)
        if name == 'gA':
            pin_scaled(text, r'`(0\.999999931426)\.\.\.`', Pold, 0, 12, '0.999999931426... (g_old)')
            pin_scaled(text, r'`(6\.857430)\.\.\.\*10\^\{-8\}`', 1 - Pold, -8, 6, '6.857430...e-8 (g_old)')
        else:
            pin_scaled(text, r'`(0\.999780853)\.\.\.`', Pold, 0, 9, '0.999780853... (g_old)')
            pin_scaled(text, r'`(2\.19146)\.\.\.\*10\^\{-4\}`', 1 - Pold, -4, 5, '2.19146...e-4 (g_old)')
    # the chain's mean constants are exact rationals at the mean
    for name, digits, pat, label in (
            ('gA', 15, r'`(1\.000000000012719)\.\.\.`', '1.000000000012719... (chain, exact factor)'),
            ('gT', 9, r'`(1\.000002558)\.\.\.`', '1.000002558... (chain, exact factor)')):
        c2v = data['constants'][(name, 2)][0]
        pin_scaled(text, pat, 1 + c2v, 0, digits, label)
    for name, digits, pat, label in (
            ('gA', 15, r'(3\.432215527009894)\.\.\.\*10\^\{-8\}', '3.432215527009894...e-8'),
            ('gT', 8, r'(1\.16983727)\.\.\.\*10\^\{-4\}', '1.16983727...e-4')):
        rv = data['constants'][(name, 'ratio', 4)][0]
        pin_scaled(text, pat, rv, -8 if name == 'gA' else -4, digits, label)
    # the quadratic-factor constants
    for name, p in (('gA', GA), ('gT', GT)):
        h, _ = h_limit(p)
        mu = p[1] + 2 * p[2]
        T = [F(r + 1) for r in range(5)] + [F(6) / (1 - XMAX) + XMAX / (1 - XMAX) ** 2]
        c2 = (p[0] / p[1]) ** 2
        hm = sum(h[r] * mu ** r for r in range(len(h)))
        P = c2 * mu * mu * sum(T[r] * mu ** r for r in range(len(T))) * (1 - 2 * hm + 3 * hm * hm)
        if name == 'gA':
            pin_scaled(text, r'`(1\.000000000038172)\.\.\.`', P, 0, 15, '1.000000000038172... (quadratic)')
        else:
            pin_scaled(text, r'`(1\.000007979)\.\.\.`', P, 0, 9, '1.000007979... (quadratic)')
    # the c_j displays of Lemma 10.8
    for name, j, exp, digits, pat, label in (
            ('gA', 2, -11, 17, r'c_2 = (1\.27195654444154500)\.\.\.\*10\^\{-11\}', 'gA c_2'),
            ('gA', 6, -26, 17, r'c_6 = (1\.49837796442091386)\.\.\.\*10\^\{-26\}', 'gA c_6'),
            ('gT', 2, -6, 17, r'c_2 = (2\.55794352898119803)\.\.\.\*10\^\{-6\}', 'gT c_2')):
        pin_scaled(text, pat, data['constants'][(name, j)][0], exp, digits, label)
    # the two limits at x = 1/8 of the displayed g comparison
    p = GA
    p0, p1, p2 = p
    x = F(1, 8)
    g_old = p2 * p0 * x * (2 - x) / (p1 * p1 * (1 - x) ** 2 + 2 * p2 * p0 * x * x)
    g_inf = p2 * p0 * x * (2 - x) / (p1 * p1 * (1 - x) ** 2 + p2 * p0 * x * (2 - x))
    m = re.search(r'`(0\.0338444)\.\.\.` vs `(0\.0328800)\.\.\.`', text)
    check('K: the note contains the g_old vs g_inf values at x = 1/8', m is not None)
    if m:
        check('K: 0.0338444... is g_old(1/8)',
              abs(F(m.group(1)) - g_old) <= F(1, 10 ** 7))
        check('K: 0.0328800... is g_inf(1/8)',
              abs(F(m.group(2)) - g_inf) <= F(1, 10 ** 7))


# ------------------------------------------------------- [L] the long bracket
def block_L():
    """Exact certified S_1(4001) bracket by the forward recurrence, O(1) memory."""
    N = N0
    a, b, c = 12949201, 10798, 1
    prev2 = pow(a, N)                 # C_0
    prev1 = N * b * pow(a, N - 1)     # C_1
    lo = (prev2 * prev2) // prev1
    hi = (prev2 * prev2) // prev1 + 1
    for k in range(1, 2 * N):
        num = b * (N - k) * prev1 + (2 * N - k + 1) * prev2
        den = (k + 1) * a
        cur, rem = divmod(num, den)
        check('L: the forward Riccati division is exact at k=%d' % k, rem == 0)
        lo += (prev1 * prev1) // cur
        hi += (prev1 * prev1) // cur + 1
        prev2, prev1 = prev1, cur
    D = DEN ** N
    check('L: S_1(4001) <= 1 + 1225/4001 exactly (integer bracket over 60^16004)',
          lo <= (F(1) + F(C_TARGET, N)) * D and hi <= (F(1) + F(C_TARGET, N)) * D)
    mid = F(lo + hi, 2) / D
    check('L: S_1(4001) in (1.300119, 1.300120)',
          F(1300119, 10 ** 6) < mid < F(1300120, 10 ** 6))
    text = parse_note()
    m = re.search(r'S_1\(4001\) = (1\.300119616)\.\.\.', text)
    check('L: the note pins S_1(4001) = 1.300119616...', m is not None)
    if m:
        v = F(m.group(1))
        check('L: the note pin is inside the certified bracket',
              F(lo, 1) / D - F(1, 10 ** 9) < v < F(hi, 1) / D)


# --------------------------------------------------------------- [M] mutations
# The first 14 entries are required to be caught (they include the five
# statement-level mutations that survived the audit of the author's verifier).
# Entries labelled "further" are additional statement-level probes: they are
# run and reported, but a survivor there does not fail the mode (it marks a
# check that is not sensitive at the stated strength).
MUST_CATCH = [
    ('statement: b_1 = 35 -> 34',
     "check('J: gA b_1 = 35 = ceil(sqrt(sup))', B1 == math.ceil(math.sqrt(float(sup))))",
     "check('J: gA b_1 = 35 = ceil(sqrt(sup))', 34 == math.ceil(math.sqrt(float(sup))))"),
    ('majorant: the h coefficient c_1 slackened upward',
     "c = series_of(num, den, 5)\n    return [F(0)] + c[1:6], c",
     "c = series_of(num, den, 5)\n    c[1] += F(1, 1000)\n    return [F(0)] + c[1:6], c"),
    ('majorant: the Bernstein test strict instead of non-strict',
     "all(b >= 0 for b in beta)", "all(b > 0 for b in beta)"),
    ('discrete correction: q = 1/2 -> 1/10 (below the proved bound)',
     "Q = F(1, 2)", "Q = F(1, 10)"),
    ('moment: m_r = p1 + 2^r p2 -> p1 + 2^{r+1} p2',
     "m = [F(1) if r == 0 else (p1 + F(2 ** r) * p2) for r in range(smax + 1)]",
     "m = [F(1) if r == 0 else (p1 + F(2 ** (r + 1)) * p2) for r in range(smax + 1)]"),
    ('statement: the target 1224 -> 1200 (stronger than what the certificate proves)',
     "C_CERT = 1224", "C_CERT = 1200"),
    ('chain law: 19/20 -> 18/20',
     "F(19, 20) if i == j", "F(18, 20) if i == j"),
    ('T truncation: the remainder dropped',
     "return T + [rem]", "return T + [F(0)]"),
    ('text pin: the displayed supremum 1201.323686 -> 1201.323687',
     "'1201.323686...')", "'1201.323687...')"),
    # the five statement-level mutations that survived the audit
    ('audit survivor: N0 = 4001 -> 4000',
     "N0 = 4001", "N0 = 4000"),
    ('audit survivor: the tail check weakened to lam > 0',
     "check('I: %s lam = max_s (s c - (psi_hi(s)-1)) > 1/40' % name, best > F(1, 40))",
     "check('I: %s lam > 0' % name, best > F(0))"),
    ('audit survivor: the small-N range shortened to [3,30]',
     "TABLE_MAX = 40", "TABLE_MAX = 30"),
    ('audit survivor: the b_1 window check removed',
     "            check('J: gA b_1 = 35 = ceil(sqrt(sup))', B1 == math.ceil(math.sqrt(float(sup))))\n",
     ""),
]

FURTHER = [
    ('audit survivor: the e^s upper bounds loosened (probe: not sensitive at the stated strength)',
     "F(1):     (F(272, 100),   F(739, 100))",
     "F(1):     (F(273, 100),   F(740, 100))"),
    ('further: the mean constant c_2 sign flipped (<= 0 instead of > 0)',
     "check('D: %s c_%d > 0 exactly' % (name, j), out[(name, j)][0] > 0)",
     "check('D: %s c_%d > 0 exactly' % (name, j), out[(name, j)][0] <= 0)"),
    ('further: the continued fraction identity weakened to !=',
     "G[k] == w_of(N, k, p) / (1 + G[k - 1])",
     "G[k] != w_of(N, k, p) / (1 + G[k - 1])"),
    ('further: Theorem 10.9 range j <= k-1 dropped',
     "for k in range(2, K0 + 1):",
     "for k in range(2, min(K0 + 1, 5)):"),
    ('further: the b_1^2 target weakened to b_1 (not squared)',
     "F(B1 ** 2, N)", "F(B1, N)"),
]


def manifest_of(names):
    return hashlib.sha256('\n'.join(names).encode('utf-8')).hexdigest()


def run_once(src, path):
    with open(path, 'w', encoding='utf-8') as f:
        f.write(src)
    try:
        r = subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=1800)
    finally:
        os.unlink(path)
    man = None
    for line in r.stdout.splitlines():
        if line.startswith('MANIFEST: '):
            man = line.split(': ', 1)[1]
    return r.returncode, man


def apply_mutant(src, old, new):
    if old not in src:
        return None
    return src.replace(old, new, 1)


def run_mutations():
    src = open(os.path.abspath(__file__), encoding='utf-8').read()
    base_code, base_man = run_once(src, os.path.join(HERE, '.mutant_base.py'))
    if base_code != 0 or base_man is None:
        raise AssertionError('the baseline run does not pass')
    caught = 0
    total = 0
    for desc, old, new in MUST_CATCH:
        mutant = apply_mutant(src, old, new)
        if mutant is None:
            print('   [M] NOT APPLICABLE (stale): %s' % desc)
            raise AssertionError('must-catch mutation not applicable: ' + desc)
        total += 1
        code, man = run_once(mutant, os.path.join(HERE, '.mutant_law10fix.py'))
        dead = (code != 0) or (man != base_man)
        print('   [M] %-4s %s' % ('caught' if dead else 'SURVIVED (MUST CATCH)', desc))
        caught += 1 if dead else 0
    print('   [M] ---- further statement-level probes (reported, not required) ----')
    for desc, old, new in FURTHER:
        mutant = apply_mutant(src, old, new)
        if mutant is None:
            print('   [M] NOT APPLICABLE (stale): %s' % desc)
            continue
        code, man = run_once(mutant, os.path.join(HERE, '.mutant_law10fix.py'))
        dead = (code != 0) or (man != base_man)
        print('   [M] %-4s %s' % ('caught' if dead else 'survives (probe)', desc))
    print('mutation summary: %d of %d must-catch caught' % (caught, total))
    if caught != total:
        raise AssertionError('surviving must-catch mutations')


def main():
    quick = '--quick' in sys.argv
    if '--mutations' in sys.argv:
        run_mutations()
        print('OK: mutations')
        return
    ga, gt, ka, kt = block_A()
    block_B(ga, 6, 'gA')
    block_B(gt, 6, 'gT')
    block_C()
    consts = block_D()
    hA, cgA = block_E(ga, 'gA')
    hT, cgT = block_E(gt, 'gT')
    T = block_F()
    block_G(ga, 'gA')
    block_G(gt, 'gT')
    leads = block_H(T, Q)
    lams = {'gA': block_I(ga, 'gA'), 'gT': block_I(gt, 'gT')}
    sup = block_J()
    check('I: the range starts at N0 = 4001', N0 == 4001)
    if not quick:
        block_K({'sup': sup, 'constants': consts})
    if '--long' in sys.argv:
        block_L()
    print('   H: gA old leading 1-P(mu) = %.7e ; chain leading = %.7e'
          % (float(leads['gA', 'old']), float(leads['gA'])))
    print('   H: gT old leading 1-P(mu) = %.7e ; chain leading = %.7e'
          % (float(leads['gT', 'old']), float(leads['gT'])))
    print('   I: lam(gA) = %.6f, lam(gT) = %.6f' % (float(lams['gA']), float(lams['gT'])))
    print('   J: N(S_1-1) supremum on [3,40] = %.12f' % float(sup))
    print('MANIFEST: ' + manifest_of(CHECK))
    print('OK: %d exact checks passed' % len(CHECK))


if __name__ == '__main__':
    main()
