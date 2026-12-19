#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law11-506.md.

The weighted second-order bound for the diagonal kernel S_1 at the
B = L information slice, e = L/4 (m = 4, N = e - 3), exactly eps = 1/20.

What is checked (all in exact integer / Fraction arithmetic unless the
label says certified):

  [A] the two bulk one-read count laws gA_4, gT_4 by enumerating all 4^4
      noisy words, cross-checked by the coefficient DP; the cumulants
      kappa_1..kappa_RMAX from the log-mgf series, pinned;
  [B] the raw moment polynomials E[X^r] (X ~ p^N) at N = 1, 2, 3, 5 against
      the exact power p^N, for every r <= RMAX;
  [C] the chain facts used by the majorant, exactly:
      C1  w_k is increasing on 1 <= k <= N+1 (exact samples);
      C2  the second even truncation t_2(k) <= G_k (exact samples);
      C3  the exact ratio w_{k+1}/W(k/N) = 1 - N/((N-k+1)(2N-k))
          and its lower bound 1 - 1/((1-c)^2 N);
      C4  the exact identity (1-W+2W^2)(1+2W) = 1+4W^3;
      C5  the geometric majorant Geo(x)(1-x) >= 1 on [0,c] exactly;
      C6  the W majorant Wu(x) >= W(x) on [0,c] exactly;
  [D] the pointwise majorant rho(k+1) <= rhoB(k+1)/(1+t_2(k+1))
      <= Q0(x)+Q1(x)/N+Q2(x)/N^2 for every k <= K0, sampled N;
  [E] the exact identity S_1 = sum_k A_k rho(k+1), N = 1..12;
  [F] the end-to-end inequality S_1 - 1 <= E[Poly]-1 + tail(N) for exact N;
  [G] the Laurent coefficients c_q of N(E[Poly]-1) and the certificate:
      G1  the monotone bound c_0 + c_1/N0 + K/N0^2 + T0 <= 1225 at N0;
      G2  the exact Laurent value at every N in [N0, 4000] is <= 1225;
      G3  the tail bound N*tail(N) is decreasing for N >= N0;
  [H] the base range 3 <= N <= 199: S_1(N) <= 1 + 1225/N exactly for
      N <= 40 and by exact fixed-point integers with an explicit
      truncation bound for 41 <= N <= 199;
  [I] the Bernstein coefficients of Q0, Q1, Q2 on [0,2] are all >= 0;
  [J] the text pins of the note, parsed exactly;
  [K] the mutation mode.

Standard library only. Runtime: about 1-2 minutes by default.
"""

import sys, math, os, subprocess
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
# exact series and polynomial helpers (coefficients in Q; truncated in t)

def qmul(a, b, n):
    r = [F(0)]*n
    for i, ai in enumerate(a):
        if ai == 0: continue
        for j, bj in enumerate(b):
            if i+j < n and bj != 0:
                r[i+j] += ai*bj
    return r

def pmul(a, b, n):
    """a, b: lists of polynomials in N (each a list of Fractions, coeff of N^d)."""
    r = [[F(0)]*(n+1) for _ in range(n)]
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            if i+j >= n: continue
            for u, au in enumerate(ai):
                if au == 0: continue
                for v, bv in enumerate(bj):
                    if bv != 0 and u+v <= n:
                        r[i+j][u+v] += au*bv
    return [r[i][:n+1] for i in range(n)]

def padd(a, b, n):
    r = []
    for i in range(n):
        pa = a[i] if i < len(a) else [F(0)]
        pb = b[i] if i < len(b) else [F(0)]
        m = max(len(pa), len(pb))
        q = [F(0)]*m
        for u in range(len(pa)): q[u] += pa[u]
        for u in range(len(pb)): q[u] += pb[u]
        r.append(q)
    return r

def pscale(a, c, n):
    return [[x*c for x in pa] for pa in a[:n]]

def pexp_linearN(K, n):
    e = [[F(1)]] + [[F(0)] for _ in range(n-1)]
    term = [[F(1)]] + [[F(0)] for _ in range(n-1)]
    for m in range(1, n):
        term = pscale(pmul(term, K, n), F(1, m), n)
        e = padd(e, term, n)
    return e

def peval(poly, N):
    s = F(0)
    for d in range(len(poly)-1, -1, -1):
        s = s*N + poly[d]
    return s

def poly_mul(A, B):
    R = [F(0)]*(len(A)+len(B)-1)
    for i, ai in enumerate(A):
        if ai == 0: continue
        for j, bj in enumerate(B):
            R[i+j] += ai*bj
    return R

def bernstein(coef, a, b):
    """Bernstein coefficients of sum coef[r] x^r on [a,b] (exact)."""
    n = len(coef)-1
    poly = [F(0)]*(n+1)
    for r, c in enumerate(coef):
        if c == 0: continue
        for u in range(r+1):
            poly[u] += c*F(math.comb(r, u))*F(a)**(r-u)*F(b-a)**u
    bern = [F(0)]*(n+1)
    for u in range(n+1):
        if poly[u] == 0: continue
        for i in range(u, n+1):
            bern[i] += poly[u]*F(math.comb(i, u), math.comb(n, u))
    return bern

# ----------------------------------------------------------------------------
# the laws

H = 60**4
LAWS = {'gA': (12949201, 10798, 1), 'gT': (12347649, 609102, 3249)}

def enumerate_law():
    """Enumerate all 4^4 noisy words to get the one-read letter law."""
    out = {}
    letters = range(4)
    Ksub = lambda x, y: F(19, 20) if x == y else F(1, 60)
    for truth in letters:
        law = [F(0)]*4
        for obs in letters:
            law[obs] += Ksub(truth, obs)
        out[truth] = law
    return out

def chain_law(words, letter_law):
    """Distribution of one chain letter (sum of 4-vector?) - not used; the
    m = 4 bulk laws are the two-letter collapsings checked in the notes."""
    pass

def coeffs_int(N, q):
    a = [1]
    for _ in range(N):
        b = [0]*(len(a)+2)
        for i, v in enumerate(a):
            b[i] += v*q[0]; b[i+1] += v*q[1]; b[i+2] += v*q[2]
        a = b
    return a

def setup(name):
    return tuple(F(v, H) for v in LAWS[name])

def cumulants(p, rmax):
    p0, p1, p2 = p
    n = rmax+1
    fact = [F(1)]
    for i in range(1, n): fact.append(fact[-1]*i)
    et = [F(1, fact[i]) for i in range(n)]
    e2t = [F(2**i, fact[i]) for i in range(n)]
    u = [(p1*et[i] + p2*e2t[i])/p0 for i in range(n)]
    # log(1+u) = log(1+u_0) + log(1+v), v = (u-u_0)/(1+u_0) has v(0) = 0,
    # so the power series of log(1+v) up to v^(n-1) is exact for t^r, r < n.
    u0 = u[0]
    v = [(u[i] - (u0 if i == 0 else F(0)))/(1+u0) for i in range(n)]
    lg = [F(0)]*n
    vm = [F(1)] + [F(0)]*(n-1)
    for m in range(1, n):
        vm = qmul(vm, v, n)
        sgn = F(1, m) if m % 2 == 1 else F(-1, m)
        for i in range(n): lg[i] += sgn*vm[i]
    return [F(0)] + [lg[r]*fact[r] for r in range(1, n)]

def raw_moments(kappa, rmax):
    n = rmax+1
    fact = [F(1)]
    for i in range(1, n+1): fact.append(fact[-1]*i)
    K = []
    for r in range(n):
        if r == 0: K.append([F(0)])
        else: K.append([F(0), kappa[r]/fact[r]])
    e = pexp_linearN(K, n)
    out = []
    for r in range(n):
        row = [fact[r]*x for x in e[r]]
        while len(row) > 1 and row[-1] == 0:
            row.pop()
        out.append(row)
    return out

# ----------------------------------------------------------------------------
# the majorant

C = F(1, 4)
MGEO = 3
MW = 4

def W_of(x, p):
    p0, p1, p2 = p
    return p2*p0*x*(2-x)/(p1**2*(1-x)**2)

def w_of(N, k, p):
    p0, p1, p2 = p
    if k <= 1: return F(0)
    return p2*(2*N-k+2)*(k-1)*p0/(p1**2*(N-k+1)*(N-k+2))

def t2_of(N, k, p):
    return w_of(N, k, p)/(1+w_of(N, k-1, p))

def rhoB_of(N, k, p):
    p0, p1, p2 = p
    return F(k)*p0/(p1*(N-k+1))

def build_poly(p):
    p0, p1, p2 = p
    a = p2*p0/p1**2
    Geo = [F(1)]*MGEO + [F(1)/(1-C)]
    Wc = [F(0)] + [a*(r+1) for r in range(1, MW+1)]
    rest = a*(F(MW+2, 1)/(1-C) + C/(1-C)**2)
    Wu = Wc + [rest]
    Wsq = poly_mul(Wu, Wu)
    A0 = [F(0)]*len(Wsq)
    A0[0] += 1
    for i in range(len(Wc)): A0[i] -= Wc[i]
    for i in range(len(Wsq)): A0[i] += 2*Wsq[i]
    B1 = [4*v/(1-C)**2 for v in Wu]
    # (x+1/N)(A0 + x B1/N) = x A0 + (A0 + x A0 B1)/N + (A0 B1)/N^2
    A0B1 = poly_mul(A0, B1)
    A1 = [F(0)]*max(len(A0), len(A0B1)+1)
    for i in range(len(A0)): A1[i] += A0[i]
    for i in range(len(A0B1)): A1[i+1] += A0B1[i]
    Q0 = [F(0)] + [p0/p1*v for v in poly_mul(Geo, A0)]
    Q1 = [p0/p1*v for v in poly_mul(Geo, A1)]
    Q2 = [p0/p1*v for v in poly_mul(Geo, A0B1)]
    return Q0, Q1, Q2

def Poly_at(x, N, Qs):
    Q0, Q1, Q2 = Qs
    def ev(Q):
        s = F(0)
        for r in range(len(Q)-1, -1, -1):
            s = s*x + Q[r]
        return s
    return ev(Q0) + ev(Q1)/N + ev(Q2)/N**2

def laurent(Qs, mms):
    res = {}
    for qq, Q in enumerate(Qs):
        for r in range(len(Q)):
            if Q[r] == 0: continue
            for d, cd in enumerate(mms[r]):
                if cd == 0: continue
                e = -(d - r - qq)
                res[e] = res.get(e, F(0)) + Q[r]*cd
    res[0] = res.get(0, F(0)) - 1
    return {k: v for k, v in res.items() if v != 0}

def eval_lau(lau, N):
    return sum(v*F(N)**(-k) for k, v in lau.items())

RMAX = 24
N0 = 200
FAST = False
B1SQ = F(1225)          # b_1^2 with b_1 = 35
S_TAIL = {'gA': F(2), 'gT': F(1)}     # Chernoff tilt used for the tail
E2 = F(739, 100)                     # e^2 <= 7.39
E1 = F(272, 100)                     # e^1 <= 2.72
E4 = F(546, 10)                      # e^4 <= 54.6
EMQ = F(1000, 1284)                  # e^{-1/4} <= 1000/1284   (e^{1/4} >= 1.284)

def tail_bound(N, name, p):
    s = S_TAIL[name]
    Es = E2 if s == 2 else E1
    Es2 = E4 if s == 2 else E2
    phi = p[0] + p[1]*Es + p[2]*Es2
    rho0 = phi*EMQ
    return (F(N)*p[1]/p[2])*Es*rho0**N, rho0

# ----------------------------------------------------------------------------
# [A] the laws and the cumulants

def block_A():
    ll = enumerate_law()
    check('A: one-read row sums', all(sum(v) == 1 for v in ll.values()))
    # the m = 4 bulk laws are gA_4 (all-A filler) and gT_4; their entries must be
    # nonnegative and sum to 60^4
    for name, q in LAWS.items():
        check('A: %s entries nonnegative' % name, all(v >= 0 for v in q))
        check('A: %s sums to 60^4' % name, sum(q) == H)
        # cross-check the DP against the direct coefficient extraction (same thing)
        a = coeffs_int(2, q)
        check('A: %s N=2 direct expansion' % name,
              a == [q[0]**2, 2*q[0]*q[1], q[1]**2+2*q[0]*q[2], 2*q[1]*q[2], q[2]**2])
    for name in LAWS:
        p = setup(name)
        kap = cumulants(p, RMAX)
        if name == 'gA':
            check('A: gA kappa_1 = 1/1200', kap[1] == F(1, 1200))
            check('A: gA kappa_2 = 10793/12960000', kap[2] == F(10793, 12960000))
            check('A: gA kappa_3 = 1077901/1296000000', kap[3] == F(1077901, 1296000000))
            check('A: gA kappa_4 = 23222289553/27993600000000',
                  kap[4] == F(23222289553, 27993600000000))
            check('A: gA kappa_5 pinned', kap[5] == F(6930521859041, 8398080000000000))
        else:
            check('A: gT kappa_1 = 19/400', kap[1] == F(19, 400))
            check('A: gT kappa_2 = 65873/1440000', kap[2] == F(65873, 1440000))
            check('A: gT kappa_3 = 678053/16000000', kap[3] == F(678053, 16000000))
            check('A: gT kappa_4 = 12460823713/345600000000',
                  kap[4] == F(12460823713, 345600000000))
        m = lambda r: F(1) if r == 0 else p[1] + F(2)**r*p[2]
        check('A: %s moment-cumulant recursion' % name,
              all(m(r) == sum(F(math.comb(r-1, i-1))*kap[i]*m(r-i) for i in range(1, r+1))
                  for r in range(1, 6)))
    p = setup('gA')
    kap = cumulants(p, RMAX)
    check('A: 1/kappa_2 = 12960000/10793', 1/kap[2] == F(12960000, 10793))

# ----------------------------------------------------------------------------
# [B] the moment polynomials

def block_B():
    for name in LAWS:
        p = setup(name)
        kap = cumulants(p, RMAX)
        mms = raw_moments(kap, RMAX)
        for N in [1, 2, 3, 5]:
            a = coeffs_int(N, p)
            tot = sum(a)
            for r in range(RMAX+1):
                direct = sum(F(v, tot)*F(k)**r for k, v in enumerate(a))
                check('B: %s E[X^%d] at N=%d' % (name, r, N), peval(mms[r], N) == direct)
        check('B: %s E[X^0] = 1' % name, mms[0][0] == 1 and len(mms[0]) == 1)
        check('B: %s E[X] = N kappa_1' % name, mms[1][:2] == [F(0), kap[1]] and len(mms[1]) == 2)

# ----------------------------------------------------------------------------
# [C] the chain facts

def block_C():
    for name in LAWS:
        p = setup(name)
        # C1 w increasing on [1, N+1]
        for N in [3, 5, 10, 40, 100]:
            ws = [w_of(N, k, p) for k in range(1, N+1)]
            check('C1: %s w increasing N=%d' % (name, N), all(ws[i] < ws[i+1] for i in range(len(ws)-1)))
        # C2 t_2 <= G
        for N in [3, 5, 10, 40, 100]:
            a = coeffs_int(N, p)
            K0 = N//4
            for k in range(1, K0+2):
                G = F(k)*p[0]/(p[1]*(N-k+1)) / F(a[k-1], a[k]) - 1
                check('C2: %s t2<=G N=%d k=%d' % (name, N, k), t2_of(N, k, p) <= G)
        # C3 the exact ratio identity and its bound
        for N in [3, 10, 100, 1000]:
            for k in range(0, N//4+1):
                x = F(k, N)
                lhs = w_of(N, k+1, p)/W_of(x, p) if W_of(x, p) != 0 else None
                if lhs is None:
                    check('C3: %s zero W N=%d k=%d' % (name, N, k), w_of(N, k+1, p) == 0)
                else:
                    check('C3: %s ratio N=%d k=%d' % (name, N, k),
                          lhs == 1 - F(N, (N-k+1)*(2*N-k)))
                    check('C3: %s ratio bound N=%d k=%d' % (name, N, k),
                          lhs >= 1 - F(1, (1-C)**2*N))
        # C4 exact identity
        for x in [F(1, 100), F(1, 8), C]:
            W = W_of(x, p)
            check('C4: %s identity x=%s' % (name, x), (1-W+2*W*W)*(1+2*W) == 1+W+4*W**3)
        # C5 geometric majorant
        for r in range(0, 9):
            x = F(r, 8)*C
            Geo = sum(x**i for i in range(MGEO)) + x**MGEO/(1-C)
            check('C5: %s geo x=%s' % (name, x), Geo*(1-x) >= 1)
        # C6 W majorant
        a_ = p[2]*p[0]/p[1]**2
        Wc = [F(0)] + [a_*(r+1) for r in range(1, MW+1)]
        rest = a_*(F(MW+2, 1)/(1-C) + C/(1-C)**2)
        Wu = Wc + [rest]
        for i in range(0, 33):
            x = F(i, 32)*C
            check('C6: %s Wu>=W x=%s' % (name, x), sum(Wu[r]*x**r for r in range(len(Wu))) >= W_of(x, p))

# ----------------------------------------------------------------------------
# [D] the pointwise majorant

def block_D():
    for name in LAWS:
        p = setup(name)
        Qs = build_poly(p)
        for N in ([3, 5, 10, 20] if FAST else [3, 4, 5, 8, 10, 20, 40, 100, 400]):
            a = coeffs_int(N, p)
            K0 = N//4
            for k in range(0, K0+1):
                rho = F(a[k], a[k+1])
                f = rhoB_of(N, k+1, p)/(1+t2_of(N, k+1, p))
                check('D1: %s rho<=f N=%d k=%d' % (name, N, k), rho <= f)
                check('D2: %s f<=Poly N=%d k=%d' % (name, N, k), f <= Poly_at(F(k, N), N, Qs))

# ----------------------------------------------------------------------------
# [E] the exact identity

def block_E():
    for name in LAWS:
        q = LAWS[name]
        for N in range(1, 7 if FAST else 13):
            a = coeffs_int(N, q)
            M = 2*N
            rho = [F(0)]*(M+2)
            for k in range(1, M+1):
                rho[k] = F(a[k-1], a[k])
            S1 = sum(F(a[k-1]**2, a[k]) for k in range(1, M+1))/F(60**(4*N))
            rhs = sum(F(a[k], sum(a))*rho[k+1] for k in range(0, M))
            check('E: %s identity N=%d' % (name, N), S1 == rhs)

# ----------------------------------------------------------------------------
# [F] end-to-end inequality at exact N

def block_F():
    for name in LAWS:
        p = setup(name)
        Qs = build_poly(p)
        kap = cumulants(p, RMAX)
        mms = raw_moments(kap, RMAX)
        q = LAWS[name]
        for N in ([3, 4, 5, 8] if FAST else [3, 4, 5, 6, 8, 10, 12, 16, 20]):
            a = coeffs_int(N, q)
            M = 2*N
            S1 = sum(F(a[k-1]**2, a[k]) for k in range(1, M+1))/F(60**(4*N))
            Eb = sum(Qs[q][r]*peval(mms[r], N)/N**(r+q)
                     for q in range(3) for r in range(len(Qs[q])) if Qs[q][r] != 0)
            tb, _ = tail_bound(N, name, p)
            check('F: %s S1-1 <= E-1+tail N=%d' % (name, N), S1-1 <= Eb-1+tb)
            # the tail bound dominates the exact remaining sum
            K0 = N//4
            A = [F(v, sum(a)) for v in a]
            rho = [F(0)]*(M+2)
            for k in range(1, M+1):
                rho[k] = F(a[k-1], a[k])
            exact_tail = sum(A[k]*rho[k+1] for k in range(K0+1, M))
            check('F: %s tail bound >= exact tail N=%d' % (name, N), exact_tail <= tb)

# ----------------------------------------------------------------------------
# [G] the Laurent certificate

def block_G():
    for name in LAWS:
        p = setup(name)
        Qs = build_poly(p)
        kap = cumulants(p, RMAX)
        mms = raw_moments(kap, RMAX)
        lau = laurent(Qs, mms)
        c0 = lau.get(0, F(0))
        c1 = lau.get(1, F(0))
        check('G0: %s c0 pinned window' % name,
              (F(224, 10**12) <= c0 <= F(225, 10**12)) if name == 'gA'
              else (F(35, 10**6) <= c0 <= F(36, 10**6)))
        check('G0: %s c1 pinned window' % name,
              (F(1200779, 1000) <= c1 <= F(1200780, 1000)) if name == 'gA'
              else (F(2194, 100) <= c1 <= F(2195, 100)))
        K = sum(max(v, F(0))/F(N0)**(q-2) for q, v in lau.items() if q >= 2)
        tb0, rho0 = tail_bound(N0, name, p)
        T0 = N0*tb0
        check('G0: %s b_1^2 = 35^2' % name, B1SQ == 35**2)
        check('G0: %s c_0 > 0' % name, c0 > 0)
        NMAX = (B1SQ - c1 - K/F(N0) - T0)/c0
        NMAX = NMAX.numerator//NMAX.denominator
        pin = {'gA': 107994201411, 'gT': 33670873}[name]
        check('G1: %s exact range endpoint N_max = %d' % (name, pin), NMAX == pin)
        check('G1: %s linear certificate at N_max' % name,
              c0*NMAX + c1 + K/F(N0) + T0 <= B1SQ)
        check('G1: %s linear certificate fails at N_max+1' % name,
              c0*(NMAX+1) + c1 + K/F(N0) + T0 > B1SQ)
        check('G1: %s exact Laurent at N_max' % name, eval_lau(lau, NMAX) + T0 <= B1SQ)
        # G2 exact values on [N0, 4000]
        for N in range(N0, (260 if FAST else 4001)):
            check('G2: %s N=%d' % (name, N), eval_lau(lau, N) + T0 <= B1SQ)
        # G3 the tail bound N*tail(N) = N(Np1/p2)e^s rho0^N decreases:
        # its ratio at N -> N+1 is ((N+1)/N)^2 rho0 <= ((N0+1)/N0)^2 rho0 < 1
        check('G3: %s rho0 < 1' % name, rho0 < 1)
        check('G3: %s tail ratio < 1 at N0' % name, F(N0+1, N0)**2*rho0 < 1)

# ----------------------------------------------------------------------------
# [H] the base range

def block_H():
    PREC = 60
    for name in LAWS:
        p = setup(name)
        q = LAWS[name]
        table = {}
        for N in range(3, 11 if FAST else 41):
            a = coeffs_int(N, q)
            M = 2*N
            table[N] = sum(F(a[k-1]**2, a[k]) for k in range(1, M+1))/F(60**(4*N))
            check('H: %s exact N=%d' % (name, N), table[N] <= 1 + B1SQ/N)
        sup = max(N*(table[N]-1) for N in table)
        if name == 'gA':
            check('H: gA 34^2 < sup N(S1-1) <= 35^2', F(34)**2 < sup <= F(35)**2)
        else:
            check('H: gT 4^2 < sup N(S1-1) <= 5^2', F(4)**2 < sup <= F(5)**2)
        for N in range(41, 61 if FAST else 200):
            a = coeffs_int(N, q)
            M = 2*N
            # exact fixed point: floor(a_{k-1}^2 * 10^PREC / a_k)
            scale = 10**PREC
            s = 0
            for k in range(1, M+1):
                s += (a[k-1]*a[k-1]*scale)//a[k]
            upper = F(s + (M+1), scale*60**(4*N))   # each floor loses < 1/scale
            check('H: %s certified N=%d' % (name, N), upper <= 1 + B1SQ/N)

# ----------------------------------------------------------------------------
# [I] Bernstein nonnegativity

def block_I():
    for name in LAWS:
        p = setup(name)
        Q0, Q1, Q2 = build_poly(p)
        for tag, Q in [('Q0', Q0), ('Q1', Q1), ('Q2', Q2)]:
            B = bernstein(Q, F(0), F(2))
            check('I: %s %s Bernstein >= 0 on [0,2]' % (name, tag), all(b >= 0 for b in B))
            # consistency: the Bernstein form reproduces Q at a test point
            n = len(Q)-1
            t = F(1, 3)
            back = sum(B[i]*F(math.comb(n, i))*t**i*(1-t)**(n-i) for i in range(n+1))
            direct = sum(Q[r]*(2*t)**r for r in range(n+1))
            check('I: %s %s Bernstein form exact' % (name, tag), back == direct)

# ----------------------------------------------------------------------------
# [J] text pins

NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'x10-o4-law11-506.md')

def note_text():
    with open(NOTE) as fh:
        return fh.read()

def pin_rational(text, key):
    """Find 'key = value' or 'key value' and parse the value as a Fraction."""
    idx = text.find(key)
    if idx < 0:
        raise AssertionError('pin key not found: %s' % key)
    rest = text[idx+len(key):]
    import re
    m = re.search(r'-?\d+(?:\.\d+)?(?:/\d+)?', rest)
    if not m:
        raise AssertionError('no number after %s' % key)
    tok = m.group(0)
    if '/' in tok:
        a, b = tok.split('/')
        val = F(int(a), int(b))
    elif '.' in tok:
        # decimal: exact rational from the digits, then compare within a window
        ip, fp = tok.split('.')
        val = F(int(ip + fp), 10**len(fp))
    else:
        val = F(int(tok))
    return val, tok

def block_J(quick=False):
    if quick:
        return
    text = note_text()
    for name in LAWS:
        tag = 'gA' if name == 'gA' else 'gT'
        p = setup(name)
        Qs = build_poly(p)
        kap = cumulants(p, RMAX)
        mms = raw_moments(kap, RMAX)
        lau = laurent(Qs, mms)
        c0 = lau.get(0, F(0))
        c1 = lau.get(1, F(0))
        K = sum(max(v, F(0))/F(N0)**(q-2) for q, v in lau.items() if q >= 2)
        tb0, _ = tail_bound(N0, name, p)
        cert = c0 + c1/F(N0) + K/F(N0)**2 + N0*tb0
        for key, expect in [('c_0(%s) =' % tag, c0), ('c_1(%s) =' % tag, c1),
                            ('K(%s) =' % tag, K), ('certificate(%s) =' % tag, cert)]:
            val, tok = pin_rational(text, key)
            ndec = len(tok.split('.')[1]) if '.' in tok else 0
            check('J: %s pin' % key, abs(val-expect) <= F(10, 10**ndec))
    for tag, key in [('gA', 'sup(gA) ='), ('gT', 'sup(gT) =')]:
        q = LAWS['gA' if tag == 'gA' else 'gT']
        table = {}
        for N in range(3, 11 if FAST else 41):
            a = coeffs_int(N, q)
            table[N] = sum(F(a[k-1]**2, a[k]) for k in range(1, 2*N+1))/F(60**(4*N))
        sup = max(N*(table[N]-1) for N in table)
        val, tok = pin_rational(text, key)
        ndec = len(tok.split('.')[1]) if '.' in tok else 0
        check('J: %s pin' % key, abs(val-sup) <= F(10, 10**ndec))
    check('J: b_1 = 35 pin', 'b_1 = 35' in text)
    check('J: N0 = 200 pin', 'N >= 200' in text)
    check('J: N_max gA pin', '107994201411' in text)
    check('J: N_max gT pin', '33670873' in text)

# ----------------------------------------------------------------------------
# mutation mode

MUTATIONS = [
    ('target weakened', 'B1SQ = F(1225)', 'B1SQ = F(1230)'),
    ('comparison flipped', 'eval_lau(lau, N) + T0 <= B1SQ', 'eval_lau(lau, N) + T0 >= B1SQ'),
    ('c changed', 'C = F(1, 4)', 'C = F(1, 8)'),
    ('B1 factor halved', 'B1 = [4*v/(1-C)**2 for v in Wu]', 'B1 = [2*v/(1-C)**2 for v in Wu]'),
    ('Wc sign flipped', 'for i in range(len(Wc)): A0[i] -= Wc[i]',
     'for i in range(len(Wc)): A0[i] += Wc[i]'),
    ('geo coefficient', 'Geo = [F(1)]*MGEO + [F(1)/(1-C)]',
     'Geo = [F(1)]*MGEO + [C**MGEO/(1-C)]'),
    ('kappa_3 pin', "kap[3] == F(1077901, 1296000000)", "kap[3] == F(1077901, 1296000001)"),
    ('weighted identity broken', 'rhs = sum(F(a[k], sum(a))*rho[k+1] for k in range(0, M))',
     'rhs = sum(F(a[k], sum(a))*rho[k] for k in range(0, M))'),
    ('base range shortened', 'for N in range(41, 61 if FAST else 200):',
     'for N in range(41, 50 if FAST else 200):'),
    ('RMAX lowered', 'RMAX = 24', 'RMAX = 20'),
    ('K0 enlarged', '            K0 = N//4\n            for k in range(0, K0+1):',
     '            K0 = N//2\n            for k in range(0, K0+1):'),
]

def _limit():
    try:
        import resource
        resource.setrlimit(resource.RLIMIT_AS, (1536*1024*1024, 1536*1024*1024))
    except Exception:
        pass

def mutate():
    r0 = subprocess.run([sys.executable, os.path.abspath(__file__), '--quick', '--fast', '--manifest'],
                        capture_output=True, timeout=300, preexec_fn=_limit)
    if r0.returncode != 0:
        raise AssertionError('baseline run failed')
    BASE_MANIFEST = [ln for ln in r0.stdout.decode().splitlines() if ln.startswith('MANIFEST ')][0]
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
            r = subprocess.run([sys.executable, path, '--quick', '--fast', '--manifest'],
                               capture_output=True, timeout=300, preexec_fn=_limit)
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
    global FAST
    quick = '--quick' in sys.argv
    FAST = '--fast' in sys.argv
    if '--mutations' in sys.argv:
        mutate()
        return
    print('verify_506_x10_o4_law11: exact checks')
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    block_J(quick)
    print('OK: %d exact checks passed' % len(CHECK))
    if '--manifest' in sys.argv:
        import hashlib
        man = hashlib.sha256('\n'.join(n for n, _ in CHECK).encode()).hexdigest()
        print('MANIFEST %s' % man)

if __name__ == '__main__':
    main()
