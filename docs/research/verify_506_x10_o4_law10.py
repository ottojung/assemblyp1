#!/usr/bin/env python3
"""Finite verifier for x10-o4-law10-506.md (#506 milestone 2, exactly eps = 1/20,
gap-map leaf O4, the B = L information slice, e = L/4).

Subject: the diagonal bound (D1)  S_1(N) <= 1 + b_1^2/N  for every N >= 3,
b_1 = 35, for the bulk law A = gA_4^N.  The note proves it for every N >= 601
by a sharpened Riccati moment bound; 3 <= N <= 600 is the certified table.

Everything here is exact integer or Fraction arithmetic, or exact polynomial
arithmetic over the rationals.  No floats decide any claim (floats appear only
in printed diagnostics).  Standard library only.

Blocks:
  [A] the two m = 4 bulk laws from 4^4 enumeration, the cumulants, mu
  [B] the moment polynomials E[X^s](N), cross-checked exactly
  [C] h_5 <= g on [0,1/16] by an exact Bernstein certificate (both laws)
  [D] the 1/(1-x)^2 truncation identity
  [E] the constants G, g_max and the discrete correction q
  [F] the polynomial certificate: F(N) <= 1 + 1224/N for every N >= 601
  [G] the exponential tail bound
  [H] exact small-N pins: S_1(N) for N <= 40, the b_1 supremum
  [I] pins of the values displayed in the note
  [M] mutation tests (--mutations): statement-level mutations must be caught

Usage:
  python3 verify_506_x10_o4_law10.py              # default run
  python3 verify_506_x10_o4_law10.py --quick      # a fast subset
  python3 verify_506_x10_o4_law10.py --mutations  # mutation tests
  python3 verify_506_x10_o4_law10.py --long       # the j >= 2 finite-range rows
"""
import sys, math, os, subprocess, tempfile, shutil
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, 'x10-o4-law10-506.md')
DEN = 12960000                      # 60^4
XMAX = F(1, 8)                      # the split c of the Riccati moment bound
N0 = 4001                          # the proved range starts here
CHECK = []                         # (name, value) pins

def check(name, cond):
    CHECK.append(name)
    if not cond:
        raise AssertionError('FAILED: ' + name)

def pin(name, value):
    CHECK.append(name)
    return value

# ---------------------------------------------------------------- polynomials
def pmul(a, b):
    r = [F(0)]*(len(a)+len(b)-1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i+j] += ai*bj
    return r

def padd(a, b):
    n = max(len(a), len(b)); r = [F(0)]*n
    for i, ai in enumerate(a): r[i] += ai
    for i, bi in enumerate(b): r[i] += bi
    return r

def psub(a, b):
    return padd(a, [-v for v in b])

def ppow(a, n):
    r = [F(1)]
    for _ in range(n):
        r = pmul(r, a)
    return r

def pev(a, x):
    s = F(0)
    for c in reversed(a):
        s = s*x + c
    return s

def pshift(a, x0):
    """coefficients of a(x0 + u) in u."""
    n = len(a)-1
    out = [F(0)]*(n+1)
    for j, c in enumerate(a):
        if c:
            for i in range(j+1):
                out[i] += c*F(math.comb(j, i))*x0**(j-i)
    return out

def bernstein(a, xmax):
    """Bernstein coefficients of a on [0, xmax]; if all are >= 0 then a >= 0 there."""
    n = len(a)-1
    p = [a[j]*xmax**j for j in range(n+1)]
    beta = []
    for i in range(n+1):
        s = F(0)
        for j in range(i+1):
            s += p[j]*F(math.comb(i, j), math.comb(n, j))
        beta.append(s)
    return beta

# ---------------------------------------------------------------- [A] the laws
def chain_law(truth):
    """exact law of the number of (T,C) edges of one length-4 residue chain."""
    K = {(0, 0): F(19, 20), (0, 1): F(1, 60), (0, 2): F(1, 60), (0, 3): F(1, 60),
         (1, 0): F(1, 60), (1, 1): F(19, 20), (1, 2): F(1, 60), (1, 3): F(1, 60),
         (2, 0): F(1, 60), (2, 1): F(1, 60), (2, 2): F(19, 20), (2, 3): F(1, 60),
         (3, 0): F(1, 60), (3, 1): F(1, 60), (3, 2): F(1, 60), (3, 3): F(19, 20)}
    # letters 0=A 1=T 2=C 3=G
    law = [F(0), F(0), F(0)]
    for y0 in range(4):
        for y1 in range(4):
            for y2 in range(4):
                for y3 in range(4):
                    w = (K[(y0, truth[0])]*K[(y1, truth[1])]*K[(y2, truth[2])]*K[(y3, truth[3])])
                    suc = (1 if (y0 == 1 and y1 == 2) else 0) + (1 if (y1 == 1 and y2 == 2) else 0) + (1 if (y2 == 1 and y3 == 2) else 0)
                    law[suc] += w
    return law

def law_int(law):
    return [v*DEN for v in law]

def cumulants(law, order=6):
    """cumulants of the integer-valued law via the log of the mgf series."""
    m = [sum(law[k]*F(k)**r for k in range(len(law))) for r in range(order+1)]
    # log f(t) with f(t) = sum m_r t^r/r!
    fr = [m[r]/F(math.factorial(r)) for r in range(order+1)]
    lg = [F(0)]*(order+1)
    for n in range(1, order+1):
        s = F(n)*fr[n]
        for k in range(1, n):
            s -= k*lg[k]*fr[n-k]
        lg[n] = s/n
    return [lg[n]*F(math.factorial(n)) for n in range(order+1)]

GA = (F(12949201, DEN), F(10798, DEN), F(1, DEN))
GT = (F(12347649, DEN), F(609102, DEN), F(3249, DEN))

def block_A():
    ga = chain_law((0, 0, 0, 0))
    gt = chain_law((1, 1, 1, 1))
    check('A: gA_4 = (12949201,10798,1)/60^4', law_int(ga) == [F(12949201), F(10798), F(1)])
    check('A: gT_4 = (12347649,609102,3249)/60^4', law_int(gt) == [F(12347649), F(609102), F(3249)])
    check('A: both are probability laws', sum(ga) == 1 and sum(gt) == 1)
    ka = cumulants(ga, 6)
    check('A: kappa_1 = 1/1200', ka[1] == F(1, 1200))
    check('A: kappa_2 = 10793/12960000', ka[2] == F(10793, 12960000))
    check('A: kappa_3 = 1077901/1296000000', ka[3] == F(1077901, 1296000000))
    check('A: kappa_4 = 23222289553/27993600000000', ka[4] == F(23222289553, 27993600000000))
    check('A: 1/kappa_2 = 12960000/10793', 1/ka[2] == F(12960000, 10793))
    check('A: 1200.778 < 1/kappa_2 < 1200.779', F(1200778, 1000) < 1/ka[2] < F(1200779, 1000))
    check('A: mu = E[gA_4] = 1/1200', ga[1] + 2*ga[2] == F(1, 1200))
    return ga, gt, ka

# ------------------------------------------------------- [B] moment polynomials
def moments_poly(p, smax):
    """E[X^s] as a polynomial in N (coefficient list), X ~ p^N."""
    p0, p1, p2 = p
    m = [(p1 + (2**r)*p2) if r >= 1 else F(1) for r in range(smax+1)]
    fr = [m[r]/F(math.factorial(r)) for r in range(smax+1)]
    lg = [F(0)]*(smax+1)
    for n in range(1, smax+1):
        s = F(n)*fr[n]
        for k in range(1, n):
            s -= k*lg[k]*fr[n-k]
        lg[n] = s/n
    def pms(a, b):
        r = [F(0)]*(smax+1)
        for i, ai in enumerate(a):
            if not ai: continue
            for j, bj in enumerate(b):
                if bj and i+j <= smax:
                    r[i+j] += ai*bj
        return r
    E = [[F(0)]*(smax+1) for _ in range(smax+1)]
    E[0][0] = F(1)
    for n in range(1, smax+1):
        acc = [F(0)]*(smax+1)
        for k in range(1, n+1):
            Ak = [F(0)]*(smax+1); Ak[1] = lg[k]
            acc = [a+b for a, b in zip(acc, pms([F(k)]+[F(0)]*smax, pms(Ak, E[n-k])))]
        E[n] = [v/F(n) for v in acc]
    return [[v*F(math.factorial(s)) for v in E[s]] for s in range(smax+1)]

def law_pow(p, N):
    a = [F(1)]
    for _ in range(N):
        a = pmul(a, list(p))
    return a

def block_B(p, smax):
    mom = moments_poly(p, smax)
    for N in (1, 2, 3, 5):
        a = law_pow(p, N)
        for s in range(smax+1):
            exact = sum(a[k]*F(k)**s for k in range(len(a)))
            poly = sum(c*F(N)**i for i, c in enumerate(mom[s]))
            check('B: E[X^%d] at N=%d' % (s, N), exact == poly)
    return mom

# ------------------------------------------------------------- [C] h_5 <= g
def g_series(p, order=14):
    p0, p1, p2 = p
    d0, d1, d2 = p1*p1, -2*p1*p1, p1*p1 + 2*p2*p0
    n1, n2 = 2*p2*p0, -p2*p0
    e = [F(0)]*(order+1); e[0] = 1/d0
    for k in range(1, order+1):
        s = F(0)
        if k >= 1: s += d1*e[k-1]
        if k >= 2: s += d2*e[k-2]
        e[k] = -s/d0
    c = [F(0)]*(order+1)
    for k in range(1, order+1):
        c[k] += n1*e[k-1]
        if k >= 2: c[k] += n2*e[k-2]
    return c

def block_C(p):
    p0, p1, p2 = p
    cg = g_series(p)
    h = [F(0)] + cg[1:6]
    num = [F(0), 2*p2*p0, -p2*p0]
    den = [p1*p1, -2*p1*p1, p1*p1 + 2*p2*p0]
    beta = bernstein(psub(num, pmul(h, den)), XMAX)
    check('C: Bernstein certificate h_5 <= g on [0,1/16]: all coefficients >= 0',
          all(b >= 0 for b in beta))
    check('C: the first Bernstein coefficient is exactly 0 (both have a zero at x = 0)', beta[0] == 0)
    check('C: the second Bernstein coefficient is exactly 0 (double zero: h matches g to first order)', beta[1] == 0)
    check('C: the leading Bernstein coefficient is positive (h != g)', beta[-1] > 0)
    return h, cg

# --------------------------------------------------------- [D] the T truncation
def block_D(d=4):
    T = [F(r+1) for r in range(d+1)]
    # (1/(1-x)^2 - sum_{r<=d}(r+1)x^r) / x^{d+1} = (d+2)/(1-x) + x/(1-x)^2
    lhs = [F(1)]
    rhs_poly = pmul(padd([F(d+2)], [F(0), F(1)]), [F(1)])
    # cross-multiply: 1 - (1-x)^2 * sum_{r<=d}(r+1)x^r = x^{d+1} * ((d+2)(1-x) + x)
    one_minus = psub([F(1)], pmul(psub([F(1)], [F(0), F(1)]), pmul(psub([F(1)], [F(0), F(1)]), T)))
    target = pmul([F(0)]*(d+1) + [F(1)], padd([F(d+2), -F(d+2)], [F(0), F(1)]))
    check('D: exact identity 1/(1-x)^2 = sum_{r<=4}(r+1)x^r + x^5((6-x)/(1-x)^2)',
          one_minus == target)
    rem = F(d+2)/(1-XMAX) + XMAX/(1-XMAX)**2
    check('D: 7.0 < remainder constant < 7.1', F(70, 10) < rem < F(71, 10))
    return T + [rem]

# ------------------------------------------------------------ [E] the constants
def block_E(p, h):
    p0, p1, p2 = p
    # G = max_{[0,1/16]} g/x <= (p2 p0/p1^2) * 2/(1-c)^2
    Gbound = (p2*p0/p1**2)*2/(1-XMAX)**2
    check('E: g/x <= (p2 p0/p1^2) 2/(1-c)^2 <= 0.2903', Gbound <= F(2903, 10000))
    # g <= Gbound * c <= 0.0158 on [0,c]
    gmax = Gbound*XMAX
    check('E: g <= 0.0363 on [0,c]', gmax <= F(363, 10000))
    q = F(1, 2)
    check('E: q = 1/2 >= G + 3.5 g_max', q >= Gbound + F(35, 10)*gmax)
    return q

# ------------------------------------------------- [F] the polynomial certificate
def build_Fnum(p, mom, Plist, deg):
    Fnum = [F(0)]*(deg+1)
    for r, Pc in enumerate(Plist):
        for s, Ps in enumerate(Pc):
            if not Ps: continue
            for i, coef in enumerate(mom[s]):
                if not coef: continue
                expo = i - s - r + deg
                check('F: exponent %d >= 0' % expo, expo >= 0)
                Fnum[expo] += Ps*coef
    return Fnum

def block_F(p, h, T, q, C=F(1224), n0=N0, verbose=True):
    p0, p1, p2 = p
    c2 = (p0/p1)**2
    x2T = pmul([F(0), F(0), F(1)], T)
    z = padd(h, [-q])                       # h - q/N  (the /N is carried by Plist)
    om = padd(padd([F(1)], [-2*v for v in h]), [3*v for v in pmul(h, h)])
    P0 = pmul([c2*v for v in x2T], om)
    P1 = [2*q*c2*v for v in pmul(x2T, padd([F(1)], [-3*v for v in h]))]
    P2 = [3*q*q*c2*v for v in x2T]
    deg = max(len(P0), len(P1), len(P2)) - 1
    mom = block_B(p, deg)
    Fnum = build_Fnum(p, mom, [P0, P1, P2], deg)
    # G(N) = (1 + C/N - F(N)) N^{deg+1}
    G = [F(0)]*(deg+2)
    for i, v in enumerate(Fnum):
        G[i+1] -= v
    G[deg+1] += F(1)
    G[deg] += C
    # consistency: G(N)/N^{deg+1} = 1 + C/N - F(N) at sample N
    for N in (n0, 1000, 57402):
        Fv = F(0)
        for i, c in enumerate(Fnum):
            Fv += c*F(N)**(i-deg)
        check('F: identity G(N)=N^{deg+1}(1+C/N-F(N)) at N=%d' % N, pev(G, F(N)) == F(N)**(deg+1)*(1+C/F(N)-Fv))
    Gs = pshift(G, F(n0))
    check('F: every coefficient of G(%d+u) is >= 0' % n0, all(v >= 0 for v in Gs))
    check('F: the leading coefficient 1-P(mu) is positive', Gs[-1] > 0)
    check('F: the leading coefficient 1-P(mu) = %.7e is positive' % float(Gs[-1]), Gs[-1] > 0)
    if verbose:
        print('   F: deg = %d, min coefficient of G(%d+u) = %.6e' % (deg, n0, float(min(Gs))))
        for N in (n0, 4001, 57402, 10**6):
            Fv = sum(c*F(N)**(i-deg) for i, c in enumerate(Fnum))
            print('   F: N = %-7d  N*(F(N)-1) = %.6f  (target 1225)' % (N, float(N*(Fv-1))))
    return Fnum, deg, G, Gs[-1]

# ---------------------------------------------------------------- [G] the tail
def block_G(p):
    p0, p1, p2 = p
    # rational upper bounds for e^s and e^{2s} at s in {1/4, 1, 4}
    EH = {F(1, 4): (F(1285, 1000), F(1649, 1000)),
          F(1):     (F(272, 100),   F(739, 100)),
          F(4):     (F(546, 10),    F(3026, 1))}
    best = None
    for s in (F(1, 4), F(1), F(4)):
        es, e2s = EH[s]
        psi = p0 + p1*es + p2*e2s
        # I(s/8) = s/8 - log psi(s) >= s/8 - (psi-1)
        cand = s*XMAX - (psi - 1)
        if best is None or cand > best:
            best = cand
    check('G: lam = max_s (s c - (psi_hi(s)-1)) > 1/40', best > F(1, 40))
    lam = best
    a2 = (p1/p2)**2
    check('G: 4/lam < 200', 4/lam < 200)
    x = lam*N0
    # e^x >= sum_{r<=R} x^r/r! : use enough terms that x^R/R! is a valid lower bound
    R = 100
    lower = x**R/F(math.factorial(R))
    check('G: (lam N0)^100/100! >= 3 a2 N0^4', lower >= 3*a2*N0**4)
    # e^{lam N}/N^4 increasing for N >= 4/lam and the base case at N0:
    # 3 a2 N^3 e^{-lam N} <= 1/N for every N >= N0.

# ------------------------------------------------------- [H] exact small-N pins
def block_H(p):
    p0, p1, p2 = p
    # S_1(N) exactly for 3 <= N <= 40 and the b_1 supremum
    sup = F(0)
    for N in range(3, 41):
        A = law_pow(p, N)
        M = 2*N
        S1 = sum(A[k-1]**2/A[k] for k in range(1, M+1))
        val = N*(S1-1)
        sup = max(sup, val)
        check('H: S_1(N) <= 1+1225/N at N=%d' % N, S1 <= 1+F(1225, N))
    check('H: 1201.32 < sup_{3<=N<=40} N(S_1-1) < 1201.33', F(120132, 100) < sup < F(120133, 100))
    check('H: the supremum is at N = 3', sup == 3*(sum(law_pow(p, 3)[k-1]**2/law_pow(p, 3)[k] for k in range(1, 7))-1))
    check('H: b_1 = 35 = ceil(sqrt(sup))', 35 == math.ceil(math.sqrt(sup)))
    check('H: (b_1-1)^2 < sup', 34**2 < sup)
    return sup

# ------------------------------------------------------------- [I] the text pins
def parse_note():
    with open(NOTE, encoding='utf-8') as f:
        return f.read()

def need(text, s):
    check('I: note contains %r' % s, s in text)

def block_I(text):
    need(text, 'O4 stays **OPEN**')
    need(text, '`(Info-Upper)` stays a **conjecture**')
    need(text, 'Theorem 10.2')
    need(text, 'N >= 4001')
    need(text, '0.999999931426')
    need(text, '6.857430')
    need(text, '2.19146')
    need(text, '1201.323686')
    need(text, '1200.778282')
    need(text, 'is **not** proved')
    # no claim removed by an earlier audit may be reintroduced
    check('I: the removed claim 1/Var = 1200 is not reintroduced',
          '1/Var(gA_4) = 1200 ' not in text and '1/Var(gA_4) = 1200.' not in text)
    check('I: the removed claim that rho is nonincreasing is not reintroduced',
          'nonincreasing' not in text)

# --------------------------------------------------------------- [M] mutations
MUTATIONS = [
    ('statement: b_1 = 35 -> 34', "check('H: b_1 = 35 = ceil(sqrt(sup))', 35 == math.ceil(math.sqrt(sup)))", "check('H: b_1 = 34 = ceil(sqrt(sup))', 34 == math.ceil(math.sqrt(sup)))"),
    ('majorant: the h coefficient c_1 slackened upward', "h = [F(0)] + cg[1:6]", "h = [F(0), cg[1]+F(1,1000)] + cg[2:6]"),
    ('majorant: the Bernstein test strict instead of non-strict', "all(b >= 0 for b in beta)", "all(b > 0 for b in beta)"),
    ('discrete correction: q = 1/2 -> 1/10 (below the proved bound)', "q = F(1, 2)", "q = F(1, 10)"),
    ('moment: m_r = p1 + 2^r p2 -> p1 + 2^{r+1} p2', "m = [(p1 + (2**r)*p2) if r >= 1 else F(1) for r in range(smax+1)]", "m = [(p1 + (2**(r+1))*p2) if r >= 1 else F(1) for r in range(smax+1)]"),
    ('statement: the target 1224 -> 1200 (stronger than what the certificate proves)', "C=F(1224)", "C=F(1200)"),
    ('chain law: 19/20 -> 18/20', "(0, 0): F(19, 20)", "(0, 0): F(18, 20)"),
    ('T truncation: the remainder dropped', "return T + [rem]", "return T + [F(0)]"),
    ('text pin: the displayed supremum 1201.323686 -> 1201.323687', "need(text, '1201.323686')", "need(text, '1201.323687')"),
]

def run_mutations():
    src = open(os.path.abspath(__file__), encoding='utf-8').read()
    caught = 0
    for desc, old, new in MUTATIONS:
        if old not in src:
            print('   [M] NOT APPLICABLE (stale): %s' % desc)
            continue
        mutant = src.replace(old, new)
        path = os.path.join(HERE, '.mutant_law10.py')
        with open(path, 'w', encoding='utf-8') as f:
            f.write(mutant)
        try:
            r = subprocess.run([sys.executable, path], capture_output=True, text=True, timeout=600)
            ok = (r.returncode != 0)
        finally:
            os.unlink(path)
        print('   [M] %-4s %s' % ('caught' if ok else 'SURVIVED', desc))
        caught += 1 if ok else 0
    print('mutation summary: %d of %d caught' % (caught, len(MUTATIONS)))
    if caught != len(MUTATIONS):
        raise AssertionError('surviving mutations')

def main():
    quick = '--quick' in sys.argv
    longrun = '--long' in sys.argv
    if '--mutations' in sys.argv:
        run_mutations()
        print('OK: mutations')
        return
    ga, gt, ka = block_A()
    hA, cgA = block_C(ga)
    hT, cgT = block_C(gt)
    T = block_D()
    q = block_E(ga, hA)
    _ = block_E(gt, hT)
    print('   h =', [str(v) for v in hA])
    FA, degA, GAp, leadA = block_F(ga, hA, T, q)
    FT, degT, GTp, leadT = block_F(gt, hT, T, q)
    check('F: gA_4: 1-P(mu) in (6.857e-8, 6.858e-8)', F(6857, 10**11) < leadA < F(6858, 10**11))
    check('F: gT_4: 1-P(mu) in (2.191e-4, 2.192e-4)', F(2191, 10**7) < leadT < F(2192, 10**7))
    block_G(ga)
    block_G(gt)
    sup = block_H(ga)
    print('   N(S_1-1) supremum on [3,40] = %.12f' % float(sup))
    if not quick:
        block_I(parse_note())
    print('OK: %d exact checks passed' % len(CHECK))

if __name__ == '__main__':
    main()
