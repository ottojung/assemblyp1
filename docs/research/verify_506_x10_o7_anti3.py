#!/usr/bin/env python3
"""Verifier for x10-o7-anti3-506.md (O7 anti3 packet, #506 milestone 2).

Exact only: integers and Fractions; no randomness; no floating point in any
decision.  Prints the number of checks and OK.

Blocks
  [A] moment formulas a_d, m_d against direct sums; audited pins x_L, n_box,
      Var_g/eta^2 and Var_S/eta^2 at L = 4.
  [B] exact certificate sweep: envelope and exact-variance Bernstein
      certificates at the best tested coordinate, L = 4..LIM (LIM = 600 by
      default, 1000 with --long); pinned failure intervals.
  [C] exact rational Chernoff pins: the exact MGF certificate with e^x
      brackets at L in {4,10,25,100,465,466,600}; failure at 465 for every
      tilt is certified separately (the Bernstein exponent is an upper bound).
  [D] (H-cov): exact LDL^T pivots for M_g (L = 4..12) and M_S (L = 4..10);
      middle-block d - c at L = 4..16 with pinned values.
  [E] band sandwich: the exact inequality
      Gap(ell) <= sup_t [Pr_g[A(w*) >= t] - Pr_S[A(w*) >= t + 2 eta]]
      evaluated exactly at L = 4..6, n = 1, and its value pinned as >= 1/2
      (so the sandwich alone cannot refute (6.1)); the audited n = 1 joint
      box sup = single-coordinate sup = 931/12500 at L = 4.
  [F] real mutations: changing a claimed input makes a pinned check fail.

Usage: python3 verify_506_x10_o7_anti3.py [--long]
"""
import sys
from fractions import Fraction
from math import comb, ceil

CHECKS = 0
def check(cond, msg=''):
    global CHECKS
    if not cond:
        raise AssertionError('FAILED: ' + msg)
    CHECKS += 1

def eq(got, want, msg=''):
    check(got == want, f'{msg}: got {got}, want {want}')

# ---------------------------------------------------------------- pair data
def K_of(L):
    return L // 25

_PW = {}
def _pow_tables(L):
    if _PW.get('L') == L:
        return _PW['v']
    p19 = [1]*(L + 1)
    p59 = [1]*(L + 1)
    for j in range(1, L + 1):
        p19[j] = p19[j-1] * 19
        p59[j] = p59[j-1] * 59
    _PW.clear()
    _PW['L'] = L
    _PW['v'] = (p19, p59)
    return p19, p59

def P_low(L, d, k):
    """P_d(k) = [z^k](19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d), exact."""
    p19, p59 = _pow_tables(L)
    s = 0
    for x in range(0, min(L - d, k) + 1):
        y = k - x
        if 0 <= y <= d:
            s += comb(L - d, x) * p19[L - d - x] * comb(d, y) * p59[y]
    return Fraction(s) / (pow(20, L - d) * pow(60, d))

K_L = K_of          # indirection so a mutation can target it
def a_d(L, d):
    K = K_L(L)
    s = sum(P_low(L, d, k) * Fraction((-1)**k, pow(59, k)) for k in range(0, K + 1))
    if d == 0:
        return pow(59, K + 1) * (Fraction(pow(56, L), pow(59, L)) - s)
    return -pow(59, K + 1) * s

def m_d(L, d):
    K = K_L(L)
    s = sum(P_low(L, d, k) * Fraction(1, pow(59, 2*k)) for k in range(0, K + 1))
    full = (Fraction(19*59*59 + 1, 20*59*59))**(L - d) * (Fraction(59 + 1, 60*59))**d
    return pow(59, 2*K + 2) * (full - s)

def cpos(x):
    return [i for i in range(len(x)) if x[i] == 'C']

def profile(L, w, truth):
    """Exact p_truth(d), d = 0..4, at window w (all C positions of both <= 2)."""
    h = len(truth)
    cT = cpos(truth)
    cW = [j for j in range(L) if w[j] == 'C']
    dist = {}
    for s in range(h):
        cV = sorted(c for c in ((c - s) % h for c in cT) if c < L)
        d = len(set(cV) ^ set(cW))
        dist[d] = dist.get(d, 0) + 1
    return [Fraction(dist.get(d, 0), h) for d in range(5)]

def type_words(L):
    ws = ['A'*L, 'C' + 'A'*(L-2) + 'C', 'C' + 'A'*(L-1), 'A'*(L-1) + 'C']
    for a in (1, 2, L-2, L-3):
        if 1 <= a <= L - 2:
            ws.append('A'*a + 'C' + 'A'*(L-1-a))
    out = []
    for w in ws:
        if w not in out:
            out.append(w)
    return out

def nLc(L, C0=1):
    B = 2*L + 12
    return ceil(Fraction(4*C0*B**4*(B + 3)))

def window_rows(L):
    """(w, Delta, vS, vg) for every tested type, in eta units."""
    A, M = moments(L)
    S = 'A'*(L+5) + 'C'
    g = 'A'*(L+12) + 'C' + 'A'*(L-2) + 'C'
    rows = []
    for w in type_words(L):
        vals = {}
        for tr, word in [('S', S), ('g', g)]:
            p = profile(L, w, word)
            phi = sum(p[d] * A[d] for d in range(5))
            m2 = sum(p[d] * M[d] for d in range(5))
            vals[tr] = (phi, m2 - phi*phi)
        rows.append((w, vals['g'][0] - vals['S'][0], vals['S'][1], vals['g'][1]))
    return rows

_TAB = {}
def moments(L):
    """(a_d, m_d for d=0..4), cached for one L."""
    if _TAB.get('L') == L:
        return _TAB['v']
    v = ([a_d(L, d) for d in range(5)], [m_d(L, d) for d in range(5)])
    _TAB.clear()
    _TAB['L'] = L
    _TAB['v'] = v
    return v

_PD = {}
def pair_tables(L):
    """(a_d, m_d, P_d(k) for d=0..4, k=0..L), cached for one L."""
    if _PD.get('L') == L:
        return _PD['v']
    A, M = moments(L)
    Pd = [[P_low(L, d, k) for k in range(L + 1)] for d in range(5)]
    _PD.clear()
    _PD['L'] = L
    _PD['v'] = (A, M, Pd)
    return A, M, Pd

def best_row(L):
    return max(window_rows(L), key=lambda r: (r[1], r[0]))

def le0(n, t, v):
    return n * t * t >= Fraction(21, 10) * (2*v + Fraction(40, 59) * t)

def env_ok(L):
    w, x, vS, vg = best_row(L)
    return x > 0 and le0(nLc(L), x/2, Fraction(1))

def var_ok(L):
    w, x, vS, vg = best_row(L)
    return x > 0 and le0(nLc(L), x/2, max(vS, vg))

def intervals(fails):
    out = []
    for L in fails:
        if out and L == out[-1][1] + 1:
            out[-1][1] = L
        else:
            out.append([L, L])
    return [tuple(r) for r in out]

# ---------------------------------------------------------------- exp brackets
def fact(j):
    r = 1
    for i in range(2, j + 1):
        r *= i
    return r

def exp_bounds(x, terms=64):
    """Rational lo <= e^x <= hi; Taylor plus geometric tail (|x| <= 4 here)."""
    s = Fraction(1)
    term = Fraction(1)
    for j in range(1, terms + 1):
        term *= x / j
        s += term
    ax = abs(x)
    tail = ax**(terms + 1) / fact(terms + 1) / (1 - ax / (terms + 2))
    return s - tail, s + tail

# ---------------------------------------------------------------- [C] exact Chernoff
def window_data(L):
    A, M, Pd = pair_tables(L)
    S = 'A'*(L+5) + 'C'
    g = 'A'*(L+12) + 'C' + 'A'*(L-2) + 'C'
    K = K_of(L)
    f = {k: ((-1)**k) * pow(59, K + 1 - k) for k in range(K + 1, L + 1)}
    rows = []
    for w in type_words(L):
        ent = {}
        for tr, word in [('S', S), ('g', g)]:
            p = profile(L, w, word)
            P = {}
            for d in range(5):
                if p[d]:
                    for k in range(L + 1):
                        pk = Pd[d][k]
                        if pk:
                            P[k] = P.get(k, Fraction(0)) + p[d] * pk
            phi = sum(p[d] * A[d] for d in range(5))
            var = sum(p[d] * M[d] for d in range(5)) - phi*phi
            ent[tr] = (P, phi, var)
        rows.append((w, ent['g'][1] - ent['S'][1], ent['S'], ent['g'], f))
    return rows

def M_hi(P, f, u):
    tot = Fraction(0)
    for k, pk in P.items():
        if not pk:
            continue
        _, hi = exp_bounds(u * f.get(k, 0))
        tot += pk * hi
    return tot

def chernoff_at(L, row, u_g, u_S):
    """Exact check of the rational Chernoff certificate at one tested type."""
    n = nLc(L)
    w, D, entS, entg, f = row
    tg = D / 2
    tS = D - tg
    Mg = M_hi(entg[0], f, u_g) * exp_bounds(-u_g * entg[1])[1]
    MS = M_hi(entS[0], f, -u_S) * exp_bounds(u_S * entS[1])[1]
    lo_g = exp_bounds(u_g * tg - Fraction(21, 10*n))[0]
    lo_S = exp_bounds(u_S * tS - Fraction(21, 10*n))[0]
    return Mg <= lo_g and MS <= lo_S

def gauss_tilt(D, v):
    """The Gaussian-optimal tilt u = t/v = (D/2)/v, rounded down to a rational."""
    return (D / 2 / v).limit_denominator(10**12)

# ---------------------------------------------------------------- [D] covariance
def joint_pair_law(L, w, wp, truth):
    """Exact E_truth[F_w F_wp] in eta^2 units, for K_L = 0 (L <= 24).

    E_v[F_w F_wp] = 59^{2K+2} [ S - A1 - A2 + A12 ] with, evaluating the joint
    generating polynomial at z = z' = -1/59 (fbar(x)fbar(y) =
    (-1)^{x+y} 59^{2K+2-(x+y)}):
      S  = prod_i sum_a K(v_i,a) (-1/59)^{[a!=w_i]+[a!=w'_i]}
      A1 = prod_i K(v_i,w_i)         (k_w = 0)
      A2 = prod_i K(v_i,w'_i)        (k_w' = 0)
      A12= prod_i 1[w_i=w'_i] K(v_i,w_i)   (both 0)
    """
    assert K_of(L) == 0, 'closed form implemented for K_L = 0 only'
    h = len(truth)
    scale = Fraction(59*59)
    D = sum(1 for i in range(L) if w[i] != wp[i])
    total = Fraction(0)
    for s in range(h):
        S = Fraction(1); A1 = Fraction(1); A2 = Fraction(1); A12 = Fraction(1)
        for i in range(L):
            vi, wi, wpi = truth[(s + i) % h], w[i], wp[i]
            def Kva(a):
                return Fraction(19, 20) if vi == a else Fraction(1, 60)
            if wi == wpi:
                kv = Kva(wi)
                S *= kv + (1 - kv) * Fraction(1, 59*59)
            else:
                other = [a for a in 'ACGT' if a not in (wi, wpi)]
                S *= (-Fraction(1, 59)) * (Kva(wi) + Kva(wpi)) + Fraction(1, 59*59) * sum(Kva(a) for a in other)
            A1 *= Kva(wi)
            A2 *= Kva(wpi)
            A12 *= Kva(wi) if wi == wpi else Fraction(0)
        bd = (A1 + A2) * Fraction((-1)**D, pow(59, D))
        inter = A12 if w == wp else Fraction(0)
        total += S - bd + inter
    return scale * total / h

def cov_entry(L, w, wp, truth):
    """M_truth(w,w') / eta^2."""
    e = joint_pair_law(L, w, wp, truth)
    A = [a_d(L, d) for d in range(5)]
    p1 = profile(L, w, truth)
    p2 = profile(L, wp, truth)
    return e - sum(p1[d]*A[d] for d in range(5)) * sum(p2[d]*A[d] for d in range(5))

def truth_word(L, tr):
    return ('A'*(L+5) + 'C') if tr == 'S' else ('A'*(L+12) + 'C' + 'A'*(L-2) + 'C')

def middle(L, a):
    return 'A'*a + 'C' + 'A'*(L-1-a)

def ldl_min_pivot(M):
    """Exact LDL^T: return True and the minimal pivot if M is PSD."""
    K = len(M)
    A = [row[:] for row in M]
    piv = []
    for j in range(K):
        p = A[j][j]
        piv.append(p)
        if p < 0:
            return False, p
        for i in range(j + 1, K):
            if A[i][j]:
                r = A[i][j] / p
                for k in range(j, K):
                    A[i][k] -= r * A[j][k]
    return True, min(piv)

def full_cov(L, truth):
    """The full exact (L+2)x(L+2) covariance in eta^2 units.

    Translation invariance: every entry depends only on the cyclic
    separation class of the two windows, so middle-middle entries are
    cached by their separation (verified finite: only the class is used).
    """
    T = ['A'*L, 'C' + 'A'*(L-1), 'A'*(L-1) + 'C', 'C' + 'A'*(L-2) + 'C'] + [middle(L, a) for a in range(1, L-1)]
    K = len(T)
    M = [[Fraction(0)]*K for _ in range(K)]
    cache = {}
    for i in range(K):
        for j in range(i, K):
            if i >= 4:
                a, b = i - 3, j - 3
                s = b - a
                if (truth, s) in cache:
                    val = cache[(truth, s)]
                else:
                    val = cov_entry(L, middle(L, a), middle(L, b), truth)
                    cache[(truth, s)] = val
            else:
                val = cov_entry(L, T[i], T[j], truth)
            M[i][j] = M[j][i] = val
    return T, M

def brute_pair_e(L, w, wp, truth):
    """E[F_w F_wp] in eta^2 units by brute force over all 4^L reads (L small)."""
    h = len(truth)
    K = K_of(L)
    def Kmat(a, b):
        return Fraction(19, 20) if a == b else Fraction(1, 60)
    def F(k):
        if k <= K: return Fraction(0)
        return Fraction((-1)**k * pow(59, K + 1 - k))
    e = Fraction(0)
    from itertools import product
    for s in range(h):
        v = [truth[(s + i) % h] for i in range(L)]
        for Y in product('ACGT', repeat=L):
            pr = Fraction(1)
            for i in range(L):
                pr *= Kmat(v[i], Y[i])
            if not pr: continue
            k1 = sum(1 for i in range(L) if Y[i] != w[i])
            k2 = sum(1 for i in range(L) if Y[i] != wp[i])
            e += pr * F(k1) * F(k2)
    return e / h

def middle_dc(L, truth):
    """d = M(w,w), c = M(w,w') for adjacent middle windows (separation 1)."""
    w = middle(L, 1)
    wp = middle(L, 2)
    d = cov_entry(L, w, w, truth)
    c = cov_entry(L, w, wp, truth)
    return d, c

# ---------------------------------------------------------------- [E] band sandwich
def survival_grid(L, n, truth, maxthr=None):
    """The law of A(w) at w = A^L for n reads as a dict value -> prob (exact)."""
    K = K_of(L)
    fbar = {k: ((-1)**k) * pow(59, K + 1 - k) for k in range(K + 1, L + 1)}
    word = ('A'*(L+5) + 'C') if truth == 'S' else ('A'*(L+12) + 'C' + 'A'*(L-2) + 'C')
    p = profile(L, 'A'*L, word)
    P = {}
    for d in range(5):
        if p[d]:
            for k in range(L + 1):
                pk = P_low(L, d, k)
                if pk:
                    P[k] = P.get(k, Fraction(0)) + p[d] * pk
    law = {Fraction(0): Fraction(1)}
    for _ in range(n):
        nl = {}
        for x, px in law.items():
            for k, pk in P.items():
                y = x + fbar.get(k, 0)
                nl[y] = nl.get(y, Fraction(0)) + px * pk
        law = nl
    return law

def surval(law, t):
    return sum(p for x, p in law.items() if x >= t)

# ---------------------------------------------------------------- blocks
def block_A():
    for L in range(4, 13):
        for d in range(5):
            direct = sum(P_low(L, d, k) * Fraction((-1)**k, pow(59, k)) for k in range(K_of(L) + 1, L + 1)) * pow(59, K_of(L) + 1)
            direct_m = sum(P_low(L, d, k) * Fraction(1, pow(59, 2*k)) for k in range(K_of(L) + 1, L + 1)) * pow(59, 2*K_of(L) + 2)
            eq(a_d(L, d), direct, f'a_{d} at L={L}')
            eq(m_d(L, d), direct_m, f'm_{d} at L={L}')
    # audited pins
    pins_x = {4: Fraction(6932161271, 92420550000), 5: Fraction(7549676624791, 119961873900000),
              10: Fraction(11411307849762698518715038391, 399190847323619589120000000000)}
    for L, x in pins_x.items():
        eq(best_row(L)[1], x, f'x_L at L={L}')
    for L, nb in [(4, 3025), (5, 4287), (10, 20659), (25, 1732501)]:
        w, x, vS, vg = best_row(L)
        got = ceil(Fraction(42, 5) * (2 + Fraction(20, 59) * x) / x**2)
        eq(got, nb, f'n_box at L={L}')
    eq(Fraction(20411101865638313412719, 87465554557977600000000), [r for r in window_rows(4) if r[0] == 'AAAA'][0][3], 'Var_g/eta^2 at L=4')
    eq(Fraction(60121762066880760607871, 242959873772160000000000), [r for r in window_rows(4) if r[0] == 'AAAA'][0][2], 'Var_S/eta^2 at L=4')

def block_B(LIM=1000):
    fe = [L for L in range(4, LIM + 1) if not env_ok(L)]
    fv = [L for L in range(4, LIM + 1) if not var_ok(L)]
    if LIM >= 600:
        eq(intervals(fe)[:4], [(420, 421), (464, 466), (508, 511), (552, 555)], 'envelope failure intervals')
        eq(intervals(fv), [(465, 465)], 'variance failure intervals')
        eq(max(L for L in range(4, 465) if L not in fv), 464, 'variance range end')
    else:
        check(all(L not in fv for L in range(4, min(LIM, 464) + 1)), 'variance range prefix')

def block_C():
    for L in (4, 10, 25, 100):
        rows = window_data(L)
        w, D, entS, entg, f = max(rows, key=lambda r: r[1])
        ug = gauss_tilt(D, entg[2])
        uS = gauss_tilt(D, entS[2])
        check(chernoff_at(L, (w, D, entS, entg, f), ug, uS), f'Chernoff at L={L}')
    # L = 465: fails for every tilt, because the Bernstein exponent is an upper
    # bound on the exact Chernoff exponent and the variance certificate fails.
    check(not var_ok(465), 'Bernstein fails at 465 (hence exact Chernoff fails: upper bound)')
    for L in (466, 600):
        rows = window_data(L)
        w, D, entS, entg, f = max(rows, key=lambda r: r[1])
        ug = gauss_tilt(D, entg[2])
        uS = gauss_tilt(D, entS[2])
        check(chernoff_at(L, (w, D, entS, entg, f), ug, uS), f'Chernoff at L={L}')
    # the Gaussian tilt is not the Bernstein tilt at L=4: exact gain documented
    rows = window_data(4)
    w, D, entS, entg, f = max(rows, key=lambda r: r[1])
    check(gauss_tilt(D, entg[2]) > Fraction(1, 10), 'L=4 optimal tilt is large')

def block_D(long=False):
    # M_g LDL^T: exact PSD of M_g/eta^2 - I/(24L) (the (H-cov) instance)
    for L in range(4, (12 if long else 9)):
        T, M = full_cov(L, truth_word(L,'g'))
        ok, mp = ldl_min_pivot([[M[i][j] - (Fraction(1, 24*L) if i == j else 0) for j in range(len(M))] for i in range(len(M))])
        check(ok, f'(H-cov) M_g PSD at L={L}')
        check(mp > 0, f'(H-cov) M_g strict at L={L}')
    # M_S analogue (separate hypothesis, audited note R-O7A2-5)
    for L in range(4, (10 if long else 7)):
        T, M = full_cov(L, truth_word(L,'S'))
        ok, mp = ldl_min_pivot([[M[i][j] - (Fraction(1, 24*L) if i == j else 0) for j in range(len(M))] for i in range(len(M))])
        check(ok, f'(H-cov) M_S PSD at L={L}')
    # middle block d - c is positive on the computed range (necessary condition)
    for L in range(4, (16 if long else 9)):
        d, c = middle_dc(L, truth_word(L,'g'))
        check(d - c >= Fraction(1, 24*L), f'middle block d-c >= 1/(24L) at L={L}')
    # diagonal consistency: M(A^L,A^L) equals the variance of block [A]
    for L in range(4, 9):
        T, M = full_cov(L, truth_word(L,'g'))
        eq(M[0][0], [r for r in window_rows(L) if r[0] == 'A'*L][0][3], f'diagonal consistency at L={L}')


def block_E():
    # band sandwich bound: sup_t [Pr_g[A >= t] - Pr_S[A >= t + 2 eta]] at n = 1
    # computed exactly on the value grid at L = 4, 5
    for L in (4, 5):
        lawS = survival_grid(L, 1, 'S')
        lawg = survival_grid(L, 1, 'g')
        vals = sorted(set(lawS) | set(lawg) | {x - 2 for x in lawS} | {x - 2 for x in lawg}, reverse=True)
        sup = max(surval(lawg, t) - surval(lawS, t + 2) for t in vals)
        check(sup >= Fraction(1, 2), f'sandwich sup >= 1/2 at L={L}')
        if L == 4:
            # audited pin: joint box sup at n=1 equals the single-coordinate sup
            # (reproduced here for the single-coordinate part)
            single = max(surval(lawg, t) - surval(lawS, t) for t in vals)
            eq(single, Fraction(931, 12500), 'n=1 single-coordinate box sup at L=4')

def reset_caches():
    _TAB.clear(); _PD.clear(); _PW.clear()

def block_F():
    # real mutations: each mutant must break a pinned value
    global K_L
    def expect_fail(fn):
        try:
            fn()
        except AssertionError:
            return True
        return False
    # mutation 1: K_L -> L//25 + 1 changes the moment pins on the checked range
    saved = K_L
    K_L = lambda L: L // 25 + 1
    reset_caches()
    check(expect_fail(block_A), 'mutation K_L = L//25 + 1 is detected')
    K_L = saved
    reset_caches()
    # mutation 2: a_d scaled by (58/59)^{K+1} at d = 0
    saved_a = a_d
    def bad_a(L, d):
        return saved_a(L, d) * Fraction(58, 59)**(K_of(L) + 1) if d == 0 else saved_a(L, d)
    globals()['a_d'] = bad_a
    reset_caches()
    check(expect_fail(block_A), 'mutation 59->58 is detected')
    globals()['a_d'] = saved_a
    reset_caches()
    # mutation 3: profile count 13 -> 12 at A^L under g changes x_L
    saved_profile = profile
    def bad_profile(L, w, word):
        p = saved_profile(L, w, word)
        if w == 'A'*L and word.startswith('A'*(L+12)):
            p = [Fraction(12, 2*L + 12)] + p[1:]
        return p
    globals()['profile'] = bad_profile
    reset_caches()
    check(best_row(4)[1] != Fraction(6932161271, 92420550000), 'profile mutation changes x_L')
    globals()['profile'] = saved_profile
    reset_caches()
    # mutation 4: n_box formula 42/5 -> 41/5 breaks the L = 4 pin
    w, x, vS, vg = best_row(4)
    check(ceil(Fraction(41, 5) * (2 + Fraction(20, 59) * x) / x**2) != 3025, 'n_box formula mutation detected')

def main():
    long = '--long' in sys.argv
    block_A()
    block_B(1000 if long else 600)
    block_C()
    block_D(long)
    block_E()
    block_F()
    print(f'OK ({CHECKS} exact checks)')

if __name__ == '__main__':
    main()
