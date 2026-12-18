#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-anti3-506.md (O7 anti3 audit, #506).

Exact only: integers and Fractions; no randomness; no floating point in any
decision.  No code is shared with verify_506_x10_o7_anti3.py or with any
other 506 verifier; every quantity is recomputed by a different route.

Blocks
  [A] moments a_d, m_d by integer polynomial sums, checked against a
      brute-force per-read law at L = 4; the pins x_L (L = 4,5,10),
      n_box (L = 4,5,10,25) and Var_g/eta^2, Var_S/eta^2 at L = 4.
  [B] independent certificate sweep L = 4..500 (envelope, exact variance,
      optimised two-tail split) and the failure intervals.
  [C] the exact Chernoff exponents of the two tails needed by a
      (7/8,1/8) witness.  The note's E_g/E_S are not those exponents: at
      L = 100 the note's E_S certificate holds and the exact upper-tail
      Chernoff bound under S also holds, so the note's criterion would
      conclude both Pr_S[A >= ell] >= 7/8 and <= 1/8.  The corrected
      exponents are certified exactly at L = 4, 10, 25, 100 and the
      L = 465 failure is proved for every tilt by a tangent argument.
  [D] (H-cov) from an independent two-dimensional DP joint second moment:
      M_g at L = 4..8 and M_S at L = 4..6 (exact LDL^T), the middle block
      d - c >= 1/(24L) at L = 4..8, translation invariance and the
      diagonal consistency.
  [E] band sandwich at L = 4, n = 1: exhaustive over band corners, the
      per-coordinate form (it needs w* maximising ell), and the pinned
      single-coordinate sup 931/12500.

Usage: python3 verify_506_x10_o7_anti3_audit.py [--long]
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial

CHECKS = 0
def check(cond, msg=''):
    global CHECKS
    if not cond:
        raise AssertionError('FAILED: ' + msg)
    CHECKS += 1

def eq(got, want, msg=''):
    check(got == want, f'{msg}: got {got}, want {want}')

# ---------------------------------------------------------------- setup
def K_of(L):
    return L // 25

def pair_words(L):
    return 'A'*(L+5)+'C', 'A'*(L+12)+'C'+'A'*(L-2)+'C'

def n_of(L, C0=1):
    B = 2*L+12
    return 4*C0*B**4*(B+3)

def n_box(L, x):
    # ceil((42/5)(2+(20/59)x)/x^2)
    q = Fr(42, 5)*(2+Fr(20, 59)*x)/x**2
    return -((-q.numerator)//q.denominator)

def window_types(L):
    ws = ['A'*L, 'C'+'A'*(L-2)+'C', 'C'+'A'*(L-1), 'A'*(L-1)+'C', 'A'+'C'+'A'*(L-2)]
    out = []
    for w in ws:
        if w not in out:
            out.append(w)
    return out

# ---------------------------------------------------------------- [A] moments
_POW = {}
def pow_tables(L):
    if _POW.get('L') == L:
        return _POW['v']
    p19 = [1]*(L+1)
    p59 = [1]*(L+1)
    for i in range(1, L+1):
        p19[i] = p19[i-1]*19
        p59[i] = p59[i-1]*59
    _POW.clear(); _POW['L'] = L; _POW['v'] = (p19, p59)
    return p19, p59

def count_coeffs(L, d):
    """integer coefficients of (19+z)^(L-d)(1+59z)^d, by the binomial form."""
    p19, p59 = pow_tables(L)
    out = [0]*(L+1)
    for k in range(L+1):
        s = 0
        for j in range(max(0, k-(L-d)), min(d, k)+1):
            s += comb(L-d, k-j)*p19[L-d-(k-j)]*comb(d, j)*p59[j]
        out[k] = s
    return out

_MOM = {}
def moments(L):
    """(a_d, m_d) for d = 0..4, exact, by integer sums over k > K_L."""
    if _MOM.get('L') == L:
        return _MOM['v']
    K = K_of(L)
    p59 = [1]*(L+1)
    p59sq = [1]*(L+1)
    for i in range(1, L+1):
        p59[i] = p59[i-1]*59
        p59sq[i] = p59sq[i-1]*59*59
    A = []
    M = []
    for d in range(5):
        den = 20**(L-d)*60**d
        coeff = count_coeffs(L, d)
        sa = 0
        sm = 0
        for k in range(K+1, L+1):
            c = coeff[k]
            if c:
                sa += c*((-1)**k)*p59[L-k]
                sm += c*p59sq[L-k]
        A.append(Fr(59**(K+1)*sa, den*p59[L]))
        M.append(Fr(59**(2*K+2)*sm, den*p59sq[L]))
    _MOM.clear(); _MOM['L'] = L; _MOM['v'] = (A, M)
    return A, M

def profile(L, w, truth):
    """p_truth(d), d = 0..4, exact fraction of the h start windows."""
    h = len(truth)
    cT = [j for j in range(h) if truth[j] == 'C']
    cW = [j for j in range(L) if w[j] == 'C']
    dist = {}
    for s in range(h):
        cV = set(c for c in ((c-s) % h for c in cT) if c < L)
        d = len(cV ^ set(cW))
        dist[d] = dist.get(d, 0)+1
    return [Fr(dist.get(d, 0), h) for d in range(5)]

def window_stats(L, w, truth, AM=None):
    A, M = AM if AM is not None else moments(L)
    p = profile(L, w, truth)
    phi = sum(p[d]*A[d] for d in range(5))
    m2 = sum(p[d]*M[d] for d in range(5))
    return phi, m2-phi*phi, p

def best_row(L):
    A, M = moments(L)
    S, g = pair_words(L)
    rows = []
    for w in window_types(L):
        ps = window_stats(L, w, S, (A, M))
        pg = window_stats(L, w, g, (A, M))
        rows.append((w, pg[0]-ps[0], ps[1], pg[1]))
    return max(rows, key=lambda r: (r[1], r[0]))

def brute_read_law(L, truth):
    """Exact per-read law of k at every window, by enumerating all 4^L reads."""
    from itertools import product
    h = len(truth)
    T = window_types(L)
    law = {}
    for s in range(h):
        v = [truth[(s+i) % h] for i in range(L)]
        for Y in product('ACGT', repeat=L):
            pr = Fr(1)
            for i in range(L):
                pr *= Fr(19, 20) if Y[i] == v[i] else Fr(1, 60)
            key = tuple(sum(1 for i in range(L) if Y[i] != w[i]) for w in T)
            law[key] = law.get(key, Fr(0))+pr/h
    return T, law

def block_A():
    # a_d, m_d against the brute-force per-read law at L = 4
    L = 4
    A, M = moments(L)
    S, g = pair_words(L)
    for truth in (S, g):
        for w in window_types(L)[:2]:
            phi, var, p = window_stats(L, w, truth, (A, M))
            T, law = brute_read_law(L, truth)
            j = T.index(w)
            bphi = sum(pr*fval(L, k) for key, pr in law.items() for k in [key[j]])
            bm2 = sum(pr*fval(L, k)**2 for key, pr in law.items() for k in [key[j]])
            eq(phi, bphi, f'phi at w={w} truth={truth[:6]}')
            eq(var, bm2-bphi*bphi, f'variance at w={w} truth={truth[:6]}')
    # pins of the note's Section 2 and the anti2 audit
    pins_x = {4: Fr(6932161271, 92420550000),
              5: Fr(7549676624791, 119961873900000),
              10: Fr(11411307849762698518715038391, 399190847323619589120000000000)}
    for L, x in pins_x.items():
        eq(best_row(L)[1], x, f'x_L at L={L}')
    for L, nb in [(4, 3025), (5, 4287), (10, 20659), (25, 1732501)]:
        x = best_row(L)[1]
        eq(n_box(L, x), nb, f'n_box at L={L}')
    eq(n_box(25, best_row(25)[1]) <= n_of(25), True, 'n_box(25) <= n_L')
    for w, want in [('AAAA', Fr(20411101865638313412719, 87465554557977600000000))]:
        eq(window_stats(4, w, pair_words(4)[1])[1], want, 'Var_g/eta^2 at L=4')
    eq(window_stats(4, 'AAAA', pair_words(4)[0])[1],
       Fr(60121762066880760607871, 242959873772160000000000), 'Var_S/eta^2 at L=4')

# ---------------------------------------------------------------- [B] sweep
def env_ok(L):
    w, x, vS, vg = best_row(L)
    t = x/2
    return x > 0 and n_of(L)*t*t >= Fr(21, 10)*(2+Fr(40, 59)*t)

def var_ok(L):
    w, x, vS, vg = best_row(L)
    t = x/2
    return x > 0 and n_of(L)*t*t >= Fr(21, 10)*(2*max(vS, vg)+Fr(40, 59)*t)

def tmin(L, v):
    """least rational t (denominator 2^40) with n t^2 >= (21/10)(2v+(40/59)t)."""
    n = n_of(L)
    T = Fr(n, 1)/Fr(21, 10)
    c = Fr(40, 59)
    Q = 1 << 40
    lo, hi = 0, Q+1
    def p(a):
        t = Fr(a, Q)
        return T*t*t - c*t - 2*v
    while p(hi) < 0:
        hi *= 2
    while lo < hi:
        mid = (lo+hi)//2
        if p(mid) >= 0:
            hi = mid
        else:
            lo = mid+1
    return Fr(lo, Q)

def split_ok(L):
    w, x, vS, vg = best_row(L)
    if x <= 0:
        return False
    return tmin(L, vg)+tmin(L, vS) <= x

def intervals(fails):
    out = []
    for L in fails:
        if out and L == out[-1][1]+1:
            out[-1][1] = L
        else:
            out.append([L, L])
    return [tuple(r) for r in out]

def block_B(LIM=500):
    fe = [L for L in range(4, LIM+1) if not env_ok(L)]
    fv = [L for L in range(4, LIM+1) if not var_ok(L)]
    fs = [L for L in range(4, LIM+1) if not split_ok(L)]
    check(420 in fe and 419 not in fe, 'envelope first failure is 420')
    check(all(L not in fe for L in range(4, 420)), 'envelope holds on [4,419]')
    eq(intervals(fe), [(420, 421), (464, 466), (508, 511), (552, 555)],
       'envelope failure intervals, complete')
    check(all(L not in fv for L in range(4, 465)), 'variance holds on [4,464]')
    check(465 in fv and 466 not in fv, 'variance fails exactly at 465, recovers at 466')
    check(all(L not in fv for L in range(466, LIM+1)), 'variance holds on [466,LIM]')
    eq(intervals(fv), [(465, 465)], 'variance failure intervals, complete')
    eq(intervals(fs), [(465, 465)], 'split certificate range')

# ---------------------------------------------------------------- [C] Chernoff
def exp_bracket(x):
    """Rigorous rational lo <= e^x <= hi (Lagrange remainder on e^{-|x|})."""
    if x == 0:
        return Fr(1), Fr(1)
    ax = abs(x)
    terms = 3 if ax <= Fr(1, 100) else (24 if ax <= 1 else 64)
    S = Fr(0)
    term = Fr(1)
    for j in range(terms+1):
        S += term
        term = term*(-ax)/(j+1)
    err = ax**(terms+1)/factorial(terms+1)
    lo_m, hi_m = S-err, S+err
    check(lo_m > 0, 'exp bracket positive')
    if x > 0:
        return 1/hi_m, 1/lo_m
    return lo_m, hi_m

def log_lower(y):
    """A rational lower bound of log y for y > 0 (y near 1)."""
    z = y-1
    if z >= 0:
        return z-z*z/2
    return z-z*z/(2*(1+z))

def log_upper(y):
    """A rational upper bound of log y for y > 0 (y near 1)."""
    z = y-1
    if z >= 0:
        return z-z*z/2+z*z*z/3
    return z-z*z/2

def read_law(L, w, truth):
    """k -> probability of the read mismatch count at window w, exact."""
    p = profile(L, w, truth)
    den = [20**(L-d)*60**d for d in range(5)]
    coeff = [count_coeffs(L, d) for d in range(5)]
    P = {}
    for d in range(5):
        if p[d]:
            for k in range(L+1):
                c = coeff[d][k]
                if c:
                    P[k] = P.get(k, Fr(0))+p[d]*Fr(c, den[d])
    return P

def fval(L, k):
    K = K_of(L)
    if k <= K:
        return 0
    return Fr((-1)**k, 59**(k-K-1))

def m_hi(P, L, u):
    """Upper bound of E[e^{u f(k)}]."""
    tot = Fr(0)
    for k, pk in P.items():
        if pk:
            lo, hi = exp_bracket(u*fval(L, k))
            tot += pk*hi
    return tot

def m_lo(P, L, u):
    tot = Fr(0)
    for k, pk in P.items():
        if pk:
            lo, hi = exp_bracket(u*fval(L, k))
            tot += pk*lo
    return tot

def md_hi(P, L, u):
    """Upper bound of |E[f e^{u f}]| (for the derivative of log M)."""
    tot = Fr(0)
    for k, pk in P.items():
        if pk:
            lo, hi = exp_bracket(u*fval(L, k))
            tot += pk*abs(fval(L, k))*hi
    return tot

def block_C(long=False):
    L = 100
    w = best_row(L)[0]
    S, g = pair_words(L)
    pg = window_stats(L, w, g)
    ps = window_stats(L, w, S)
    D = pg[0]-ps[0]
    t = D/2
    n = n_of(L)
    Pg = read_law(L, w, g)
    PS = read_law(L, w, S)
    u = Fr(50, 95783)                      # the tilt the note's table uses
    # (1) the note's E_S: n E_S >= 21/10
    M_lo = m_lo(PS, L, -u)
    note_ES_lo = u*t-log_upper(m_hi(PS, L, -u))-u*ps[0]
    check(n*note_ES_lo >= Fr(21, 10), 'note E_S certificate at L=100')
    # (2) the exact S upper tail: n [u ell - log M_S(u)] >= 21/10
    ex_up_lo = u*(ps[0]+t)-log_upper(m_hi(PS, L, u))
    check(n*ex_up_lo >= Fr(21, 10), 'exact S upper-tail Chernoff at L=100')
    # (3) the note's E_g and the exact g lower tail of the complement
    note_Eg_lo = u*t-log_upper(m_hi(Pg, L, u))+u*pg[0]
    check(n*note_Eg_lo >= Fr(21, 10), 'note E_g certificate at L=100')
    ex_low_lo = -u*(pg[0]-t)-log_upper(m_hi(Pg, L, -u))
    check(n*ex_low_lo >= Fr(21, 10), 'exact g lower-tail Chernoff at L=100')
    # so the note's E_S would give Pr_S[A >= ell] >= 7/8 while the exact
    # Markov bound gives Pr_S[A >= ell] <= e^{-21/10} < 1/8.

    # corrected exact certificates (rational tilts, exact decision); the
    # L = 466, 600 pins (exact) are the slow ones, kept for --long
    for L in ((4, 10, 25, 100, 466, 600) if long else (4, 10, 25, 100)):
        S, g = pair_words(L)
        w = best_row(L)[0]
        n = n_of(L)
        pg = window_stats(L, w, g)
        ps = window_stats(L, w, S)
        D = pg[0]-ps[0]
        t = D/2
        Pg = read_law(L, w, g)
        PS = read_law(L, w, S)
        for side, P, phi, sgn in (('g', Pg, pg[0], -1), ('S', PS, ps[0], +1)):
            v = pg[1] if side == 'g' else ps[1]
            base = (t/v).limit_denominator(10**6)
            ok = False
            for mult in (Fr(1), Fr(3, 4), Fr(5, 4), Fr(1, 2), Fr(3, 2), Fr(2)):
                u = (base*mult).limit_denominator(10**6)
                if u <= 0:
                    continue
                if side == 'g':
                    # -u phi + u t - log M_g(-u) >= 21/(10n)
                    ex_lo = -u*phi+u*t-log_upper(m_hi(P, L, -u))
                else:
                    # u phi + u t - log M_S(u) >= 21/(10n)
                    ex_lo = u*phi+u*t-log_upper(m_hi(P, L, u))
                if n*ex_lo >= Fr(21, 10):
                    ok = True
                    break
            check(ok, f'corrected exact Chernoff {side} at L={L}')

    # L = 465: fails for every tilt.  E(u) = u t - log(M(-u) e^{u phi}) is
    # concave, E(0) = 0, E'(0) = t, E'(u) = t + m(-u) - phi with
    # m(-u) = M'(-u)/M(-u) decreasing; |f| <= 1.
    L = 465
    S, g = pair_words(L)
    w = best_row(L)[0]
    n = n_of(L)
    phi, var, _ = window_stats(L, w, g)
    t = (window_stats(L, w, g)[0]-window_stats(L, w, S)[0])/2
    P = read_law(L, w, g)
    thr = Fr(21, 10)/n
    m2 = var+phi*phi
    m3p = sum(pk*abs(fval(L, k))**3 for k, pk in P.items())
    u_last = Fr(1, 10**7)
    e_u = exp_bracket(u_last)[1]

    def Mlo(u):
        return 1-u*phi+u*u*m2/2-u_last**3*m3p*e_u/6

    def Ehi(u):
        return u*t-u*phi-log_lower(Mlo(u))

    def dhi(u):
        return t-phi+(phi-u*m2+u_last*u_last*m3p*e_u/2)/Mlo(u)

    # [0, 1e-8]: E(u) <= u t because E' <= E'(0) = t
    u0 = Fr(1, 10**8)
    check(u0*t < thr, '465: [0,u0] tangent bound')
    grid = [Fr(1, 10**8), Fr(1, 10**7)]
    for i, u in enumerate(grid):
        check(Mlo(u) > 0, '465: M lower bound positive')
        if i+1 < len(grid):
            nxt = grid[i+1]
            val = Ehi(u)+max(dhi(u), Fr(0))*(nxt-u)
            check(val < thr, f'465: interval [{u},{nxt}]')
        else:
            check(Ehi(u) < thr, '465: E(u_last) upper bound')
            check(dhi(u) < 0, '465: E\'(u_last) < 0')
    # E' is decreasing, so E(u) <= E(u_last) for every u >= u_last and
    # E(u) <= 21/(10n) on all of [0, inf): no tilt certifies the witness.

# ---------------------------------------------------------------- [D] (H-cov)
def joint_second_dp(L, v, w, wp):
    """E_v[F_w F_w']/eta^2 by a 2-D polynomial DP (K_L = 0 only)."""
    K = K_of(L)
    check(K == 0, 'DP joint moment needs K_L = 0')
    poly = {(0, 0): Fr(1)}
    for i in range(L):
        vi = v[i]
        new = {}
        for a in 'ACGT':
            ka = Fr(19, 20) if a == vi else Fr(1, 60)
            dp = 0 if a == w[i] else 1
            dq = 0 if a == wp[i] else 1
            for (p, q), c in poly.items():
                key = (p+dp, q+dq)
                new[key] = new.get(key, Fr(0))+c*ka
        poly = new
    tot = Fr(0)
    for (p, q), c in poly.items():
        if p > K and q > K:
            tot += c*Fr((-1)**(p+q), 59**(p+q-2*K-2))
    return tot

def phi_dp(L, v, w):
    K = K_of(L)
    poly = {0: Fr(1)}
    for i in range(L):
        vi = v[i]
        new = {}
        for a in 'ACGT':
            ka = Fr(19, 20) if a == vi else Fr(1, 60)
            d = 0 if a == w[i] else 1
            for p, c in poly.items():
                new[p+d] = new.get(p+d, Fr(0))+c*ka
        poly = new
    return sum(c*Fr((-1)**p, 59**(p-K-1)) for p, c in poly.items() if p > K)

def starts(truth, L):
    h = len(truth)
    return [[truth[(s+i) % h] for i in range(L)] for s in range(h)]

def full_cov_dp(L, truth):
    T = ['A'*L, 'C'+'A'*(L-1), 'A'*(L-1)+'C', 'C'+'A'*(L-2)+'C']
    T += ['A'*a+'C'+'A'*(L-1-a) for a in range(1, L-1)]
    V = starts(truth, L)
    n = len(T)
    phi = [sum(phi_dp(L, v, w) for v in V)/len(V) for w in T]
    M = [[Fr(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            e = sum(joint_second_dp(L, v, T[i], T[j]) for v in V)/len(V)
            M[i][j] = M[j][i] = e-phi[i]*phi[j]
    return T, M

def ldl_min(M, shift):
    n = len(M)
    A = [row[:] for row in M]
    mp = None
    for j in range(n):
        p = A[j][j]-shift
        if p <= 0:
            return False, p
        mp = p if mp is None else min(mp, p)
        for i in range(j+1, n):
            if A[i][j]:
                r = A[i][j]/p
                for k in range(j, n):
                    A[i][k] -= r*A[j][k]
    return True, mp

def block_D(long=False):
    for L in range(4, (9 if not long else 10)):
        T, M = full_cov_dp(L, pair_words(L)[1])
        ok, mp = ldl_min(M, Fr(1, 24*L))
        check(ok, f'(H-cov) M_g PSD at L={L}')
    for L in range(4, (7 if not long else 8)):
        T, M = full_cov_dp(L, pair_words(L)[0])
        ok, mp = ldl_min(M, Fr(1, 24*L))
        check(ok, f'(H-cov) M_S PSD at L={L}')
    for L in range(4, (9 if not long else 11)):
        T, M = full_cov_dp(L, pair_words(L)[1])
        # middle indices 4..L+1; separations (j-i) mod L
        mid = list(range(4, L+2))
        d = M[mid[0]][mid[0]]
        c = M[mid[0]][mid[1]]
        check(d-c >= Fr(1, 24*L), f'middle block d-c at L={L}')
        # translation invariance: entries depend only on the separation
        seen = {}
        for i in mid:
            for j in mid:
                s = (j-i) % L
                if s in seen:
                    eq(M[i][j], seen[s], f'translation invariance at L={L}, s={s}')
                else:
                    seen[s] = M[i][j]
        # diagonal consistency with the exact per-window variance
        eq(M[0][0], window_stats(L, 'A'*L, pair_words(L)[1])[1], f'diagonal at L={L}')

# ---------------------------------------------------------------- [E] sandwich
def block_E():
    L = 4
    S, g = pair_words(L)
    T = window_types(L)
    vals = sorted({fval(L, k) for k in range(L+1)})
    _, lawg = brute_read_law(L, g)
    _, lawS = brute_read_law(L, S)
    atoms = list(lawg.items())
    atomsS = list(lawS.items())

    def orth(atom_list, ell):
        return sum(pr for key, pr in atom_list if all(fval(L, k) >= e for k, e in zip(key, ell)))

    def surv(atom_list, j, t):
        return sum(pr for key, pr in atom_list if fval(L, key[j]) >= t)

    checked = 0
    hold_max = 0
    viol_other = 0
    box_sup = None
    band_sup = None
    for ell in __import__('itertools').product(vals, repeat=len(T)):
        gap = orth(atoms, ell)-orth(atomsS, ell)
        box_sup = gap if box_sup is None else max(box_sup, gap)
        if max(ell)-min(ell) > 2:
            continue
        checked += 1
        band_sup = gap if band_sup is None else max(band_sup, gap)
        imax = max(range(len(T)), key=lambda i: ell[i])
        if gap <= surv(atoms, imax, ell[imax])-surv(atomsS, imax, ell[imax]+2):
            hold_max += 1
        for i in range(len(T)):
            if i != imax:
                if gap > surv(atoms, i, ell[i])-surv(atomsS, i, ell[i]+2):
                    viol_other += 1
    check(checked > 0, 'band corners enumerated')
    eq(box_sup, Fr(931, 12500), 'n=1 joint box sup at L=4')
    eq(band_sup, Fr(931, 12500), 'band-restricted box sup equals the full one')
    check(hold_max == checked, 'sandwich holds for every band corner at w* = argmax ell')
    # the statement "for every coordinate w*" is not what the proof gives;
    # at L = 4, n = 1 no counterexample was found either
    print(f'  [E] band corners {checked}; per-coordinate violations for w* != argmax: {viol_other}')

    # the pinned single-coordinate sup at n = 1
    single = max(surv(atoms, 0, t)-surv(atomsS, 0, t) for t in vals)
    eq(single, Fr(931, 12500), 'n=1 single-coordinate sup at L=4')
    # at the 7/8 quantile of A(w*) under g the S term vanishes
    qg = max(t for t in vals if surv(atoms, 0, t) >= Fr(7, 8))
    eq(surv(atomsS, 0, qg+2), Fr(0), 'second term vanishes at the g quantile')
    check(surv(atoms, 0, qg)-surv(atomsS, 0, qg+2) >= Fr(7, 8), 'sandwich right side >= 7/8 at the quantile')

def main():
    long = '--long' in sys.argv
    block_A()
    block_B(600)
    block_C(long)
    block_D(long)
    block_E()
    print(f'OK ({CHECKS} exact checks)')

if __name__ == '__main__':
    main()
