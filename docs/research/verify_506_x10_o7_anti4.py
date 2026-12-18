#!/usr/bin/env python3
"""Verifier for x10-o7-anti4-506.md (O7 anti4 packet, #506 milestone 2).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision.  Prints the number of checks and OK.

Blocks
  [A] the exact window ledger at L = 465: the truth start-window counts,
      the distance profiles of the eight window types, the pinned tuples.
  [B] the per-read moments a_d, m_d (direct polynomial route), the pinned
      truncated values, and the internal diagonal check
      E[F_w^2]/eta^2 = sum_d p_x(d) m_d.
  [C] Delta(w) = phi_g(w) - phi_S(w): the exact identities
      Delta(A^L) = Delta(CA^{L-2}C) = x, Delta(CA^{L-1}) = Delta(A^{L-1}C)
      = -x, Delta(middle) = -y, with x, y > 0 pinned, and y/x pinned.
  [D] the exact per-read variances and the exact joint second moment:
      the joint-moment routine is validated by brute force over all 4^L
      reads at L = 4, its diagonal agrees with [B], and the pinned
      variances/covariances at L = 465 are checked in two-sided decimal
      windows.
  [E] the linear (Bernstein/Chernoff) cap: the exact two-coordinate
      quadratic forms (n/2) t^T M_x^{-1} t for x in {g, S} are pinned and
      proved < 21/10, together with the mean/sd certified brackets.
  [F] real mutations: each mutation of a claimed input makes a pinned
      check fail.
"""

import sys
from fractions import Fraction
from math import comb

L = 465
K = L // 25

PA = Fraction(19, 20)
PB = Fraction(1, 60)

CHECKS = 0
def check(ok, msg):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise SystemExit('FAIL: ' + msg)

# ---------------------------------------------------------------- decimals
def trunc(fr, nd):
    """Exact truncation of a Fraction toward zero as a decimal string."""
    num, den = fr.numerator, fr.denominator
    sign = '-' if num < 0 else ''
    num = abs(num)
    scale = 10 ** nd
    q = (num * scale) // den
    return sign + str(q // scale) + '.' + str(q % scale).zfill(nd)

def trunc_sci(fr, sig=12):
    """Exact significant-digit truncation toward zero, e.g. 3.93941263693e-9."""
    if fr == 0:
        return '0'
    num, den = abs(fr.numerator), fr.denominator
    sign = '-' if fr < 0 else ''
    e = len(str(num)) - len(str(den))
    def ge(e):
        if e >= 0:
            return num >= den * 10 ** e
        return num * 10 ** (-e) >= den
    while not ge(e):
        e -= 1
    while ge(e + 1):
        e += 1
    shift = sig - 1 - e
    if shift >= 0:
        mant = (num * 10 ** shift) // den
    else:
        mant = num // (den * 10 ** (-shift))
    s = str(mant)
    return sign + s[0] + '.' + s[1:] + 'e' + str(e)

def pin(fr, shown, nd=12):
    check(trunc(fr, nd) == shown, 'pin %s != %s' % (shown, trunc(fr, nd)))

def pin_sci(fr, shown, sig=12):
    check(trunc_sci(fr, sig) == shown, 'pin %s != %s' % (shown, trunc_sci(fr, sig)))

# ---------------------------------------------------------------- truth pair
def truth_windows(which):
    """Distinct start windows of the truth as {C-position set: count}."""
    if which == 'S':
        d = {frozenset(): 6}
        for j in range(L):
            d[frozenset((j,))] = 1
        return d
    d = {frozenset(): 13, frozenset((0, L - 1)): 1}
    for j in range(L):
        d[frozenset((j,))] = 1 if j in (0, L - 1) else 2
    return d

def profile(which, W):
    """Exact p_x(d), d = 0..4, at the window with C-position set W."""
    counts = truth_windows(which)
    h = sum(counts.values())
    out = [0] * 5
    for V, c in counts.items():
        out[len(W ^ V)] += c
    return tuple(Fraction(c, h) for c in out)

# ---------------------------------------------------------------- moments
def poly_d(d):
    """Integer coefficients of (19+z)^(L-d) (1+59z)^d."""
    p = [1]
    for _ in range(L - d):
        new = [0] * (len(p) + 1)
        for i, c in enumerate(p):
            new[i] += 19 * c
            new[i + 1] += c
        p = new
    for _ in range(d):
        new = [0] * (len(p) + 1)
        for i, c in enumerate(p):
            new[i] += c
            new[i + 1] += 59 * c
        p = new
    return p

def moments(Kval=K):
    """a_d, m_d for d = 0..4, from the direct coefficient polynomials."""
    A, M = [], []
    for d in range(5):
        p = poly_d(d)
        den = (20 ** (L - d)) * (60 ** d)
        sa = Fraction(0)
        sm = Fraction(0)
        for k in range(Kval + 1, L + 1):
            c = p[k]
            if c == 0:
                continue
            sa += c * (Fraction(-1) ** k) * Fraction(1, 59 ** (k - Kval - 1))
            sm += c * Fraction(1, 59 ** (2 * (k - Kval - 1)))
        A.append(sa / den)
        M.append(sm / den)
    return A, M

def f_of(k):
    """F_w/eta_L as a function of k: (-1)^k 59^(K+1-k) for k > K, else 0."""
    if k <= K:
        return 0
    v = Fraction(1, 59 ** (k - K - 1))
    return v if k % 2 == 0 else -v

# ---------------------------------------------------------------- joint moment
def _factor(v, w, wp):
    """Law of (u,u') = (1[r != w], 1[r != wp]) for r ~ K(v,.)."""
    out = {}
    for r in 'ACGT':
        pr = PA if r == v else PB
        key = (1 if r != w else 0, 1 if r != wp else 0)
        out[key] = out.get(key, Fraction(0)) + pr
    return out

def _mul1(A, B, Kval):
    C = [Fraction(0)] * (min(Kval, len(A) + len(B) - 2) + 1)
    for i, a in enumerate(A):
        if i > Kval:
            break
        if a == 0:
            continue
        for j, b in enumerate(B):
            if b == 0:
                continue
            if i + j > Kval:
                break
            C[i + j] += a * b
    return C

def _mul2(A, B, Kval):
    C = [[Fraction(0)] * (Kval + 1) for _ in range(Kval + 1)]
    for i1, row in enumerate(A):
        if i1 > Kval:
            break
        for j1, a in enumerate(row):
            if a == 0 or j1 > Kval:
                continue
            for i2, row2 in enumerate(B):
                if i1 + i2 > Kval:
                    break
                for j2, b in enumerate(row2):
                    if b == 0 or j1 + j2 > Kval:
                        continue
                    C[i1 + i2][j1 + j2] += a * b
    return C

def moment_v(Kval, Cset, w, wp):
    """E_v[F_w F_w'] for the fixed truth start window v (C-set Cset).

    Exact: expand prod_i (19/20 + 1/20 z z') over the A positions and the
    per-position factor over the special positions, then keep the terms
    k, k' > K (subtract k <= K, k' <= K, add back both) with
    f(k) = (-1)^k 59^(K+1-k).
    """
    special = set(Cset) | set(w) | set(wp)
    N = L - len(special)
    c = Fraction(-1, 59)
    b00, b11 = Fraction(19, 20), Fraction(1, 20)
    basepow = [comb(N, t) * (b00 ** (N - t)) * ((b11 * c) ** t) for t in range(min(Kval, N) + 1)]
    full_sp = Fraction(1)
    uni = [Fraction(1)]     # polynomial in z at z' = c
    uni2 = [Fraction(1)]    # polynomial in z' at z = c
    bi = [[Fraction(1)]]
    for i in sorted(special):
        vi = 'C' if i in Cset else 'A'
        wi = 'C' if i in w else 'A'
        wpi = 'C' if i in wp else 'A'
        f = _factor(vi, wi, wpi)
        full_sp *= sum(p * (c ** (u + up)) for (u, up), p in f.items())
        lin = [Fraction(0), Fraction(0)]
        lin2 = [Fraction(0), Fraction(0)]
        for (u, up), p in f.items():
            lin[u] += p * (c ** up)
            lin2[up] += p * (c ** u)
        uni = _mul1(uni, lin, Kval)
        uni2 = _mul1(uni2, lin2, Kval)
        maxu = max(u for u, _ in f)
        maxup = max(up for _, up in f)
        fp = [[Fraction(0)] * (maxup + 1) for _ in range(maxu + 1)]
        for (u, up), p in f.items():
            fp[u][up] += p
        bi = _mul2(bi, fp, Kval)
    full = (b00 + b11 * c * c) ** N * full_sp
    H = _mul1(basepow, uni, Kval)
    Bw = sum(H[k] * (c ** k) for k in range(len(H)))
    H2 = _mul1(basepow, uni2, Kval)
    Bwp = sum(H2[k] * (c ** k) for k in range(len(H2)))
    basebi = [[Fraction(0)] * (min(Kval, N) + 1) for _ in range(min(Kval, N) + 1)]
    for t in range(min(Kval, N) + 1):
        basebi[t][t] = comb(N, t) * (b00 ** (N - t)) * (b11 ** t)
    Bi = _mul2(basebi, bi, Kval)
    Bboth = sum(Bi[k][kp] * (c ** (k + kp)) for k in range(Kval + 1) for kp in range(Kval + 1))
    return Fraction(59) ** (2 * Kval + 2) * (full - Bw - Bwp + Bboth)

def moment_pair(W1, W2, which, Kval=K):
    """E_x[F_w F_w'] averaged over the h start windows of the truth."""
    counts = truth_windows(which)
    h = sum(counts.values())
    Spos = W1 | W2
    total = Fraction(0)
    generic = 0
    for V, mult in counts.items():
        if len(V) == 1 and next(iter(V)) not in Spos:
            generic += mult
        else:
            total += mult * moment_v(Kval, V, W1, W2)
    if generic:
        j0 = next(j for j in range(L) if j not in Spos)
        total += generic * moment_v(Kval, frozenset((j0,)), W1, W2)
    return total / h

# ---------------------------------------------------------------- window data
TYPES = {
    'A': frozenset(),
    '2C': frozenset((0, L - 1)),
    'end0': frozenset((0,)),
    'endL': frozenset((L - 1,)),
    'mid1': frozenset((1,)),
    'mid2': frozenset((2,)),
    'midmid': frozenset((L // 2,)),
}

A_MOM, M_MOM = moments()

def phi_var(which, name):
    ps, pg = PROF[name]
    p = pg if which == 'g' else ps
    phi = sum(p[d] * A_MOM[d] for d in range(5))
    m2 = sum(p[d] * M_MOM[d] for d in range(5))
    return phi, m2 - phi * phi

def delta(name):
    ps, pg = PROF[name]
    return sum((pg[d] - ps[d]) * A_MOM[d] for d in range(5))

PROF = {name: (profile('S', W), profile('g', W)) for name, W in TYPES.items()}

N_L = 4 * (2 * L + 12) ** 4 * (2 * L + 12 + 3)
ETA = Fraction(59, 56) ** L * Fraction(1, 59 ** (K + 1))

X = delta('A')                  # Delta(A^L) = Delta(CA^{L-2}C)
Y = -delta('mid1')              # -Delta(middle)

def cov(which, n1, n2):
    mom = moment_pair(TYPES[n1], TYPES[n2], which)
    p1, _ = phi_var(which, n1)
    p2, _ = phi_var(which, n2)
    return mom - p1 * p2

def two_by_two(which):
    v1 = phi_var(which, 'A')[1]
    v2 = phi_var(which, '2C')[1]
    c = cov(which, 'A', '2C')
    return v1, v2, c

def cap2(which, t1, t2):
    """Exact (n/2) t^T M^{-1} t for the 2x2 block (A^L, 2C)."""
    v1, v2, c = two_by_two(which)
    det = v1 * v2 - c * c
    q = (v2 * t1 * t1 - 2 * c * t1 * t2 + v1 * t2 * t2) / det
    return Fraction(N_L, 2) * q

# ================================================================ [A]
print('[A] exact window ledger at L = 465')
check(L == 465 and K == 18, 'L, K')
check(sum(truth_windows('S').values()) == L + 6, '|S|')
check(sum(truth_windows('g').values()) == 2 * L + 12, '|g|')
PINS = {
    'A': (('2/157', '155/157', '0', '0', '0'),
          ('13/942', '464/471', '1/942', '0', '0')),
    '2C': (('0', '2/471', '2/157', '463/471', '0'),
           ('1/942', '1/471', '13/942', '463/471', '0')),
    'end0': (('1/471', '2/157', '464/471', '0', '0'),
             ('1/942', '7/471', '309/314', '0', '0')),
    'endL': (('1/471', '2/157', '464/471', '0', '0'),
             ('1/942', '7/471', '309/314', '0', '0')),
    'mid1': (('1/471', '2/157', '464/471', '0', '0'),
             ('1/471', '13/942', '463/471', '1/942', '0')),
    'mid2': (('1/471', '2/157', '464/471', '0', '0'),
             ('1/471', '13/942', '463/471', '1/942', '0')),
    'midmid': (('1/471', '2/157', '464/471', '0', '0'),
               ('1/471', '13/942', '463/471', '1/942', '0')),
}
for name in TYPES:
    for j, prof in enumerate(PROF[name]):
        shown = tuple(str(v) for v in prof)
        check(shown == PINS[name][j], 'profile pin ' + name + ' ' + str(j))
# the minimum positive p_g on T(g) and the box upper side
check(min(v for v in PROF['end0'][1] if v > 0) == Fraction(1, 942), 'min p_g')
check(Fraction(1, 942) > ETA, 'p_g > eta')

# ================================================================ [B]
print('[B] per-read moments')
A_PIN = ['-0.059052360499', '-0.048398456156', '-0.037740840886', '-0.027925190984', '-0.019546953876']
M_PIN = ['0.060248544034', '0.049429441559', '0.038588471527', '0.028588312922', '0.020039264006']
for d in range(5):
    pin(A_MOM[d], A_PIN[d])
    pin(M_MOM[d], M_PIN[d])
# internal diagonal check of the joint routine against sum_d p m_d
for which, name in [('g', 'A'), ('S', 'A'), ('g', '2C'), ('S', '2C')]:
    _, v = phi_var(which, name)
    check(cov(which, name, name) == v, 'diagonal ' + which + ' ' + name)
# brute force over all 4^L reads at L = 4 validates moment_v
L_SAVE, K_SAVE = L, K
L, K = 4, 0
for Cset, w, wp in [(frozenset(), frozenset(), frozenset((0,))),
                    (frozenset((1,)), frozenset((0, 1)), frozenset((2,))),
                    (frozenset((0, 2)), frozenset((1,)), frozenset((0, 1, 2)))]:
    brute = Fraction(0)
    for code in range(4 ** L):
        digits = []
        for _ in range(L):
            digits.append('ACGT'[code % 4])
            code //= 4
        pr = Fraction(1)
        kw = kwp = 0
        for i in range(L):
            v = 'C' if i in Cset else 'A'
            pr *= PA if digits[i] == v else PB
            kw += digits[i] != ('C' if i in w else 'A')
            kwp += digits[i] != ('C' if i in wp else 'A')
        brute += pr * f_of(kw) * f_of(kwp)
    check(brute == moment_v(0, Cset, w, wp), 'brute force joint moment L=4')
L, K = L_SAVE, K_SAVE

# ================================================================ [C]
print('[C] the exact window difference ledger')
pin_sci(X, '3.93941263693e-9')
pin_sci(Y, '8.93806122899e-7')
pin_sci(Y / X, '2.26888169703e2')
check(X > 0 and Y > 0, 'x, y positive')
check(delta('2C') == X, 'Delta(2C)=x')
check(delta('end0') == -X and delta('endL') == -X, 'Delta(end)=-x')
check(delta('mid1') == -Y and delta('mid2') == -Y and delta('midmid') == -Y, 'Delta(mid)=-y')

# ================================================================ [D]
print('[D] exact variances and covariances')
VAR_PIN = {('g', 'A'): '0.047211675577', ('S', 'A'): '0.047211698409',
           ('g', '2C'): '0.028012477712', ('S', '2C'): '0.028012500704',
           ('g', 'end0'): '0.037334516370', ('S', 'end0'): '0.037334493455',
           ('g', 'mid1'): '0.037335318245', ('S', 'mid1'): '0.037334493455'}
for key, shown in VAR_PIN.items():
    pin(phi_var(*key)[1], shown)
COV_PIN = {('g', 'A', '2C'): '-0.000032876380', ('S', 'A', '2C'): '0.000059226930'}
for key, shown in COV_PIN.items():
    pin(cov(*key), shown)
# certified correlation brackets (used by the Gaussian evidence of the note)
vA_g, v2_g, c_g = two_by_two('g')
vA_s, v2_s, c_s = two_by_two('S')
check(c_g * c_g <= Fraction(1, 1000) ** 2 * vA_g * v2_g, '|rho_g| <= 1/1000')
check(c_s > 0 and c_s * c_s <= Fraction(2, 1000) ** 2 * vA_s * v2_s, '0 < rho_S <= 2/1000')

# ================================================================ [E]
print('[E] the linear cap')
check(N_L == 2976428202914880, 'n_L pin')
for name, lo, hi in [('A', Fraction(98, 100), Fraction(99, 100)),
                     ('2C', Fraction(128, 100), Fraction(129, 100))]:
    v = phi_var('S', name)[1]
    check(lo * lo * v <= N_L * X * X, 'd lower ' + name)
    check(N_L * X * X <= hi * hi * v, 'd upper ' + name)
for name in ('A', '2C'):
    vg = phi_var('g', name)[1]
    vs = phi_var('S', name)[1]
    lo, hi = Fraction(9999, 10000), Fraction(10001, 10000)
    check(lo * lo * vs <= vg <= hi * hi * vs, 'sd ratio ' + name)
CAP_PIN = {('g', 'x', 'x'): '1.314814650978', ('S', 'x', 'x'): '1.311599280977',
           ('g', 'half', 'half'): '0.328703662744', ('S', 'half', 'half'): '0.327899820244',
           ('g', 'x', '0'): '0.489191951996', ('S', 'x', '0'): '0.489192613148'}
for (which, t1, t2), shown in CAP_PIN.items():
    tt = {'x': X, 'half': X / 2, '0': Fraction(0)}[t1]
    uu = {'x': X, 'half': X / 2, '0': Fraction(0)}[t2]
    pin(cap2(which, tt, uu), shown)
for which in ('g', 'S'):
    check(cap2(which, X, X) < Fraction(21, 10), 'cap full ' + which)
    check(cap2(which, X / 2, X / 2) < Fraction(21, 10), 'cap half ' + which)
# for every split one side is below 21/10: min(Qg(tg), Qs(x-tg)) <= Qg(x)
check(max(cap2('g', X, X), cap2('S', X, X)) < Fraction(21, 10), 'split cap')

# ================================================================ [F]
print('[F] mutations')
def outside(fr, shown, nd=12):
    return trunc(fr, nd) != shown

A_K1, _ = moments(Kval=K + 1)
check(outside(A_K1[0], A_PIN[0]), 'mutation K -> K+1')
check(outside(-A_MOM[0], A_PIN[0]), 'mutation a_d -> -a_d')
W_MUT = frozenset((0, L - 2))
check(profile('g', W_MUT) != PROF['2C'][1], 'mutation g second C at L-2')
check(outside(2 * cov('S', 'A', '2C'), COV_PIN[('S', 'A', '2C')]), 'mutation 2 Cov')
check(cap2('S', X, X) * 2 > Fraction(21, 10), 'mutation n -> 2n kills the cap')
check(cap2('S', X, X) > Fraction(1, 2), 'mutation 21/10 -> 1/2')
ETA_MUT = Fraction(59, 56) ** L * Fraction(1, 59 ** K)
check(trunc_sci(ETA_MUT) != '7.80844641839e-24', 'mutation eta exponent')
pin_sci(ETA, '7.80844641839e-24')

print('OK (%d exact checks)' % CHECKS)
