#!/usr/bin/env python3
"""Verifier for x7-o1-tag0-506.md: a degree-3 tag-0 arm for pair-balanced
single-cycle truths (#506, milestone 2, leaf O1).

Standard library only; exact integers and Fractions; no floating point in
any decision.  Checks:
  [A] triple-arm constants: the exact variance bound for degree 3, the
      annihilating-pattern threshold inequality for every L >= 400 (the
      forall step is monotonicity, proved in the note; here the endpoint
      inequality at L = 400 and the coefficient identities are checked),
      the guard algebra 560 -> 60 -> 1/15 -> majority, and the failure of
      the generic full-window (degree-L) variance guard on the audit
      family (the C-window-count route);
  [B] the p = 401 audit family: primitivity, W not a rotation of C, the
      exhibited triple pattern (offsets (0,1,3), letters CCC) has e_P = 0
      and d^(m) = 1 for m = 1..5, its numerator is 401 for every m, and
      the insertion step d^(m+1) - d^(m) = e_P at m = 1..4;
  [C] pair balance at m = 1 (hence every degree-<=2 numerator is zero)
      and gcd(p, p) = 401;
  [D] the small-p mechanism family p = 7..12: pair balance at m = 1, 2,
      the same pattern has e_P = 0 and d = 1, and an annihilating triple
      exists among all offsets;
  [E] the pattern-count insertion identity d^(2) - d^(1) = e_P for every
      triple pattern at p = 7..12, m = 1 (finite mechanism check; the
      general proof is in the note);
  [F] the audited audit-instance parameters recomputed lightly: h, m,
      h >= K, the first dense clause h^4 >= L 4^L, and gcd = 401.
It does not check any analytical proof.
"""

from collections import Counter
from fractions import Fraction
from math import gcd

L = 400
P = 401
CPRIME = 1252698796            # C'
ALPHA = Fraction(59, 56)
V_NUM, V_DEN = 3307, 3136

C = 'A' * (P - 4) + 'C' + 'A' + 'C' + 'C'
W = 'A' * (P - 4) + 'C' + 'C' + 'A' + 'C'
OFFS = (0, 1, 3)
LETT = 'CCC'

CHECKS = 0
FAILS = []


def check(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        print('FAIL:', name)


def rotations(s):
    return {s[i:] + s[:i] for i in range(len(s))}


def windows_cyc(X, ell):
    h = len(X)
    ext = X * (ell // h + 2)
    return [ext[i:i + ell] for i in range(h)]


def count_pattern_cyc(S, offs, lett):
    h = len(S)
    return sum(1 for x in range(h)
               if all(S[(x + o) % h] == lett[i] for i, o in enumerate(offs)))


def e_pattern(Cw, offs, lett, ell):
    """Number of distinct length-ell windows of C^infty matching the pattern."""
    p = len(Cw)
    ws = windows_cyc(Cw, ell)
    if len(set(ws)) != p:
        return -1                     # distinctness fails; flagged by caller
    return sum(1 for w in ws
               if all(w[o] == lett[i] for i, o in enumerate(offs)))


def pair_matrix(X, t):
    h = len(X)
    c = Counter()
    for x in range(h):
        c[(X[x], X[(x + t) % h])] += 1
    return c


# ---------------------------------------------------------------- [A]
alpha6 = ALPHA ** 6
v3max = 9 * alpha6 + Fraction(1, 4)
check('A1 alpha^6 exact value', alpha6 == Fraction(59 ** 6, 56 ** 6))
check('A2 Var_P <= 9*alpha^6 + 1/4 form', v3max == Fraction(387335047633, 30840979456))
# Annihilating threshold: N_P >= p >= L suffices iff L >= 560*Var_P/C';
# with Var_P <= v3max it suffices that 400 >= 560*v3max/C' (checked), and
# then every L >= 400 works since L^2 >= 560*Var_P*L/C' iff L >= 560*Var_P/C'.
check('A3 annihilating endpoint: 560*v3max <= 400*C\'',
      560 * v3max <= 400 * CPRIME)
check('A4 guard algebra: (3/28)*560 = 60', Fraction(3, 28) * 560 == 60)
check('A5 per-group fraction: 4/60 = 1/15', Fraction(4, 60) == Fraction(1, 15))
check('A6 majority fraction: 4*(1/15)*(14/15) = 56/225 < 1/4',
      4 * Fraction(1, 15) * Fraction(14, 15) == Fraction(56, 225) < Fraction(1, 4))
var_p401 = 9 * alpha6 / (L - OFFS[-1]) + Fraction(1, 4)
check('A7 pattern (0,1,3) variance: q = 397', L - OFFS[-1] == 397)
check('A8 pattern threshold at L=400: 401^2 >= 560*Var_P*400/C\'',
      401 ** 2 >= 560 * var_p401 * L / CPRIME)
check('A9 search-ratio endpoint: 400^2 <= 2^29 * 400^3', 400 ** 2 <= 2 ** 29 * 400 ** 3)
# Full-window (degree-L) generic variance guard on the audit family:
# Var <= L^2 alpha^{2L} + 1/4; pure threshold would need
# N_set^2 = (401^2)^2 >= 560 * Var * L / C'.  It fails by a huge factor.
var_full = L * L * ALPHA ** (2 * L) + Fraction(1, 4)
n_set = P * P
check('A10b at L=400 every triple threshold is < 1: 560*v3max*400 < C\'',
      560 * v3max * 400 < CPRIME)
check('A10 full-window generic guard fails on audit family: '
      '560*Var_full*400/C\' > (401^2)^2',
      560 * var_full * L / CPRIME > n_set ** 2)

# ---------------------------------------------------------------- [B]
check('B1 |C| = |W| = 401', len(C) == 401 and len(W) == 401)
check('B2 C primitive (all rotations distinct)', len(rotations(C)) == 401)
check('B3 W primitive (all rotations distinct)', len(rotations(W)) == 401)
check('B4 W not a rotation of C', W not in rotations(C))
e401 = e_pattern(C, OFFS, LETT, L)
check('B5 C-windows distinct and e_P = 0 for (0,1,3) CCC', e401 == 0)
ds = []
for m in range(1, 6):
    Sm = C * m + W
    d = count_pattern_cyc(Sm, OFFS, LETT)
    ds.append(d)
    check('B6 d^(%d) = 1' % m, d == 1)
    h_m = (m + 1) * P
    check('B7 numerator at m=%d is 401' % m, abs(P * d - e401 * h_m) == 401)
check('B8 insertion for the pattern: d^(m+1) - d^(m) = e_P = 0, m=1..4',
      all(ds[m + 1] - ds[m] == e401 for m in range(4)))

# ---------------------------------------------------------------- [C]
S1 = C + W
pair_ok = True
num_ok = True
for t in range(L):
    mc = pair_matrix(C, t)
    ms = pair_matrix(S1, t)
    if any(ms.get(k, 0) != 2 * mc.get(k, 0)
           for k in set(mc) | set(ms)):
        pair_ok = False
    # every degree-<=2 numerator zero: |p*M_t(S) - e_t*h| = 0 entrywise
    if any(abs(P * ms.get(k, 0) - mc.get(k, 0) * len(S1)) != 0
           for k in set(mc) | set(ms)):
        num_ok = False
check('C1 pair balance M_t(CW) = 2 M_t(C) for all t < 400', pair_ok)
check('C2 all degree-<=2 numerators zero at m = 1', num_ok)
check('C3 gcd(401, 401) = 401', gcd(P, P) == 401)

# ---------------------------------------------------------------- [D]
small_all = True
for p in range(7, 13):
    lp = p - 1
    cp = 'A' * (p - 4) + 'C' + 'A' + 'C' + 'C'
    wp = 'A' * (p - 4) + 'C' + 'C' + 'A' + 'C'
    ep = e_pattern(cp, OFFS, LETT, lp)
    for m in (1, 2):
        sp = cp * m + wp
        hp = (m + 1) * p
        bal = all(pair_matrix(sp, t) ==
                  {k: (m + 1) * v for k, v in pair_matrix(cp, t).items()}
                  for t in range(lp))
        d = count_pattern_cyc(sp, OFFS, LETT)
        if not (bal and ep == 0 and d == 1):
            small_all = False
    # an annihilating triple exists among all offsets
    s1 = cp + wp
    h1 = len(s1)
    exists = False
    for s in range(1, lp):
        for t in range(s + 1, lp):
            cset = {(cp[x % p], cp[(x + s) % p], cp[(x + t) % p])
                    for x in range(p)}
            sset = {(s1[x % h1], s1[(x + s) % h1], s1[(x + t) % h1])
                    for x in range(h1)}
            if sset - cset:
                exists = True
                break
        if exists:
            break
    if not exists:
        small_all = False
check('D1 p=7..12: pair balance m=1,2; (0,1,3)CCC has e=0, d=1; '
      'an annihilating triple exists', small_all)

# ---------------------------------------------------------------- [E]
ins_all = True
for p in range(7, 13):
    lp = p - 1
    cp = 'A' * (p - 4) + 'C' + 'A' + 'C' + 'C'
    wp = 'A' * (p - 4) + 'C' + 'C' + 'A' + 'C'
    s_a = cp + wp
    s_b = cp * 2 + wp

    def all_pattern_counts(S):
        h = len(S)
        cnt = Counter()
        for x in range(h):
            for s in range(1, lp):
                for t in range(s + 1, lp):
                    cnt[(s, t, S[x], S[(x + s) % h], S[(x + t) % h])] += 1
        return cnt

    ca = all_pattern_counts(s_a)
    cb = all_pattern_counts(s_b)
    # e_P from C residues (windows distinct at these p)
    ce = Counter()
    for x in range(p):
        for s in range(1, lp):
            for t in range(s + 1, lp):
                ce[(s, t, cp[x % p], cp[(x + s) % p], cp[(x + t) % p])] += 1
    if len(set(windows_cyc(cp, lp))) != p:
        ins_all = False
    for key in set(ca) | set(cb) | set(ce):
        if cb.get(key, 0) - ca.get(key, 0) != ce.get(key, 0):
            ins_all = False
check('E1 insertion identity for every triple pattern, p=7..12, m=1->2',
      ins_all)

# ---------------------------------------------------------------- [F]
M_AUDIT = 17921310237374902377966781967607865937338905871278056212439
H_AUDIT = 7186445405187335853564679569010754240872901254382500541188440
check('F1 h = (m+1)*401 for the audit instance', H_AUDIT == (M_AUDIT + 1) * P)
check('F2 gcd(401, h - m*401) = 401', gcd(P, H_AUDIT - M_AUDIT * P) == 401)
# K = ceil(L * V^(L/2)): least integer >= L * V^200 (exact integer sqrt)
num = L * V_NUM ** 200
den = V_DEN ** 200
K = -(-num // den)            # ceil(L * V^200) = ceil(L * sqrt(V^400))
check('F3 K(400) = 16356417', K == 16356417)
check('F4 h >= K', H_AUDIT >= K)
check('F5 first dense clause h^4 >= 400 * 4^400', H_AUDIT ** 4 >= L * 4 ** L)

# ---------------------------------------------------------------- summary
print()
if FAILS:
    print('FAILED', len(FAILS), 'of', CHECKS, 'checks')
    raise SystemExit(1)
print('OK', CHECKS, 'checks passed')
print('pattern: offsets', OFFS, 'letters', LETT, ' e_P =', e401,
      ' d^(m) =', ds)
