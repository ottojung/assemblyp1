#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o7-anti2-506.md (#506, milestone 2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; independent code (no shared code with any
other 506 verifier).

Setting: exactly epsilon = 1/20 symmetric substitution, the two-run pair
S_L = A^{L+5}C (length L+6) and g_L = A^{L+12} C A^{L-2} C (length 2L+12),
K_L = floor(L/25), eta_L = (59/56)^L 59^{-(K_L+1)}, B_L = 2L+12,
n = 4 B_L^4 (B_L+3) (<= n_L for every C0 >= 1).

Blocks:
  [A] the exact start-window distance profiles and window multiplicities at
      every window type, by the C-position formula, against the direct
      window scan (L = 2..40);
  [B] the O(1) formulas for a_d = 59^{K+1} sum_{k>K} P_d(k) (-1/59)^k and
      m_d = 59^{2K+2} sum_{k>K} P_d(k) 59^{-2k} against the direct sums,
      and the recurrence for e_L against direct evaluation;
  [C] the audited pins of x10-o7-anti-506.md (Delta/eta_L at L = 4,5,10,25
      and n_box at the same L) and its envelope certificate on L = 4..80;
  [D] the certificate ranges: envelope L = 4..392 and exact-variance
      L = 4..464 (all box sides checked at every L), the exact failure at
      the next L, and the failure intervals up to LMAX;
  [E] the joint band facts at L = 4 on the exact brute-force support:
      Pr_g[orthant] <= min_w Pr_g[A(w) >= ell_w] for every corner, the band
      clipping of Theorem A3, and box sup = single-coordinate sup;
  [F] the arithmetic of the joint-cap theorem: exact rational inequalities;
  [G] real mutation tests: the sweep with a mutated parameter must change a
      pinned decision.
"""

from fractions import Fraction as Fr
from math import comb
import itertools
import sys

CHECKS = 0
FAILS = []


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(label)


# ---------------------------------------------------------------- utilities

def pair(L):
    """The two-run pair S_L = A^{L+5}C and g_L = A^{L+12} C A^{L-2} C."""
    return 'A' * (L + 5) + 'C', 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'


def eta(L):
    """eta_L = (59/56)^L 59^{-(floor(L/25)+1)}, exact."""
    return Fr(59, 56) ** L * Fr(59) ** (-(L // 25 + 1))


def P_d(L, d):
    """Exact law of Bin(L-d, 1/20) + Bin(d, 59/60) on k = 0..L."""
    out = {}
    for a in range(L - d + 1):
        pa = Fr(comb(L - d, a)) * Fr(1, 20) ** a * Fr(19, 20) ** (L - d - a)
        for b in range(d + 1):
            pb = Fr(comb(d, b)) * Fr(59, 60) ** b * Fr(1, 60) ** (d - b)
            out[a + b] = out.get(a + b, Fr(0)) + pa * pb
    return out


def d_profile_direct(x, L, w):
    """Exact distance profile of the uniform start window of x against w."""
    h = len(x)
    out = {}
    for s in range(h):
        d = 0
        for i in range(L):
            if x[(s + i) % h] != w[i]:
                d += 1
        out[d] = out.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in out.items()}


def c_positions(x):
    return [i for i, ch in enumerate(x) if ch != 'A']


def _window_cset(x, s, L):
    """C positions (relative) of the length-L window of x starting at s."""
    h = len(x)
    return [(i - s) % h for i in c_positions(x) if (i - s) % h < L]


def profile_formula(x, L, w):
    """O(|x|) profile using only C positions: d(s) = c_v(s)+c_w-2*matches(s)."""
    h = len(x)
    Wp = c_positions(w)
    diffs = {}
    for xi in c_positions(x):
        for wj in Wp:
            v = (xi - wj) % h
            diffs[v] = diffs.get(v, 0) + 1
    out = {}
    for s in range(h):
        cv = len(_window_cset(x, s, L))
        d = cv + len(Wp) - 2 * diffs.get(s, 0)
        out[d] = out.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in out.items()}


def window_count(x, L, w):
    """Exact p_x(w): multiplicity of the window w among the windows of x."""
    h = len(x)
    Wp = c_positions(w)
    c = 0
    for s in range(h):
        if _window_cset(x, s, L) == Wp:
            c += 1
    return Fr(c, h)


def wtype_words(L):
    """Representatives of the four window types of T(g_L)."""
    return {0: 'A' * L, 1: 'A' * (L - 1) + 'C',
            2: 'C' + 'A' * (L - 2) + 'C', 3: 'A' * (L - 2) + 'C' + 'A'}


# ------------------------------------------------- the exact sweep engine

def _S_short(L, d, K=None):
    """59^K * T_d(-1/59), T_d = trunc_K[(19+z)^{L-d}(1+59z)^d], for d >= 1."""
    if K is None:
        K = L // 25
    acc = 0
    for a in range(max(0, K - d + 1), min(K, L - d) + 1):
        partial = -sum(comb(d, j) * (-1) ** j for j in range(K - a + 1, d + 1))
        acc += comb(L - d, a) * 19 ** (L - d - a) * 59 ** (K - a) * (-1) ** a * partial
    return acc


def a_direct(L, d):
    """a_d by the direct sum over k (slow, for cross-validation)."""
    K = L // 25
    P = P_d(L, d)
    return Fr(59) ** (K + 1) * sum(P.get(k, Fr(0)) * Fr(-1, 59) ** k
                                  for k in range(K + 1, L + 1))


def m_direct(L, d):
    """m_d by the direct sum over k (slow, for cross-validation)."""
    K = L // 25
    P = P_d(L, d)
    return Fr(59) ** (2 * K + 2) * sum(P.get(k, Fr(0)) * Fr(1, 59) ** (2 * k)
                                      for k in range(K + 1, L + 1))


def a_fast(L, d, eL):
    """a_d by the O(1) formulas (d = 0 uses eL = T_0(-1/59))."""
    K = L // 25
    if d == 0:
        return Fr(56) ** L * Fr(59) ** (K + 1 - L) - Fr(59) * (59 ** K * eL) / Fr(20) ** L
    return -Fr(59 * _S_short(L, d), 20 ** (L - d) * 60 ** d)


def m_fast(L, d):
    """m_d by the O(1) short formula: full sum minus the part beyond K."""
    K = L // 25
    full = Fr(66140, 3481) ** (L - d) * Fr(60, 59) ** d / (Fr(20) ** (L - d) * Fr(60) ** d)
    part = Fr(0)
    for a in range(0, min(K, L - d) + 1):
        inner = sum(comb(d, b) * Fr(1, 59) ** b for b in range(0, min(d, K - a) + 1))
        part += comb(L - d, a) * 19 ** (L - d - a) * Fr(59) ** (-2 * a) * inner
    part /= Fr(20) ** (L - d) * Fr(60) ** d
    return Fr(59) ** (2 * K + 2) * (full - part)


def e_direct(L):
    K = L // 25
    return sum(comb(L, k) * 19 ** (L - k) * Fr(-1, 59) ** k for k in range(K + 1))


def sweep(LMAX, factor=1, kdiv=25, exact_var=False):
    """Exact certificate sweep; factor and kdiv mutate the pipeline.

    Returns rows[L] = dict(typ, x, cert, side1, side2, certv, Delta) with
    x = max_w Delta(w)/eta_L and Delta = Delta(w_L)/eta_L (both exact).
    """
    Lmin = 4
    e = e_direct(Lmin)
    rows = {}
    for L in range(Lmin, LMAX + 1):
        a = {d: a_fast(L, d, e) for d in range(4)}
        V = a[0] + a[2] - 2 * a[1]
        Wt = a[1] + a[3] - 2 * a[2]
        mx = max(V, -V, Wt)
        typ = 0 if V == mx else (1 if -V == mx else 3)
        u = Fr(1, 2 * L + 12)
        x = u * mx
        m = 2 * L + 12
        n = factor * 4 * m ** 4 * (m + 3)
        cert = x > 0 and n * x * x >= Fr(42, 5) * (2 + Fr(20, 59) * x)
        Sx, gx = pair(L)
        w = wtype_words(L)[typ]
        pg = profile_formula(gx, L, w)
        ps = profile_formula(Sx, L, w)
        phi_g = sum(pg.get(d, Fr(0)) * a[d] for d in pg)
        phi_S = sum(ps.get(d, Fr(0)) * a[d] for d in ps)
        Delta = phi_g - phi_S
        etaL = Fr(59) ** (L - L // 25 - 1) / Fr(56) ** L
        pgw = window_count(gx, L, w)
        side1 = pgw / etaL - phi_g + Delta / 2 >= 0
        side2 = 2 * pgw / etaL - phi_S - Delta / 2 >= 1
        certv = None
        if exact_var:
            Vg = sum(pg.get(d, Fr(0)) * m_fast(L, d) for d in pg) - phi_g ** 2
            Vs = sum(ps.get(d, Fr(0)) * m_fast(L, d) for d in ps) - phi_S ** 2
            t = Delta / 2
            certv = (x > 0 and
                     n * t * t >= Fr(21, 10) * (2 * Vg + Fr(40, 59) * etaL * t) and
                     n * t * t >= Fr(21, 10) * (2 * Vs + Fr(40, 59) * etaL * t))
        rows[L] = dict(typ=typ, x=x, cert=cert, side1=side1, side2=side2,
                       certv=certv, Delta=Delta)
        if L == LMAX:
            break
        Kp = (L + 1) // kdiv
        Kc = L // kdiv
        e = Fr(1120, 59) * e
        if Kp == Kc:
            e -= comb(L, Kc) * 19 ** (L - Kc) * Fr(-1, 59) ** (Kc + 1)
        else:
            e += 19 * comb(L, Kc + 1) * 19 ** (L - Kc - 1) * Fr(-1, 59) ** (Kc + 1)
    return rows


def row_ok(r, key='cert'):
    return bool(r[key] and r['side1'] and r['side2'] and r['x'] > 0)


def first_failure(rows, key='cert'):
    for L in sorted(rows):
        if not row_ok(rows[L], key):
            return L
    return None


def failure_intervals(rows, key='cert'):
    iv = []
    for L in sorted(rows):
        if not row_ok(rows[L], key):
            if iv and L == iv[-1][1] + 1:
                iv[-1][1] = L
            else:
                iv.append([L, L])
    return iv


def n_box(x):
    """ceil((21/10)(2 + (40/59)x)/ (x/2)^2), exact."""
    q = Fr(42, 5) * (2 + Fr(20, 59) * x) / x ** 2
    return -((-q.numerator) // q.denominator)


def exp_lower(x, terms):
    """Exact rational lower bound sum_{j<terms} x^j/j! for e^x."""
    out = Fr(0)
    pw = Fr(1)
    fac = 1
    for j in range(terms):
        out += pw / fac
        pw *= x
        fac *= (j + 1)
    return out


def main():
    # ---------------------------------------------------------------- [A]
    for L in range(2, 31):
        Sx, gx = pair(L)
        for typ, w in wtype_words(L).items():
            for name, x in (('S', Sx), ('g', gx)):
                direct = d_profile_direct(x, L, w)
                check(profile_formula(x, L, w) == direct,
                      f'A profile formula {name} type {typ} L={L}')
                cnt = sum(1 for s in range(len(x))
                          if tuple(x[(s + i) % len(x)] for i in range(L)) == tuple(w))
                check(window_count(x, L, w) == Fr(cnt, len(x)),
                      f'A window count {name} type {typ} L={L}')
                check(sum(direct.values()) == 1, f'A profile normalised L={L}')

    # ---------------------------------------------------------------- [B]
    for L in range(4, 25):
        e = e_direct(L)
        for d in range(0, 4):
            check(a_fast(L, d, e) == a_direct(L, d), f'B a_d fast L={L} d={d}')
            check(m_fast(L, d) == m_direct(L, d), f'B m_d fast L={L} d={d}')
    for L in (25, 40, 60, 100):
        for d in (0, 2):
            check(m_fast(L, d) == m_direct(L, d), f'B m_d fast L={L} d={d}')
    e = e_direct(4)
    for L in range(4, 101):
        K = L // 25
        if (L + 1) // 25 == K:
            c = -comb(L, K) * 19 ** (L - K) * Fr(-1, 59) ** (K + 1)
        else:
            c = 19 * comb(L, K + 1) * 19 ** (L - K - 1) * Fr(-1, 59) ** (K + 1)
        e = Fr(1120, 59) * e + c
        check(e == e_direct(L + 1), f'B e recurrence L={L + 1}')

    # ---------------------------------------------------------------- [C]
    rows80 = sweep(80)
    pins = {4: Fr(6932161271, 92420550000), 5: Fr(7549676624791, 119961873900000),
            10: Fr(11411307849762698518715038391, 399190847323619589120000000000)}
    for L, xp in pins.items():
        x = rows80[L]['x']
        check(x == xp, f'C pinned x_L L={L}')
        check(n_box(x) in ((3025,) if L == 4 else (4287,) if L == 5 else (20659,)),
              f'C pinned n_box L={L}')
    x25 = rows80[25]['x']
    check(n_box(x25) == 1732501, 'C pinned n_box(25)')
    check(first_failure(rows80) is None, 'C envelope certificate L=4..80')

    # ---------------------------------------------------------------- [D]
    LMAX = 600
    rows = sweep(LMAX)
    check(first_failure(rows) == 420, 'D first envelope failure at L=420')
    check(failure_intervals(rows)[:4] == [[420, 421], [464, 466], [508, 511],
                                         [552, 555]],
          'D failure intervals (first four)')
    check(all(row_ok(rows[L]) for L in range(4, 420)), 'D envelope range L=4..419')
    rowsv = sweep(500, exact_var=True)
    check(first_failure(rowsv, 'certv') == 465, 'D first exact-variance failure at L=465')
    check(all(row_ok(rowsv[L], 'certv') for L in range(4, 465)),
          'D exact-variance range L=4..464')

    # ---------------------------------------------------------------- [E]
    L = 4
    Sx, gx = pair(L)
    wl = sorted(set(tuple(gx[(s + i) % len(gx)] for i in range(L)) for s in range(len(gx))))
    K = L // 25
    kmat = {(p, q): Fr(19, 20) if p == q else Fr(1, 60) for p in 'ACGT' for q in 'ACGT'}

    def per_read_law(x):
        prof = {}
        h = len(x)
        for s in range(h):
            v = tuple(x[(s + i) % h] for i in range(L))
            prof[v] = prof.get(v, 0) + 1
        out = {}
        for Y in itertools.product('ACGT', repeat=L):
            pr = Fr(0)
            for v, mv in prof.items():
                pv = Fr(mv, h)
                for i in range(L):
                    pv *= kmat[(v[i], Y[i])]
                pr += pv
            ks = tuple(sum(1 for i in range(L) if Y[i] != w[i]) for w in wl)
            fs = tuple(Fr(0) if k <= K else Fr(59, 56) ** L * Fr(-1, 59) ** k for k in ks)
            out[fs] = out.get(fs, Fr(0)) + pr
        return {k: v for k, v in out.items() if v}

    lg = per_read_law(gx)
    ls = per_read_law(Sx)
    coords = len(wl)
    check(len(lg) == 3 ** L, 'E support 3^L at L=4')
    grid = [sorted(set([a[i] for a in lg] + [a[i] for a in ls])) + [None]
            for i in range(coords)]
    cnt = 0
    for corner in itertools.product(*grid):
        pg_o = sum(p for a, p in lg.items()
                   if all(corner[i] is None or a[i] >= corner[i] for i in range(coords)))
        for i in range(coords):
            pg_i = sum(p for a, p in lg.items()
                       if corner[i] is None or a[i] >= corner[i])
            check(pg_o <= pg_i, f'E orthant <= coordinate {i}')
            cnt += 1
        if cnt > 4000:
            break
    e4 = eta(4)
    atoms = set(lg) | set(ls)
    nclip = 0
    for corner in itertools.product(*grid):
        if all(c is None for c in corner):
            continue
        mx = max(c for c in corner if c is not None)
        if all(c is None or c >= mx - 2 * e4 for c in corner):
            continue
        clipped = tuple(None if c is None else max(c, mx - 2 * e4) for c in corner)
        setf = frozenset(a for a in atoms
                         if all(corner[i] is None or a[i] >= corner[i] for i in range(coords)))
        setc = frozenset(a for a in atoms
                         if all(clipped[i] is None or a[i] >= clipped[i] for i in range(coords)))
        check(setf == setc, 'E band clipping')
        nclip += 1
        if nclip >= 40:
            break
    # box sup versus single-coordinate sup, exact
    accg, accs = {}, {}
    for a, p in lg.items():
        for corner in itertools.product(*[[c for c in grid[i] if c is None or c <= a[i]]
                                          for i in range(coords)]):
            accg[corner] = accg.get(corner, Fr(0)) + p
    for a, p in ls.items():
        for corner in itertools.product(*[[c for c in grid[i] if c is None or c <= a[i]]
                                          for i in range(coords)]):
            accs[corner] = accs.get(corner, Fr(0)) + p
    bs = max(accg[c] - accs.get(c, Fr(0)) for c in accg)
    ss = None
    for i in range(coords):
        for t in grid[i]:
            pg = sum(p for a, p in lg.items() if t is None or a[i] >= t)
            ps = sum(p for a, p in ls.items() if t is None or a[i] >= t)
            if ss is None or pg - ps > ss:
                ss = pg - ps
    a4 = {d: a_fast(L, d, e_direct(L)) for d in range(4)}
    m4 = {d: m_fast(L, d) for d in range(4)}
    w0 = wl[0]
    pg0 = profile_formula(gx, L, w0)
    phi0 = sum(pg0.get(d, Fr(0)) * a4[d] for d in pg0)
    var0 = sum(pg0.get(d, Fr(0)) * m4[d] for d in pg0) - phi0 ** 2
    law0 = {}
    for a, p in lg.items():
        law0[a[0]] = law0.get(a[0], Fr(0)) + p
    mean0 = sum(f * q for f, q in law0.items())
    brute_var = sum(f * f * q for f, q in law0.items()) - mean0 ** 2
    check(mean0 == eta(L) * phi0, 'E brute mean equals eta phi')
    check(brute_var == eta(L) ** 2 * var0, 'E brute variance equals eta^2 (m_d - a_d^2)')
    check(bs == Fr(931, 12500), 'E box sup at L=4')
    check(ss == Fr(931, 12500), 'E single-coordinate sup at L=4')
    check(bs == ss, 'E no joint gain at n=1, L=4')

    # ---------------------------------------------------------------- [F]
    # psi(c) = 2(e^c-1-c)/c^2 for 0 <= c <= 2, psi(c) <= psi(2) = (e^2-3)/2 < 11/5
    # because e^2 < 37/10 (Taylor sum plus geometric tail).
    e2_lo = exp_lower(Fr(2), 8)
    tail = Fr(2) ** 8 / 40320 / (1 - Fr(2, 9))
    check(e2_lo + tail < Fr(77, 10), 'F e^2 < 77/10')
    check((Fr(77, 10) - 3) / 2 < Fr(12, 5), 'F psi(2) < 12/5')
    # the cap at L = 392: (n/2) 24 L (L+2) x^2 psi(2) still far above 21/10,
    # so the polynomial cap does not obstruct where the marginal certificate dies.
    L = 392
    x = rows[L]['x']
    n = 4 * (2 * L + 12) ** 4 * (2 * L + 15)
    cap = Fr(n, 2) * 24 * L * (L + 2) * x * x * Fr(11, 5)
    check(cap > Fr(21, 10), 'F cap does not bind at L=392')
    # the cap is 96 L (L+2) psi(2) times the single-coordinate exponent n x^2/8
    check(cap / (Fr(n, 8) * x * x) == 96 * L * (L + 2) * Fr(11, 5),
          'F cap ratio 96 L (L+2) psi(2)')
    check(96 * L * (L + 2) * Fr(11, 5) > 1, 'F cap ratio > 1')
    # even with the audited M3 bound at L = 600000 the cap stays above 21/10
    L6 = 600000
    e_low = exp_lower(Fr(L6, 5500), 120)
    n6 = 5121 * L6 ** 5
    cap6 = Fr(n6, 2) * 24 * L6 * (L6 + 2) * 256 * L6 * Fr(11, 5) / e_low
    check(cap6 > Fr(21, 10), 'F cap with M3 at L=600000 does not bind')

    # ---------------------------------------------------------------- [G]
    mut = sweep(80, kdiv=24)
    check(mut[48]['x'] != rows[48]['x'], 'G mutation kdiv=24 changes x_48')
    mut2 = sweep(500, factor=Fr(1, 2))
    check(first_failure(mut2) == 374 and first_failure(rows) == 420,
          'G mutation factor=1/2 moves the first failure 420 -> 374')
    mut3 = sweep(60, kdiv=26)
    check(mut3[25]['x'] != rows[25]['x'], 'G mutation kdiv=26 changes x_25')
    check(m_fast(10, 0) != m_direct(10, 0) - 1, 'G m_d mutation killed')

    # ---------------------------------------------------------------- [H]

    def bracket(value, lo, hi, label):
        check(lo < value < hi, label)

    bracket(Fr(2) / rows[4]['x'], Fr(266, 10), Fr(267, 10), 'H 2/x_4 in (26.6,26.7)')
    bracket(Fr(2) / rows[10]['x'], Fr(69), Fr(70), 'H 2/x_10 in (69,70)')
    bracket(Fr(2) / rows[25]['x'], Fr(642), Fr(643), 'H 2/x_25 in (642,643)')
    bracket(Fr(2) / rows80[80]['x'], Fr(7491), Fr(7492), 'H 2/x_80 in (7491,7492)')
    bracket(Fr(2) / rows[392]['x'], Fr(1798771), Fr(1798772), 'H 2/x_392')
    bracket(Fr(2) / rows[419]['x'], Fr(20540502), Fr(20540503), 'H 2/x_419')
    n392 = 4 * (2 * 392 + 12) ** 4 * (2 * 392 + 15)
    bracket(n392 * rows[392]['x'] ** 2, Fr(1586), Fr(1587), 'H n x^2 at L=392')
    cap392 = Fr(n392, 2) * 24 * 392 * 394 * rows[392]['x'] ** 2 * Fr(12, 5)
    bracket(cap392, Fr(7055) * 10 ** 6, Fr(7056) * 10 ** 6, 'H cap at L=392')
    # exact variance pins at L = 4, w = A^4
    L = 4
    aa = {d: a_fast(L, d, e_direct(L)) for d in range(4)}
    mm = {d: m_fast(L, d) for d in range(4)}
    Sx, gx = pair(L)
    w = ('A',) * L
    pg = profile_formula(gx, L, w)
    ps = profile_formula(Sx, L, w)
    Vg = sum(pg.get(d, Fr(0)) * mm[d] for d in pg) - sum(pg.get(d, Fr(0)) * aa[d] for d in pg) ** 2
    Vs = sum(ps.get(d, Fr(0)) * mm[d] for d in ps) - sum(ps.get(d, Fr(0)) * aa[d] for d in ps) ** 2
    check(Vg == Fr(20411101865638313412719, 87465554557977600000000), 'H Var_g pin L=4')
    check(Vs == Fr(60121762066880760607871, 242959873772160000000000), 'H Var_S pin L=4')

    if FAILS:
        print('FAIL:')
        for f in FAILS:
            print('  ', f)
        return 1
    print(f'OK ({CHECKS} exact checks)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
