#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-anti2-506.md
(#506, milestone 2, O7).  Written for the audit; no code shared with the
packet verifier verify_506_x10_o7_anti2.py or with any other 506 verifier.

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision (decimals appear only in printed renderings).

Setting: exactly epsilon = 1/20 symmetric substitution, the two-run pair
S_L = A^{L+5}C (length L+6) and g_L = A^{L+12} C A^{L-2} C (length 2L+12),
K_L = floor(L/25), eta_L = (59/56)^L 59^{-(K_L+1)}, B_L = 2L+12,
n = 4 B_L^4 (B_L+3) (<= n_L for every C0 >= 1).

Independent route (deliberately different from the packet):
  * a_d and m_d are evaluated from integer binomial sums over the exact
    polynomial (19+z)^{L-d}(1+59z)^d, with the truncation sum formed
    directly over the (a,b) pairs, and are cross-checked against the
    direct sum over k;
  * the start-window profiles are computed from C-position convolutions
    of the circular truth and are cross-checked against a direct window
    scan;
  * the L = 4 joint law is rebuilt by brute force over all 4^L reads and
    every corner is handled as a bitmask of atoms;
  * the exact covariance M_g and M_S at L = 4..10 are rebuilt from the
    start-window mixture with per-position 2-variable polynomials.

Blocks:
  [A] profile implementation against the direct scan (L = 2..30);
  [B] a_d, m_d against the direct sums and the e_L recurrence;
  [C] the audited pins and the envelope certificate L = 4..80;
  [D] the full exact sweep L = 4..600: ranges, first failures, failure
      intervals, both box sides at every L, variance recovery;
  [E] the exact n = 1 joint law at L = 4: every corner, band clipping,
      box sup = single-coordinate sup = 931/12500;
  [F] the exact per-coordinate variance at L = 4 against the brute force;
  [G] the joint-cap arithmetic (psi(2) bounds and the corrected factor);
  [H] (H-cov) at L = 4..10 for M_g and M_S, and the corrected oracle gain;
  [I] mutations of this verifier's own pipeline that must change a pinned
      decision.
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


# ---------------------------------------------------------------- basics

def pair(L):
    """S_L = A^{L+5}C and g_L = A^{L+12} C A^{L-2} C."""
    return 'A' * (L + 5) + 'C', 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'


def eta(L):
    return Fr(59) ** (L - L // 25 - 1) / Fr(56) ** L


def windows(L):
    """The L+2 distinct length-L windows of g_L."""
    return ['A' * L] + ['A' * a + 'C' + 'A' * (L - 1 - a) for a in range(L)] \
        + ['C' + 'A' * (L - 2) + 'C']


def profile(x, L, w):
    """Exact law of d_H(v,w) for v the uniform length-L circular window of x."""
    h = len(x)
    Cp = [i for i in range(h) if x[i] != 'A']
    Wp = [i for i in range(len(w)) if w[i] != 'A']
    match = [0] * h
    for p in Cp:
        for q in Wp:
            match[(p - q) % h] += 1
    cv = [0] * h
    for p in Cp:
        for s in range(p - L + 1, p + 1):
            cv[s % h] += 1
    out = {}
    for s in range(h):
        d = cv[s] + len(Wp) - 2 * match[s]
        out[d] = out.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in out.items()}


def profile_scan(x, L, w):
    """Direct scan of the h start windows (slow reference)."""
    h = len(x)
    out = {}
    for s in range(h):
        d = 0
        for i in range(L):
            if x[(s + i) % h] != w[i]:
                d += 1
        out[d] = out.get(d, 0) + 1
    return {d: Fr(c, h) for d, c in out.items()}


def window_count(x, L, w):
    h = len(x)
    return Fr(sum(1 for s in range(h)
                  if all(x[(s + i) % h] == w[i] for i in range(L))), h)


# ------------------------------------------------------- exact a_d, m_d

def poly_coeffs(L, d):
    """Integer coefficients of (19+z)^{L-d}(1+59z)^d."""
    out = [0] * (L + 1)
    for b in range(min(d, L) + 1):
        cb = comb(d, b) * 59 ** b
        for a in range(L - d + 1):
            out[a + b] += comb(L - d, a) * 19 ** (L - d - a) * cb
    return out


def a_m_direct(L, d, kdiv=25):
    """a_d, m_d from the direct sum over k of the exact atom probabilities."""
    K = L // kdiv
    c = poly_coeffs(L, d)
    den = 20 ** (L - d) * 60 ** d
    # sum_{k>K} c_k/den * (-1/59)^k and * 59^{-2k}, multiplied by 59^{K+1}
    # resp. 59^{2K+2}; clear the denominators exactly.
    na = sum(c[k] * (-1) ** k * 59 ** (L - k) for k in range(K + 1, L + 1))
    nm = sum(c[k] * 59 ** (2 * L - 2 * k) for k in range(K + 1, L + 1))
    return Fr(na, 59 ** (L - K - 1) * den), Fr(nm, 59 ** (2 * L - 2 * K - 2) * den)


def a_m_pair_sum(L, d):
    """a_d, m_d from the (a,b) binomial sums (the sweep's route)."""
    K = L // 25
    den = Fr(20 ** (L - d) * 60 ** d)
    a = Fr(0)
    m = Fr(0)
    for b in range(min(d, L) + 1):
        cb = Fr(comb(d, b) * 59 ** b)
        for aa in range(L - d + 1):
            k = aa + b
            c = Fr(comb(L - d, aa) * 19 ** (L - d - aa)) * cb
            if k > K:
                a += c * Fr(-1, 59) ** k
                m += c * Fr(1, 59) ** (2 * k)
    a *= Fr(59) ** (K + 1)
    m *= Fr(59) ** (2 * K + 2)
    return a / den, m / den


# --------------------------------------------------------------- sweep

def wtype_words(L):
    return {0: 'A' * L, 1: 'A' * (L - 1) + 'C',
            2: 'C' + 'A' * (L - 2) + 'C', 3: 'A' * (L - 2) + 'C' + 'A'}


def sweep(LMAX, factor=1, kdiv=25, thresh=Fr(21, 10), bad_eta=False):
    """Exact certificate sweep; returns scalar rows only (bounded memory)."""
    rows = {}
    for L in range(4, LMAX + 1):
        K = L // kdiv
        e = Fr(59) ** (L - K - 1) / Fr(56) ** L
        if bad_eta:
            e = Fr(59) ** (L - K) / Fr(56) ** L
        am = {d: a_m_direct(L, d, kdiv) for d in range(5)}
        Sx, gx = pair(L)
        best = None
        for name, w in wtype_words(L).items():
            pg = profile(gx, L, w)
            ps = profile(Sx, L, w)
            Pg = sum(pg[d] * am[d][0] for d in pg)
            Ps = sum(ps[d] * am[d][0] for d in ps)
            D = Pg - Ps
            if best is None or D > best[0]:
                best = (D, name, w, pg, ps, Pg, Ps)
        D, name, w, pg, ps, Pg, Ps = best
        m = 2 * L + 12
        n = factor * 4 * m ** 4 * (m + 3)
        cert = D > 0 and n * D * D >= (4 * thresh) * (2 + Fr(20, 59) * D)
        pgw = window_count(gx, L, w)
        side1 = pgw / e - Pg + D / 2 >= 0
        side2 = 2 * pgw / e - Ps - D / 2 >= 1
        Vg = sum(pg[d] * am[d][1] for d in pg) - Pg ** 2
        Vs = sum(ps[d] * am[d][1] for d in ps) - Ps ** 2
        certv = (D > 0
                 and n * D * D >= (4 * thresh) * (2 * Vg + Fr(20, 59) * D)
                 and n * D * D >= (4 * thresh) * (2 * Vs + Fr(20, 59) * D))
        rows[L] = dict(D=D, cert=cert, side1=side1, side2=side2, certv=certv,
                       Vg=Vg, Vs=Vs, name=name)
    return rows


def ok(row, key):
    return bool(row[key] and row['side1'] and row['side2'] and row['D'] > 0)


def intervals(rows, key):
    out = []
    for L in sorted(rows):
        if not ok(rows[L], key):
            if out and L == out[-1][1] + 1:
                out[-1][1] = L
            else:
                out.append([L, L])
    return out


def n_box(x):
    q = Fr(42, 5) * (2 + Fr(20, 59) * x) / x ** 2
    return -((-q.numerator) // q.denominator)


def exp_lower(x, terms):
    out = Fr(0)
    pw = Fr(1)
    fac = 1
    for j in range(terms):
        out += pw / fac
        pw *= x
        fac *= (j + 1)
    return out


# ------------------------------------------- exact joint law at L = 4

def per_read_joint(x, L, W, K):
    """Exact per-read law of (F_w) as {atom tuple: Fraction}."""
    h = len(x)
    T = Fr(59, 56) ** L
    out = {}
    for s in range(h):
        v = tuple(x[(s + i) % h] for i in range(L))
        for Y in itertools.product('ACGT', repeat=L):
            pr = Fr(1, h)
            for i, ch in enumerate(Y):
                pr *= Fr(19, 20) if ch == v[i] else Fr(1, 60)
            if pr == 0:
                continue
            fs = []
            for w in W:
                k = sum(1 for i in range(L) if Y[i] != w[i])
                fs.append(Fr(0) if k <= K else T * Fr(-1, 59) ** k)
            key = tuple(fs)
            out[key] = out.get(key, Fr(0)) + pr
    return {k: v for k, v in out.items() if v}


def main():
    # ---------------------------------------------------------------- [A]
    for L in range(2, 31):
        Sx, gx = pair(L)
        for w in windows(L):
            for x in (Sx, gx):
                pro = profile(x, L, w)
                check(pro == profile_scan(x, L, w), f'A profile L={L} {w}')
                check(sum(pro.values()) == 1, f'A normalised L={L}')
                check(window_count(x, L, w) == Fr(sum(
                    1 for s in range(len(x))
                    if tuple(x[(s + i) % len(x)] for i in range(L)) == tuple(w)),
                    len(x)), f'A window count L={L}')

    # ---------------------------------------------------------------- [B]
    for L in range(4, 31):
        for d in range(0, min(L, 4) + 1):
            check(a_m_pair_sum(L, d) == a_m_direct(L, d), f'B a/m L={L} d={d}')
    for L in (50, 100, 200, 419, 600):
        for d in range(0, 4):
            check(a_m_pair_sum(L, d) == a_m_direct(L, d), f'B a/m L={L} d={d}')
    # e_L = sum_{k<=K} C(L,k) 19^{L-k} (-1/59)^k and the corrected recurrence
    e = sum(comb(4, k) * 19 ** (4 - k) * Fr(-1, 59) ** k for k in range(4 // 25 + 1))
    for L in range(4, 101):
        K = L // 25
        if (L + 1) // 25 == K:
            c = -comb(L, K) * 19 ** (L - K) * Fr(-1, 59) ** (K + 1)
        else:
            c = 19 * comb(L, K + 1) * 19 ** (L - K - 1) * Fr(-1, 59) ** (K + 1)
        e = Fr(1120, 59) * e + c
        ed = sum(comb(L + 1, k) * 19 ** (L + 1 - k) * Fr(-1, 59) ** k
                 for k in range((L + 1) // 25 + 1))
        check(e == ed, f'B e recurrence L={L + 1}')

    # ---------------------------------------------------------------- [C]
    rows80 = sweep(80)
    pins = {4: Fr(6932161271, 92420550000),
            5: Fr(7549676624791, 119961873900000),
            10: Fr(11411307849762698518715038391, 399190847323619589120000000000),
            25: Fr('30557158547387591860475515462128569186202252737319237387356047252815359/'
                   '9810257381622771022915369912363572902111176949760000000000000000000000000')}
    nbox = {4: 3025, 5: 4287, 10: 20659, 25: 1732501}
    for L in pins:
        check(rows80[L]['D'] == pins[L], f'C pinned x_L L={L}')
        check(n_box(rows80[L]['D']) == nbox[L], f'C pinned n_box L={L}')
    check(all(ok(rows80[L], 'cert') for L in range(4, 81)), 'C envelope L=4..80')

    # ---------------------------------------------------------------- [D]
    rows = sweep(600)
    check(all(rows[L]['side1'] and rows[L]['side2'] for L in rows),
          'D both box sides at every L=4..600')
    check(all(ok(rows[L], 'cert') for L in range(4, 420)), 'D envelope L=4..419')
    check(intervals(rows, 'cert') == [[420, 421], [464, 466], [508, 511], [552, 555]],
          'D envelope failure intervals to 600')
    check(all(ok(rows[L], 'certv') for L in range(4, 465)), 'D variance L=4..464')
    check(not ok(rows[465], 'certv'), 'D variance fails at 465')
    check(ok(rows[466], 'certv'), 'D variance recovers at 466')
    check(intervals(rows, 'certv') == [[465, 465]], 'D variance intervals to 600')
    # the 4-type maximum is the maximum over all L+2 windows (L <= 40)
    for L in range(4, 41):
        Sx, gx = pair(L)
        am = {d: a_m_pair_sum(L, d) for d in range(5)}
        best = None
        for w in windows(L):
            pg = profile(gx, L, w)
            ps = profile(Sx, L, w)
            D = sum(pg[d] * am[d][0] for d in pg) - sum(ps[d] * am[d][0] for d in ps)
            if best is None or D > best:
                best = D
        check(best == rows[L]['D'], f'D full-window max L={L}')
    for L in (50, 100):
        am = {d: a_m_pair_sum(L, d) for d in range(5)}
        Sx, gx = pair(L)
        vals = []
        for w in windows(L):
            pg = profile(gx, L, w)
            ps = profile(Sx, L, w)
            vals.append(sum(pg[d] * am[d][0] for d in pg) - sum(ps[d] * am[d][0] for d in ps))
        check(max(vals) == rows[L]['D'], f'D all-window max L={L}')
    for L in (200, 419):
        am = {d: a_m_pair_sum(L, d) for d in range(5)}
        Sx, gx = pair(L)
        vals = []
        for w in ('A' * L, 'A' + 'C' + 'A' * (L - 2), 'C' + 'A' * (L - 2) + 'C'):
            pg = profile(gx, L, w)
            ps = profile(Sx, L, w)
            vals.append(sum(pg[d] * am[d][0] for d in pg) - sum(ps[d] * am[d][0] for d in ps))
        check(max(vals) == rows[L]['D'], f'D sampled window max L={L}')
    check(Fr(2) / rows[4]['D'] > Fr(266, 10), 'D 2/x_4 > 26.6')
    check(Fr(2) / rows[419]['D'] > 20000000, 'D 2/x_419 > 2*10^7')
    # the displayed 3-decimal renderings of Section 5 are exact
    shown = {4: '26.664', 10: '69.964', 25: '642.092', 80: '7491.761',
             392: '1798771.302', 419: '20540502.705'}
    for L, txt in shown.items():
        q = Fr(2) / rows[L]['D']
        v = q.numerator * 1000 // q.denominator
        check(f'{v // 1000}.{v % 1000:03d}' == txt, f'D 2/x_{L} renders {txt}')
    q = rows[392]['D']
    n392 = 4 * (2 * 392 + 12) ** 4 * (2 * 392 + 15)
    v = n392 * q * q
    check(f'{v.numerator * 1000 // v.denominator // 1000}.'
          f'{v.numerator * 1000 // v.denominator % 1000:03d}' == '1586.233',
          'D n x^2 at 392 renders 1586.233')

    # ---------------------------------------------------------------- [E]
    L = 4
    Sx, gx = pair(L)
    W = windows(L)
    K = L // 25
    lg = per_read_joint(gx, L, W, K)
    ls = per_read_joint(Sx, L, W, K)
    check(len(lg) == 3 ** L, 'E support 3^L under g')
    check(len(ls) == 3 ** L, 'E support 3^L under S')
    # atom-value grid; every corner handled as a bitmask over the atoms
    atoms = sorted(set(lg) | set(ls))
    idx = {a: i for i, a in enumerate(atoms)}
    massg = [lg.get(a, Fr(0)) for a in atoms]
    masss = [ls.get(a, Fr(0)) for a in atoms]
    grid = [sorted(set([a[i] for a in atoms])) for i in range(len(W))]
    masks = {}
    for i in range(len(W)):
        for t in grid[i]:
            m = 0
            for j, a in enumerate(atoms):
                if a[i] >= t:
                    m |= 1 << j
            masks[(i, t)] = m
    mass_cache = {}

    def mass_of(mask, mass):
        key = (mask, id(mass))
        if key not in mass_cache:
            tot = Fr(0)
            m = mask
            while m:
                low = m & -m
                j = low.bit_length() - 1
                tot += mass[j]
                m ^= low
            mass_cache[key] = tot
        return mass_cache[key]

    e4 = eta(L)
    boxg, boxs = {}, {}
    for corner in itertools.product(*[grid[i] + [None] for i in range(len(W))]):
        mask = (1 << len(atoms)) - 1
        for i, c in enumerate(corner):
            if c is not None:
                mask &= masks[(i, c)]
        pg = mass_of(mask, massg)
        ps = mass_of(mask, masss)
        boxg[corner] = pg
        boxs[corner] = ps
        for i, c in enumerate(corner):
            if c is None:
                continue
            pi = mass_of(masks[(i, c)], massg)
            check(pg <= pi, f'E orthant <= coordinate {corner[:2]}')
        mx = max(c for c in corner if c is not None) if any(
            c is not None for c in corner) else None
        if mx is not None and any(c is not None and c < mx - 2 * e4 for c in corner):
            clipped = tuple(None if c is None else max(c, mx - 2 * e4) for c in corner)
            maskc = (1 << len(atoms)) - 1
            for i, c in enumerate(clipped):
                if c is not None:
                    maskc &= masks[(i, c)]
            check(mask == maskc, f'E band clipping {corner[:2]}')
    bs = max(boxg[c] - boxs[c] for c in boxg)
    ss = None
    for i in range(len(W)):
        for t in grid[i]:
            d = mass_of(masks[(i, t)], massg) - mass_of(masks[(i, t)], masss)
            if ss is None or d > ss:
                ss = d
    check(bs == Fr(931, 12500), 'E box sup 931/12500')
    check(ss == Fr(931, 12500), 'E single-coordinate sup 931/12500')
    check(bs == ss, 'E no joint gain at n=1')

    # ---------------------------------------------------------------- [F]
    am4 = {d: a_m_pair_sum(4, d) for d in range(5)}
    for x, law, label in ((gx, lg, 'g'), (Sx, ls, 'S')):
        for wi, w in enumerate(W):
            prof = profile(x, L, w)
            Pn = sum(prof[d] * am4[d][0] for d in prof)
            Vn = sum(prof[d] * am4[d][1] for d in prof) - Pn ** 2
            atom = {}
            for a, p in law.items():
                atom[a[wi]] = atom.get(a[wi], Fr(0)) + p
            mean = sum(atom[f] * f for f in atom)
            var = sum(atom[f] * f * f for f in atom) - mean ** 2
            check(mean == eta(L) * Pn, f'F brute mean L=4 {label} {w}')
            check(var == eta(L) ** 2 * Vn, f'F brute variance L=4 {label} {w}')
            if w == 'A' * L:
                if label == 'g':
                    check(Vn == Fr(20411101865638313412719,
                                  87465554557977600000000), 'F Var_g/eta^2 pin')
                else:
                    check(Vn == Fr(60121762066880760607871,
                                  242959873772160000000000), 'F Var_S/eta^2 pin')

    # ---------------------------------------------------------------- [G]
    e2_lo = exp_lower(Fr(2), 8)
    tail = Fr(2) ** 8 / 40320 / (1 - Fr(2, 9))
    check(e2_lo + tail < Fr(77, 10), 'G e^2 < 77/10')
    check((Fr(77, 10) - 3) / 2 < Fr(12, 5), 'G psi(2) < 12/5')
    # g(s) = s - s^2/(2(1-rs/3)) <= 1/2 on a rational grid
    for r in (Fr(0), Fr(1, 10), Fr(3, 10), Fr(9, 10), Fr(1)):
        for s10 in range(0, 11):
            s = Fr(s10, 10)
            if r * s > 1:
                continue
            check(s - s * s / (2 * (1 - r * s / 3)) <= Fr(1, 2), f'G g(s)<=1/2 r={r} s={s}')
    # the note's factor 24 is a factor 4 below the exact ratio: with the
    # exponent bound (n/2) 24 L (L+2) x^2 against n x^2/8 the ratio is 96 L(L+2)
    L, n, x = 392, 4 * (2 * 392 + 12) ** 4 * (2 * 392 + 15), rows[392]['D']
    cap = Fr(n, 2) * 24 * L * (L + 2) * x * x
    check(cap / (Fr(n, 8) * x * x) == 96 * L * (L + 2), 'G exact factor is 96 L(L+2)')
    check(24 * L * (L + 2) != 96 * L * (L + 2), 'G 24 differs from 96')

    # ---------------------------------------------------------------- [H]
    gains = {}
    for L in range(4, 11):
        Sx, gx = pair(L)
        data = {}
        for x, label in ((gx, 'g'), (Sx, 'S')):
            ws, E = joint_moments(x, L)
            am = {d: a_m_pair_sum(L, d) for d in range(5)}
            ph = [eta(L) * sum(profile(x, L, w)[d] * am[d][0] for d in profile(x, L, w))
                  for w in ws]
            M = [[E[i][j] - ph[i] * ph[j] for j in range(len(ws))] for i in range(len(ws))]
            data[label] = (M, ph)
            piv = ldl_pivots([[M[i][j] - eta(L) ** 2 / (24 * L) * (1 if i == j else 0)
                              for j in range(len(ws))] for i in range(len(ws))])
            check(all(p > 0 for p in piv), f'H (H-cov) at L={L} M_{label}')
        Mg, phg = data['g']
        Delta = [phg[i] - data['S'][1][i] for i in range(len(phg))]
        Mi = invert(Mg)
        gains[L] = quad(Delta, Mi) / max(Delta[i] ** 2 / Mg[i][i] for i in range(len(phg)))
        check(gains[L] <= Fr(138, 100), f'H oracle gain <= 1.38 at L={L}')
        check(gains[L] > Fr(136, 100) or L > 4, f'H gain at 4 exceeds 1.36')
        if L > 4:
            check(gains[L] <= gains[L - 1], f'H gain nonincreasing at L={L}')
    # corrected oracle gain at L = 4 from the exact joint law
    L = 4
    Sx, gx = pair(L)
    W = windows(L)
    lg = per_read_joint(gx, L, W, 0)
    am = {d: a_m_pair_sum(L, d) for d in range(5)}
    phg = [eta(L) * sum(profile(gx, L, w)[d] * am[d][0] for d in profile(gx, L, w)) for w in W]
    phs = [eta(L) * sum(profile(Sx, L, w)[d] * am[d][0] for d in profile(Sx, L, w)) for w in W]
    Delta = [phg[i] - phs[i] for i in range(len(W))]
    E = [[Fr(0)] * len(W) for _ in W]
    for a, p in lg.items():
        for i in range(len(W)):
            for j in range(i, len(W)):
                E[i][j] += p * a[i] * a[j]
    for i in range(len(W)):
        for j in range(i + 1, len(W)):
            E[j][i] = E[i][j]
    M = [[E[i][j] - phg[i] * phg[j] for j in range(len(W))] for i in range(len(W))]
    Mi = invert(M)
    gain = quad(Delta, Mi) / max(Delta[i] ** 2 / M[i][i] for i in range(len(W)))
    check(Fr(136, 100) < gain < Fr(138, 100), 'H corrected gain at L=4 in (1.36,1.38)')
    check(gain != Fr(1341, 1000), 'H corrected gain differs from M5 table')

    # ---------------------------------------------------------------- [I]
    mut = sweep(80, kdiv=24)
    check(mut[48]['D'] != rows80[48]['D'], 'I kdiv=24 changes x_48')
    mut2 = sweep(500, factor=Fr(1, 2))
    check(intervals(mut2, 'cert') and intervals(mut2, 'cert')[0][0] != 420,
          'I factor=1/2 moves the first failure')
    mut3 = sweep(80, thresh=Fr(5000))
    check(intervals(mut3, 'cert') != intervals(rows80, 'cert'), 'I threshold 5000 changes the intervals')
    mut4 = sweep(80, bad_eta=True)
    check(any(not (mut4[L]['side1'] and mut4[L]['side2']) for L in mut4),
          'I eta exponent breaks a box side')

    if FAILS:
        print('FAIL:')
        for f in FAILS:
            print('  ', f)
        return 1
    print(f'OK ({CHECKS} exact checks)')
    return 0


# --------------------------------------- exact linear algebra, covariance

def invert(A):
    n = len(A)
    B = [A[i][:] + [Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]
    for j in range(n):
        p = B[j][j]
        B[j] = [z / p for z in B[j]]
        for i in range(n):
            if i != j and B[i][j] != 0:
                f = B[i][j]
                B[i] = [B[i][k] - f * B[j][k] for k in range(2 * n)]
    return [r[n:] for r in B]


def quad(c, M):
    return sum(c[i] * M[i][j] * c[j] for i in range(len(c)) for j in range(len(c)))


def ldl_pivots(M):
    n = len(M)
    A = [row[:] for row in M]
    piv = []
    for j in range(n):
        piv.append(A[j][j])
        if A[j][j] == 0:
            return piv
        for i in range(j + 1, n):
            f = A[i][j] / A[j][j]
            for k in range(j, n):
                A[i][k] -= f * A[j][k]
    return piv


def joint_moments(x, L):
    """E_x[F_w F_w'] for every window pair, by the start-window mixture."""
    h = len(x)
    ws = ['A' * L] + ['A' * a + 'C' + 'A' * (L - 1 - a) for a in range(L)] \
        + ['C' + 'A' * (L - 2) + 'C']
    K = L // 25
    T = Fr(59, 56) ** L
    nw = len(ws)
    E = [[Fr(0)] * nw for _ in range(nw)]
    for s in range(h):
        v = [x[(s + i) % h] for i in range(L)]
        for a in range(nw):
            for b in range(a, nw):
                poly = {(0, 0): Fr(1)}
                for i in range(L):
                    vi, wi, wj = v[i], ws[a][i], ws[b][i]
                    if wi == wj:
                        fac = {(0, 0): Fr(19, 20), (1, 1): Fr(1, 20)} if vi == wi \
                            else {(0, 0): Fr(1, 60), (1, 1): Fr(59, 60)}
                    elif vi == wi:
                        fac = {(0, 1): Fr(19, 20), (1, 0): Fr(1, 60), (1, 1): Fr(1, 30)}
                    elif vi == wj:
                        fac = {(0, 1): Fr(1, 60), (1, 0): Fr(19, 20), (1, 1): Fr(1, 30)}
                    else:
                        fac = {(0, 1): Fr(1, 60), (1, 0): Fr(1, 60), (1, 1): Fr(29, 30)}
                    new = {}
                    for (k1, k2), c in poly.items():
                        for (d1, d2), p in fac.items():
                            if k1 + d1 <= L and k2 + d2 <= L:
                                key = (k1 + d1, k2 + d2)
                                new[key] = new.get(key, Fr(0)) + c * p
                    poly = new
                val = sum(c * Fr(-1, 59) ** (k1 + k2) for (k1, k2), c in poly.items()
                          if k1 > K and k2 > K)
                E[a][b] += val * T * T / h
                if b > a:
                    E[b][a] = E[a][b]
    return ws, E


if __name__ == '__main__':
    sys.exit(main())
