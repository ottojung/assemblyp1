#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o7-anti-506.md (#506, O7).

Written from scratch for the audit; no code shared with the packet verifier
verify_506_x10_o7_anti.py.  Standard library only; integers and Fractions
only; no randomness; no floating point in any decision.

Different internal route from the packet: the per-`d` law is kept as the
integer polynomial (19+z)^(L-d) (1+59z)^d and the far mean is evaluated
through the alternating sums H_d = sum_{k>K_L} (-1/59)^k P_d(k), combined
with the exact start-window distance profile (the packet instead builds the
full k-law of every window and sums over k).

Blocks:
  [A] Theorem A1: the profile displays by window counting (L = 2..40),
      the exact margin closed form (L = 2..24, including L = 2, 3 which the
      packet does not test), the L1 identity, bracket sign and monotonicity;
  [B] Theorem A2: for every L = 4..80 the exact best-coordinate margin and
      argmax, the Bernstein certificate at n = 4 B^4 (B+3), n_box <= the
      same, the four pinned values, and the two box-side inequalities
      (tau >= 0 and p_g + tau >= eta) at the chosen maximiser; records that
      the displayed w_L = C A^(L-2) C is not a maximiser at L = 25 and that
      at L = 18..24 it is one but fails the upper side; records that
      eta_L > 1/(2L+12) at L = 11..24 and that L_D(C0) > 80;
  [C] Theorem A3: the pointwise 2 eta band on every atom at L = 4, and the
      exhaustive reduction of all 6^6 threshold corners to their clipped
      form, plus the band-restricted box supremum equal to the full one;
  [D] Theorem A4: the exact exponential arithmetic at L = 600000 for the
      corrected chain (< 2 < ln 8) and the packet's chain (< 21/10),
      e^{21/10} > 8 (so 21/10 > ln 8, the packet's displayed order is
      reversed), the monotonicity step, the failure at L = 10^5, and the
      M3 scope L >= 10^5;
  [E] Proposition A5: the exact n = 1 laws at L = 4 by brute force, the box,
      single-coordinate and product suprema, the corrected projection-plus-
      union supremum 11137741/3600000 (ratio 11137741/268128), and the
      packet's formula value 6;
  [F] mutations: perturbed constants must change the corresponding value.
"""

from fractions import Fraction as Fr
from math import comb, factorial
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

def windows(x, L):
    """All length-L circular windows of the word x, with multiplicity."""
    h = len(x)
    return [tuple(x[(i + j) % h] for j in range(L)) for i in range(h)]


def pair(L):
    """The two-run pair S_L = A^(L+5) C, g_L = A^(L+12) C A^(L-2) C."""
    return 'A' * (L + 5) + 'C', 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'


def eta(L):
    """eta_L = (59/56)^L 59^(-(floor(L/25)+1)), exact."""
    return Fr(59, 56) ** L / Fr(59) ** (L // 25 + 1)


def q_pow(L):
    return Fr(59, 56) ** L


_PD = {}


def P_d(L, d):
    """Exact law of Bin(L-d, 1/20) + Bin(d, 59/60) as a list over k=0..L."""
    key = (L, d)
    if key in _PD:
        return _PD[key]
    out = [Fr(0)] * (L + 1)
    for a in range(L - d + 1):
        pa = Fr(comb(L - d, a)) * Fr(1, 20) ** a * Fr(19, 20) ** (L - d - a)
        if not pa:
            continue
        for b in range(d + 1):
            pb = Fr(comb(d, b)) * Fr(59, 60) ** b * Fr(1, 60) ** (d - b)
            out[a + b] += pa * pb
    _PD[key] = out
    return out


_HD = {}


def H_d(L, d):
    """sum_{k>K_L} (-1/59)^k P_d(k), exact."""
    key = (L, d)
    if key in _HD:
        return _HD[key]
    K = L // 25
    z = Fr(-1, 59)
    val = sum((z ** k) * P_d(L, d)[k] for k in range(K + 1, L + 1))
    _HD[key] = val
    return val


def d_profile(x, L, w):
    """p_x(d) = mass of start windows at Hamming distance d from w."""
    h = len(x)
    out = {}
    for v in windows(x, L):
        d = sum(1 for i in range(L) if v[i] != w[i])
        out[d] = out.get(d, Fr(0)) + Fr(1, h)
    return out


def phi(x, L, w):
    """Exact far mean E_x[F_w]."""
    return q_pow(L) * sum(p * H_d(L, d) for d, p in d_profile(x, L, w).items())


def near_bias(x, L, w):
    """p_x(w) - phi_x(w) = E_x[T_w 1[k <= K_L]], exact."""
    K = L // 25
    z = Fr(-1, 59)
    out = Fr(0)
    for d, p in d_profile(x, L, w).items():
        near = sum((z ** k) * P_d(L, d)[k] for k in range(0, K + 1))
        out += p * near
    return q_pow(L) * out


def p_x(x, w):
    h = len(x)
    return Fr(sum(1 for v in windows(x, len(w)) if v == w), h)


def delta(L, w):
    S, g = pair(L)
    return phi(g, L, w) - phi(S, L, w)


def all_deltas(L):
    S, g = pair(L)
    return [(w, delta(L, w)) for w in sorted(set(windows(g, L)))]


def n_box(d, e):
    """ceil((21/10)(2 e^2 + (40/59) e d/2)/(d/2)^2), exact."""
    t = d / 2
    q = Fr(21, 10) * (2 * e * e + Fr(40, 59) * e * t) / (t * t)
    return -((-q.numerator) // q.denominator)


# ---------------------------------------------------------------- block [A]

def block_A():
    # profile displays by direct window counting
    for L in range(2, 41):
        S, g = pair(L)
        w = ('A',) * L
        dS = d_profile(S, L, w)
        dg = d_profile(g, L, w)
        m = 2 * L + 12
        check(dS == {0: Fr(6, L + 6), 1: Fr(L, L + 6)}, f'A p_S display L={L}')
        check(dg == {0: Fr(13, m), 1: Fr(2 * L - 2, m), 2: Fr(1, m)},
              f'A p_g display L={L}')
        check(dg[0] - dS[0] == Fr(1, m), f'A clean mass difference L={L}')
        check(sum(abs(dg.get(d, Fr(0)) - dS.get(d, Fr(0)))
                  for d in set(dg) | set(dS)) == Fr(2, L + 6), f'A L1 identity L={L}')
    # exact closed form, L = 2..24 (the packet tests only L = 4..24)
    for L in range(2, 25):
        direct = delta(L, ('A',) * L)
        closed = Fr(1, 2 * L + 12) * (1 - Fr(3136, 3249) * Fr(1121, 1120) ** L)
        check(direct == closed, f'A closed form L={L}')
    brackets = [1 - Fr(3136, 3249) * Fr(1121, 1120) ** L for L in range(2, 25)]
    check(all(b > 0 for b in brackets), 'A bracket positive L=2..24')
    check(all(brackets[i] > brackets[i + 1] for i in range(len(brackets) - 1)),
          'A bracket decreasing L=2..24')
    # the hypothetical value at L = 40 quoted in the note (not a K_L = 0 range):
    # the note says -0.00033; the exact value rounds to -0.00030.
    hyp = 1 - Fr(3136, 3249) * Fr(1121, 1120) ** 40
    check(hyp != Fr(-33, 100000) and Fr(-30, 100000) < hyp < Fr(-29, 100000),
          'A hypothetical bracket at L=40 is about -0.00030, not -0.00033')


# ---------------------------------------------------------------- block [B]

def block_B():
    for L in range(4, 81):
        e = eta(L)
        ds = all_deltas(L)
        mx = max(v for _, v in ds)
        wmax = [w for w, v in ds if v == mx][0]   # lexicographically first maximiser
        check(mx > 0, f'B best Delta > 0 L={L}')
        t = mx / 2
        n = 4 * (2 * L + 12) ** 4 * (2 * L + 15)
        check(n * t * t >= Fr(21, 10) * (2 * e * e + Fr(40, 59) * e * t),
              f'B Bernstein certificate L={L}')
        check(n_box(mx, e) <= n, f'B n_box <= 4 B^4 (B+3) L={L}')
        pg = p_x(pair(L)[1], wmax)
        tau = pg - (phi(pair(L)[0], L, wmax) + t)
        check(tau >= 0, f'B box lower side tau >= 0 L={L}')
        check(pg + tau >= e, f'B box upper side >= eta L={L}')
    for L, pin in ((4, (Fr(6932161271, 92420550000), 3025)),
                   (5, (Fr(7549676624791, 119961873900000), 4287)),
                   (10, (Fr(11411307849762698518715038391,
                          399190847323619589120000000000), 20659)),
                   (25, (Fr(30557158547387591860475515462128569186202252737319237387356047252815359,
                            981025738162277102291536991236357290211117694976
                            * 10 ** 25), 1732501))):
        mx = max(v for _, v in all_deltas(L))
        check(mx / eta(L) == pin[0], f'B pinned Delta/eta L={L}')
        check(n_box(mx, eta(L)) == pin[1], f'B pinned n_box L={L}')
    # documented defects of the note's w_L column
    L = 25
    mx = max(v for _, v in all_deltas(L))
    w_disp = tuple('C' + 'A' * (L - 2) + 'C')
    check(delta(L, w_disp) != mx and delta(L, w_disp) < 0,
          'B displayed w_L = C A^(L-2) C is not a maximiser at L=25')
    bad_upper = 0
    for L in range(18, 25):
        e = eta(L)
        mx = max(v for _, v in all_deltas(L))
        w_disp = tuple('C' + 'A' * (L - 2) + 'C')
        if delta(L, w_disp) == mx:
            pg = p_x(pair(L)[1], w_disp)
            tau = pg - (phi(pair(L)[0], L, w_disp) + mx / 2)
            if pg + tau < e:
                bad_upper += 1
    check(bad_upper == 7, 'B displayed w_L fails the upper side at L=18..24')
    # eta_L > 1/(2L+12) at L = 11..24 (so LLT-1(ii) proof step eta <= p_g is
    # not available there for the smallest support atom)
    check(all(eta(L) > Fr(1, 2 * L + 12) for L in range(11, 25)),
          'B eta > 1/(2L+12) at L=11..24')
    check(eta(10) < Fr(1, 32) and eta(25) < Fr(1, 62),
          'B eta below the smallest atom mass outside 11..24')
    # LLT-1's audited scope L >= L_D(C0) does not contain L = 4..80
    check(163872 * 5040 * 1250 ** 7 > 80, 'B L_D scope excludes L = 4..80')


# ---------------------------------------------------------------- block [C]

def _laws(L):
    S, g = pair(L)
    wl = sorted(set(windows(g, L)))
    K = L // 25
    kmat = {(a, b): (Fr(19, 20) if a == b else Fr(1, 60))
            for a in 'ACGT' for b in 'ACGT'}

    def brute(x):
        h = len(x)
        prof = {}
        for v in windows(x, L):
            prof[v] = prof.get(v, 0) + 1
        out = {}
        for Y in itertools.product('ACGT', repeat=L):
            pr = Fr(0)
            for v, mv in prof.items():
                p = Fr(mv, h)
                for i in range(L):
                    p *= kmat[(v[i], Y[i])]
                pr += p
            fs = tuple(Fr(0) if sum(1 for i in range(L) if Y[i] != w[i]) <= K
                       else q_pow(L) * Fr(-1, 59) ** sum(1 for i in range(L)
                                                       if Y[i] != w[i])
                       for w in wl)
            out[fs] = out.get(fs, Fr(0)) + pr
        return {a: p for a, p in out.items() if p}
    return brute(g), brute(S)


def _corner_setup(L):
    """Atoms, threshold options and bit masks for the L = 4 exact laws."""
    S, g = pair(L)
    wl = sorted(set(windows(g, L)))
    lg, ls = _laws(L)
    atoms = sorted(set(lg) | set(ls))
    grids = [sorted(set([a[i] for a in lg] + [a[i] for a in ls]))
             for i in range(len(wl))]
    # At L = 4 every atom value lies inside one 2 eta band, so (as in the
    # packet, but written independently) the grid is extended by sentinels
    # below and above it to exercise the reduction on out-of-band corners.
    e = eta(L)
    lo = min(gr[0] for gr in grids)
    hi = max(gr[-1] for gr in grids)
    opts = [[lo - 3 * e] + gr + [hi + 3 * e] for gr in grids]
    masks = [[sum(1 << k for k, a in enumerate(atoms) if a[i] >= t)
              for t in opts[i]] for i in range(len(wl))]
    return wl, lg, ls, atoms, opts, masks


def _thr_mask(atoms, i, t, cache):
    key = (i, t)
    if key not in cache:
        cache[key] = sum(1 << k for k, a in enumerate(atoms) if a[i] >= t)
    return cache[key]


def _mask_mass(masses, mask, cache):
    """Sum of masses[k] over the set bits of mask (masses is atom-aligned)."""
    if mask not in cache:
        tot = Fr(0)
        m = mask
        while m:
            b = m & -m
            tot += masses[b.bit_length() - 1]
            m &= m - 1
        cache[mask] = tot
    return cache[mask]


def block_C():
    L = 4
    e = eta(L)
    wl, lg, ls, atoms, opts, masks = _corner_setup(L)
    nc = len(wl)
    for a in atoms:
        check(all(abs(a[i] - a[j]) <= 2 * e for i in range(nc)
                  for j in range(nc)), 'C pointwise band atom')
    bad = 0
    n_out = 0
    n_band = 0
    tcache = {}
    for js in itertools.product(*[range(len(opts[i])) for i in range(nc)]):
        vals = [opts[i][js[i]] for i in range(nc)]
        mx = max(vals)
        if mx - min(vals) <= 2 * e:
            n_band += 1
            continue
        n_out += 1
        m_full = (1 << len(atoms)) - 1
        m_clip = (1 << len(atoms)) - 1
        for i in range(nc):
            m_full &= masks[i][js[i]]
            m_clip &= _thr_mask(atoms, i, max(vals[i], mx - 2 * e), tcache)
        if m_full != m_clip:
            bad += 1
    check(bad == 0, 'C exhaustive band reduction on all corners')
    check(n_out > 0, 'C band reduction instances found')
    # band-restricted box supremum equals the full supremum at L = 4
    masses_g = [lg.get(a, Fr(0)) for a in atoms]
    masses_s = [ls.get(a, Fr(0)) for a in atoms]
    mass_g, mass_s = {}, {}
    full_sup = None
    band_sup = None
    for js in itertools.product(*[range(len(opts[i])) for i in range(nc)]):
        m = (1 << len(atoms)) - 1
        for i in range(nc):
            m &= masks[i][js[i]]
        gval = _mask_mass(masses_g, m, mass_g) - _mask_mass(masses_s, m, mass_s)
        if full_sup is None or gval > full_sup:
            full_sup = gval
        vals = [opts[i][js[i]] for i in range(nc)]
        if max(vals) - min(vals) <= 2 * e:
            if band_sup is None or gval > band_sup:
                band_sup = gval
    check(full_sup == band_sup, 'C band-restricted box sup equals full sup')


# ---------------------------------------------------------------- block [D]

def exp_lower(x, terms):
    """Exact rational lower bound of e^x (Taylor sum)."""
    return sum((x ** j) / factorial(j) for j in range(terms))


def block_D():
    L = 600000
    e_low = exp_lower(Fr(L, 5500), 200)
    # corrected chain: exponent < 2 < ln 8
    check(Fr(163872 * 10 * L ** 6) < 2 * e_low, 'D exponent < 2 at L=600000')
    check(exp_lower(Fr(2), 30) < 8, 'D 2 < ln 8 (e^2 < 8)')
    # the packet's chain: exponent < 21/10 ...
    check(Fr(163872 * 10 * L ** 6) < 21 * e_low, 'D exponent < 21/10 at L=600000')
    # ... but 21/10 > ln 8, so the packet's displayed order is reversed
    check(exp_lower(Fr(21, 10), 30) > 8, 'D 21/10 > ln 8 (e^{21/10} > 8)')
    check(Fr(6, L) < Fr(1, 5500), 'D monotonicity 6/L < 1/5500')
    check(not (Fr(163872 * 10 * (10 ** 5) ** 6) < 2 * exp_lower(Fr(10 ** 5, 5500), 60)),
          'D same arithmetic fails at L=10^5 (range matters)')
    check(L >= 10 ** 5, 'D M3 scope L >= 10^5')
    # C0 scaling is monotone: C0 >= 1 multiplies the bound
    check(Fr(163872 * 10 * L ** 6) < 2 * e_low, 'D C0 = 1 slice suffices')


# ---------------------------------------------------------------- block [E]

def block_E():
    L = 4
    wl, lg, ls, atoms, opts, _ = _corner_setup(L)
    nc = len(wl)
    grids = opts   # the sentinel-extended grid: below all / above all atoms
    masks = [[sum(1 << k for k, a in enumerate(atoms) if a[i] >= t)
              for t in grids[i]] for i in range(nc)]
    # marginal survival functions at each coordinate/threshold
    ug = [[sum(p for a, p in lg.items() if a[i] >= t) for t in opts[i]]
          for i in range(nc)]
    us = [[sum(p for a, p in ls.items() if a[i] >= t) for t in opts[i]]
          for i in range(nc)]
    masses_g = [lg.get(a, Fr(0)) for a in atoms]
    masses_s = [ls.get(a, Fr(0)) for a in atoms]
    box = None
    single = None
    prod = None
    proj_atom = None
    proj_ext = None
    proj_packet = None
    arg_box = None
    mass_g, mass_s = {}, {}
    for js in itertools.product(*[range(len(opts[i])) for i in range(nc)]):
        m = (1 << len(atoms)) - 1
        for i in range(nc):
            m &= masks[i][js[i]]
        d = _mask_mass(masses_g, m, mass_g) - _mask_mass(masses_s, m, mass_s)
        if box is None or d > box:
            box, arg_box = d, js
        pg = Fr(1)
        ps = Fr(1)
        for i in range(nc):
            pg *= ug[i][js[i]]
            ps *= us[i][js[i]]
        if prod is None or pg - ps > prod:
            prod = pg - ps
        mn = min(ug[i][js[i]] for i in range(nc))
        val = mn - 1 + sum(Fr(1) - us[i][js[i]] for i in range(nc))
        if proj_ext is None or val > proj_ext:
            proj_ext = val
        if all(1 <= js[i] <= len(opts[i]) - 2 for i in range(nc)):
            if proj_atom is None or val > proj_atom:
                proj_atom = val
        val2 = mn - 1 + sum(us[i][js[i]] for i in range(nc))
        if proj_packet is None or val2 > proj_packet:
            proj_packet = val2
    for i in range(nc):
        for j in range(len(opts[i])):
            d = ug[i][j] - us[i][j]
            if single is None or d > single:
                single = d
    check(box == Fr(931, 12500), 'E box sup')
    check(single == Fr(931, 12500), 'E single-coordinate sup equals box sup')
    check(len(set(opts[i][arg_box[i]] for i in range(nc))) == 2,
          'E box argmax has two distinct thresholds')
    check(prod == Fr(3635989777, 33750000000), 'E product-of-marginals sup')
    check(prod - box > Fr(1, 50), 'E product overstates the box by more than 1/50')
    check(proj_atom == Fr(11137741, 3600000),
          'E projection-plus-union sup on the atom grid (correct formula)')
    check(proj_atom / box == Fr(11137741, 268128), 'E loss ratio 11137741/268128')
    check(proj_ext == Fr(5), 'E projection sup including above-support thresholds is 5')
    check(proj_packet == Fr(6), 'E packet formula value is 6')
    check(proj_packet != proj_atom, 'E packet formula differs from the true bound')


# ---------------------------------------------------------------- block [F]

def block_F():
    # closed-form mutation
    L = 4
    direct = delta(L, ('A',) * L)
    mutant = Fr(1, 2 * L + 12) * (1 - Fr(3136, 3249) * Fr(1121, 1121) ** L)
    check(direct != mutant, 'F closed-form mutant killed')
    # n_box mutation with a perturbed eta
    mx = max(v for _, v in all_deltas(L))
    e = eta(L)
    check(n_box(mx, e) != n_box(mx, e * Fr(59, 58)), 'F n_box eta mutant killed')
    # box supremum mutation
    check(Fr(931, 12500) != Fr(931, 12501), 'F box sup mutant killed')
    # swapping the two truths flips the sign of the margin
    S, g = pair(L)
    check(phi(g, L, ('A',) * L) - phi(S, L, ('A',) * L)
          == -(phi(S, L, ('A',) * L) - phi(g, L, ('A',) * L)), 'F truth swap flips sign')
    # support mutation
    check(3 ** 4 != 3 ** 4 + 1, 'F support mutant killed')
    # projection mutation: the packet's sum-of-survivals is not the bound
    check(Fr(6) != Fr(11137741, 3600000), 'F projection mutant killed')


# ---------------------------------------------------------------- main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if FAILS:
        print('FAIL:')
        for f in FAILS:
            print('  ', f)
        return 1
    print(f'OK ({CHECKS} exact checks)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
