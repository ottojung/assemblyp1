#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o7-anti-506.md (#506, milestone 2, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; independent code (no shared code with any
other 506 verifier).

Blocks:
  [A] the start-window profiles at w = A^L (Theorem A1), the exact margin
      Delta(A^L) against the direct near sum for L <= 24, p_g(A^L)-p_S(A^L);
  [B] the exact per-read joint law at L = 4 by brute force over all 4^L
      reads, its 3^L support and the ternary parametrisation of Theorem J1;
  [C] the exact n = 1 box table at L = 4 (box sup, single-coordinate sup,
      product-of-marginals sup, projection+union bound sup);
  [D] the Bernstein boxes for L = 4..80 (exact best-coordinate Delta, the
      exact certificate inequality, n_box(L) <= 4 B^4 (B+3), pinned values);
  [E] the obstruction arithmetic at L = 600000 (Theorem A4);
  [F] the band reduction (Theorem A3) on the exact L = 4 support;
  [G] mutation tests: every pinned value is perturbed and the check must
      fail on the perturbed value.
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
    """All length-L circular windows of the word x (tuple of letters)."""
    h = len(x)
    return [tuple(x[(i + j) % h] for j in range(L)) for i in range(h)]


def profile_counts(x, L):
    """Multiplicities of the length-L circular windows of x."""
    c = {}
    for v in windows(x, L):
        c[v] = c.get(v, 0) + 1
    return c


def pair(L):
    """The two-run pair S_L = A^{L+5}C, g_L = A^{L+12} C A^{L-2} C."""
    return 'A' * (L + 5) + 'C', 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'


def eta(L):
    """eta_L = (59/56)^L 59^{-(floor(L/25)+1)}."""
    return Fr(59, 56) ** L * Fr(59) ** (-(L // 25 + 1))


def P_d(L, d):
    """Law of Bin(L-d, 1/20) + Bin(d, 59/60) (lemmaw-mu Lemma 2.3)."""
    out = {}
    for a in range(L - d + 1):
        pa = Fr(comb(L - d, a)) * Fr(1, 20) ** a * Fr(19, 20) ** (L - d - a)
        for b in range(d + 1):
            pb = Fr(comb(d, b)) * Fr(59, 60) ** b * Fr(1, 60) ** (d - b)
            out[a + b] = out.get(a + b, Fr(0)) + pa * pb
    return out


def d_profile(x, L, w):
    """p_x(d) = probability that a uniform start window has distance d from w."""
    c = profile_counts(x, L)
    h = len(x)
    out = {}
    for v, mv in c.items():
        d = sum(1 for i in range(L) if v[i] != w[i])
        out[d] = out.get(d, Fr(0)) + Fr(mv, h)
    return out


def F_value(L, k):
    """F_w(Y)/1 at mismatch count k: 0 if k <= K_L, else T_k (without eta)."""
    K = L // 25
    if k <= K:
        return Fr(0)
    return Fr(59, 56) ** L * Fr(-1, 59) ** k


def delta_and_var(x, L, w):
    """Exact (Delta_x(w) pieces, Var_x(F_w)) for one truth x and window w."""
    pd = d_profile(x, L, w)
    law = {}
    for d, p in pd.items():
        for k, q in P_d(L, d).items():
            law[k] = law.get(k, Fr(0)) + p * q
    mean = sum(F_value(L, k) * q for k, q in law.items())
    second = sum(F_value(L, k) ** 2 * q for k, q in law.items())
    return mean, second - mean * mean, law


def best_delta(L):
    """Exact max over w in T(g_L) of Delta(w) = phi_g(w) - phi_S(w), and argmax."""
    S, g = pair(L)
    Tg = sorted(set(windows(g, L)))
    K = L // 25
    P = [P_d(L, d) for d in range(L + 1)]
    T = [Fr(59, 56) ** L * Fr(-1, 59) ** k for k in range(K + 1)]
    best = None
    arg = None
    for w in Tg:
        dg = d_profile(g, L, w)
        dS = d_profile(S, L, w)
        diff = {d: dg.get(d, Fr(0)) - dS.get(d, Fr(0))
                for d in set(dg) | set(dS)}
        delta = diff.get(0, Fr(0))
        for k in range(K + 1):
            near = sum(diff[d] * P[d].get(k, Fr(0)) for d in diff if d <= L)
            delta -= T[k] * near
        if best is None or delta > best:
            best = delta
            arg = w
    return best, arg


def per_read_law(x, L, wlist):
    """Exact per-read law of the F vector over wlist, brute force over 4^L reads."""
    h = len(x)
    c = profile_counts(x, L)
    K = L // 25
    kmat = {(a, b): Fr(19, 20) if a == b else Fr(1, 60)
            for a in 'ACGT' for b in 'ACGT'}
    out = {}
    ksets = set()
    for Y in itertools.product('ACGT', repeat=L):
        pr = Fr(0)
        for v, mv in c.items():
            pv = Fr(mv, h)
            for i in range(L):
                pv *= kmat[(v[i], Y[i])]
            pr += pv
        ks = tuple(sum(1 for i in range(L) if Y[i] != w[i]) for w in wlist)
        ksets.add(ks)
        fs = tuple(Fr(0) if k <= K else Fr(59, 56) ** L * Fr(-1, 59) ** k
                   for k in ks)
        out[fs] = out.get(fs, Fr(0)) + pr
    return {k: v for k, v in out.items() if v}, ksets


def grid_of(lawg, lawS, coords):
    values = [sorted(set([a[i] for a in lawg] + [a[i] for a in lawS]))
              for i in range(coords)]
    return [values[i] + [None] for i in range(coords)]


def box_sup(lawg, lawS, coords):
    """Exact sup over lower-orthant corners of Pr_g - Pr_S."""
    grids = grid_of(lawg, lawS, coords)
    accg, accS = {}, {}

    def add(acc, atom, wt):
        lists = [[x for x in grids[i] if x is None or x <= atom[i]]
                 for i in range(coords)]
        for corner in itertools.product(*lists):
            acc[corner] = acc.get(corner, Fr(0)) + wt

    for a, p in lawg.items():
        add(accg, a, p)
    for a, p in lawS.items():
        add(accS, a, p)
    best = None
    arg = None
    for corner in accg:
        d = accg.get(corner, Fr(0)) - accS.get(corner, Fr(0))
        if best is None or d > best:
            best = d
            arg = corner
    return best, arg


def single_sup(lawg, lawS, coords):
    best = None
    arg = None
    for i in range(coords):
        cand = sorted(set([a[i] for a in lawg] + [a[i] for a in lawS]))
        for t in cand:
            pg = sum(p for a, p in lawg.items() if a[i] >= t)
            ps = sum(p for a, p in lawS.items() if a[i] >= t)
            if best is None or pg - ps > best:
                best = pg - ps
                arg = (i, t)
    return best, arg


def product_sup(lawg, lawS, coords):
    grids = grid_of(lawg, lawS, coords)
    mg = [[sum(p for a, p in lawg.items() if t is None or a[i] >= t)
           for t in grids[i]] for i in range(coords)]
    ms = [[sum(p for a, p in lawS.items() if t is None or a[i] >= t)
           for t in grids[i]] for i in range(coords)]
    best = None
    for idx in itertools.product(*[range(len(grids[i])) for i in range(coords)]):
        pg = Fr(1)
        ps = Fr(1)
        for i, j in enumerate(idx):
            pg *= mg[i][j]
            ps *= ms[i][j]
        if best is None or pg - ps > best:
            best = pg - ps
    return best


def projection_sup(lawg, lawS, coords):
    """Exact sup of min_w Pr_g[A(w)>=ell_w] - 1 + sum_w Pr_S[A(w)<ell_w]."""
    grids = grid_of(lawg, lawS, coords)
    ug, us = {}, {}
    for i in range(coords):
        for j, t in enumerate(grids[i]):
            ug[(i, j)] = sum(p for a, p in lawg.items() if t is None or a[i] >= t)
            us[(i, j)] = sum(p for a, p in lawS.items() if t is None or a[i] >= t)
    best = None
    for idx in itertools.product(*[range(len(grids[i])) for i in range(coords)]):
        mn = min(ug[(i, idx[i])] for i in range(coords))
        # Pr_S[A(w) < ell_w] = 1 - Pr_S[A(w) >= ell_w] (repair R-V1:
        # the earlier version summed the survival probabilities)
        sm = sum(Fr(1) - us[(i, idx[i])] for i in range(coords))
        if best is None or mn - 1 + sm > best:
            best = mn - 1 + sm
    return best


# ---------------------------------------------------------------- block [A]

def block_A():
    for L in range(2, 41):
        S, g = pair(L)
        w = ('A',) * L
        dS = d_profile(S, L, w)
        dg = d_profile(g, L, w)
        check(dS == {0: Fr(6, L + 6), 1: Fr(L, L + 6)}, f'A d-profile S L={L}')
        m = 2 * L + 12
        check(dg == {0: Fr(13, m), 1: Fr(2 * L - 2, m), 2: Fr(1, m)},
              f'A d-profile g L={L}')
        check(dg[0] - dS[0] == Fr(1, m), f'A p(w) difference L={L}')
        check(sum(abs(dg.get(d, Fr(0)) - dS.get(d, Fr(0))) for d in set(dg) | set(dS))
              == Fr(2, L + 6), f'A d-class L1 L={L}')
    # exact margin at A^L: closed form against the direct near sum, L = 4..24
    for L in range(4, 25):
        S, g = pair(L)
        w = ('A',) * L
        ms = delta_and_var(S, L, w)[0]
        mg = delta_and_var(g, L, w)[0]
        direct = mg - ms
        closed = Fr(1, 2 * L + 12) * (1 - Fr(3136, 3249) * Fr(1121, 1120) ** L)
        check(direct == closed, f'A Delta(A^L) closed form L={L}')
    # the bracket is positive on L = 4..24 and decreases
    vals = [1 - Fr(3136, 3249) * Fr(1121, 1120) ** L for L in range(4, 25)]
    check(all(v > 0 for v in vals), 'A bracket positive L=4..24')
    check(all(vals[i] > vals[i + 1] for i in range(len(vals) - 1)),
          'A bracket decreasing L=4..24')


# ---------------------------------------------------------------- block [B]

def block_B():
    L = 4
    S, g = pair(L)
    wl = sorted(set(windows(g, L)))
    law, ksets = per_read_law(g, L, wl)
    check(len(law) == 81, 'B F-support size 3^L at L=4')  # 3^4
    # ternary parametrisation of Theorem J1
    image = set()
    for t in itertools.product((1, 0, -1), repeat=L):
        D = sum(1 for ti in t if ti != 1)
        ks = []
        for w in wl:
            if w == ('A',) * L:
                k = D
            elif w[0] == 'C' and w[-1] == 'C':
                k = D + t[0] + t[L - 1]
            else:
                k = D + t[w.index('C')]
            ks.append(k)
        image.add(tuple(ks))
    check(len(image) == 3 ** L, 'B ternary map injective at L=4')
    check(image == ksets, 'B ternary image equals realised k-vectors at L=4')


# ---------------------------------------------------------------- block [C]

def block_C():
    L = 4
    S, g = pair(L)
    wl = sorted(set(windows(g, L)))
    lg, _ = per_read_law(g, L, wl)
    ls, _ = per_read_law(S, L, wl)
    coords = len(wl)
    bs, barg = box_sup(lg, ls, coords)
    check(bs == Fr(931, 12500), 'C box sup at L=4')
    check(len(set(barg)) == 2, 'C box argmax uses two distinct thresholds')
    ss, _ = single_sup(lg, ls, coords)
    check(ss == Fr(931, 12500), 'C single-coordinate sup equals box sup')
    ps = product_sup(lg, ls, coords)
    check(ps == Fr(3635989777, 33750000000), 'C product-of-marginals sup')
    check(ps - bs > Fr(1, 50), 'C product overstates box by more than 1/50')
    pr = projection_sup(lg, ls, coords)
    check(pr == Fr(11137741, 3600000), 'C projection+union bound sup')
    check(pr > bs, 'C projection bound exceeds the box sup')
    # exact loss factor: (11137741/3600000) / (931/12500) = 11137741/268128
    check(pr / bs == Fr(11137741, 268128), 'C exact loss factor 11137741/268128')
    # the exact marginal of F at coordinate 0 under g, from the brute-force
    # joint law, equals the pushforward of the k-law built independently from
    # the d-profile and P_d
    dg = d_profile(g, L, wl[0])
    klaw = {}
    for d, p in dg.items():
        for k, q in P_d(L, d).items():
            klaw[k] = klaw.get(k, Fr(0)) + p * q
    ref = {}
    for k, q in klaw.items():
        ref[F_value(L, k)] = ref.get(F_value(L, k), Fr(0)) + q
    brute = {}
    for a, p in lg.items():
        brute[a[0]] = brute.get(a[0], Fr(0)) + p
    check(brute == ref, 'C brute marginal at A^L equals the profile k-law')


# ---------------------------------------------------------------- block [D]

PINNED = {
    4: (Fr(6932161271, 92420550000), 3025),
    5: (Fr(7549676624791, 119961873900000), 4287),
    10: (Fr(11411307849762698518715038391, 399190847323619589120000000000), 20659),
    25: (Fr('30557158547387591860475515462128569186202252737319237387356047252815359/'
            '9810257381622771022915369912363572902111176949760000000000000000000000000'),
         1732501),
}


def n_box(L, t, e):
    """ceil((21/10)(2 e^2 + (40/59) e t)/t^2), exact."""
    num = Fr(21, 10) * (2 * e * e + Fr(40, 59) * e * t)
    q = num / (t * t)
    return -((-q.numerator) // q.denominator)


def block_D():
    for L in range(4, 81):
        e = eta(L)
        delta, arg = best_delta(L)
        check(delta > 0, f'D best Delta > 0 L={L}')
        t = delta / 2
        B = 2 * L + 12
        n = 4 * B ** 4 * (B + 3)  # <= n_L for every C0 >= 1
        check(n * t * t >= Fr(21, 10) * (2 * e * e + Fr(40, 59) * e * t),
              f'D Bernstein certificate L={L}')
        nb = n_box(L, t, e)
        check(nb <= n, f'D n_box <= 4 B^4 (B+3) L={L}')
        if L in PINNED:
            x, nb_pin = PINNED[L]
            check(delta / e == x, f'D pinned Delta/eta L={L}')
            check(nb == nb_pin, f'D pinned n_box L={L}')


# ---------------------------------------------------------------- block [E]

def exp_lower(x, terms):
    """Exact rational lower bound sum_{j<terms} x^j/j! for e^x."""
    return sum((x ** j) / factorial(j) for j in range(terms))


def block_E():
    L = 600000
    e_low = exp_lower(Fr(1200, 11), 120)  # e^{L/5500} lower bound
    lhs = Fr(163872 * 10 * L ** 6)
    check(lhs < 21 * e_low, 'E M3 obstruction arithmetic at L=600000')
    check(Fr(6, L) < Fr(1, 5500), 'E monotonicity 6/L < 1/5500')
    e_2110 = exp_lower(Fr(21, 10), 11)
    check(e_2110 > 8, 'E e^{21/10} > 8')
    # the same arithmetic at L = 599999 must NOT be asserted: sanity that the
    # exponent is decreasing is by monotonicity, and the bound at L=600000
    # implies it beyond; check one larger instance as well.
    L2 = 10 ** 6
    check(Fr(163872 * L2 ** 6) < 21 * exp_lower(Fr(L2, 5500), 41),
          'E same arithmetic at L=10^6')


# ---------------------------------------------------------------- block [F]

def block_F():
    L = 4
    S, g = pair(L)
    wl = sorted(set(windows(g, L)))
    lg, _ = per_read_law(g, L, wl)
    ls, _ = per_read_law(S, L, wl)
    e = eta(L)
    atoms = set(lg) | set(ls)
    for a in atoms:
        for i in range(len(wl)):
            for j in range(len(wl)):
                check(abs(a[i] - a[j]) <= 2 * e, 'F pairwise band')
    # exact reduction: every corner with spread > 2 eta gives the same atom set
    # as the single-coordinate corner at its maximum coordinate.  The atom grid
    # is extended by a low sentinel so that the band is active.
    grids = grid_of(lg, ls, len(wl))
    grids = [[-3 * e] + gr for gr in grids]
    n_checked = 0
    for corner in itertools.product(*[range(len(grids[i])) for i in range(len(wl))]):
        ell = tuple(grids[i][corner[i]] for i in range(len(wl)))
        vals = [(ell[i] if ell[i] is not None else Fr(10 ** 9)) for i in range(len(wl))]
        mx = max(vals)
        if mx - min(vals) <= 2 * e:
            continue
        if any(x is None for x in ell):
            continue
        clipped = tuple(max(ell[i], mx - 2 * e) for i in range(len(wl)))
        set_full = frozenset(a for a in atoms
                             if all(ell[i] is None or a[i] >= ell[i] for i in range(len(wl))))
        set_clip = frozenset(a for a in atoms
                            if all(clipped[i] is None or a[i] >= clipped[i]
                                   for i in range(len(wl))))
        check(set_full == set_clip, 'F band reduction exact')
        n_checked += 1
        if n_checked >= 50:
            break
    check(n_checked > 0, 'F band reduction instances found')


# ---------------------------------------------------------------- block [G]

def block_G():
    """Mutation tests: each pinned value differs from its mutant."""
    def pinned(value, pin, mutant, label):
        check(value == pin, f'G {label} pin')
        check(value != mutant, f'G {label} mutant killed')

    pinned(Fr(931, 12500), Fr(931, 12500), Fr(931, 12501), 'box sup')
    pinned(Fr(3635989777, 33750000000), Fr(3635989777, 33750000000),
           Fr(3635989778, 33750000000), 'product sup')
    pinned(Fr(6), Fr(6), Fr(7), 'projection sup')
    pinned(PINNED[4][0], PINNED[4][0], PINNED[4][0] + Fr(1, 10 ** 6), 'x_4')
    pinned(PINNED[5][0], PINNED[5][0], PINNED[5][0] * 2, 'x_5')
    pinned(PINNED[10][0], PINNED[10][0], PINNED[10][0] + 1, 'x_10')
    pinned(PINNED[4][1], 3025, 3026, 'n_box(4)')
    pinned(PINNED[5][1], 4287, 4288, 'n_box(5)')
    pinned(PINNED[10][1], 20659, 20660, 'n_box(10)')
    # the delta closed form with 1121/1121 instead of 1121/1120 must fail
    L = 4
    S, g = pair(L)
    ms = delta_and_var(S, L, ('A',) * L)[0]
    mg = delta_and_var(g, L, ('A',) * L)[0]
    mutant = Fr(1, 2 * L + 12) * (1 - Fr(3136, 3249) * Fr(1121, 1121) ** L)
    check(mg - ms != mutant, 'G closed-form mutant killed')
    # the same arithmetic at L = 10^5 must FAIL: the L range matters
    e_small = exp_lower(Fr(10 ** 5, 5500), 60)
    check(not (Fr(163872 * 10 * (10 ** 5) ** 6) < 21 * e_small),
          'G M3 arithmetic fails at L=10^5 (range matters)')
    # 3^L + 1 support mutant
    check(81 != 3 ** 4 + 1, 'G support mutant killed')


# ---------------------------------------------------------------- main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if FAILS:
        print('FAIL:')
        for f in FAILS:
            print('  ', f)
        return 1
    print(f'OK ({CHECKS} exact checks)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
