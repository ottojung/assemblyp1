#!/usr/bin/env python3
"""Verify the 506 g0=2 two-block "second Fourier/eigenbasis" research note.

Usage:
  python3 -I docs/research/verify_506_bl_neartwin_g02_fourier2.py
  python3 -I docs/research/verify_506_bl_neartwin_g02_fourier2.py --mutate

Stdlib only, deterministic. Checks:
  - constants / family identities;
  - pair-mode Fourier coefficient G({i,j}) = 16*(j-i) (exact algebraic identity);
  - even-weight extremal coefficients G_max(weight 2m) = 16*(L-m);
  - eigenvalue dominance: the endpoint pair mode (weight 2, separation L-1)
    dominates every other individual Fourier mode once the channel eigenvalue
    lambda^{|S|} is included;
  - subset/weight aggregation cannot beat the endpoint mode: any average of
    pair modes has coefficient 16 * (average separation) <= 16*(L-1);
  - numerical comparison on small cases: endpoint-mode lower bound vs a
    weighted aggregate lower bound;
  - same L^2/B^4 scaling obstruction (ratio-to-clean decays as B grows).
Mutation (--mutate): perturbs the pair coefficient formula and is caught.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import math

EPS = Fraction(1, 20)
LAMBDA = Fraction(14, 15)
KAPPA = Fraction(3616, 1143000000000)
KAPPA4 = KAPPA / 4

K_DIAG = Fraction(57, 60)
K_OFF = Fraction(1, 60)
AC_STAY = Fraction(29, 30)
BSC_P = Fraction(1, 58)
MU_BSC = Fraction(28, 29)

ALPH = 'ACGT'


def check_constants() -> None:
    assert LAMBDA == Fraction(14, 15)
    assert K_DIAG == Fraction(57, 60)
    assert K_OFF == Fraction(1, 60)
    assert AC_STAY == Fraction(29, 30)
    assert BSC_P == Fraction(1, 58)
    assert MU_BSC == Fraction(28, 29)
    assert AC_STAY * MU_BSC == LAMBDA
    print('constants OK')


def G_S(L: int, mask: int) -> int:
    k = bin(mask).count('1')
    val = (4 * L - 12) + (4 * L + 4) * ((-1) ** k)
    s = 0
    for r in range(1, L):
        v1 = 1
        v2 = 1
        for i in range(L):
            if mask & (1 << i):
                v1 *= (1 if i < r else -1)
                v2 *= (-1 if i < r else 1)
        s += v1 + v2
    val += -4 * s
    return val


def check_pair_formula() -> None:
    for L in range(3, 16):
        for i in range(L):
            for j in range(i + 1, L):
                mask = (1 << i) | (1 << j)
                g = G_S(L, mask)
                assert g == 16 * (j - i), (L, i, j, g, 16 * (j - i))
    print('pair-mode formula G({i,j}) = 16*(j-i) OK (L=3..15)')


def check_even_weight_extrema() -> None:
    for L in [8, 10, 12, 16]:
        for m in range(1, L // 2 + 1):
            k = 2 * m
            ms = [mm for mm in range(1 << L) if bin(mm).count('1') == k]
            mx = max(abs(G_S(L, mm)) for mm in ms)
            formula = 16 * (L - m)
            assert mx == formula, (L, k, mx, formula)
    # odd weights stay O(1) (max 16) for L large enough
    for L in [10, 12]:
        for k in range(1, L + 1, 2):
            ms = [mm for mm in range(1 << L) if bin(mm).count('1') == k]
            mx = max(abs(G_S(L, mm)) for mm in ms)
            assert mx == 16, (L, k, mx)
    print('even-weight extrema G_max(weight 2m)=16*(L-m) and odd-weight max=16 OK')


def check_eigenvalue_dominance() -> None:
    # endpoint mode: weight 2, separation L-1 -> lambda^2 * 16*(L-1)
    # any even weight 2m mode: lambda^(2m) * 16*(L-m)
    # dominance: lambda^(2m-2) * (L-m)/(L-1) <= 1 for m>=2, L>=3
    for L in [3, 5, 10, 100, 1000]:
        for m in range(2, L // 2 + 1):
            ratio = (float(LAMBDA) ** (2 * m - 2)) * (L - m) / (L - 1)
            assert ratio < 1.0, (L, m, ratio)
    # odd weights: 16*lambda^k <= 16*lambda^2*(L-1) for L>=3,k odd (trivially for L>=3)
    for L in [3, 5, 10]:
        assert float(LAMBDA) ** 1 * 16 <= float(LAMBDA) ** 2 * 16 * (L - 1)
    print('eigenvalue dominance: endpoint pair mode dominates all other individual modes OK')


def check_aggregation_bound() -> None:
    # For any subset T of pair modes, the coefficient of the averaged test
    # function f_T = (1/|T|) sum_{(i,j) in T} chi_{ij} is
    #   16 * (average separation over T) / prod * lambda^2
    # and average separation <= L-1 (max separation). Hence no pair-mode
    # aggregate beats the endpoint mode.
    for L in [6, 8, 10, 12]:
        pairs = [(i, j) for i in range(L) for j in range(i + 1, L)]
        # random subsets
        import random
        rng = random.Random(12345)
        for _ in range(20):
            size = rng.randint(1, len(pairs))
            T = rng.sample(pairs, size)
            avg_sep = sum(j - i for i, j in T) / len(T)
            assert avg_sep <= L - 1 + 1e-12, (L, avg_sep)
        # weighted by separation^p also has average separation <= L-1 in the
        # sense that the ratio sum (L-d? no) sum d^{p+1}/sum d^p <= L-1
        for p in [0, 1, 2, 5]:
            num = sum((j - i) ** (p + 1) for i, j in pairs)
            den = sum((j - i) ** p for i, j in pairs)
            ratio = num / den
            assert ratio <= L - 1 + 1e-9, (L, p, ratio)
    print('aggregation bound: no pair-mode aggregate beats endpoint separation L-1 OK')


# --- small-L numerical comparison (reuse first verifier helpers) ---

def window_dist_S(L: int, B: int) -> dict[str, Fraction]:
    p = B // 2 + 1
    q = B // 2 - 3
    h = B - 2
    d: dict[str, Fraction] = {}
    def add(w, v):
        d[w] = d.get(w, Fraction(0)) + v
    add('A' * L, Fraction(p - L + 1, h))
    add('C' * L, Fraction(q - L + 1, h))
    for r in range(1, L):
        add('A' * r + 'C' * (L - r), Fraction(1, h))
        add('C' * r + 'A' * (L - r), Fraction(1, h))
    return d


def window_dist_g(L: int, B: int) -> dict[str, Fraction]:
    pp = B // 2 - 1
    qp = B // 2 - 5
    hp = B - 6
    d: dict[str, Fraction] = {}
    def add(w, v):
        d[w] = d.get(w, Fraction(0)) + v
    add('A' * L, Fraction(pp - L + 1, hp))
    add('C' * L, Fraction(qp - L + 1, hp))
    for r in range(1, L):
        add('A' * r + 'C' * (L - r), Fraction(1, hp))
        add('C' * r + 'A' * (L - r), Fraction(1, hp))
    return d


def k_channel(x, y):
    if x == y:
        return K_DIAG
    return K_OFF


def noisy_dist(p, L):
    out = {}
    for y_idx in range(4 ** L):
        y = ''
        t = y_idx
        for _ in range(L):
            y = ALPH[t % 4] + y
            t //= 4
        qy = Fraction(0)
        for w, pw in p.items():
            pr = Fraction(1)
            for i in range(L):
                pr *= k_channel(w[i], y[i])
            qy += pw * pr
        if qy != 0:
            out[y] = qy
    return out


def moment(p, mask):
    s = Fraction(0)
    for w, pw in p.items():
        c = 1
        for i in range(len(w)):
            if mask & (1 << i):
                if w[i] == 'A':
                    c *= 1
                elif w[i] == 'C':
                    c *= -1
                else:
                    c = 0
                    break
        if c != 0:
            s += pw * c
    return s


def chi_mask(y, mask):
    v = 1
    for i in range(len(y)):
        if mask & (1 << i):
            if y[i] == 'A':
                v *= 1
            elif y[i] == 'C':
                v *= -1
            else:
                return 0
    return v


def check_numerical_comparison() -> None:
    cases = [(3, 24), (4, 20), (5, 24), (6, 24)]
    print('\nNumerical comparison (endpoint mode vs weighted pair aggregate):')
    print('L  B   ep_Lf_noisy   agg_Lf_noisy   ep_lb_TV   agg_lb_TV')
    for L, B in cases:
        pS = window_dist_S(L, B)
        pg = window_dist_g(L, B)
        qS = noisy_dist(pS, L)
        qg = noisy_dist(pg, L)
        prod = (B - 2) * (B - 6)

        # endpoint mode functional (noisy)
        mask_ep = 1 | (1 << (L - 1))
        m_ep = moment(qS, mask_ep) - moment(qg, mask_ep)
        ep_Lf = float(m_ep)

        # weighted aggregate over all pair modes with weight (j-i):
        # L(f) = sum_{i<j} (j-i)/C * chi_{ij}(Delta)
        #      = (lambda^2 / C) * sum_{i<j} (j-i)*16*(j-i)/prod
        pairs = [(i, j) for i in range(L) for j in range(i + 1, L)]
        Cw = sum(j - i for i, j in pairs)
        Qw = sum((j - i) ** 2 for i, j in pairs)
        # noisy eigenvalue lambda^2
        agg_Lf = (float(LAMBDA) ** 2) * 16.0 * Qw / (Cw * prod)
        # (sign check: endpoint should be larger)
        assert abs(ep_Lf) >= agg_Lf - 1e-12, (L, B, abs(ep_Lf), agg_Lf)

        ep_lb_TV = abs(ep_Lf) / 2.0
        agg_lb_TV = agg_Lf / 2.0
        print(f'{L:<2} {B:<3} {abs(ep_Lf):.4e}     {agg_Lf:.4e}      {ep_lb_TV:.4e}   {agg_lb_TV:.4e}')
    print('endpoint mode dominates weighted pair aggregate OK')


def check_scaling_note() -> None:
    L = 5
    ratios = []
    for B in [20, 40, 80, 160, 320, 640]:
        prod = (B - 2) * (B - 6)
        gS = 16 * (L - 1)
        tv_lb = 0.5 * float(LAMBDA ** 2) * abs(gS) / prod
        Db_lb = 0.5 * tv_lb * tv_lb
        pS = window_dist_S(L, B)
        pg = window_dist_g(L, B)
        Db_clean = None
        # reuse d_bhatt from first verifier? implement quickly
        qS = noisy_dist(pS, L)
        qg = noisy_dist(pg, L)
        # clean Db not needed; use first verifier's d_bhatt approximation
        keys = set(pS) | set(pg)
        bc = 0.0
        for k in keys:
            import math
            bc += math.sqrt(float(pS.get(k, Fraction(0))) * float(pg.get(k, Fraction(0))))
        Db_clean = -math.log(bc)
        ratios.append(Db_lb / Db_clean)
    assert max(ratios[2:]) < max(ratios[:2])
    assert ratios[-1] < 0.05
    assert ratios[-1] < ratios[-2] < ratios[-3]
    print('scaling sanity (ratio decays as B grows for fixed L) OK:', [f'{r:.4e}' for r in ratios])


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutate', action='store_true')
    args = parser.parse_args()

    check_constants()
    check_pair_formula()
    check_even_weight_extrema()
    check_eigenvalue_dominance()
    check_aggregation_bound()
    check_numerical_comparison()
    check_scaling_note()

    if args.mutate:
        # Mutate the pair formula: claim G({i,j}) = 17*(j-i) (wrong constant)
        ok = True
        L = 8
        for i in range(L):
            for j in range(i + 1, L):
                mask = (1 << i) | (1 << j)
                g = G_S(L, mask)
                if g != 17 * (j - i):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            print('MUTATION MISSED')
            raise SystemExit(1)
        print('MUTATION FAIL (pair coefficient perturbation caught)')
        raise SystemExit(1)

    print('\nOK')


if __name__ == '__main__':
    main()
