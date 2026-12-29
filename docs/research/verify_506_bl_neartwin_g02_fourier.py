#!/usr/bin/env python3
"""Verify the 506 g0=2 two-block Fourier/eigenbasis lower-bound note.

Usage:
  python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py
  python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py --mutate

Stdlib only, deterministic. Checks:
  - constants / family identities;
  - Walsh/Fourier eigenvalue identity for the symmetric channel K;
  - endpoint Fourier coefficient G({0,L-1}) = 16*(L-1) (exact algebraic identity);
  - single-mode TV/D_B lower bound from the endpoint Fourier mode;
  - full 4^L noisy D_B and ratio table for small cases (cross-check vs g02-chicontract/ratio-scan);
  - A/C-subcube BSC factorization identity (q = (29/30)^L * BSC_{1/58}^{⊗L} p on {A,C}^L);
  - quantitative: Fourier single-mode lower bound is below full D_B (sanity) and
    has the same L^2/B^4 scaling (ratio-to-clean goes to 0 as B grows for fixed L).

Mutation (--mutate): perturbs the endpoint coefficient formula and is caught.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import math

EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3  # 14/15
KAPPA = Fraction(3616, 1143000000000)  # ~3.163e-9
KAPPA4 = KAPPA / 4

# Symmetric 4-ary channel K: 57/60 identity, 1/60 otherwise
K_DIAG = Fraction(57, 60)
K_OFF = Fraction(1, 60)
BSC_P = Fraction(1, 58)  # induced BSC on {A,C} conditioned on staying in {A,C}
AC_STAY = Fraction(29, 30)  # prob of staying in {A,C} per coordinate
MU_BSC = 1 - 2 * BSC_P  # 28/29


def check_constants() -> None:
    assert LAMBDA == Fraction(14, 15)
    assert K_DIAG == Fraction(57, 60)
    assert K_OFF == Fraction(1, 60)
    assert BSC_P == Fraction(1, 58)
    assert AC_STAY == Fraction(29, 30)
    assert MU_BSC == Fraction(28, 29)
    # eigenvalue consistency: AC_STAY * MU_BSC == LAMBDA
    assert AC_STAY * MU_BSC == LAMBDA
    # kappa/4
    assert float(KAPPA4) < 8e-10
    print('constants OK')


def G_S(L: int, mask: int) -> int:
    """Integer Fourier coefficient G(S): m_S(D) = G(S)/prod."""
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


def check_endpoint_formula() -> None:
    # G({0,L-1}) = 16*(L-1)
    for L in range(3, 25):
        mask = 1 | (1 << (L - 1))
        g = G_S(L, mask)
        assert g == 16 * (L - 1), (L, g)
        # weight-1 singleton gives -16
        g1 = G_S(L, 1)
        assert g1 == -16, (L, g1)
    print('endpoint formula G({0,L-1})=16*(L-1) OK (L=3..24)')


def k_channel(x: str, y: str) -> Fraction:
    if x == y:
        return K_DIAG
    return K_OFF


ALPH = 'ACGT'


def check_eigenvalue_identity() -> None:
    # chi_1(x) = 1_{A}-1_{C} is an eigenvector of K with eigenvalue lambda
    chi = {'A': Fraction(1), 'C': Fraction(-1), 'G': Fraction(0), 'T': Fraction(0)}
    for y in ALPH:
        val = sum(k_channel(x, y) * chi[x] for x in ALPH)
        assert val == LAMBDA * chi[y], (y, val)
    # v_AC = 1_{A,C}-1_{G,T} also eigenvalue lambda
    v = {'A': 1, 'C': 1, 'G': -1, 'T': -1}
    for y in ALPH:
        val = sum(k_channel(x, y) * Fraction(v[x]) for x in ALPH)
        assert val == LAMBDA * Fraction(v[y]), (y, val)
    # constant is eigenvalue 1
    for y in ALPH:
        assert sum(k_channel(x, y) for x in ALPH) == 1
    print('eigenvalue identities OK')


def window_dist_S(L: int, B: int) -> dict[str, Fraction]:
    # p_S over Sigma^L for S=A^p C^q (cyclic windows, uniform start)
    p = B // 2 + 1
    q = B // 2 - 3
    h = B - 2
    d: dict[str, Fraction] = {}
    def add(w: str, v: Fraction) -> None:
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
    def add(w: str, v: Fraction) -> None:
        d[w] = d.get(w, Fraction(0)) + v
    add('A' * L, Fraction(pp - L + 1, hp))
    add('C' * L, Fraction(qp - L + 1, hp))
    for r in range(1, L):
        add('A' * r + 'C' * (L - r), Fraction(1, hp))
        add('C' * r + 'A' * (L - r), Fraction(1, hp))
    return d

def noisy_dist(p: dict[str, Fraction], L: int) -> dict[str, Fraction]:
    # K^{⊗L} p by full enumeration (only feasible for small L)
    out: dict[str, Fraction] = {}
    # enumerate all y in Sigma^L
    def enum_y(prefix: str, prob_prefix: Fraction, depth: int) -> None:
        if depth == L:
            # push mass from all w
            pass
        return
    # better: for each support window w, push its mass to all y
    # but 4^L y's total - fine for L<=8
    for y_idx in range(4**L):
        y = ''
        t = y_idx
        for _ in range(L):
            y = ALPH[t % 4] + y
            t //= 4
        # compute q(y) = sum_w p(w) prod_i K(w_i,y_i)
        qy = Fraction(0)
        for w, pw in p.items():
            pr = Fraction(1)
            for i in range(L):
                pr *= k_channel(w[i], y[i])
            qy += pw * pr
        if qy != 0:
            out[y] = qy
    return out


def d_bhatt(p: dict[str, Fraction], q: dict[str, Fraction]) -> float:
    keys = set(p) | set(q)
    bc = 0.0
    for k in keys:
        bc += math.sqrt(float(p.get(k, Fraction(0))) * float(q.get(k, Fraction(0))))
    return -math.log(bc)


def chi_S(y: str, mask: int) -> int:
    # product_{i in S} (1_{A}-1_{C})(y_i)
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


def moment(p: dict[str, Fraction], mask: int) -> Fraction:
    s = Fraction(0)
    for w, pw in p.items():
        c = chi_S(w, mask)
        if c:
            s += pw * c
    return s


def check_fourier_lower_bound() -> None:
    # For each small case, check:
    # 1) m_S(q_S-q_g) == lambda^{|S|} * m_S(p_S-p_g) for endpoint mode
    # 2) TV lower bound from endpoint mode <= actual TV
    # 3) D_B lower bound from endpoint TV <= actual D_B
    # 4) endpoint moment equals 16*(L-1)/prod
    cases = [(3, 16), (3, 24), (4, 20), (4, 24), (5, 20), (6, 24)]
    print('\nFourier lower-bound check:')
    print('L  B   D_Bclean  D_Bnoisy  TVnoisy  TVlb_fourier  DBlb_fourier  ratio_full  ratio_fourier_lb')
    for L, B in cases:
        pS = window_dist_S(L, B)
        pg = window_dist_g(L, B)
        qS = noisy_dist(pS, L)
        qg = noisy_dist(pg, L)
        Db_clean = d_bhatt(pS, pg)
        Db_noisy = d_bhatt(qS, qg)
        # actual TV
        keys = set(qS) | set(qg)
        tv_noisy = 0.5 * sum(abs(float(qS.get(k, Fraction(0)) - qg.get(k, Fraction(0)))) for k in keys)

        # endpoint mode
        mask = 1 | (1 << (L - 1))
        k = 2
        m_clean = moment(pS, mask) - moment(pg, mask)
        m_noisy = moment(qS, mask) - moment(qg, mask)
        # identity m_noisy == lambda^k * m_clean
        expected = (LAMBDA ** k) * m_clean
        assert abs(float(m_noisy - expected)) < 1e-12, (L, B, float(m_noisy), float(expected))

        # endpoint G formula
        prod = (B - 2) * (B - 6)
        gS = G_S(L, mask)
        assert gS == 16 * (L - 1)
        assert m_clean == Fraction(gS, prod), (L, B, m_clean, Fraction(gS, prod))

        tv_lb = 0.5 * float(LAMBDA ** k) * abs(gS) / prod
        Db_lb = 0.5 * tv_lb * tv_lb
        # also a tighter TV-based bound: D_B >= 2*TV^2? No, D_B >= 2*TV^2 is false in general; 
        # correct is D_B >= (1/2)*||p-q||_1^2? Wait: Pinsker gives D_KL >= (1/2)||p-q||_1^2 = 2*TV^2.
        # And D_B = -ln BC. Also H^2 = 2(1-BC) >= (1/2)||p-q||_1^2? Le Cam: H^2 >= TV^2 and TV^2 >= H^2(1-H^2/2).
        # Also D_B >= H^2/2 (since -ln(1-x) >= x) and H^2 >= TV^2 gives D_B >= TV^2/2. Yes.
        # So D_B >= TV^2/2. And TV >= tv_lb. So D_B >= tv_lb^2/2.
        assert tv_noisy + 1e-12 >= tv_lb, (L, B, tv_noisy, tv_lb)
        assert Db_noisy + 1e-12 >= Db_lb, (L, B, Db_noisy, Db_lb)

        ratio_full = Db_noisy / Db_clean
        ratio_lb = Db_lb / Db_clean
        print(f'{L:<2} {B:<3} {Db_clean:.4e}  {Db_noisy:.4e}  {tv_noisy:.4e}  {tv_lb:.4e}     {Db_lb:.4e}     {ratio_full:.4f}      {ratio_lb:.4e}')
    print('Fourier lower-bound checks OK')


def check_ac_subcube_factorization() -> None:
    # q(y) = (29/30)^L * (BSC_{1/58}^{⊗L} p)(y) for y in {A,C}^L
    # check for L=3,4
    for L, B in [(3, 16), (4, 20)]:
        pS = window_dist_S(L, B)
        qS = noisy_dist(pS, L)
        # compute BSC pushforward on {A,C}^L
        bsc = Fraction(1, 58)
        stay = Fraction(1) - bsc  # 57/58
        for y_idx in range(2**L):
            y = ''
            t = y_idx
            for _ in range(L):
                y = ('A' if (t % 2 == 0) else 'C') + y
                t //= 2
            # BSC_{1/58}^{⊗L} pS (pS supported on {A,C}^L)
            bq = Fraction(0)
            for w, pw in pS.items():
                pr = Fraction(1)
                for i in range(L):
                    if w[i] == y[i]:
                        pr *= stay
                    else:
                        # w in {A,C}, y in {A,C}, different
                        if w[i] in ('A','C') and y[i] in ('A','C'):
                            pr *= bsc
                        else:
                            pr *= Fraction(0)
                bq += pw * pr
            expected = (AC_STAY ** L) * bq
            actual = qS.get(y, Fraction(0))
            assert actual == expected, (L, B, y, actual, expected)
    print('A/C-subcube BSC factorization OK (L=3,4)')


def check_scaling_note() -> None:
    # For fixed L, the Fourier single-mode D_B lower bound scales as 1/B^4
    # while clean D_B scales as 1/B^3, so the ratio lower bound goes to 0 as B grows.
    # (Not monotone at very small B; asymptotic 1/B decay.)
    L = 5
    ratios = []
    for B in [20, 40, 80, 160, 320, 640]:
        prod = (B - 2) * (B - 6)
        gS = 16 * (L - 1)
        tv_lb = 0.5 * float(LAMBDA ** 2) * abs(gS) / prod
        Db_lb = 0.5 * tv_lb * tv_lb
        pS = window_dist_S(L, B)
        pg = window_dist_g(L, B)
        Db_clean = d_bhatt(pS, pg)
        ratios.append(Db_lb / Db_clean)
    # asymptotic decay: large-B ratio is much smaller than medium-B peak
    assert max(ratios[2:]) < max(ratios[:2])
    assert ratios[-1] < 0.05
    assert ratios[-1] < ratios[-2] < ratios[-3]
    print('scaling sanity (ratio decays as B grows for fixed L, asymptotic 1/B) OK:', [f'{r:.4e}' for r in ratios])


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutate', action='store_true')
    args = parser.parse_args()

    check_constants()
    check_eigenvalue_identity()
    check_endpoint_formula()
    check_ac_subcube_factorization()
    check_fourier_lower_bound()
    check_scaling_note()

    if args.mutate:
        # Mutate the endpoint formula: claim G({0,L-1}) = 16*L (off by 16)
        ok = True
        for L in range(3, 25):
            mask = 1 | (1 << (L - 1))
            g = G_S(L, mask)
            if g != 16 * L:  # correct formula is 16*(L-1), so this should fail
                ok = False
                break
        if ok:
            print('MUTATION MISSED')
            raise SystemExit(1)
        print('MUTATION FAIL (endpoint formula perturbation caught)')
        raise SystemExit(1)

    print('\nOK')


if __name__ == '__main__':
    main()
