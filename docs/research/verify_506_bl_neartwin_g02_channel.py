#!/usr/bin/env python3
"""Verify bl-neartwin-g02-channel-506 (channel-aware D_B bounds, g0=2 family).

Checks:
- g0=2 two-block family structural identities.
- clean D formula coefficients and TV.
- A-count noisy projection: exact D_B(q_S^{(A)}, q_g^{(A)}) for small/medium L
  (binomial-mixture DP) and TV lower bound.
- full 4^L noisy D_B(q_S,q_g) for very small L (exact enumeration).
- channel-aware lower bound: D_B(q_S,q_g) >= D_B(A-count projection).
- crossing / gap arithmetic for B=2^63,2^64,2^20000.
- structural obstruction report: clean D_B asymptotic 4L/B^3 stays factor 4/kappa
  above near-twin threshold for whole family; A-count projection falls below above
  crossing; full-channel small-L evidence.

Stdlib only, deterministic. --mutate flips one kappa digit and expects failure.
"""
from __future__ import annotations

import argparse
import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 200

EPS = Fraction = None  # avoid unused
from fractions import Fraction as Frac

# Constants (scope lock)
EPSILON = Frac(1, 20)
LAMBDA = Frac(14, 15)  # 1 - 4*epsilon/3? Wait: K_ii = 57/60, (1-lambda)/4 = 1/60 => lambda = 14/15. Yes.
# channel: P(same)=57/60, P(other)=1/60
P_SAME = Frac(57, 60)
P_OTHER = Frac(1, 60)  # to a specific other base
# For A-count on A-input: P(A)=57/60; on C-input: P(A)=1/60
P_A_GIVEN_A = Frac(57, 60)
P_A_GIVEN_C = Frac(1, 60)

C_CONST = 3 * 10**14
V5 = Frac(45472, 855)
C_B = (Decimal(2).ln() / (Decimal(684) * Decimal(45472) / Decimal(855)))
# use exact-ish rational-ish via Decimal
KAPPA = Decimal('18.08') / (Decimal(C_CONST) * C_B)
G0 = Decimal('0.0111') * Decimal(C_CONST)
Q_LC = Decimal('0.00042') * Decimal(C_CONST)
Q_B = Decimal('21000000')


def log2(x: Decimal) -> Decimal:
    return x.ln() / Decimal(2).ln()


def check_constants():
    # kappa ~ 3.163e-9
    assert Decimal('3.162e-9') < KAPPA < Decimal('3.164e-9')
    assert abs(G0 - Decimal('3.33e12')) < Decimal('1e9')
    # lambda consistency
    assert LAMBDA == Frac(14, 15)
    assert P_SAME == LAMBDA + (1 - LAMBDA) / 4
    assert P_OTHER == (1 - LAMBDA) / 4
    assert P_SAME + 3 * P_OTHER == 1


def family_params(L: int, B: int):
    assert B % 2 == 0
    h = B - 2
    hp = B - 6
    p = B // 2 + 1
    q = B // 2 - 3
    pp = B // 2 - 1
    qp = B // 2 - 5
    g0 = math.gcd(h, hp)
    lcm = h * hp // g0
    prod = h * hp
    return dict(L=L, B=B, h=h, hp=hp, p=p, q=q, pp=pp, qp=qp, g0=g0, lcm=lcm, prod=prod)


def check_family_structure(L: int, B: int):
    d = family_params(L, B)
    h, hp, p, q, pp, qp = d['h'], d['hp'], d['p'], d['q'], d['pp'], d['qp']
    assert p + q == h
    assert pp + qp == hp
    assert d['g0'] == 2
    assert h - hp == 4
    assert p - pp == 2
    assert q - qp == 2
    assert d['prod'] == 2 * d['lcm']
    assert min(p, q, pp, qp) >= L
    # primitivity
    assert math.gcd(p, q) == 1
    assert math.gcd(pp, qp) == 1
    # not rotations
    assert h != hp


def check_D_formula(L: int, B: int):
    d = family_params(L, B)
    prod = d['prod']
    num_A = (4 * L - 12)
    num_C = (4 * L + 4)
    num_M = -4
    # algebraic identities
    p, q, pp, qp, h, hp = d['p'], d['q'], d['pp'], d['qp'], d['h'], d['hp']
    assert ((p - L + 1) * hp - (pp - L + 1) * h) == num_A
    assert ((q - L + 1) * hp - (qp - L + 1) * h) == num_C
    assert (hp - h) == num_M
    # sum to zero
    assert num_A + num_C + 2 * (L - 1) * num_M == 0
    # TV
    tv_num = abs(num_A) + abs(num_C) + 2 * (L - 1) * abs(num_M)
    assert tv_num == 16 * L - 16
    tv = Decimal(tv_num) / Decimal(2 * prod)
    # asymptotic TV ~ 8L/B^2
    return tv, Decimal(num_A), Decimal(num_C), Decimal(num_M), Decimal(prod)


def binom_pmf(n: int, k: int, p: Frac) -> Frac:
    if k < 0 or k > n:
        return Frac(0)
    return Frac(math.comb(n, k), 1) * (p ** k) * ((1 - p) ** (n - k))


def a_count_pmf(L: int, r: int):
    """PMF of N_A over {0,...,L} for window with r A's and L-r C's.
    X = Bin(r, 57/60) + Bin(L-r, 1/60). Returns list of Decimal probs.
    """
    # convolve two binomials
    # P(X = x) = sum_j P(Bin(r,pA)=j) * P(Bin(L-r,pC)=x-j)
    pA = P_A_GIVEN_A
    pC = P_A_GIVEN_C
    # precompute
    pmf_r = [binom_pmf(r, j, pA) for j in range(r + 1)]
    pmf_c = [binom_pmf(L - r, j, pC) for j in range(L - r + 1)]
    out = [Frac(0)] * (L + 1)
    for j, pj in enumerate(pmf_r):
        if pj == 0:
            continue
        for k, pk in enumerate(pmf_c):
            x = j + k
            if x <= L:
                out[x] += pj * pk
    # sanity
    s = sum(out)
    assert s == 1
    return out


def mixture_a_count(L: int, B: int, which: str):
    """Return A-count distribution as list[Frac] for S or g."""
    d = family_params(L, B)
    if which == 'S':
        h, p, q = d['h'], d['p'], d['q']
    else:
        h, p, q = d['hp'], d['pp'], d['qp']
    # weights: A^L -> p-L+1, C^L -> q-L+1, A^r C^{L-r} and C^r A^{L-r} -> 1 each
    w_AL = p - L + 1
    w_CL = q - L + 1
    # compute mixture
    out = [Frac(0)] * (L + 1)
    # A^L means r=L
    mu_L = a_count_pmf(L, L)
    mu_0 = a_count_pmf(L, 0)
    for x in range(L + 1):
        out[x] += Frac(w_AL, h) * mu_L[x]
        out[x] += Frac(w_CL, h) * mu_0[x]
    for r in range(1, L):
        mu_r = a_count_pmf(L, r)
        mu_lr = a_count_pmf(L, L - r)
        for x in range(L + 1):
            out[x] += Frac(1, h) * (mu_r[x] + mu_lr[x])
    s = sum(out)
    assert s == 1
    return out


def to_dec(x) -> Decimal:
    if isinstance(x, Frac):
        return frac_to_dec(x)
    return Decimal(x)


def tv_dist(p, q):
    return sum(abs(to_dec(a) - to_dec(b)) for a, b in zip(p, q)) / Decimal(2)


def D_B_from_dists(p, q):
    # D_B = -ln(BC), BC = sum sqrt(p_i q_i)
    bc = Decimal(0)
    for a, b in zip(p, q):
        if a > 0 and b > 0:
            bc += (to_dec(a) * to_dec(b)).sqrt()
    assert bc > 0
    # clamp for numerical safety
    if bc >= 1:
        return Decimal(0)
    return -bc.ln()


def hellinger2(p, q):
    # H^2 = 1 - BC
    bc = Decimal(0)
    for a, b in zip(p, q):
        if a > 0 and b > 0:
            bc += (Decimal(a) * Decimal(b)).sqrt()
    return Decimal(1) - bc


def check_a_count_projection_small():
    # Small L,B where we can compute exact binomial mixtures exactly as Fractions.
    cases = [
        (4, 24),
        (4, 32),
        (5, 40),
        (6, 48),
    ]
    results = []
    for L, B in cases:
        check_family_structure(L, B)
        tv_clean, *_ = check_D_formula(L, B)
        pS = mixture_a_count(L, B, 'S')
        pG = mixture_a_count(L, B, 'g')
        tv = tv_dist(pS, pG)
        db = D_B_from_dists(pS, pG)
        # clean D_B for the window laws (finite alphabet of 2L windows)
        db_clean = clean_DB_two_block(L, B)
        results.append((L, B, tv, db, db_clean))
        # basic sanity
        assert tv >= 0
        assert db >= 0
        # data processing: D_B(noisy A-count) <= D_B(clean windows)
        assert db <= db_clean + Decimal('1e-30')
        # TV lower bound from A-count event is weaker than actual TV
        # but actual TV should be positive
        assert tv > 0
    return results


def frac_to_dec(x: Frac) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def clean_DB_two_block(L: int, B: int) -> Decimal:
    """Exact D_B(p_S,p_g) for the two-block family (clean window laws)."""
    d = family_params(L, B)
    h, hp, p, q, pp, qp = d['h'], d['hp'], d['p'], d['q'], d['pp'], d['qp']
    # windows: A^L, C^L, 2(L-1) mixed types
    # p_S(A^L)=(p-L+1)/h, p_g(A^L)=(pp-L+1)/hp etc
    def bc_term(cs: Frac, cg: Frac) -> Decimal:
        return (frac_to_dec(cs) * frac_to_dec(cg)).sqrt()
    bc = Decimal(0)
    # A^L
    bc += bc_term(Frac(p - L + 1, h), Frac(pp - L + 1, hp))
    # C^L
    bc += bc_term(Frac(q - L + 1, h), Frac(qp - L + 1, hp))
    # mixed: 2(L-1) windows each with weight 1/h vs 1/hp
    bc += Decimal(2 * (L - 1)) * bc_term(Frac(1, h), Frac(1, hp))
    assert bc > 0
    if bc >= 1:
        return Decimal(0)
    return -bc.ln()


def clean_TV_two_block(L: int, B: int) -> Decimal:
    d = family_params(L, B)
    prod = d['prod']
    return Decimal(16 * L - 16) / Decimal(2 * prod)


def check_clean_asymptotic():
    # D_B(p_S,p_g) * B^3 / L -> 4 for this family
    for B in [10**6, 10**7, 10**8]:
        L = 1000
        db = clean_DB_two_block(L, B)
        ratio = db * Decimal(B**3) / Decimal(L)
        assert Decimal('3.99') < ratio < Decimal('4.01')
        tv = clean_TV_two_block(L, B)
        ratio_tv = tv * Decimal(B**2) / Decimal(L)
        assert Decimal('7.99') < ratio_tv < Decimal('8.01')


def check_full_channel_small_L():
    """Compute full 4^L noisy D_B(q_S,q_g) for very small L by enumeration.

    This is the channel-aware ground truth (feasible only for L<=7).
    """
    results = []
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        d = family_params(L, B)
        h, hp, p, q, pp, qp = d['h'], d['hp'], d['p'], d['q'], d['pp'], d['qp']
        # Build clean window weight vectors over all 4^L windows.
        # Index windows as base-4 numbers over {A,C,G,T} = {0,1,2,3}.
        # Map: A=0, C=1, G=2, T=3
        A, Cc, G, T = 0, 1, 2, 3
        nwin = 4 ** L
        wS = [Frac(0)] * nwin
        wG = [Frac(0)] * nwin

        def idx(seq):
            v = 0
            for s in seq:
                v = v * 4 + s
            return v

        # A^L
        wS[idx([A] * L)] += Frac(p - L + 1, h)
        wG[idx([A] * L)] += Frac(pp - L + 1, hp)
        # C^L
        wS[idx([Cc] * L)] += Frac(q - L + 1, h)
        wG[idx([Cc] * L)] += Frac(qp - L + 1, hp)
        # mixed
        for r in range(1, L):
            w = [A] * r + [Cc] * (L - r)
            wS[idx(w)] += Frac(1, h)
            wG[idx(w)] += Frac(1, hp)
            w2 = [Cc] * r + [A] * (L - r)
            wS[idx(w2)] += Frac(1, h)
            wG[idx(w2)] += Frac(1, hp)

        assert sum(wS) == 1
        assert sum(wG) == 1

        # Apply K^{⊗L}. For small L, compute by dense matrix-vector in float-ish
        # but we can also do exact rational for very small L. L<=5 => 1024.
        # Use exact rational for L<=4, Decimal for L==5.
        if L <= 4:
            # build transition matrix rows on the fly
            # q(y) = sum_x w(x) * prod_i K(x_i, y_i)
            K = [[P_OTHER] * 4 for _ in range(4)]
            for i in range(4):
                K[i][i] = P_SAME
            qS = [Frac(0)] * nwin
            qGv = [Frac(0)] * nwin
            # enumerate x and y
            for x in range(nwin):
                wxS = wS[x]
                wxG = wG[x]
                if wxS == 0 and wxG == 0:
                    continue
                # decode x
                xdigits = []
                tmp = x
                for _ in range(L):
                    xdigits.append(tmp % 4)
                    tmp //= 4
                xdigits = list(reversed(xdigits))
                # enumerate y
                for y in range(nwin):
                    tmp = y
                    ydigits = []
                    for _ in range(L):
                        ydigits.append(tmp % 4)
                        tmp //= 4
                    ydigits = list(reversed(ydigits))
                    prob = Frac(1)
                    for i in range(L):
                        prob *= K[xdigits[i]][ydigits[i]]
                    if wxS:
                        qS[y] += wxS * prob
                    if wxG:
                        qGv[y] += wxG * prob
            assert sum(qS) == 1
            assert sum(qGv) == 1
            tv = sum(abs(frac_to_dec(a) - frac_to_dec(b)) for a, b in zip(qS, qGv)) / Decimal(2)
            db = D_B_from_dists(qS, qGv)
        else:
            # Decimal convolution via per-position DP is easier; but L=5 small enough
            # to do exact rational too (1024x1024 terms) - still fine.
            K = [[P_OTHER] * 4 for _ in range(4)]
            for i in range(4):
                K[i][i] = P_SAME
            qS = [Decimal(0)] * nwin
            qGv = [Decimal(0)] * nwin
            # precompute K as Decimal
            KD = [[Decimal(K[i][j].numerator) / Decimal(K[i][j].denominator) for j in range(4)] for i in range(4)]
            for x in range(nwin):
                wxS = wS[x]
                wxG = wG[x]
                if wxS == 0 and wxG == 0:
                    continue
                xdigits = []
                tmp = x
                for _ in range(L):
                    xdigits.append(tmp % 4)
                    tmp //= 4
                xdigits = list(reversed(xdigits))
                wxSD = Decimal(wxS.numerator) / Decimal(wxS.denominator) if wxS else Decimal(0)
                wxGD = Decimal(wxG.numerator) / Decimal(wxG.denominator) if wxG else Decimal(0)
                for y in range(nwin):
                    tmp = y
                    prob = Decimal(1)
                    for i in range(L - 1, -1, -1):
                        yd = tmp % 4
                        tmp //= 4
                        prob *= KD[xdigits[i]][yd]
                    if wxS:
                        qS[y] += wxSD * prob
                    if wxG:
                        qGv[y] += wxGD * prob
            sS = sum(qS)
            sG = sum(qGv)
            assert abs(sS - 1) < Decimal('1e-20')
            assert abs(sG - 1) < Decimal('1e-20')
            tv = sum(abs(a - b) for a, b in zip(qS, qGv)) / Decimal(2)
            # BC
            bc = sum((a * b).sqrt() for a, b in zip(qS, qGv) if a > 0 and b > 0)
            db = -bc.ln()

        db_clean = clean_DB_two_block(L, B)
        db_acount = D_B_from_dists(mixture_a_count(L, B, 'S'), mixture_a_count(L, B, 'g'))
        # data processing
        assert db <= db_clean + Decimal('1e-25')
        assert db_acount <= db + Decimal('1e-25')
        results.append((L, B, tv, db, db_clean, db_acount))
    return results


def check_crossing_arithmetic():
    L = 3_000_000_000
    # crossing
    crossing = Decimal('6.1952') * Decimal(L) / KAPPA
    assert Decimal(2) ** 62 < crossing < Decimal(2) ** 63
    # B=2^63
    B = 2 ** 63
    d = family_params(L, B)
    prod = Decimal(d['prod'])
    lcm = Decimal(d['lcm'])
    # R1 lower
    gamma_lower = (Decimal('3.52') * Decimal(L) - Decimal(29)) ** 2 / Decimal(8)
    assert gamma_lower > Decimal('1.39e19')
    # A-count lower bound on D_B
    db_lower = gamma_lower / (lcm ** 2)
    threshold = KAPPA * Decimal(L) / (Decimal(B) ** 3)
    assert db_lower < threshold  # above crossing
    # clean upper asymptotic
    clean_upper = Decimal(4) * Decimal(L) / (Decimal(B) ** 3)
    assert clean_upper > threshold
    ratio = clean_upper / threshold
    assert Decimal('1.26e9') < ratio < Decimal('1.27e9')
    # B=2^64
    B2 = 2 ** 64
    d2 = family_params(L, B2)
    prod2 = Decimal(d2['prod'])
    lcm2 = Decimal(d2['lcm'])
    db_lower2 = gamma_lower / (lcm2 ** 2)
    threshold2 = KAPPA * Decimal(L) / (Decimal(B2) ** 3)
    assert db_lower2 < threshold2
    # gap grows by ~1 bit
    gap1 = log2(threshold / db_lower)
    gap2 = log2(threshold2 / db_lower2)
    assert Decimal('0.9') < (gap2 - gap1) < Decimal('1.1')
    # B=2^20000 qualitative
    B3 = 2 ** 20000
    threshold3 = KAPPA * Decimal(L) / (Decimal(B3) ** 3)
    clean_upper3 = Decimal(4) * Decimal(L) / (Decimal(B3) ** 3)
    assert clean_upper3 > threshold3
    # A-count lower bound uses same Gamma_lower but lcm ~ B^2/2
    lcm3 = Decimal(B3 - 2) * Decimal(B3 - 6) / Decimal(2)
    db_lower3 = gamma_lower / (lcm3 ** 2)
    assert db_lower3 < threshold3


def check_channel_aware_small_L_trend():
    """Channel-aware observation: for small L, compute full D_B and A-count D_B
    and compare to clean D_B and near-twin threshold.

    This is numerical evidence, not a proof.
    """
    # For small L, threshold kappa*L/B^3 is much larger than actual D_B in this
    # family (we're in the small-B regime where A-count lower bound is above
    # threshold? Let's check).
    rows = []
    for L, B in [(4, 24), (4, 32), (5, 40), (6, 48)]:
        clean = clean_DB_two_block(L, B)
        ac = D_B_from_dists(mixture_a_count(L, B, 'S'), mixture_a_count(L, B, 'g'))
        thr = KAPPA * Decimal(L) / (Decimal(B) ** 3)
        # also full for L<=5
        full = None
        if L <= 5:
            # compute full
            full_results = { (r[0], r[1]): r[3] for r in check_full_channel_small_L_cached() }
            full = full_results.get((L, B))
        rows.append((L, B, clean, ac, full, thr))
    return rows

_FULL_CACHE = None
def check_full_channel_small_L_cached():
    global _FULL_CACHE
    if _FULL_CACHE is None:
        _FULL_CACHE = check_full_channel_small_L()
    return _FULL_CACHE


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()

    if args.mutate:
        # flip one kappa-related constant: make kappa 10x larger (would make
        # near-twin threshold larger and change gap verdict)
        global KAPPA
        KAPPA = KAPPA * Decimal(10)
        # this should break crossing/gap assertions
        try:
            check_constants()  # kappa range will fail
            print('MUTATION NOT CAUGHT')
            return 1
        except AssertionError:
            print('MUTATION FAIL')
            return 1

    check_constants()
    # structure / D formula
    for L, B in [(3_000_000_000, 2**63), (3_000_000_000, 2**64), (1000, 10**6)]:
        check_family_structure(L, B)
        check_D_formula(L, B)

    check_clean_asymptotic()
    ac_results = check_a_count_projection_small()
    full_results = check_full_channel_small_L()
    check_crossing_arithmetic()

    # Print compact report
    print('A-count projection (small L,B):')
    for L, B, tv, db, db_clean in ac_results:
        ratio = db / db_clean if db_clean > 0 else Decimal('nan')
        print(f'  L={L} B={B} TV_ac={tv:.6e} D_B_ac={db:.6e} D_B_clean={db_clean:.6e} ratio_ac/clean={ratio:.6e}')

    print('Full channel (small L,B):')
    for L, B, tv, db, db_clean, db_ac in full_results:
        r_full = db / db_clean if db_clean > 0 else Decimal('nan')
        r_ac = db_ac / db_clean if db_clean > 0 else Decimal('nan')
        r_ac_full = db_ac / db if db > 0 else Decimal('nan')
        print(f'  L={L} B={B} TV_full={tv:.6e} D_B_full={db:.6e} D_B_ac={db_ac:.6e} D_B_clean={db_clean:.6e} full/clean={r_full:.6e} ac/clean={r_ac:.6e} ac/full={r_ac_full:.6e}')

    print('OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
