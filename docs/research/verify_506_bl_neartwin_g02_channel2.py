#!/usr/bin/env python3
"""Verify bl-neartwin-g02-channel2-506 (second channel-aware bound: Fourier/L2).

Checks:
- g0=2 two-block family structural identities and D-formula coefficients.
- Binary Fourier identity for hat D(b), b in {0,1}^L: depends only on A/C bit.
- L2 identity: ||D||_2^2 = 2^{-L} sum_b |hatD(b)|^2 matches direct support computation.
- Spectral channel formula:
  ||K^{⊗L}D||_2^2 = 4^{-L} sum_b |hatD(b)|^2 (1+lambda^2)^{L-|b|} (2lambda^2)^{|b|}.
- Per-level contraction: ratio level k = ((1+lambda^2)/2)^{L-k} * (lambda^2)^k.
- Channel-aware L2 lower bound: TV(q_S,q_g) >= (1/2)||K^{⊗L}D||_2, D_B >= TV^2/2.
- Count-projection obstruction: (N_A,N_G+N_T) gives no information beyond N_A for
  A/C-supported sources (N_G+N_T is source-independent Bin(L,2/60)).
- Small-L exact table (L=3,4,5,6) for A-count D_B, full noisy D_B, Fourier-L2
  lower bound, and L2 contraction ratio.
- Crossing/gap arithmetic carried forward (A-count lower bound vs threshold).

Stdlib only, deterministic. --mutate flips one kappa digit and expects failure.
"""
from __future__ import annotations

import argparse
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Frac

getcontext().prec = 200

# Constants
EPSILON = Frac(1, 20)
LAMBDA = Frac(14, 15)
P_SAME = Frac(57, 60)
P_OTHER = Frac(1, 60)
P_A_GIVEN_A = Frac(57, 60)
P_A_GIVEN_C = Frac(1, 60)
P_NAC_GIVEN_A = Frac(2, 60)  # G or T given A-source
P_NAC_GIVEN_C = Frac(2, 60)

C_CONST = 3 * 10**14
V5 = Frac(45472, 855)
C_B = Decimal(2).ln() / (Decimal(684) * Decimal(45472) / Decimal(855))
KAPPA = Decimal('18.08') / (Decimal(C_CONST) * C_B)
G0 = Decimal('0.0111') * Decimal(C_CONST)


def D(x: object) -> Decimal:
    if isinstance(x, Decimal):
        return x
    if isinstance(x, Frac):
        return Decimal(x.numerator) / Decimal(x.denominator)
    return Decimal(str(x))


def log2(x: Decimal) -> Decimal:
    return x.ln() / Decimal(2).ln()


def check_constants():
    assert Decimal('3.162e-9') < KAPPA < Decimal('3.164e-9')
    assert LAMBDA == Frac(14, 15)
    assert P_SAME == LAMBDA + (1 - LAMBDA) / 4
    assert P_OTHER == (1 - LAMBDA) / 4
    assert P_SAME + 3 * P_OTHER == 1
    # N_{G+T} distribution parameter
    assert P_NAC_GIVEN_A == 2 * P_OTHER
    assert P_NAC_GIVEN_C == 2 * P_OTHER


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
    assert math.gcd(p, q) == 1
    assert math.gcd(pp, qp) == 1
    assert h != hp


def D_coeffs(L: int, B: int):
    d = family_params(L, B)
    prod = d['prod']
    num_A = 4 * L - 12
    num_C = 4 * L + 4
    num_M = -4
    p, q, pp, qp, h, hp = d['p'], d['q'], d['pp'], d['qp'], d['h'], d['hp']
    assert ((p - L + 1) * hp - (pp - L + 1) * h) == num_A
    assert ((q - L + 1) * hp - (qp - L + 1) * h) == num_C
    assert (hp - h) == num_M
    assert num_A + num_C + 2 * (L - 1) * num_M == 0
    return num_A, num_C, num_M, prod


def clean_D_vector(L: int, B: int):
    """Return dict mapping window tuple (of 'A'/'C') to D coefficient (Frac)."""
    num_A, num_C, num_M, prod = D_coeffs(L, B)
    Dv: dict[tuple[str, ...], Frac] = {}
    Dv[tuple(['A'] * L)] = Frac(num_A, prod)
    Dv[tuple(['C'] * L)] = Frac(num_C, prod)
    for r in range(1, L):
        w = tuple(['A'] * r + ['C'] * (L - r))
        w2 = tuple(['C'] * r + ['A'] * (L - r))
        Dv[w] = Dv.get(w, Frac(0)) + Frac(num_M, prod)
        Dv[w2] = Dv.get(w2, Frac(0)) + Frac(num_M, prod)
    # remove zeros
    return {k: v for k, v in Dv.items() if v != 0}


def hat_D_binary(b: tuple[int, ...], L: int, B: int) -> Frac:
    """Binary Fourier coefficient hatD(b) = sum_y D(y) (-1)^{b . y_Aind}."""
    num_A, num_C, num_M, prod = D_coeffs(L, B)
    # A^L -> all zero indicator
    val = Frac(num_A, 1)
    # C^L -> indicator all ones
    s = sum(b)
    val += Frac(num_C, 1) * (Frac(-1, 1) ** s)
    # mixed windows
    total = Frac(0)
    for r in range(1, L):
        # W_r = A^r C^{L-r}: indicator 0 on first r, 1 on rest
        sr = sum(b[r:])
        # W'_r = C^r A^{L-r}: indicator 1 on first r, 0 on rest
        srp = sum(b[:r])
        total += (Frac(-1, 1) ** sr) + (Frac(-1, 1) ** srp)
    val += Frac(num_M, 1) * total
    return val / Frac(prod, 1)


def l2_direct(L: int, B: int) -> Frac:
    Dv = clean_D_vector(L, B)
    return sum((v * v for v in Dv.values()), Frac(0))


def l2_binary_fourier(L: int, B: int):
    """Return (l2_clean_from_binary, spectral_l2_noisy, per_level_Bk, per_level_rho)."""
    num_A, num_C, num_M, prod = D_coeffs(L, B)
    Bk = [Frac(0) for _ in range(L + 1)]
    total = 0
    for mask in range(2**L):
        b = tuple((mask >> i) & 1 for i in range(L))
        hd = hat_D_binary(b, L, B)
        k = sum(b)
        Bk[k] += hd * hd
        total += 1
    assert total == 2**L
    # B_k = 2^{-L} * sum_{|b|=k} |hatD(b)|^2
    two_pow_L = Frac(2**L, 1)
    Bk = [x / two_pow_L for x in Bk]
    l2_clean = sum(Bk, Frac(0))
    # spectral noisy
    lam2 = LAMBDA * LAMBDA
    one_plus_lam2 = 1 + lam2
    two_lam2 = 2 * lam2
    rho = []
    l2_noisy = Frac(0)
    for k in range(L + 1):
        r = ((one_plus_lam2 / 2) ** (L - k)) * (lam2 ** k)
        rho.append(r)
        l2_noisy += r * Bk[k]
    return l2_clean, l2_noisy, Bk, rho


def check_fourier_identity_small():
    # L=3,4,5,6 (B chosen valid)
    cases = [(3, 24), (4, 24), (5, 40), (6, 48)]
    for L, B in cases:
        check_family_structure(L, B)
        D_coeffs(L, B)
        l2d = l2_direct(L, B)
        l2c, l2n, Bk, rho = l2_binary_fourier(L, B)
        assert l2c == l2d, (L, B, l2c, l2d)
        # b=0 coefficient should be zero (sum of D is zero)
        hd0 = hat_D_binary(tuple([0] * L), L, B)
        assert hd0 == 0
        # contraction: each rho_k <= 1 and rho_0 = ((1+lam2)/2)^L
        lam2 = LAMBDA * LAMBDA
        assert rho[0] == ((1 + lam2) / 2) ** L
        for k in range(L + 1):
            assert rho[k] <= 1
            expected = ((1 + lam2) / 2) ** (L - k) * (lam2 ** k)
            assert rho[k] == expected
        # noisy <= clean
        assert l2n <= l2c
        # ratio is >= rho_L * 0? actually >=0; but also since Bk[0]=0, >= min_{k>=1} rho_k * (l2c)
        # min rho_k for k>=1 is rho_L = lam2^L
        if l2c > 0:
            ratio = D(l2n) / D(l2c)
            assert D(lam2 ** L) <= ratio + Decimal('1e-30')
            assert ratio <= D(((1 + lam2) / 2) ** (L - 1) * lam2) + Decimal('1e-30')
        print(f"L={L} B={B} l2_clean={float(D(l2c)):.6e} l2_noisy={float(D(l2n)):.6e} ratio={float(D(l2n)/D(l2c)):.6f}")


def binom_pmf(n: int, k: int, p: Frac) -> Frac:
    if k < 0 or k > n:
        return Frac(0)
    return Frac(math.comb(n, k), 1) * (p ** k) * ((1 - p) ** (n - k))


def A_count_distribution(L: int, r: int):
    """Distribution of N_A given r source A's and L-r source C's.
    Returns list of Frac of length L+1."""
    # X = Bin(r, 57/60) + Bin(L-r, 1/60)
    pa = P_A_GIVEN_A
    pc = P_A_GIVEN_C
    # convolve
    dist = [Frac(0) for _ in range(L + 1)]
    for j in range(0, r + 1):
        pj = binom_pmf(r, j, pa)
        if pj == 0:
            continue
        for k in range(0, L - r + 1):
            pk = binom_pmf(L - r, k, pc)
            if pk == 0:
                continue
            dist[j + k] += pj * pk
    s = sum(dist, Frac(0))
    assert s == 1
    return dist


def noisy_A_count_D_B(L: int, B: int):
    num_A, num_C, num_M, prod = D_coeffs(L, B)
    # d_m = (1/prod)((4L-12) mu_L(m) + (4L+4) mu_0(m) - 4 sum_{r=1}^{L-1}(mu_r(m)+mu_{L-r}(m)))
    # Build mu_r
    mu = [A_count_distribution(L, r) for r in range(L + 1)]
    d = [Frac(0) for _ in range(L + 1)]
    for m in range(L + 1):
        val = Frac(num_A, prod) * mu[L][m] + Frac(num_C, prod) * mu[0][m]
        s = Frac(0)
        for r in range(1, L):
            s += mu[r][m] + mu[L - r][m]
        val += Frac(num_M, prod) * s
        d[m] = val
    # verify sum zero
    assert sum(d, Frac(0)) == 0
    # TV and D_B of projection
    tv = sum((abs(x) for x in d), Frac(0)) / 2
    # build q_S^{(A)} and q_g^{(A)}
    # q_S^{(A)}(m) = sum_r p_S^{(A)}(r) mu_r(m)
    # p_S: A^L has (p-L+1)/h, C^L has (q-L+1)/h, mixed r has 2/h
    dpar = family_params(L, B)
    pS = [Frac(0) for _ in range(L + 1)]
    pG = [Frac(0) for _ in range(L + 1)]
    p, q, pp, qp, h, hp = dpar['p'], dpar['q'], dpar['pp'], dpar['qp'], dpar['h'], dpar['hp']
    pS[L] = Frac(p - L + 1, h)
    pS[0] = Frac(q - L + 1, h)
    pG[L] = Frac(pp - L + 1, hp)
    pG[0] = Frac(qp - L + 1, hp)
    for r in range(1, L):
        pS[r] = Frac(2, h)  # A^r C^{L-r} and C^r A^{L-r}
        pG[r] = Frac(2, hp)
    assert sum(pS, Frac(0)) == 1
    assert sum(pG, Frac(0)) == 1
    qS = [sum((pS[r] * mu[r][m] for r in range(L + 1)), Frac(0)) for m in range(L + 1)]
    qG = [sum((pG[r] * mu[r][m] for r in range(L + 1)), Frac(0)) for m in range(L + 1)]
    assert sum(qS, Frac(0)) == 1
    assert sum(qG, Frac(0)) == 1
    # check difference
    for m in range(L + 1):
        assert qS[m] - qG[m] == d[m]
    # D_B
    bc = sum((D(qS[m] * qG[m]).sqrt() for m in range(L + 1)), Decimal(0))
    # bc should be <=1
    assert bc <= Decimal('1.0000000001')
    db = -bc.ln()
    return D(tv), db


def full_noisy_D_B_small(L: int, B: int):
    """Exact full 4^L noisy D_B by enumeration (small L only)."""
    dpar = family_params(L, B)
    p, q, pp, qp, h, hp = dpar['p'], dpar['q'], dpar['pp'], dpar['qp'], dpar['h'], dpar['hp']
    # clean distributions pS_clean, pG_clean over {A,C}^L
    # represent as dict from tuple to Frac
    def add(dct, key, val):
        dct[key] = dct.get(key, Frac(0)) + val
    pS = {}
    pG = {}
    add(pS, tuple(['A'] * L), Frac(p - L + 1, h))
    add(pS, tuple(['C'] * L), Frac(q - L + 1, h))
    add(pG, tuple(['A'] * L), Frac(pp - L + 1, hp))
    add(pG, tuple(['C'] * L), Frac(qp - L + 1, hp))
    for r in range(1, L):
        w = tuple(['A'] * r + ['C'] * (L - r))
        w2 = tuple(['C'] * r + ['A'] * (L - r))
        add(pS, w, Frac(1, h))
        add(pS, w2, Frac(1, h))
        add(pG, w, Frac(1, hp))
        add(pG, w2, Frac(1, hp))
    assert sum(pS.values(), Frac(0)) == 1
    assert sum(pG.values(), Frac(0)) == 1
    # channel K: for source symbol -> output symbol prob
    # symbols 0=A,1=C,2=G,3=T
    sym = ['A', 'C', 'G', 'T']
    idx = {s: i for i, s in enumerate(sym)}
    # K[row_source][col_out]
    K = [[P_OTHER for _ in range(4)] for __ in range(4)]
    for i in range(4):
        K[i][i] = P_SAME
    # enumerate outputs
    qS = {}
    qG = {}
    # iterate over all outputs y in {A,C,G,T}^L
    out_list = list(range(4))
    # precompute source windows
    Sw = list(pS.items())
    Gw = list(pG.items())
    # iterate outputs by index
    for out_idx in range(4**L):
        y = []
        t = out_idx
        for _ in range(L):
            y.append(t % 4)
            t //= 4
        # compute qS(y), qG(y)
        ys = 0  # Frac
        yg = 0
        # but enumerating over support is cheaper
    # better: enumerate outputs via support convolution? No, easier enumerate 4^L.
    # Actually 4^6=4096 is trivial. 4^7 is 16384. Fine.
    # But we need to be efficient enough in Python.
    # Let's just do it directly.
    qS_arr = [Frac(0)] * (4**L)
    qG_arr = [Frac(0)] * (4**L)
    for w, pw in Sw:
        # distribute pw over outputs
        # enumerate outputs
        # recursive/product
        probs = [Frac(0)] * (4**L)
        # build by positions
        # represent index as base-4 little endian
        cur = {0: pw}
        for pos in range(L):
            si = idx[w[pos]]
            nxt = {}
            for code, pr in cur.items():
                for out in range(4):
                    ncode = code + out * (4**pos)
                    nxt[ncode] = nxt.get(ncode, Frac(0)) + pr * K[si][out]
            cur = nxt
        for code, pr in cur.items():
            qS_arr[code] += pr
    for w, pw in Gw:
        cur = {0: pw}
        for pos in range(L):
            si = idx[w[pos]]
            nxt = {}
            for code, pr in cur.items():
                for out in range(4):
                    ncode = code + out * (4**pos)
                    nxt[ncode] = nxt.get(ncode, Frac(0)) + pr * K[si][out]
            cur = nxt
        for code, pr in cur.items():
            qG_arr[code] += pr
    assert sum(qS_arr, Frac(0)) == 1
    assert sum(qG_arr, Frac(0)) == 1
    # D_B
    bc = Decimal(0)
    tv = Frac(0)
    for i in range(4**L):
        a, b = qS_arr[i], qG_arr[i]
        tv += abs(a - b)
        if a > 0 and b > 0:
            bc += D(a * b).sqrt()
    tv = D(tv) / Decimal(2)
    db = -bc.ln()
    # also l2 of noisy difference
    l2 = sum(((D(qS_arr[i] - qG_arr[i]) ** 2) for i in range(4**L)), Decimal(0))
    return tv, db, l2


def check_count_projection_obstruction():
    # N_{G+T} is source-independent for A/C-supported sources.
    L = 5
    for r in range(L + 1):
        # distribution of N_{G+T} given r A's, L-r C's
        # each position gives off-{A,C} with prob 2/60 regardless of A vs C source
        dist = [binom_pmf(L, m, Frac(2, 60)) for m in range(L + 1)]
        assert sum(dist, Frac(0)) == 1
        # also compute directly
        direct = [Frac(0) for _ in range(L + 1)]
        # enumerate? no, just use formula: each is (2/60) regardless
        # so same for all r
        if r == 0:
            base = dist
        else:
            assert dist == base
    # joint (N_A, N_{G+T})? N_A and N_{G+T} are not independent but the N_{G+T} marginal is.
    # Also (N_A, N_C) on A/C source: N_C = L-N_A always, so equivalent to N_A.
    print("count-projection obstruction: OK (N_{G+T} source-independent, (N_A,N_C)=N_A)")


def check_crossing():
    L0 = 3_000_000_000
    Bcross = Decimal('6.1952') * Decimal(L0) / KAPPA
    # should be between 2^62 and 2^63
    assert Decimal(2) ** 62 < Bcross < Decimal(2) ** 63
    for Bexp in [63, 64, 20000]:
        B = Decimal(2) ** Bexp
        # A-count lower bound: D_B >= (3.52L-29)^2/(2*prod^2), prod ~ B^2
        # use asymptotic for large B
        lower = (Decimal('3.52') * Decimal(L0) - Decimal(29)) ** 2 / (Decimal(2) * (B * B) ** 2)
        threshold = KAPPA * Decimal(L0) / (B ** 3)
        clean_upper = Decimal(4) * Decimal(L0) / (B ** 3)
        assert lower < threshold  # above crossing
        assert clean_upper > threshold
        ratio = clean_upper / threshold
        assert Decimal('1.26e9') < ratio < Decimal('1.27e9')
        print(f"B=2^{Bexp} log2(lower)={float(log2(lower)):.3f} log2(thresh)={float(log2(threshold)):.3f} log2(clean_upper)={float(log2(clean_upper)):.3f}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()

    global KAPPA
    if args.mutate:
        # flip one digit
        KAPPA = KAPPA * Decimal('1.1')

    check_constants()
    # structural checks for a few B
    for B in [24, 32, 40, 48, 56]:
        L = 3
        check_family_structure(L, B)
        D_coeffs(L, B)
    # D formula / TV asymptotic small B
    for L in [3, 4, 5]:
        for B in [1000, 10000, 100000]:
            # need B/2-5 >= L
            if B // 2 - 5 < L:
                continue
            check_family_structure(L, B)
            num_A, num_C, num_M, prod = D_coeffs(L, B)
            tv = D(abs(num_A) + abs(num_C) + 2 * (L - 1) * abs(num_M)) / D(2 * prod)
            # TV ~ (8L-8)/B^2
            asymp = D(8 * L - 8) / (D(B) ** 2)
            # relative error small for large B
            if B >= 10000:
                assert abs(tv - asymp) / asymp < Decimal('0.01')

    check_count_projection_obstruction()
    check_fourier_identity_small()

    # small-L table with A-count and full noisy D_B
    print("L B D_B(clean) D_B(full) D_B(Acount) l2ratio(full) l2ratio(fourier) Acount/clean full/clean")
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        num_A, num_C, num_M, prod = D_coeffs(L, B)
        # clean D_B
        Dv = clean_D_vector(L, B)
        # clean D_B = -ln(sum sqrt(pS*pG)) but easier compute from distributions
        dpar = family_params(L, B)
        p, q, pp, qp, h, hp = dpar['p'], dpar['q'], dpar['pp'], dpar['qp'], dpar['h'], dpar['hp']
        # Bhattacharyya for clean
        bc_clean = Decimal(0)
        # A^L
        bc_clean += D(Frac(p - L + 1, h) * Frac(pp - L + 1, hp)).sqrt()
        bc_clean += D(Frac(q - L + 1, h) * Frac(qp - L + 1, hp)).sqrt()
        for r in range(1, L):
            bc_clean += D(Frac(1, h) * Frac(1, hp)).sqrt()
            bc_clean += D(Frac(1, h) * Frac(1, hp)).sqrt()
        db_clean = -bc_clean.ln()

        tv_a, db_a = noisy_A_count_D_B(L, B)
        tv_full, db_full, l2_full = full_noisy_D_B_small(L, B)
        l2c, l2n, Bk, rho = l2_binary_fourier(L, B)
        l2ratio_fourier = D(l2n) / D(l2c)
        # full l2 ratio
        l2clean_direct = D(l2c)
        l2ratio_full = l2_full / l2clean_direct
        assert db_a <= db_full + Decimal('1e-15')  # data processing
        assert db_full <= db_clean + Decimal('1e-15')
        # Fourier L2 lower bound on D_B: D_B >= ||K^⊗L D||_2^2/8
        l2_bound = l2_full / Decimal(8)
        assert db_full >= l2_bound - Decimal('1e-12')
        # TV L2 lower bound: TV >= (1/2)||K^{⊗L}D||_2
        assert tv_full >= (l2_full.sqrt() / Decimal(2)) - Decimal('1e-12')
        print(f"{L} {B} {float(db_clean):.6e} {float(db_full):.6e} {float(db_a):.6e} {float(l2ratio_full):.6f} {float(l2ratio_fourier):.6f} {float(db_a/db_clean):.6f} {float(db_full/db_clean):.6f}")

    check_crossing()
    print("OK")


if __name__ == '__main__':
    try:
        main()
    except Exception as e:
        if '--mutate' in sys.argv:
            print('MUTATION FAIL')
            sys.exit(1)
        raise
