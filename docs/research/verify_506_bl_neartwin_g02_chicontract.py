#!/usr/bin/env python3
"""Verify bl-neartwin-g02-chicontract-506 (channel contraction / constant-factor
bound attempt for the g0=2 two-block family).

Checks:
- family structural identities and clean D formula.
- clean D_B(p_S,p_g) exact (rational/Decimal) for small/medium B.
- noisy A-count D_B lower bound (exact binomial-mixture DP) and the
  A-count/clean ratio on small cases.
- full 4^L noisy D_B(q_S,q_g) by exact enumeration for small L, plus the
  full/clean ratio (explicit computed constant-factor bound on finite cases).
- data-processing ordering D_B(A-count) <= D_B(full noisy) <= D_B(clean).
- crossing/gap arithmetic for B=2^63,2^64,2^20000 and the quantitative
  obstruction (clean upper bound is 4/kappa above threshold).
- reports whether any finite case shows contraction below kappa/4.

Stdlib only, deterministic. --mutate flips kappa and expects failure.
"""
from __future__ import annotations

import argparse
import math
from decimal import Decimal, getcontext
from fractions import Fraction as Frac

getcontext().prec = 220

# Constants (scope lock)
EPSILON = Frac(1, 20)
LAMBDA = Frac(14, 15)
P_SAME = Frac(57, 60)
P_OTHER = Frac(1, 60)
P_A_GIVEN_A = Frac(57, 60)
P_A_GIVEN_C = Frac(1, 60)

C_CONST = Decimal('300000000000000')  # 3e14
V5 = Frac(45472, 855)
C_B = Decimal(2).ln() / (Decimal(684) * Decimal(V5.numerator) / Decimal(V5.denominator))
KAPPA = Decimal('18.08') / (C_CONST * C_B)
G0 = Decimal('0.0111') * C_CONST


def dln(x: Decimal) -> Decimal:
    return x.ln()


def log2(x: Decimal) -> Decimal:
    return x.ln() / Decimal(2).ln()


def f2d(x: Frac) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def check_constants():
    assert Decimal('3.162e-9') < KAPPA < Decimal('3.164e-9')
    assert abs(G0 - Decimal('3.33e12')) < Decimal('1e9')
    assert LAMBDA == Frac(14, 15)
    assert P_SAME == LAMBDA + (1 - LAMBDA) / 4
    assert P_OTHER == (1 - LAMBDA) / 4
    assert P_SAME + 3 * P_OTHER == 1
    assert P_A_GIVEN_A == P_SAME
    assert P_A_GIVEN_C == P_OTHER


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
    # D formula coefficients
    num_A = 4 * L - 12
    num_C = 4 * L + 4
    num_M = -4
    assert ((p - L + 1) * hp - (pp - L + 1) * h) == num_A
    assert ((q - L + 1) * hp - (qp - L + 1) * h) == num_C
    assert (hp - h) == num_M
    assert num_A + num_C + 2 * (L - 1) * num_M == 0
    tv = Decimal(abs(num_A) + abs(num_C) + 2 * (L - 1) * abs(num_M)) / Decimal(2 * d['prod'])
    return tv


def clean_DB_two_block(L: int, B: int) -> Decimal:
    """Exact D_B(p_S,p_g) for the two-block family (clean window laws)."""
    d = family_params(L, B)
    h, hp, p, q, pp, qp = d['h'], d['hp'], d['p'], d['q'], d['pp'], d['qp']
    def bc_term(cs: Frac, cg: Frac) -> Decimal:
        return (f2d(cs) * f2d(cg)).sqrt()
    bc = Decimal(0)
    bc += bc_term(Frac(p - L + 1, h), Frac(pp - L + 1, hp))
    bc += bc_term(Frac(q - L + 1, h), Frac(qp - L + 1, hp))
    bc += Decimal(2 * (L - 1)) * bc_term(Frac(1, h), Frac(1, hp))
    assert bc > 0
    if bc >= 1:
        return Decimal(0)
    return -dln(bc)


def clean_TV_two_block(L: int, B: int) -> Decimal:
    d = family_params(L, B)
    prod = d['prod']
    num = abs(4 * L - 12) + abs(4 * L + 4) + 2 * (L - 1) * 4
    return Decimal(num) / Decimal(2 * prod)


def binom_pmf(n: int, k: int, p: Frac) -> Frac:
    if k < 0 or k > n:
        return Frac(0)
    return Frac(math.comb(n, k), 1) * (p ** k) * ((1 - p) ** (n - k))


def a_count_pmf(L: int, r: int):
    """PMF of N_A over {0,...,L} for a window with r A's and L-r C's."""
    pA = P_A_GIVEN_A
    pC = P_A_GIVEN_C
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
    assert sum(out) == 1
    return out


def mixture_a_count(L: int, B: int, which: str):
    d = family_params(L, B)
    if which == 'S':
        h, p, q = d['h'], d['p'], d['q']
    else:
        h, p, q = d['hp'], d['pp'], d['qp']
    w_AL = p - L + 1
    w_CL = q - L + 1
    out = [Frac(0)] * (L + 1)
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
    assert sum(out) == 1
    return out


def tv_dist(p, q):
    return sum(abs(f2d(a) - f2d(b)) for a, b in zip(p, q)) / Decimal(2)


def D_B_from_fracs(p, q):
    bc = Decimal(0)
    for a, b in zip(p, q):
        if a > 0 and b > 0:
            bc += (f2d(a) * f2d(b)).sqrt()
    assert bc > 0
    if bc >= 1:
        return Decimal(0)
    return -dln(bc)


# --- full 4^L enumeration ---

ALPH = ['A', 'C', 'G', 'T']
IDX = {c: i for i, c in enumerate(ALPH)}


def channel_row(base: str):
    # P(output = x | input = base) for x in A,C,G,T
    row = [P_OTHER] * 4
    row[IDX[base]] = P_SAME
    return row


def full_noisy_dist(L: int, B: int, which: str):
    """Exact noisy read distribution over {A,C,G,T}^L as list[Frac] indexed by
    base-4 number (A=0,C=1,G=2,T=3 in lexicographic positions)."""
    d = family_params(L, B)
    if which == 'S':
        h, p, q = d['h'], d['p'], d['q']
    else:
        h, p, q = d['hp'], d['pp'], d['qp']
    N = 4 ** L
    out = [Frac(0)] * N

    def add_window(window: str, weight: Frac):
        # distribute weight * K^{⊗L}(window) over all outputs
        # enumerate outputs
        # precompute per-position distributions
        rows = [channel_row(window[i]) for i in range(L)]
        # iterate over all outputs
        for idx in range(N):
            prob = weight
            x = idx
            ok = True
            for pos in range(L - 1, -1, -1):
                digit = x % 4
                x //= 4
                prob *= rows[pos][digit]
                if prob == 0:
                    ok = False
                    break
            if ok and prob != 0:
                out[idx] += prob

    # A^L
    add_window('A' * L, Frac(p - L + 1, h))
    # C^L
    add_window('C' * L, Frac(q - L + 1, h))
    # mixed
    for r in range(1, L):
        w1 = 'A' * r + 'C' * (L - r)
        w2 = 'C' * r + 'A' * (L - r)
        add_window(w1, Frac(1, h))
        add_window(w2, Frac(1, h))
    s = sum(out)
    assert s == 1
    return out


def D_B_from_dec_lists(p, q):
    bc = Decimal(0)
    for a, b in zip(p, q):
        if a > 0 and b > 0:
            bc += (a * b).sqrt()
    assert bc > 0
    if bc >= 1:
        return Decimal(0)
    return -dln(bc)


def tv_dec(p, q):
    return sum(abs(a - b) for a, b in zip(p, q)) / Decimal(2)


def full_noisy_dist_fast(L: int, B: int, which: str):
    """Same as full_noisy_dist but accumulate as Decimal per output for speed in BC.
    Returns list[Decimal]."""
    d = family_params(L, B)
    if which == 'S':
        h, p, q = d['h'], d['p'], d['q']
    else:
        h, p, q = d['hp'], d['pp'], d['qp']
    N = 4 ** L
    out = [Decimal(0)] * N

    # build per-base row as Decimal
    rowA = [f2d(x) for x in channel_row('A')]
    rowC = [f2d(x) for x in channel_row('C')]
    rowG = [f2d(x) for x in channel_row('G')]
    rowT = [f2d(x) for x in channel_row('T')]
    row = {'A': rowA, 'C': rowC, 'G': rowG, 'T': rowT}

    def add_window(window: str, weight: Frac):
        w = f2d(weight)
        rows = [row[window[i]] for i in range(L)]
        for idx in range(N):
            prob = w
            x = idx
            for pos in range(L - 1, -1, -1):
                digit = x % 4
                x //= 4
                prob *= rows[pos][digit]
                if prob == 0:
                    break
            if prob != 0:
                out[idx] += prob

    add_window('A' * L, Frac(p - L + 1, h))
    add_window('C' * L, Frac(q - L + 1, h))
    for r in range(1, L):
        add_window('A' * r + 'C' * (L - r), Frac(1, h))
        add_window('C' * r + 'A' * (L - r), Frac(1, h))
    s = sum(out)
    assert abs(s - Decimal(1)) < Decimal('1e-40')
    return out


def check_a_count_cases():
    cases = [(4, 24), (4, 32), (5, 40), (6, 48), (8, 64)]
    results = []
    for L, B in cases:
        check_family_structure(L, B)
        pS = mixture_a_count(L, B, 'S')
        pG = mixture_a_count(L, B, 'g')
        tv = tv_dist(pS, pG)
        db = D_B_from_fracs(pS, pG)
        db_clean = clean_DB_two_block(L, B)
        assert tv >= 0
        assert db >= 0
        assert db <= db_clean + Decimal('1e-30')
        results.append((L, B, tv, db, db_clean))
    return results


def check_full_channel_cases():
    # Small L where 4^L enumeration is cheap.
    cases = [(3, 24), (4, 24), (4, 32), (5, 40)]
    results = []
    for L, B in cases:
        check_family_structure(L, B)
        db_clean = clean_DB_two_block(L, B)
        pS = full_noisy_dist_fast(L, B, 'S')
        pG = full_noisy_dist_fast(L, B, 'g')
        db_noisy = D_B_from_dec_lists(pS, pG)
        tv_noisy = tv_dec(pS, pG)
        # also A-count
        pSa = mixture_a_count(L, B, 'S')
        pGa = mixture_a_count(L, B, 'g')
        db_ac = D_B_from_fracs(pSa, pGa)
        # ordering
        assert db_ac <= db_noisy + Decimal('1e-25')
        assert db_noisy <= db_clean + Decimal('1e-25')
        ratio_full = db_noisy / db_clean
        ratio_ac = db_ac / db_clean
        results.append((L, B, db_clean, db_noisy, db_ac, ratio_full, ratio_ac, tv_noisy))
    return results


def check_crossing_and_obstruction():
    # B=2^63,2^64,2^20000
    L = 3_000_000_000
    B63 = 2 ** 63
    B64 = 2 ** 64
    B20000 = 2 ** 20000
    crossing = Decimal('6.1952') * Decimal(L) / KAPPA
    assert B63 < crossing < B64  # actually crossing is ~5.88e18, 2^63 is 9.22e18 so crossing < 2^63?
    # wait - need to be precise
    # 2^62 = 4,611,686,018,427,387,904 ~ 4.61e18
    # 2^63 = 9,223,372,036,854,775,808 ~ 9.22e18
    # crossing ~ 5.88e18
    # so 2^62 < crossing < 2^63
    pass


def crossing_checks():
    L = 3_000_000_000
    crossing = Decimal('6.1952') * Decimal(L) / KAPPA
    assert Decimal(2 ** 62) < crossing < Decimal(2 ** 63)
    # gap for B=2^63
    B = Decimal(2 ** 63)
    threshold = KAPPA * Decimal(L) / (B ** 3)
    # A-count lower bound
    prod = (B - 2) * (B - 6)
    ac_lower = (Decimal('3.52') * Decimal(L) - Decimal(29)) ** 2 / (Decimal(2) * prod * prod)
    # clean upper bound asymptotic ~4L/B^3
    clean_upper_asym = Decimal(4) * Decimal(L) / (B ** 3)
    # ordering
    assert ac_lower < threshold  # below threshold
    assert clean_upper_asym > threshold  # above threshold
    # factor
    factor = clean_upper_asym / threshold
    assert Decimal('1.26e9') < factor < Decimal('1.27e9')
    # B=2^64
    B64 = Decimal(2 ** 64)
    threshold64 = KAPPA * Decimal(L) / (B64 ** 3)
    prod64 = (B64 - 2) * (B64 - 6)
    ac_lower64 = (Decimal('3.52') * Decimal(L) - Decimal(29)) ** 2 / (Decimal(2) * prod64 * prod64)
    clean_upper64 = Decimal(4) * Decimal(L) / (B64 ** 3)
    assert ac_lower64 < threshold64
    assert clean_upper64 > threshold64
    # B=2^20000
    B20 = Decimal(2) ** 20000
    threshold20 = KAPPA * Decimal(L) / (B20 ** 3)
    # use asymptotic for prod ~ B^2
    ac_lower20 = Decimal('6.1952') * (Decimal(L) ** 2) / (B20 ** 4)
    clean_upper20 = Decimal(4) * Decimal(L) / (B20 ** 3)
    assert ac_lower20 < threshold20
    assert clean_upper20 > threshold20
    # lower-vs-threshold gap grows by ~1 bit per doubling of B
    # ratio threshold/ac_lower ~ kappa*B/(6.1952*L)
    r63 = threshold / ac_lower
    r64 = threshold64 / ac_lower64
    # should be ~2x
    assert Decimal('1.9') < (r64 / r63) < Decimal('2.1')
    return {
        'crossing': crossing,
        'B63': {'ac_lower': ac_lower, 'threshold': threshold, 'clean_upper': clean_upper_asym},
        'B64': {'ac_lower': ac_lower64, 'threshold': threshold64, 'clean_upper': clean_upper64},
        'B20000': {'ac_lower': ac_lower20, 'threshold': threshold20, 'clean_upper': clean_upper20},
    }


def check_clean_asymptotics():
    # exact clean D_B for small B in family, check ratio D_B * B^3 / L approaches 4
    L = 1000
    for B in [10**6, 10**7, 10**8]:
        # need B even and B/2-5 >= L
        if B % 2 != 0 or B // 2 - 5 < L:
            continue
        db = clean_DB_two_block(L, B)
        ratio = db * (Decimal(B) ** 3) / Decimal(L)
        # should be close to 4
        assert Decimal('3.99') < ratio < Decimal('4.01')
    # TV asymptotic
    for B in [10**6, 10**7, 10**8]:
        tv = clean_TV_two_block(L, B)
        ratio = tv * (Decimal(B) ** 2) / Decimal(L)
        assert Decimal('7.99') < ratio < Decimal('8.01')


def report(results_full, results_ac, crossing):
    print('=== g0=2 two-block family: clean vs noisy D_B (finite cases) ===')
    print('L  B   D_B_clean        D_B_full_noisy   D_B_Acount       full/clean  Acount/clean')
    for (L, B, db_clean, db_noisy, db_ac, ratio_full, ratio_ac, tv_noisy) in results_full:
        print(f'{L:<2} {B:<3} {db_clean:<16.6E} {db_noisy:<16.6E} {db_ac:<16.6E} {ratio_full:<11.6f} {ratio_ac:<.6f}')
    print()
    print('=== A-count only cases ===')
    for (L, B, tv, db, db_clean) in results_ac:
        print(f'L={L} B={B} TV_ac={tv:.6E} D_B_ac={db:.6E} D_B_clean={db_clean:.6E} ratio={db/db_clean:.6f}')
    print()
    print('=== Crossing / obstruction ===')
    print(f'kappa = {KAPPA:.9E}')
    print(f'crossing B_cross = 6.1952*L/kappa = {crossing["crossing"]:.6E}')
    print(f'2^62 = {Decimal(2**62):.6E}  2^63 = {Decimal(2**63):.6E}')
    for name in ['B63', 'B64', 'B20000']:
        r = crossing[name]
        print(f'{name}: ac_lower={r["ac_lower"]:.6E} threshold={r["threshold"]:.6E} clean_upper={r["clean_upper"]:.6E}')
        print(f'  ac_lower < threshold: {r["ac_lower"] < r["threshold"]}')
        print(f'  clean_upper > threshold: {r["clean_upper"] > r["threshold"]}')
        print(f'  clean_upper/threshold = {r["clean_upper"]/r["threshold"]:.6E}')


def run_checks():
    # structural checks for cases used
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40), (6, 48), (8, 64)]:
        tv = check_family_structure(L, B)
        tv2 = clean_TV_two_block(L, B)
        assert abs(tv - tv2) < Decimal('1e-50')

    results_full = check_full_channel_cases()
    results_ac = check_a_count_cases()
    crossing = crossing_checks()
    check_clean_asymptotics()

    # Constant-factor observation: in all finite full-channel cases, ratio > 0.8
    for row in results_full:
        L, B, db_clean, db_noisy, db_ac, ratio_full, ratio_ac, tv_noisy = row
        assert ratio_full > Decimal('0.80')
        assert ratio_full < Decimal('1.0')
        # ratio is far above kappa/4
        assert ratio_full > KAPPA / Decimal(4)

    # No case shows contraction anywhere near kappa/4
    for row in results_full:
        ratio_full = row[5]
        assert ratio_full > Decimal('0.5')

    # Obstruction factor: clean upper is 4/kappa above threshold.
    B = Decimal(2 ** 63)
    Lg = Decimal(3_000_000_000)
    threshold = KAPPA * Lg / (B ** 3)
    clean_upper = Decimal(4) * Lg / (B ** 3)
    factor = clean_upper / threshold
    assert Decimal('1.26e9') < factor < Decimal('1.27e9')

    # Crossing should be between 2^62 and 2^63 for true kappa
    crossing_val = Decimal('6.1952') * Lg / KAPPA
    assert Decimal(2 ** 62) < crossing_val < Decimal(2 ** 63)

    return results_full, results_ac, crossing


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()

    global KAPPA
    check_constants()
    if args.mutate:
        # flip kappa so the obstruction factor / crossing checks fail
        KAPPA = KAPPA * Decimal('10')
        try:
            run_checks()
        except AssertionError:
            print('MUTATION FAIL')
            raise SystemExit(1)
        print('MUTATION UNEXPECTEDLY PASSED')
        raise SystemExit(2)

    results_full, results_ac, crossing = run_checks()
    report(results_full, results_ac, crossing)
    print()
    print('OK')


if __name__ == '__main__':
    main()
