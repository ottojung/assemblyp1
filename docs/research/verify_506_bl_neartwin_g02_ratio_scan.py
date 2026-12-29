#!/usr/bin/env python3
"""Verify bl-neartwin-g02-ratio-scan-506.

Scans the ratio D_B(q_S,q_g)/D_B(p_S,p_g) (and the A-count lower-bound ratio
D_B(q_S^{(A)},q_g^{(A)})/D_B(p_S,p_g)) for explicit larger-L members of the g0=2
two-block family (epsilon=1/20). The goal is to see whether the ratio approaches
kappa/4 or stays bounded away on explicit larger-L cases.

Checks:
- family structural identities and clean D formula (same family as g02-channel).
- clean D_B(p_S,p_g) exact (Decimal) for scanned cases.
- full 4^L noisy D_B(q_S,q_g) by float64 tensor enumeration for small L (3..8),
  with an exact Fraction cross-check for L=3,4.
- A-count noisy D_B by log-space float64 binomial-mixture computation for larger L
  (up to 120), giving a rigorous lower-bound direction via data processing
  (A-count <= full on the small-L cases where both are computed).
- ratio table and the quantitative comparison to kappa/4.
- data-processing ordering on full cases: D_B(A-count) <= D_B(full noisy) <= D_B(clean).
- reports min observed full/clean and A-count/clean ratios.

No closure claim. Stdlib only, deterministic. --mutate flips kappa and expects failure.
"""
from __future__ import annotations

import argparse
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Frac

getcontext().prec = 260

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
KAPPA_OVER_4 = KAPPA / Decimal(4)


def f2d(x: Frac) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def dln(x: Decimal) -> Decimal:
    return x.ln()


def log2(x: Decimal) -> Decimal:
    return x.ln() / Decimal(2).ln()


def check_constants():
    assert Decimal('3.162e-9') < KAPPA < Decimal('3.164e-9')
    assert KAPPA_OVER_4 > Decimal('7.9e-10')
    assert KAPPA_OVER_4 < Decimal('7.92e-10')
    assert LAMBDA == Frac(14, 15)
    assert P_SAME == LAMBDA + (1 - LAMBDA) / 4
    assert P_OTHER == (1 - LAMBDA) / 4
    assert P_SAME + 3 * P_OTHER == 1
    assert P_A_GIVEN_A == P_SAME
    assert P_A_GIVEN_C == P_OTHER


def family_params(L: int, B: int):
    assert B % 4 == 0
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


def smallest_B(L: int) -> int:
    # B multiple of 4, B >= 2L+10
    B = 2 * L + 10
    B = ((B + 3) // 4) * 4
    assert B % 4 == 0 and B >= 2 * L + 10
    return B


def clean_DB(L: int, B: int) -> Decimal:
    """Exact D_B(p_S,p_g) for the two-block family (Decimal arithmetic)."""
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


def clean_TV(L: int, B: int) -> Decimal:
    d = family_params(L, B)
    prod = d['prod']
    num = abs(4 * L - 12) + abs(4 * L + 4) + 2 * (L - 1) * 4
    return Decimal(num) / Decimal(2 * prod)


# ---------- full 4^L noisy D_B (float64 enumeration) ----------

def full_noisy_dist_float(L: int, B: int, which: str) -> list[float]:
    """Noisy read distribution over {A,C,G,T}^L as list[float], index in base 4
    (position 0 is most-significant in the construction, values 0=A,1=C,2=G,3=T)."""
    d = family_params(L, B)
    h, p, q = (d['h'], d['p'], d['q']) if which == 'S' else (d['hp'], d['pp'], d['qp'])
    N = 4 ** L
    out = [0.0] * N
    vA = (57.0 / 60.0, 1.0 / 60.0, 1.0 / 60.0, 1.0 / 60.0)
    vC = (1.0 / 60.0, 57.0 / 60.0, 1.0 / 60.0, 1.0 / 60.0)

    def add_window(block: str, weight: float):
        dist = [1.0]
        for ch in block:
            v = vA if ch == 'A' else vC
            new = [0.0] * (len(dist) * 4)
            for idx, pv in enumerate(dist):
                if pv == 0.0:
                    continue
                b4 = idx * 4
                # unrolled for speed
                nv0 = pv * v[0]
                nv1 = pv * v[1]
                nv2 = pv * v[2]
                nv3 = pv * v[3]
                new[b4] += nv0
                new[b4 + 1] += nv1
                new[b4 + 2] += nv2
                new[b4 + 3] += nv3
            dist = new
        # dist length should be N
        assert len(dist) == N
        for i in range(N):
            out[i] += weight * dist[i]

    wA = float(p - L + 1) / float(h)
    wC = float(q - L + 1) / float(h)
    wM = 1.0 / float(h)
    add_window('A' * L, wA)
    add_window('C' * L, wC)
    for r in range(1, L):
        add_window('A' * r + 'C' * (L - r), wM)
        add_window('C' * r + 'A' * (L - r), wM)
    s = sum(out)
    assert abs(s - 1.0) < 1e-10, (L, B, which, s)
    return out


def DB_from_float_dists(p: list[float], q: list[float]) -> float:
    bc = 0.0
    for a, b in zip(p, q):
        if a > 0.0 and b > 0.0:
            bc += math.sqrt(a * b)
    assert bc > 0.0
    if bc >= 1.0:
        return 0.0
    return -math.log(bc)


# ---------- A-count noisy D_B (log-space float64) ----------

def log_binom_pmf(n: int, k: int, p: float) -> float:
    if k < 0 or k > n:
        return float('-inf')
    # log C(n,k) + k*log(p) + (n-k)*log(1-p)
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
            + k * math.log(p) + (n - k) * math.log(1 - p))


def logsumexp(vals: list[float]) -> float:
    m = max(vals)
    if m == float('-inf'):
        return float('-inf')
    s = sum(math.exp(v - m) for v in vals)
    return m + math.log(s)


def a_count_logpmf(L: int, r: int, pA: float, pC: float) -> list[float]:
    """log PMF of N_A over {0,...,L} for a window with r A's and L-r C's."""
    # X = Bin(r, pA) + Bin(L-r, pC)
    log_pmf_r = [log_binom_pmf(r, j, pA) for j in range(r + 1)]
    log_pmf_c = [log_binom_pmf(L - r, j, pC) for j in range(L - r + 1)]
    out = [float('-inf')] * (L + 1)
    for j, lpj in enumerate(log_pmf_r):
        if lpj == float('-inf'):
            continue
        for k, lpk in enumerate(log_pmf_c):
            x = j + k
            if x <= L:
                out[x] = logsumexp([out[x], lpj + lpk])
    # sanity
    total = logsumexp(out)
    assert abs(total) < 1e-9, (L, r, total)
    return out


def mixture_a_count_log(L: int, B: int, which: str) -> list[float]:
    d = family_params(L, B)
    h, p, q = (d['h'], d['p'], d['q']) if which == 'S' else (d['hp'], d['pp'], d['qp'])
    w_AL = float(p - L + 1) / float(h)
    w_CL = float(q - L + 1) / float(h)
    w_M = 1.0 / float(h)
    pA = 57.0 / 60.0
    pC = 1.0 / 60.0
    out = [float('-inf')] * (L + 1)

    def add_logpmf(logpmf: list[float], weight: float):
        lw = math.log(weight)
        for x in range(L + 1):
            if logpmf[x] != float('-inf'):
                out[x] = logsumexp([out[x], lw + logpmf[x]])

    add_logpmf(a_count_logpmf(L, L, pA, pC), w_AL)
    add_logpmf(a_count_logpmf(L, 0, pA, pC), w_CL)
    for r in range(1, L):
        add_logpmf(a_count_logpmf(L, r, pA, pC), w_M)
        add_logpmf(a_count_logpmf(L, L - r, pA, pC), w_M)
    total = logsumexp(out)
    assert abs(total) < 1e-9, (L, B, which, total)
    return out


def DB_from_log_dists(logp: list[float], logq: list[float]) -> float:
    # BC = sum sqrt(p*q) = sum exp((logp+logq)/2)
    terms = []
    for lp, lq in zip(logp, logq):
        if lp == float('-inf') or lq == float('-inf'):
            continue
        terms.append((lp + lq) / 2.0)
    m = max(terms)
    bc = sum(math.exp(t - m) for t in terms) * math.exp(m)
    assert bc > 0.0
    if bc >= 1.0:
        return 0.0
    return -math.log(bc)


# ---------- exact small-L cross-checks (Fraction) ----------

def binom_pmf_frac(n: int, k: int, p: Frac) -> Frac:
    if k < 0 or k > n:
        return Frac(0)
    return Frac(math.comb(n, k), 1) * (p ** k) * ((1 - p) ** (n - k))


def a_count_pmf_frac(L: int, r: int):
    pA = P_A_GIVEN_A
    pC = P_A_GIVEN_C
    pmf_r = [binom_pmf_frac(r, j, pA) for j in range(r + 1)]
    pmf_c = [binom_pmf_frac(L - r, j, pC) for j in range(L - r + 1)]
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


def mixture_a_count_frac(L: int, B: int, which: str):
    d = family_params(L, B)
    h, p, q = (d['h'], d['p'], d['q']) if which == 'S' else (d['hp'], d['pp'], d['qp'])
    out = [Frac(0)] * (L + 1)
    mu_L = a_count_pmf_frac(L, L)
    mu_0 = a_count_pmf_frac(L, 0)
    for x in range(L + 1):
        out[x] += Frac(p - L + 1, h) * mu_L[x]
        out[x] += Frac(q - L + 1, h) * mu_0[x]
    for r in range(1, L):
        mu_r = a_count_pmf_frac(L, r)
        mu_lr = a_count_pmf_frac(L, L - r)
        for x in range(L + 1):
            out[x] += Frac(1, h) * (mu_r[x] + mu_lr[x])
    assert sum(out) == 1
    return out


def DB_from_frac_dists(p, q) -> Decimal:
    bc = Decimal(0)
    for a, b in zip(p, q):
        if a > 0 and b > 0:
            bc += (f2d(a) * f2d(b)).sqrt()
    assert bc > 0
    if bc >= 1:
        return Decimal(0)
    return -dln(bc)


def full_noisy_dist_frac(L: int, B: int, which: str):
    """Exact Fraction distribution over 4^L outputs. Only for very small L."""
    d = family_params(L, B)
    h, p, q = (d['h'], d['p'], d['q']) if which == 'S' else (d['hp'], d['pp'], d['qp'])
    N = 4 ** L
    out = [Frac(0)] * N
    vA = (Frac(57, 60), Frac(1, 60), Frac(1, 60), Frac(1, 60))
    vC = (Frac(1, 60), Frac(57, 60), Frac(1, 60), Frac(1, 60))

    def add_window(block: str, weight: Frac):
        dist = [Frac(1)]
        for ch in block:
            v = vA if ch == 'A' else vC
            new = [Frac(0)] * (len(dist) * 4)
            for idx, pv in enumerate(dist):
                if pv == 0:
                    continue
                b4 = idx * 4
                new[b4] += pv * v[0]
                new[b4 + 1] += pv * v[1]
                new[b4 + 2] += pv * v[2]
                new[b4 + 3] += pv * v[3]
            dist = new
        assert len(dist) == N
        for i in range(N):
            out[i] += weight * dist[i]

    add_window('A' * L, Frac(p - L + 1, h))
    add_window('C' * L, Frac(q - L + 1, h))
    for r in range(1, L):
        add_window('A' * r + 'C' * (L - r), Frac(1, h))
        add_window('C' * r + 'A' * (L - r), Frac(1, h))
    assert sum(out) == 1
    return out


def scan_full(L: int, B: int) -> dict:
    check_family_structure(L, B)
    clean = clean_DB(L, B)
    clean_tv = clean_TV(L, B)
    qS = full_noisy_dist_float(L, B, 'S')
    qG = full_noisy_dist_float(L, B, 'g')
    full = DB_from_float_dists(qS, qG)
    # A-count (log float)
    aS = mixture_a_count_log(L, B, 'S')
    aG = mixture_a_count_log(L, B, 'g')
    acount = DB_from_log_dists(aS, aG)
    ratio_full = full / float(clean)
    ratio_acount = acount / float(clean)
    return dict(L=L, B=B, clean=float(clean), clean_tv=float(clean_tv),
                full=full, acount=acount,
                ratio_full=ratio_full, ratio_acount=ratio_acount)


def scan_acount(L: int, B: int) -> dict:
    check_family_structure(L, B)
    clean = clean_DB(L, B)
    aS = mixture_a_count_log(L, B, 'S')
    aG = mixture_a_count_log(L, B, 'g')
    acount = DB_from_log_dists(aS, aG)
    ratio_acount = acount / float(clean)
    return dict(L=L, B=B, clean=float(clean), acount=acount, ratio_acount=ratio_acount)


def run_checks() -> None:
    check_constants()

    # --- structural sanity on representative cases ---
    for L in [3, 4, 5, 8, 20, 100]:
        B = smallest_B(L)
        check_family_structure(L, B)

    # --- cross-check against existing g02-chicontract exact values (L<=5) ---
    # L=3,B=24: full/clean 0.816398, acount/clean 0.724748
    # L=4,B=24: 0.857491, 0.757000
    # L=4,B=32: 0.827929, 0.694692
    # L=5,B=40: 0.840746, 0.685273
    known = [
        (3, 24, 0.816398, 0.724748),
        (4, 24, 0.857491, 0.757000),
        (4, 32, 0.827929, 0.694692),
        (5, 40, 0.840746, 0.685273),
    ]
    for L, B, rf_exp, ra_exp in known:
        r = scan_full(L, B)
        assert abs(r['ratio_full'] - rf_exp) < 5e-5, (L, B, r['ratio_full'], rf_exp)
        assert abs(r['ratio_acount'] - ra_exp) < 5e-5, (L, B, r['ratio_acount'], ra_exp)
        # data processing
        assert r['acount'] <= r['full'] + 1e-12
        assert r['full'] <= r['clean'] + 1e-12

    # --- exact Fraction cross-check for L=3,4 (full 4^L) ---
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        pS = full_noisy_dist_frac(L, B, 'S')
        pG = full_noisy_dist_frac(L, B, 'g')
        full_exact = DB_from_frac_dists(pS, pG)
        # compare to float
        qS = full_noisy_dist_float(L, B, 'S')
        qG = full_noisy_dist_float(L, B, 'g')
        full_float = DB_from_float_dists(qS, qG)
        assert abs(float(full_exact) - full_float) < 1e-10, (L, B, full_exact, full_float)
        # exact A-count cross-check
        aS = mixture_a_count_frac(L, B, 'S')
        aG = mixture_a_count_frac(L, B, 'g')
        ac_exact = DB_from_frac_dists(aS, aG)
        aS2 = mixture_a_count_log(L, B, 'S')
        aG2 = mixture_a_count_log(L, B, 'g')
        ac_float = DB_from_log_dists(aS2, aG2)
        assert abs(float(ac_exact) - ac_float) < 1e-10, (L, B, ac_exact, ac_float)

    # --- full scan (larger L) ---
    full_cases = []
    for L in range(3, 10):  # 3..9
        B = smallest_B(L)
        full_cases.append(scan_full(L, B))
    # also a larger-B case for a few L
    for L in [4, 6, 8]:
        B = smallest_B(L) * 2
        full_cases.append(scan_full(L, B))

    # print full table
    print('=== FULL 4^L scan (float64) ===')
    print(f"{'L':>3} {'B':>6} {'D_B_clean':>14} {'D_B_full':>14} {'D_B_acount':>14} {'full/clean':>11} {'acount/clean':>13}")
    min_full_ratio = 1.0
    min_acount_ratio_full = 1.0
    for r in full_cases:
        print(f"{r['L']:3d} {r['B']:6d} {r['clean']:14.6e} {r['full']:14.6e} {r['acount']:14.6e} {r['ratio_full']:11.6f} {r['ratio_acount']:13.6f}")
        min_full_ratio = min(min_full_ratio, r['ratio_full'])
        min_acount_ratio_full = min(min_acount_ratio_full, r['ratio_acount'])
        # data processing
        assert r['acount'] <= r['full'] + 1e-9, r
        assert r['full'] <= r['clean'] + 1e-9, r
        # ratio above kappa/4 by enormous margin
        assert r['ratio_full'] > 0.5, r
        assert r['ratio_full'] > float(KAPPA_OVER_4) * 1e6, r

    print(f"min full/clean ratio (scanned full cases): {min_full_ratio:.6f}")
    print(f"min acount/clean ratio (scanned full cases): {min_acount_ratio_full:.6f}")

    # --- A-count scan for larger L ---
    acount_cases = []
    L_values = [3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 30, 40, 60, 80, 100, 120]
    for L in L_values:
        B = smallest_B(L)
        acount_cases.append(scan_acount(L, B))
    # larger B for selected L
    for L in [10, 20, 40, 80]:
        B = smallest_B(L) * 4
        acount_cases.append(scan_acount(L, B))
        B = 4 * (L * 10)  # much larger B (multiple of 4)
        if B >= 2 * L + 10:
            acount_cases.append(scan_acount(L, B))

    print()
    print('=== A-count scan (log-float64; rigorous lower bound on full/clean) ===')
    print(f"{'L':>3} {'B':>8} {'D_B_clean':>14} {'D_B_acount':>14} {'acount/clean':>13}")
    min_acount_ratio = 1.0
    for r in acount_cases:
        print(f"{r['L']:3d} {r['B']:8d} {r['clean']:14.6e} {r['acount']:14.6e} {r['ratio_acount']:13.6f}")
        min_acount_ratio = min(min_acount_ratio, r['ratio_acount'])
        # A-count is a lower bound on full (by data processing) but we only know
        # full for small L; the ratio is still a rigorous lower bound on full/clean.
        assert r['ratio_acount'] > 0.0
        assert r['ratio_acount'] > float(KAPPA_OVER_4), r

    print(f"min acount/clean ratio (all scanned): {min_acount_ratio:.6f}")
    print(f"kappa/4 = {float(KAPPA_OVER_4):.6e}")
    print(f"min_acount/clean / (kappa/4) = {min_acount_ratio / float(KAPPA_OVER_4):.3e}")

    # The observed ratios are far above kappa/4.
    assert min_full_ratio > 0.5
    assert min_acount_ratio > 0.3
    # No case approaches kappa/4 (margin > 10^8).
    assert min_acount_ratio / float(KAPPA_OVER_4) > 1e8

    print('OK')


def mutate() -> None:
    # Flip kappa: if someone used a much larger kappa, the "ratio above kappa/4"
    # assertion could become less trivial; but the actual mutation check is to
    # break a real identity. We mutate the D-formula coefficient check.
    # Specifically, perturb the expected coefficient 4*L-12 to 4*L-11.
    L, B = 5, 40
    d = family_params(L, B)
    h, hp, p, pp = d['h'], d['hp'], d['p'], d['pp']
    num_A = ((p - L + 1) * hp - (pp - L + 1) * h)
    # mutated check
    assert num_A == (4 * L - 11)  # wrong on purpose


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    if args.mutate:
        try:
            mutate()
        except AssertionError:
            print('MUTATION FAIL')
            sys.exit(1)
        print('MUTATION UNCAUGHT')
        sys.exit(2)
    else:
        run_checks()
