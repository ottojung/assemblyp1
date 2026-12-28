#!/usr/bin/env python3
"""Finite/exact checks for spread-alllag-hL-506.md.

Stdlib only. Runs under `python3 -I`.
Exits 0 on success, 1 on any failure.  --mutate flips one assertion.
"""
from __future__ import annotations

import argparse
import itertools
from fractions import Fraction
from math import log

# Channel / chi constants (epsilon = 1/20, symmetric substitution on DNA, |A|=4).
P_BG = Fraction(1, 20)
P_DEF = Fraction(59, 60)
A = Fraction(57, 56)        # chi when marked
B = Fraction(-3, 56)        # chi when unmarked
S0 = Fraction(171, 3136)    # E[chi^2 | bg]
S1 = Fraction(3195, 3136)   # E[chi^2 | def]


def chi(z: int) -> Fraction:
    return A if z else B


def x_d(zvec: list[int], d: int) -> Fraction:
    L = len(zvec)
    return sum(chi(zvec[j]) * chi(zvec[(j + d) % L]) for j in range(L))


def c_p(defects: set[int], L: int, d: int) -> int:
    return sum(1 for x in defects if (x + d) % L in defects)


def all_binary(L: int):
    for bits in itertools.product([0, 1], repeat=L):
        yield list(bits)


def channel_prob(zvec: list[int], defects: set[int]) -> Fraction:
    p = Fraction(1, 1)
    for j, z in enumerate(zvec):
        pz = P_DEF if j in defects else P_BG
        p *= pz if z else (1 - pz)
    return p


def expected_xd(L: int, defects: set[int], d: int) -> Fraction:
    mean = Fraction(0, 1)
    for zvec in all_binary(L):
        mean += channel_prob(zvec, defects) * x_d(zvec, d)
    return mean


def profile(defects: set[int], L: int) -> dict[int, int]:
    return {d: c_p(defects, L, d) for d in range(1, L)}


def err(bar: dict[int, Fraction], prof: dict[int, int]) -> Fraction:
    return max(abs(bar[d] - Fraction(prof[d], 1)) for d in prof)


def sep(prof_p: dict[int, int], other_profiles: list[dict[int, int]]) -> int:
    best = None
    for q in other_profiles:
        m = max(abs(prof_p[d] - q[d]) for d in prof_p)
        best = m if best is None else min(best, m)
    assert best is not None
    return best


def alllag_certificate(bar: dict[int, Fraction], cand: dict[int, int],
                       other_profiles: list[dict[int, int]], gamma: Fraction) -> tuple[bool, Fraction, int]:
    e = err(bar, cand)
    s = sep(cand, other_profiles)
    return (e < gamma / 2 and Fraction(s, 1) >= gamma), e, s


def check_constants() -> None:
    assert P_BG == Fraction(3, 60)
    assert P_DEF == Fraction(59, 60)
    # means
    assert P_BG * A + (1 - P_BG) * B == 0
    assert P_DEF * A + (1 - P_DEF) * B == 1
    # second moments
    assert P_BG * A * A + (1 - P_BG) * B * B == S0
    assert P_DEF * A * A + (1 - P_DEF) * B * B == S1


def check_mean_identity_small() -> None:
    # Lemma 1 / inherited: E[X_d|R] = c_P(d). Exhaustive small channels.
    for L, defects in [(5, {0, 2}), (7, {0, 3}), (7, {0, 1, 3})]:
        for d in range(1, L):
            assert expected_xd(L, defects, d) == Fraction(c_p(defects, L, d), 1)


def two_defect_family(L: int) -> list[set[int]]:
    assert L % 2 == 1 and L >= 5
    return [{0, d0} for d0 in range(1, (L - 1) // 2 + 1)]


def check_family_separation() -> None:
    # Corollary 2a profile separation: sep=1 for distinct two-defect members.
    for L in [5, 7, 11, 17, 31, 401]:
        fam = two_defect_family(L)
        profs = [profile(p, L) for p in fam]
        for i, p in enumerate(profs):
            others = profs[:i] + profs[i + 1:]
            assert sep(p, others) == 1
            # explicit witness: unique lag coordinate
            d0 = i + 1
            assert p[d0] == 1
            assert all(q[d0] == 0 for q in others)


def check_certificate_pass_fail() -> None:
    L = 11
    gamma = Fraction(1, 1)
    fam = two_defect_family(L)
    profs = {tuple(sorted(p)): profile(p, L) for p in fam}

    P = {0, 3}
    cP = profs[tuple(sorted(P))]
    others_P = [profs[k] for k in profs if k != tuple(sorted(P))]

    # PASS witness: exact profile as sample mean.
    bar_exact = {d: Fraction(cP[d], 1) for d in cP}
    ok, e, s = alllag_certificate(bar_exact, cP, others_P, gamma)
    assert ok is True
    assert e == 0
    assert s == 1

    # Nearest wrong candidate is separated above gamma/2.
    Q = {0, 1}
    cQ = profs[tuple(sorted(Q))]
    assert err(bar_exact, cQ) == 1
    assert err(bar_exact, cQ) > gamma / 2

    # FAIL witness: wrong candidate evaluated as candidate.
    others_Q = [profs[k] for k in profs if k != tuple(sorted(Q))]
    ok_q, e_q, s_q = alllag_certificate(bar_exact, cQ, others_Q, gamma)
    assert ok_q is False
    assert e_q == 1
    assert s_q == 1  # family still separated; the sample is wrong for Q

    # FAIL witness: null-like sample.
    bar_null = {d: Fraction(0, 1) for d in cP}
    ok_n, e_n, s_n = alllag_certificate(bar_null, cP, others_P, gamma)
    assert ok_n is False
    assert e_n == 1
    assert s_n == 1

    # A borderline FAIL: error exactly gamma/2.
    bar_border = dict(bar_exact)
    bar_border[3] = Fraction(1, 2)  # distance 1/2 at true lag
    ok_b, e_b, _s_b = alllag_certificate(bar_border, cP, others_P, gamma)
    assert e_b == Fraction(1, 2)
    assert ok_b is False  # strict inequality required


def check_separation_implication() -> None:
    # Lemma 2 finite logical check.
    L = 17
    gamma = Fraction(1, 1)
    fam = two_defect_family(L)
    profs = [profile(p, L) for p in fam]
    P = profs[4]  # d0=5
    others = profs[:4] + profs[5:]
    # construct a PASSing sample: within gamma/4 of P
    bar = {d: Fraction(P[d], 1) + Fraction(1, 8) * Fraction((-1) ** d, 5) for d in P}
    assert err(bar, P) < gamma / 2
    assert sep(P, others) >= 1
    ok, e, s = alllag_certificate(bar, P, others, gamma)
    assert ok is True
    # implication: every other candidate is > gamma/2 away
    for q in others:
        d_witness = max(P.keys(), key=lambda d, q=q: abs(P[d] - q[d]))
        assert abs(P[d_witness] - q[d_witness]) >= s
        lhs = abs(bar[d_witness] - q[d_witness])
        rhs_gap = abs(P[d_witness] - q[d_witness]) - abs(bar[d_witness] - P[d_witness])
        assert lhs >= rhs_gap
        assert rhs_gap > gamma - gamma / 2
        assert err(bar, q) > gamma / 2
        assert err(bar, q) > e


def check_direct_cost_and_obstruction() -> None:
    # Lemma 4 / Obstruction 5 arithmetic.
    for L in [5, 11, 401]:
        m_u = L - 1  # all nonzero directed lags
        direct_cost_per_read = m_u * L  # one O(L) pass per lag
        assert direct_cost_per_read == (L - 1) * L
        n = 7 * L  # illustrative O(L) read count
        assert n * direct_cost_per_read == 7 * L * (L - 1) * L  # O(nL^2)

    # Inherited direct-route SNR/read-budget boundary.
    C = 15000
    u = 3
    delta = Fraction(1, 8)
    # small L: obstruction not active numerically but cost is still O(L^2)
    L = 401
    m_u = (L - 1) // 2
    T = 2 * log(float(m_u) / float(delta))
    n_reads = C * L * (u + log(L))
    R_star = L * float(S0 * S0) * T
    k_needed = (m_u * R_star) / n_reads
    assert 0 < k_needed < 0.01
    assert m_u * L == 200 * 401  # all-lag direct cost per read
    # large L: fixed k insufficient
    L = 10**7 + 19
    m_u = (L - 1) // 2
    T = 2 * log(float(m_u) / float(delta))
    n_reads = C * L * (u + log(L))
    R_star = L * float(S0 * S0) * T
    k_needed = (m_u * R_star) / n_reads
    assert k_needed > 1.8


def run_all(mutated: bool = False) -> None:
    check_constants()
    check_mean_identity_small()
    check_family_separation()
    check_certificate_pass_fail()
    check_separation_implication()
    check_direct_cost_and_obstruction()
    if mutated:
        # Flip the key separation implication: claim a wrong candidate passes.
        L = 11
        gamma = Fraction(1, 1)
        fam = two_defect_family(L)
        profs = {tuple(sorted(p)): profile(p, L) for p in fam}
        P = {0, 3}
        cP = profs[tuple(sorted(P))]
        others_Q = [profs[k] for k in profs if k != tuple(sorted({0, 1}))]
        bar_exact = {d: Fraction(cP[d], 1) for d in cP}
        cQ = profs[tuple(sorted({0, 1}))]
        ok_q, _, _ = alllag_certificate(bar_exact, cQ, others_Q, gamma)
        assert ok_q is True  # intentionally false


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        run_all(mutated=args.mutate)
    except Exception as e:
        print(f"verify_506_spread_alllag_hL: FAIL: {e}")
        raise SystemExit(1)
    print("verify_506_spread_alllag_hL: OK")


if __name__ == "__main__":
    main()
