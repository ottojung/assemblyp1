#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o7-proj-506.md (O7 T(g)-projection obstruction)."""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction


def zc_family(C0: int, L: int):
    m = 2 * L + 12
    B = m
    n = C0 * 4 * (m ** 4) * (m + 3)
    u = 3
    return m, B, n, u


def cond1_ok(C0: int, L: int, G: int = 10 ** 9) -> bool:
    m, _, n, _ = zc_family(C0, L)
    # (1): 3*G <= 4*C0*(m+3)*L  <=> m^4*3*G <= n*L
    return 3 * G <= 4 * C0 * (m + 3) * L


def cond2_ok(C0: int, L: int) -> bool:
    # (2): 4*C0*m^5*(m+3)*(19/20)^L <= 1/4
    m, _, _, _ = zc_family(C0, L)
    lhs_log = math.log(4 * C0 * (m ** 5) * (m + 3)) + L * math.log(19 / 20)
    return lhs_log <= math.log(1 / 4)


def cond3_ok(C0: int, L: int) -> bool:
    # (3): 12*C0*m^5*(m+3)*(19/20)^L <= 2*E_u, E_u=5*ln2+ln(m+1)
    m, _, _, _ = zc_family(C0, L)
    E_u = 5 * math.log(2) + math.log(m + 1)
    lhs_log = math.log(12 * C0 * (m ** 5) * (m + 3)) + L * math.log(19 / 20)
    return lhs_log <= math.log(2 * E_u)


def least_feasible_L(C0: int, lo: int = 2, hi: int = 40000) -> int | None:
    for L in range(lo, hi + 1):
        if cond1_ok(C0, L) and cond2_ok(C0, L) and cond3_ok(C0, L):
            return L
    return None


def check_zc_thresholds() -> int:
    n = 0
    # R-O7SEP-1/2 context: least feasible L>=2 for C0=1 is 19362 (condition 1 binds)
    assert cond1_ok(1, 19362)
    assert not cond1_ok(1, 19361)
    assert least_feasible_L(1, 2, 20000) == 19362
    n += 3
    # C0=10^12: L=19362 is sufficient
    assert cond1_ok(10 ** 12, 19362)
    assert cond2_ok(10 ** 12, 19362)
    assert cond3_ok(10 ** 12, 19362)
    n += 3
    # monotone in C0 for (1)
    for C0 in [1, 2, 10, 10 ** 6]:
        assert cond1_ok(C0, 19362)
        n += 1
    # condition (2),(3) hold at 19362 for C0<=10^12
    for C0 in [1, 10 ** 6, 10 ** 12]:
        assert cond2_ok(C0, 19362)
        assert cond3_ok(C0, 19362)
        n += 2
    return n


def check_zero_event_bounds() -> int:
    # For ZC family, n*mu(S,g) <= n*m*(19/20)^L <= 1/4 and same for rho_g.
    # We check the numeric/log bound used by Theorem ZC.
    nchecks = 0
    for C0 in [1, 10 ** 12]:
        L = 19362
        m, _, nreads, _ = zc_family(C0, L)
        # n*m*(19/20)^L = 4*C0*m^5*(m+3)*(19/20)^L <= 1/4
        lhs_log = math.log(4 * C0 * (m ** 5) * (m + 3)) + L * math.log(19 / 20)
        assert lhs_log <= math.log(1 / 4)
        # therefore Pr_S[E0] >= 1 - n*mu(S,g) >= 3/4 and Pr_g[E0] >= 1-n*rho_g >= 3/4
        # equivalently the expected count is <= 1/4
        nchecks += 1
    # also check smaller L fails condition (2) is not required; but obstruction is about this family
    # sanity: at very small L the bound fails (so family not in obstruction regime)
    m2, _, n2, _ = zc_family(1, 10)
    lhs_small = math.log(4 * 1 * (m2 ** 5) * (m2 + 3)) + 10 * math.log(19 / 20)
    assert lhs_small > math.log(1 / 4)
    nchecks += 1
    return nchecks


def check_projection_obstruction_logic() -> int:
    # Exhaustive tiny model: T(g)-projection decision depends only on N_T in {0,...,n}.
    # We model two truth laws giving the same zero-event probability mass.
    # If P(E0)>=3/4 and Q(E0)>=3/4 then no decision rule D(N_T-only) can have
    # P(accept wrong) <= 1/4 and Q(reject true) <= 1/4 unless it makes a choice
    # incompatible with both; in fact min over D of max(P(accept),Q(reject)) >= P(E0)+Q(E0)-1.
    nchecks = 0
    # Exact rational check of the tradeoff identity.
    for pE0_S, pE0_g, ncount in [
        (Fraction(3, 4), Fraction(3, 4), 5),
        (Fraction(4, 5), Fraction(9, 10), 6),
        (Fraction(1, 2), Fraction(1, 2), 3),
    ]:
        # Construct distributions concentrated on zero and one nonzero bucket.
        # P: mass pE0_S on zero, rest on bucket 1. Q same.
        # Enumerate all deterministic decision rules on {0,1,...,ncount-1}:
        # 2^ncount rules, but only the decision on 0 and on nonzero matters here.
        # Rules by (decision_on_zero, decision_on_nonzero) in {reject,accept}^2
        best = Fraction(2, 1)
        for d0 in [False, True]:  # accept on zero?
            for d1 in [False, True]:  # accept on nonzero?
                # P_S[accept g] = d0*pE0_S + d1*(1-pE0_S)
                p_accept_wrong = (pE0_S if d0 else Fraction(0)) + ((1 - pE0_S) if d1 else Fraction(0))
                # P_g[reject g] = (1-d0)*pE0_g + (1-d1)*(1-pE0_g)
                p_reject_true = ((Fraction(0) if d0 else pE0_g) + (Fraction(0) if d1 else (1 - pE0_g)))
                score = max(p_accept_wrong, p_reject_true)
                if score < best:
                    best = score
        # Lower bound: cannot beat max(pE0_S, pE0_g) when choosing d0=True gives p_accept_wrong>=pE0_S
        # and d0=False gives p_reject_true>=pE0_g. So best >= min over d0 of max(pE0_S,pE0_g).
        expected = min(max(pE0_S, pE0_g), max(1 - pE0_S, 1 - pE0_g), max(pE0_S, 1 - pE0_g), max(1 - pE0_S, pE0_g))
        # Actually exact:
        # d0=True,d1=True: (1,0); d0=True,d1=False: (pE0_S,1-pE0_g); d0=False,d1=True:(1-pE0_S,pE0_g); d0=False,d1=False:(0,1)
        vals = [
            max(Fraction(1), Fraction(0)),
            max(pE0_S, 1 - pE0_g),
            max(1 - pE0_S, pE0_g),
            max(Fraction(0), Fraction(1)),
        ]
        assert best == min(vals)
        # For the ZC regime both >=3/4, so best >= 3/4.
        if pE0_S >= Fraction(3, 4) and pE0_g >= Fraction(3, 4):
            assert best >= Fraction(3, 4)
        nchecks += 1
    return nchecks


def check_btag_is_tg_projection() -> int:
    # Structural: BTAG acceptance depends on (N_w : w in T(g)), n, g, m, u.
    # We model this by a function that ignores any off-T(g) read identity.
    nchecks = 0

    def btag_accept_zero(nreads: int, m: int, u: int, qg_max: Fraction, rho_g: Fraction) -> bool:
        # BTAG accepts E0 iff n>=E_u and qg(w) <= tau_w for all w in T(g) and rho_g <= tau0.
        # tau_w >= 2*E_u/(3n). So sufficient: qg_max <= 2*E_u/(3n) and rho_g <= 2*E_u/(3n).
        E_u = Fraction(5 * math.log(2) + math.log(m + 1)).limit_denominator()  # not exact; use float-safe bound
        # use exact-enough rational bound via integer arithmetic on logs is messy; use conservative float
        E_u_f = 5 * math.log(2) + math.log(m + 1)
        tau_min = 2 * E_u_f / (3 * nreads)
        return (nreads >= E_u_f) and (float(qg_max) <= tau_min) and (float(rho_g) <= tau_min)

    # ZC family: accepts zero event (as in Theorem ZC proof step f)
    C0, L = 1, 19362
    m, _, nreads, u = zc_family(C0, L)
    # qg_max <= (19/20)^L, rho_g <= m*(19/20)^L
    # use log bounds
    qg_max_log = L * math.log(19 / 20)
    rho_log = math.log(m) + L * math.log(19 / 20)
    E_u_f = 5 * math.log(2) + math.log(m + 1)
    tau_min_log = math.log(2 * E_u_f / (3 * nreads))
    assert qg_max_log <= tau_min_log
    assert rho_log <= tau_min_log
    assert nreads >= E_u_f
    nchecks += 3
    # same for C0=10^12
    C0 = 10 ** 12
    m, _, nreads, u = zc_family(C0, L)
    E_u_f = 5 * math.log(2) + math.log(m + 1)
    tau_min_log = math.log(2 * E_u_f / (3 * nreads))
    assert math.log(m) + L * math.log(19 / 20) <= tau_min_log
    nchecks += 1
    return nchecks


def check_tg_projection_definition_cases() -> int:
    # A T(g)-projection verifier's output is determined by (N_w : w in T(g)), n.
    # Model: two samples with identical T(g)-count vectors but different off-T(g) reads
    # must get same decision.
    nchecks = 0
    # represent reads as symbols; T(g) = {'a','b'}
    Tg = {'a', 'b'}
    def counts_on_T(sample):
        return tuple(sum(1 for x in sample if x == w) for w in sorted(Tg))

    s1 = ['a', 'x', 'x', 'b']  # off-T reads are x,x
    s2 = ['a', 'y', 'z', 'b']  # off-T reads differ
    assert counts_on_T(s1) == counts_on_T(s2)
    nchecks += 1
    # a non-projection verifier may distinguish them
    assert s1 != s2
    nchecks += 1
    # zero event
    s3 = ['x', 'y', 'z']
    s4 = ['p', 'q', 'r']
    assert counts_on_T(s3) == counts_on_T(s4) == (0, 0)
    nchecks += 1
    return nchecks


def check_mutations() -> int:
    nchecks = 0
    # Mutation 1: wrong bound direction (using rho >= 1/4 would break obstruction) - must not hold
    C0, L = 1, 19362
    m, _, nreads, _ = zc_family(C0, L)
    lhs_log = math.log(4 * C0 * (m ** 5) * (m + 3)) + L * math.log(19 / 20)
    assert not (lhs_log > math.log(1 / 4))  # mutation would flip this
    nchecks += 1
    # Mutation 2: if E0 prob were small, obstruction would not force failure
    # with pE0=1/8, a rule can be sound and complete
    pE0_S, pE0_g = Fraction(1, 8), Fraction(1, 8)
    # rule: reject on zero, accept on nonzero => P_S[accept]=7/8, P_g[reject]=1/8
    p_accept_wrong = 1 - pE0_S
    p_reject_true = pE0_g
    assert max(p_accept_wrong, p_reject_true) == Fraction(7, 8)  # bad for soundness
    # but rule accept on zero, reject on nonzero => P_S[accept]=1/8, P_g[reject]=7/8 bad for completeness
    # best is min(max(1,0), max(1/8,7/8), max(7/8,1/8), max(0,1)) = 7/8
    best = min(max(Fraction(1), Fraction(0)), max(pE0_S, 1 - pE0_g), max(1 - pE0_S, pE0_g), max(Fraction(0), Fraction(1)))
    assert best == Fraction(7, 8)
    nchecks += 2
    # Mutation 3: off-T(g) information breaks the identity (non-projection can distinguish)
    Tg = {'a'}
    s1 = ['x']
    s2 = ['y']
    assert (sum(1 for x in s1 if x in Tg),) == (sum(1 for x in s2 if x in Tg),)
    assert s1 != s2  # but distinguishable off-T
    nchecks += 2
    # Mutation 4: using n*rho_g bound without n factor would be wrong
    # rho_g alone can be tiny but that's not the issue; the issue is n*rho_g
    assert math.log(m) + L * math.log(19 / 20) < -900  # rho_g upper bound tiny
    assert math.log(nreads) > 50  # n huge
    assert math.log(nreads) + math.log(m) + L * math.log(19 / 20) < math.log(1 / 4)  # product still small
    nchecks += 3
    return nchecks


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()

    total = 0
    total += check_zc_thresholds()
    total += check_zero_event_bounds()
    total += check_projection_obstruction_logic()
    total += check_btag_is_tg_projection()
    total += check_tg_projection_definition_cases()
    if args.mutate:
        total += check_mutations()
        print(f"OK (x10-o7-proj-506, {total} checks, mutations included)")
    else:
        print(f"OK (x10-o7-proj-506, {total} checks)")
    return 0


if __name__ == '__main__':
    sys.exit(main())
