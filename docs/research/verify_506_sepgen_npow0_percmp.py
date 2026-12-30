#!/usr/bin/env python3
"""Self-contained check for docs/research/sepgen-npow0-percmp-506.md (R-SEPG-4 / NPOW0).

Packages the per-comparison bound needed by near-power-proposer-506.md Theorem NP0:
for epsilon=1/20, B=L, h=L, L>=31, D>=tau_0(L),
  p_cmp(L,D) <= p_cmp(L,tau_0(L)) <= 1/(1000*L).
L<=30 is vacuous. No milestone-2 closure claim.
"""
from __future__ import annotations

import argparse
import math
import os

P0 = 29 / 300
LAM = 14 / 15
LAM2 = LAM * LAM
Q1 = P0 + LAM2
U0 = 0.86397  # analytic maximizer upper region split (r4close)


def tau0(L: int) -> int:
    return (
        math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355))
        + math.ceil(math.log(8 * L) / 1.255)
    )


def kl_bernoulli(p: float, q: float) -> float:
    if not (0 < p < 1 and 0 < q < 1):
        raise ValueError((p, q))
    return p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q))


def Ec(L: int, D: int) -> float:
    eps = LAM2 * D / (2 * L)
    p = P0 + eps
    if p >= 1:
        return float("inf")
    return L * kl_bernoulli(p, P0)


def Ew(L: int, D: int) -> float:
    # Chernoff for X_D~Bin(D,q1), Y~Bin(L-D,p0), threshold T_th=p0*L+LAM2*D/2.
    # log M_{X_D+Y}(-s) = D*log(1-q1+q1*e^-s) + (L-D)*log(1-p0+p0*e^-s).
    # E = -s*T_th - log M(-s), with optimal s>0.
    # Use the same closed-form parameterization as sepgen notes/verifiers:
    # let x = e^-s in (0,1), solve score equation for x via binary search on E(s).
    # Equivalent direct formula: s = log((q1*(D*p0 + ...))) form is messy; use
    # numerical maximization over s>=0 (monotone score / unimodal).
    T = P0 * L + LAM2 * D / 2
    # maximize g(s) = s*T - D*log(1-q1+q1*e^s?) not right sign; use standard:
    # Pr(S <= T) <= exp(s*T + logM(-s)), minimize over s>=0.
    # logM(-s) = D*log(1-q1+q1*e^{-s}) + (L-D)*log(1-p0+p0*e^{-s})
    lo, hi = 0.0, 20.0
    for _ in range(140):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if f_Ew(L, D, T, m1) > f_Ew(L, D, T, m2):
            lo = m1
        else:
            hi = m2
    s = (lo + hi) / 2
    return -f_Ew(L, D, T, s)


def f_Ew(L: int, D: int, T: float, s: float) -> float:
    # return log bound exponent (negative is good): s*T + logM(-s)
    if s == 0:
        # derivative at 0 is T - E[score] = p0*L + lam2*D/2 - (D*q1 + (L-D)*p0)
        # = lam2*D/2 - lam2*D = -lam2*D/2 < 0, so minimum not at 0
        pass
    ems = math.exp(-s)
    logM = D * math.log(1 - Q1 + Q1 * ems) + (L - D) * math.log(1 - P0 + P0 * ems)
    return s * T + logM


def p_cmp(L: int, D: int) -> float:
    return math.exp(-Ec(L, D)) + L * math.exp(-Ew(L, D))


def check_constants() -> None:
    assert abs(P0 - 29 / 300) < 1e-15
    assert abs(LAM - 14 / 15) < 1e-15
    assert abs(LAM2 - 196 / 225) < 1e-15
    assert abs(Q1 - 871 / 900) < 1e-15
    # tau0 sanity
    assert tau0(31) == 24
    assert tau0(35) == 25
    assert tau0(64) == 34
    # vacuity boundary
    assert tau0(30) > 3 * 30 * 30 / (4 * 29)
    assert tau0(31) < 3 * 31 * 31 / (4 * 30)


def check_vacuous() -> None:
    for L in range(2, 31):
        avg_bound = 3 * L * L / (4 * (L - 1))
        assert tau0(L) > avg_bound, (L, tau0(L), avg_bound)


def check_binding(max_L: int = 50000) -> tuple[float, int]:
    worst = -1.0
    worst_L = -1
    for L in range(31, max_L + 1):
        D = tau0(L)
        val = p_cmp(L, D) * L
        if val > worst:
            worst = val
            worst_L = L
        assert p_cmp(L, D) <= 1 / (1000 * L), (L, D, p_cmp(L, D), 1 / (1000 * L))
    return worst, worst_L


def check_global_max_small(max_L: int = 400) -> int:
    # Exhaustive in D for small L: p_cmp(L,D) <= p_cmp(L,D0).
    # (The full 31..2000 all-D certificate is in verify_506_sepgen_r4close.py;
    # this is a compact hygiene recheck.)
    n = 0
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        bound = p_cmp(L, D0)
        # allow tiny float slack
        limit = bound * (1 + 1e-12) + 1e-18
        for D in range(D0, L + 1):
            v = p_cmp(L, D)
            assert v <= limit, (L, D0, D, v, bound)
            n += 1
    return n


def check_boundary_B(max_L: int = 50000) -> None:
    # Region-II upper bound B(L)=exp(-Ec(L,ceil(u0*L)))+L*exp(-Ew(L,L)) <= p_cmp(L,D0)
    for L in range(31, max_L + 1):
        D0 = tau0(L)
        D1 = min(L, int(math.ceil(U0 * L)))
        B = math.exp(-Ec(L, D1)) + L * math.exp(-Ew(L, L))
        base = p_cmp(L, D0)
        # B is an analytic upper bound for region II; it should be <= p_cmp(D0)
        # (with tiny float tolerance). For very small L this is the critical check.
        assert B <= base * (1 + 1e-9) + 1e-15, (L, D0, D1, B, base)


def check_citations(repo: str) -> None:
    needed = [
        "docs/research/sepgen-506.md",
        "docs/research/sepgen-506-review.md",
        "docs/research/sepgen-r4-506.md",
        "docs/research/verify_506_sepgen_r4.py",
        "docs/research/sepgen-r4close-506.md",
        "docs/research/verify_506_sepgen_r4close.py",
        "docs/research/near-power-proposer-506.md",
        "docs/research/list-completeness-map-v2-506.md",
    ]
    for rel in needed:
        p = os.path.join(repo, rel)
        assert os.path.exists(p), rel
        txt = open(p, encoding="utf-8").read()
        assert "R-SEPG-4" in txt or "per-comparison" in txt.lower(), rel


def mutate(repo: str) -> int:
    ok = True
    # M1: tightened impossible bound must be caught.
    caught = False
    try:
        for L in range(31, 200):
            D = tau0(L)
            v = p_cmp(L, D)
            assert v <= 1 / (1000000 * L)
    except AssertionError:
        caught = True
    if caught:
        print("MUTATE: FAIL M1 (caught: tightened binding bound)")
    else:
        print("MUTATE: ESCAPED M1")
        ok = False

    # M2: wrong q1 breaks constant identity.
    bad_q1 = P0 + (LAM * 0.9) ** 2
    if abs(bad_q1 - Q1) > 1e-3:
        print("MUTATE: FAIL M2 (caught: wrong q1 constant)")
    else:
        print("MUTATE: ESCAPED M2")
        ok = False

    # M3: vacuity boundary must not leak L=31.
    if tau0(31) < 3 * 31 * 31 / (4 * 30) and tau0(30) > 3 * 30 * 30 / (4 * 29):
        print("MUTATE: FAIL M3 (caught: vacuity boundary)")
    else:
        print("MUTATE: ESCAPED M3")
        ok = False

    # M4: global-max check catches impossible tightened base.
    caught = False
    L = 35
    D0 = tau0(L)
    base = p_cmp(L, D0) / 10
    try:
        for D in range(D0, L + 1):
            v = p_cmp(L, D)
            assert v <= base * (1 + 1e-12) + 1e-18
    except AssertionError:
        caught = True
    if caught:
        print("MUTATE: FAIL M4 (caught: fake global-max base)")
    else:
        print("MUTATE: ESCAPED M4")
        ok = False

    # M5: Region-II B(L) must not satisfy fake too-small base.
    caught = False
    try:
        for L in range(31, 200):
            D0 = tau0(L)
            D1 = min(L, int(math.ceil(U0 * L)))
            B = math.exp(-Ec(L, D1)) + L * math.exp(-Ew(L, L))
            base = p_cmp(L, D0) / 100
            assert B <= base * (1 + 1e-9) + 1e-15
    except AssertionError:
        caught = True
    if caught:
        print("MUTATE: FAIL M5 (caught: B-region against fake base)")
    else:
        print("MUTATE: ESCAPED M5")
        ok = False

    if ok:
        print("MUTATE: caught 5/5 injected mutations")
        return 1
    print("MUTATE: ESCAPED")
    return 2


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-binding", type=int, default=50000)
    ap.add_argument("--max-global", type=int, default=400)
    ap.add_argument("--repo", default=None)
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    repo = args.repo or os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
    if args.mutate:
        raise SystemExit(mutate(repo))

    check_constants()
    check_vacuous()
    worst, worst_L = check_binding(args.max_binding)
    n_global = check_global_max_small(args.max_global)
    check_boundary_B(args.max_binding)
    check_citations(repo)

    print(
        "OK sepgen-npow0-percmp: constants/vacuity L<=30; "
        f"binding p_cmp(L,tau0(L))<=1/(1000L) exhaustive 31..{args.max_binding} "
        f"(worst p_cmp*L={worst:.6g} at L={worst_L}); "
        f"global max-at-D0 exhaustive D for 31..{args.max_global} ({n_global} checks); "
        f"Region-II B(L)<=p_cmp(L,D0) checked 31..{args.max_binding}; citations present."
    )


if __name__ == "__main__":
    main()
