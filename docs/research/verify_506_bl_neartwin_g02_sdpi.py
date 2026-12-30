#!/usr/bin/env python3
"""Verifier for bl-neartwin-g02-sdpi-506.md (exactly epsilon=1/20)."""
from __future__ import annotations

import argparse
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product

getcontext().prec = 80

EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3  # 14/15
ETA = Fraction(29, 30)  # P(output in {A,C} | source in {A,C})
DELTA_BSC = Fraction(1, 58)  # P(A|C, visible) = 1/58
MU_BSC = 1 - 2 * DELTA_BSC  # 28/29
C_CONST = 3 * 10**14
V5 = Fraction(45472, 855)
# Use float for c_B (matches other notes' numeric value).
C_B_FLOAT = math.log(2) / (684 * float(V5))
KAPPA = 18.08 / (C_CONST * C_B_FLOAT)
Q_B = 2.1e7
G0 = 0.0111 * C_CONST

A, Cc, G, T = 0, 1, 2, 3
LETTERS = (A, Cc, G, T)


def k_kernel():
    # K(x|x)=57/60, else 1/60
    return [[Fraction(57, 60) if i == j else Fraction(1, 60) for j in range(4)] for i in range(4)]


K = k_kernel()


def build_family(L: int, B: int):
    assert B % 2 == 0
    p = B // 2 + 1
    q = B // 2 - 3
    pp = B // 2 - 1
    qp = B // 2 - 5
    h = p + q
    hp = pp + qp
    assert h == B - 2
    assert hp == B - 6
    assert p >= L and q >= L and pp >= L and qp >= L
    prod_lcm = h * hp
    return {
        "L": L,
        "B": B,
        "p": p,
        "q": q,
        "pp": pp,
        "qp": qp,
        "h": h,
        "hp": hp,
        "prod": prod_lcm,
        "g0": math.gcd(h, hp),
    }


def clean_counts(fam):
    L = fam["L"]
    prod_lcm = fam["prod"]
    # D = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))
    counts = {}
    aL = tuple([A] * L)
    cL = tuple([Cc] * L)
    counts[aL] = counts.get(aL, Fraction(0)) + Fraction(4 * L - 12, prod_lcm)
    counts[cL] = counts.get(cL, Fraction(0)) + Fraction(4 * L + 4, prod_lcm)
    for r in range(1, L):
        w1 = tuple([A] * r + [Cc] * (L - r))
        w2 = tuple([Cc] * r + [A] * (L - r))
        counts[w1] = counts.get(w1, Fraction(0)) + Fraction(-4, prod_lcm)
        counts[w2] = counts.get(w2, Fraction(0)) + Fraction(-4, prod_lcm)
    return counts


def clean_pS_pg(fam):
    L = fam["L"]
    p, q, pp, qp = fam["p"], fam["q"], fam["pp"], fam["qp"]
    h, hp = fam["h"], fam["hp"]
    S = {}
    g = {}
    aL = tuple([A] * L)
    cL = tuple([Cc] * L)
    S[aL] = Fraction(p - L + 1, h)
    S[cL] = Fraction(q - L + 1, h)
    g[aL] = Fraction(pp - L + 1, hp)
    g[cL] = Fraction(qp - L + 1, hp)
    for r in range(1, L):
        w1 = tuple([A] * r + [Cc] * (L - r))
        w2 = tuple([Cc] * r + [A] * (L - r))
        S[w1] = S.get(w1, Fraction(0)) + Fraction(1, h)
        S[w2] = S.get(w2, Fraction(0)) + Fraction(1, h)
        g[w1] = g.get(w1, Fraction(0)) + Fraction(1, hp)
        g[w2] = g.get(w2, Fraction(0)) + Fraction(1, hp)
    return S, g


def tv_from_signed(diff: dict) -> Fraction:
    return sum((abs(v) for v in diff.values()), Fraction(0)) / 2


def db_from_dists(p: dict, q: dict) -> float:
    # D_B(p,q) = -ln(sum sqrt(p*q)) over union support
    keys = set(p) | set(q)
    getcontext().prec = 80
    bc = Decimal(0)
    for k in keys:
        pk = p.get(k, Fraction(0))
        qk = q.get(k, Fraction(0))
        if pk > 0 and qk > 0:
            bc += (Decimal(pk.numerator) / Decimal(pk.denominator) * Decimal(qk.numerator) / Decimal(qk.denominator)).sqrt()
    if bc <= 0:
        return float("inf")
    # -ln(bc)
    return float(-bc.ln())


def hellinger2_from_dists(p: dict, q: dict) -> float:
    keys = set(p) | set(q)
    bc = 0.0
    for k in keys:
        pk = float(p.get(k, Fraction(0)))
        qk = float(q.get(k, Fraction(0)))
        if pk > 0 and qk > 0:
            bc += math.sqrt(pk * qk)
    return 2.0 - 2.0 * bc


def apply_channel_to_dist(dist: dict, L: int) -> dict:
    # full 4^L output distribution, exact rational
    out = {}
    for x, px in dist.items():
        # enumerate all outputs
        # iterative distribution
        cur = {(): Fraction(1, 1)}
        for i in range(L):
            nxt = {}
            for yprefix, py in cur.items():
                for b in LETTERS:
                    nxt[yprefix + (b,)] = nxt.get(yprefix + (b,), Fraction(0)) + py * K[x[i]][b]
            cur = nxt
        for y, py in cur.items():
            out[y] = out.get(y, Fraction(0)) + px * py
    # prune zeros
    return {k: v for k, v in out.items() if v != 0}


def noisy_A_count_dist(pS: dict, pG: dict, L: int):
    # pushforward through N_A of noisy read law. Use DP on binomial mixture.
    # For a source window with r A's and L-r C's, N_A(Y) = Bin(r,57/60)+Bin(L-r,1/60).
    # Build source A-count histogram then convolve.
    def source_hist(dist):
        h = [Fraction(0)] * (L + 1)
        for w, pw in dist.items():
            r = sum(1 for c in w if c == A)
            h[r] += pw
        return h

    hS = source_hist(pS)
    hG = source_hist(pG)

    # distribution of X_r = Bin(r,57/60) + Bin(L-r,1/60)
    # compute pmf by DP
    def binom_pmf(n, pnum, pden):
        # returns list of Fraction length n+1
        pmf = [Fraction(0)] * (n + 1)
        pmf[0] = Fraction(1, 1)
        p = Fraction(pnum, pden)
        q = Fraction(1, 1) - p
        for _ in range(n):
            new = [Fraction(0)] * (n + 1)
            for k, v in enumerate(pmf):
                if v == 0:
                    continue
                new[k] += v * q
                new[k + 1] += v * p
            pmf = new
        return pmf

    def convolve(a, b):
        out = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, va in enumerate(a):
            if va == 0:
                continue
            for j, vb in enumerate(b):
                out[i + j] += va * vb
        return out

    # precompute X_r pmf
    pmfS = [Fraction(0)] * (L + 1)
    pmfG = [Fraction(0)] * (L + 1)
    for r in range(L + 1):
        pr = binom_pmf(r, 57, 60)
        pc = binom_pmf(L - r, 1, 60)
        px = convolve(pr, pc)
        assert len(px) == L + 1
        for m in range(L + 1):
            pmfS[m] += hS[r] * px[m]
            pmfG[m] += hG[r] * px[m]
    return pmfS, pmfG


def tv_pmf(a, b):
    return sum((abs(x - y) for x, y in zip(a, b)), Fraction(0)) / 2


def db_pmf(a, b):
    bc = 0.0
    for x, y in zip(a, b):
        fx, fy = float(x), float(y)
        if fx > 0 and fy > 0:
            bc += math.sqrt(fx * fy)
    return -math.log(bc) if bc > 0 else float("inf")


def bsc_apply_to_AC_dist(dist: dict, J: list[int], L: int) -> dict:
    # dist is over {A,C}^L. Apply BSC_{1/58} on coordinates in J, keep others as-is.
    out = {}
    for x, px in dist.items():
        cur = {(): Fraction(1, 1)}
        for i in range(L):
            nxt = {}
            for yprefix, py in cur.items():
                if i in J:
                    # BSC on A/C
                    if x[i] == A:
                        probs = {A: Fraction(57, 58), Cc: Fraction(1, 58)}
                    elif x[i] == Cc:
                        probs = {A: Fraction(1, 58), Cc: Fraction(57, 58)}
                    else:
                        raise ValueError("non-AC source")
                else:
                    probs = {x[i]: Fraction(1, 1)}
                for b, pb in probs.items():
                    nxt[yprefix + (b,)] = nxt.get(yprefix + (b,), Fraction(0)) + py * pb
            cur = nxt
        for y, py in cur.items():
            out[y] = out.get(y, Fraction(0)) + px * py
    return {k: v for k, v in out.items() if v != 0}


def marginalize_AC(dist: dict, J: list[int]) -> dict:
    # marginal on J coordinates (keeps order of J)
    out = {}
    for x, px in dist.items():
        key = tuple(x[i] for i in J)
        out[key] = out.get(key, Fraction(0)) + px
    return out


def restrict_dist_to_AC_visible(dist: dict, J: list[int]) -> dict:
    # represent as tuple over J
    return marginalize_AC(dist, J)


def check_constants():
    assert LAMBDA == Fraction(14, 15)
    assert ETA == Fraction(29, 30)
    assert DELTA_BSC == Fraction(1, 58)
    assert MU_BSC == Fraction(28, 29)
    assert abs(C_B_FLOAT - math.log(2) / (684 * float(V5))) < 1e-18
    # BC per coordinate between K(.|A),K(.|C)
    bc1 = (math.sqrt(57) + 1) / 30
    bc1_direct = 2 * math.sqrt((57/60) * (1/60)) + 2 * math.sqrt((1/60) * (1/60))
    assert abs(bc1 - bc1_direct) < 1e-15
    assert abs(float(KAPPA) - 18.08 / (C_CONST * C_B_FLOAT)) < 1e-30


def check_family_and_D():
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40), (6, 48)]:
        fam = build_family(L, B)
        S, g = clean_pS_pg(fam)
        D = {k: S.get(k, Fraction(0)) - g.get(k, Fraction(0)) for k in set(S) | set(g)}
        D = {k: v for k, v in D.items() if v != 0}
        D_formula = clean_counts(fam)
        # same keys/values (ignore explicit zeros)
        D_formula_nz = {k: v for k, v in D_formula.items() if v != 0}
        assert set(D.keys()) == set(D_formula_nz.keys())
        for k in D:
            assert D[k] == D_formula_nz[k]
        # sum zero
        assert sum(D.values(), Fraction(0)) == 0
        # TV formula
        tv = tv_from_signed(D)
        assert tv == Fraction(8 * L - 8, fam["prod"])


def check_erasure_bsc_decomposition():
    # For small L, BC(q_S,q_g) == E_J BC(BSC_J p_{S|J}, BSC_J p_{g|J})
    # and H^2/TV linearity over J.
    random.seed(0)
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        bc_full = 0.0
        keys = set(qS) | set(qG)
        for k in keys:
            a = float(qS.get(k, Fraction(0)))
            b = float(qG.get(k, Fraction(0)))
            if a > 0 and b > 0:
                bc_full += math.sqrt(a * b)
        h2_full = 2 - 2 * bc_full
        tv_full = 0.5 * sum(abs(float(qS.get(k, Fraction(0))) - float(qG.get(k, Fraction(0)))) for k in keys)

        bc_mix = 0.0
        h2_mix = 0.0
        tv_mix = 0.0
        # enumerate all J subsets
        for mask in range(1 << L):
            J = [i for i in range(L) if (mask >> i) & 1]
            pJ = (float(ETA) ** len(J)) * ((1 - float(ETA)) ** (L - len(J)))
            # marginal on J
            pSJ = restrict_dist_to_AC_visible(pS, J)
            pGJ = restrict_dist_to_AC_visible(pG, J)
            # apply BSC on J
            qSJ = bsc_apply_to_AC_dist(pSJ, list(range(len(J))), len(J)) if J else {(): Fraction(1)}
            qGJ = bsc_apply_to_AC_dist(pGJ, list(range(len(J))), len(J)) if J else {(): Fraction(1)}
            # BC/TV/H2
            keysj = set(qSJ) | set(qGJ)
            bcj = 0.0
            for k in keysj:
                a = float(qSJ.get(k, Fraction(0)))
                b = float(qGJ.get(k, Fraction(0)))
                if a > 0 and b > 0:
                    bcj += math.sqrt(a * b)
            h2j = 2 - 2 * bcj
            tvj = 0.5 * sum(abs(float(qSJ.get(k, Fraction(0))) - float(qGJ.get(k, Fraction(0)))) for k in keysj)
            bc_mix += pJ * bcj
            h2_mix += pJ * h2j
            tv_mix += pJ * tvj

        assert abs(bc_full - bc_mix) < 1e-10, (L, B, bc_full, bc_mix)
        assert abs(h2_full - h2_mix) < 1e-10, (L, B, h2_full, h2_mix)
        assert abs(tv_full - tv_mix) < 1e-10, (L, B, tv_full, tv_mix)
        # also check full equals direct 4-ary
        assert abs(h2_full - hellinger2_from_dists(qS, qG)) < 1e-10


def check_tv_db_scaling_obstruction():
    # For this g0=2 family: TV ~ 8L/B^2, D_B ~ 4L/B^3, so D_B/TV^2 ~ B/(16L).
    # Therefore any TV-based lower bound D_B(q)>=TV(q)^2/2 is structurally
    # too weak by factor ~B/(8L) relative to D_B(p) (even perfect TV preservation).
    for L, B in [(1000, 10**6), (1000, 10**7), (1000, 10**8), (5, 10**6), (3, 10**6)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        D = {k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in set(pS) | set(pG)}
        D = {k: v for k, v in D.items() if v != 0}
        tv = float(tv_from_signed(D))
        db = db_from_dists(pS, pG)
        ratio = db / (tv * tv)
        asym = B / (16 * L)
        # Loose bound: ratio is Theta(B/L), close to B/(16L) in asymptotic regime.
        assert ratio > B / (100 * L), (L, B, ratio, asym)
        assert ratio < B / (2 * L), (L, B, ratio, asym)
        if L >= 1000:
            assert abs(ratio - asym) / asym < 0.01, (L, B, ratio, asym)
        # TV route best possible gives D_B(q)/D_B(p) <= TV(p)^2/(2*D_B(p)) ~ 8L/B.
        tv_bound_ratio = (tv * tv / 2) / db
        if L >= 1000:
            assert abs(tv_bound_ratio - 8 * L / B) / (8 * L / B) < 0.01, (L, B, tv_bound_ratio, 8 * L / B)
        # In all cases this is much smaller than 1 when B >> L.
        assert tv_bound_ratio < 100 * L / B


def check_small_L_full():
    # exact small-L sanity table
    rows = []
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        db_clean = db_from_dists(pS, pG)
        db_noisy = db_from_dists(qS, qG)
        aS, aG = noisy_A_count_dist(pS, pG, L)
        db_acount = db_pmf(aS, aG)
        tv_clean = float(tv_from_signed({k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in set(pS) | set(pG)}))
        tv_noisy = 0.5 * sum(abs(float(qS.get(k, Fraction(0))) - float(qG.get(k, Fraction(0)))) for k in set(qS) | set(qG))
        rows.append((L, B, db_clean, db_noisy, db_acount, tv_clean, tv_noisy))
        # ordering
        assert db_acount <= db_noisy + 1e-10
        assert db_noisy <= db_clean + 1e-10
        assert tv_noisy <= tv_clean + 1e-10
        # D_B >= TV^2/2
        assert db_noisy >= tv_noisy * tv_noisy / 2 - 1e-10
        # Hellinger decomposition consistency
        h2 = hellinger2_from_dists(qS, qG)
        assert db_noisy >= h2 / 2 - 1e-10
    return rows


def check_crossing_arithmetic():
    # Carried-forward crossing/gap arithmetic (structural context).
    L = 3_000_000_000
    Bcross = 6.1952 * L / KAPPA
    assert 2**62 < Bcross < 2**63
    # Clean upper bound is 4/kappa above near-twin threshold (asymptotically).
    assert abs(4 / KAPPA - 1.26e9) / 1.26e9 < 0.05


def run(mutate: bool = False):
    check_constants()
    check_family_and_D()
    check_erasure_bsc_decomposition()
    check_tv_db_scaling_obstruction()
    check_crossing_arithmetic()
    rows = check_small_L_full()

    if mutate:
        # Mutation: claim TV route is sufficient (D_B/TV^2 ~ 1) -- false.
        L, B = 1000, 10**6
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        Ddiff = {k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in set(pS) | set(pG)}
        Ddiff = {k: v for k, v in Ddiff.items() if v != 0}
        tv = float(tv_from_signed(Ddiff))
        db = db_from_dists(pS, pG)
        ratio = db / (tv * tv)
        assert abs(ratio - 1.0) < 0.1, "mutation should have been caught"

    print("L B D_B_clean D_B_noisy D_B_Acount TV_clean TV_noisy")
    for L, B, db_clean, db_noisy, db_acount, tv_clean, tv_noisy in rows:
        print(f"{L} {B} {db_clean:.6e} {db_noisy:.6e} {db_acount:.6e} {tv_clean:.6e} {tv_noisy:.6e}")
    print("OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        raise SystemExit(1)
    run(mutate=False)


if __name__ == "__main__":
    main()
