#!/usr/bin/env python3
"""Verifier for bl-neartwin-g02-product-506.md (exactly epsilon=1/20)."""
from __future__ import annotations

import argparse
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product

getcontext().prec = 80

EPS = Fraction(1, 20)
LAMBDA = 1 - 4 * EPS / 3  # 14/15
ETA = Fraction(29, 30)  # P(output in {A,C} | source in {A,C})
DELTA_BSC = Fraction(1, 58)
MU_BSC = 1 - 2 * DELTA_BSC  # 28/29
C_CONST = 3 * 10**14
V5 = Fraction(45472, 855)
C_B_FLOAT = math.log(2) / (684 * float(V5))
KAPPA = 18.08 / (C_CONST * C_B_FLOAT)

A, Cc, G, T = 0, 1, 2, 3
LETTERS = (A, Cc, G, T)


def k_kernel():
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
    return {"L": L, "B": B, "p": p, "q": q, "pp": pp, "qp": qp, "h": h, "hp": hp, "prod": prod_lcm}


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


def diff_dist(fam):
    pS, pG = clean_pS_pg(fam)
    keys = set(pS) | set(pG)
    return {k: pS.get(k, Fraction(0)) - pG.get(k, Fraction(0)) for k in keys}


def tv_signed(diff: dict) -> Fraction:
    return sum((abs(v) for v in diff.values()), Fraction(0)) / 2


def l2_signed(diff: dict) -> Fraction:
    # sum v^2
    return sum((v * v for v in diff.values()), Fraction(0))


def db_from_dists(p: dict, q: dict) -> float:
    keys = set(p) | set(q)
    bc = Decimal(0)
    for k in keys:
        pk = p.get(k, Fraction(0))
        qk = q.get(k, Fraction(0))
        if pk > 0 and qk > 0:
            bc += (Decimal(pk.numerator) / Decimal(pk.denominator) * Decimal(qk.numerator) / Decimal(qk.denominator)).sqrt()
    if bc <= 0:
        return float("inf")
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
    out = {}
    for x, px in dist.items():
        cur = {(): Fraction(1, 1)}
        for i in range(L):
            nxt = {}
            for yprefix, py in cur.items():
                for b in LETTERS:
                    nxt[yprefix + (b,)] = nxt.get(yprefix + (b,), Fraction(0)) + py * K[x[i]][b]
            cur = nxt
        for y, py in cur.items():
            out[y] = out.get(y, Fraction(0)) + px * py
    return {k: v for k, v in out.items() if v != 0}


def project_to_J(dist: dict, J: tuple[int, ...]):
    # marginal on A/C coordinates J, discarding G/T as erasures (source must be A/C supported)
    out = {}
    for x, px in dist.items():
        z = tuple(x[i] for i in J)
        out[z] = out.get(z, Fraction(0)) + px
    return out


def apply_bsc_to_dist(dist: dict, m: int) -> dict:
    # binary symmetric channel on {A,C}^m with crossover DELTA_BSC
    bsc = {
        A: {A: Fraction(1, 1) - DELTA_BSC, Cc: DELTA_BSC},
        Cc: {A: DELTA_BSC, Cc: Fraction(1, 1) - DELTA_BSC},
    }
    out = {}
    for x, px in dist.items():
        cur = {(): Fraction(1, 1)}
        for i in range(m):
            nxt = {}
            for yprefix, py in cur.items():
                for b in (A, Cc):
                    nxt[yprefix + (b,)] = nxt.get(yprefix + (b,), Fraction(0)) + py * bsc[x[i]][b]
            cur = nxt
        for y, py in cur.items():
            out[y] = out.get(y, Fraction(0)) + px * py
    return {k: v for k, v in out.items() if v != 0}


def all_subsets(L: int):
    for mask in range(1 << L):
        J = tuple(i for i in range(L) if (mask >> i) & 1)
        yield J


def p_J(J: tuple[int, ...], L: int) -> Fraction:
    m = len(J)
    return (ETA**m) * ((Fraction(1, 1) - ETA) ** (L - m))


def noisy_A_count_dist(pS: dict, pG: dict, L: int):
    def source_hist(dist):
        h = [Fraction(0)] * (L + 1)
        for w, pw in dist.items():
            r = sum(1 for c in w if c == A)
            h[r] += pw
        return h

    hS = source_hist(pS)
    hG = source_hist(pG)

    def binom_pmf(n, pnum, pden):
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

    pmfS = [Fraction(0)] * (L + 1)
    pmfG = [Fraction(0)] * (L + 1)
    for r in range(L + 1):
        pr = binom_pmf(r, 57, 60)
        pc = binom_pmf(L - r, 1, 60)
        px = convolve(pr, pc)
        for m in range(L + 1):
            pmfS[m] += hS[r] * px[m]
            pmfG[m] += hG[r] * px[m]
    return pmfS, pmfG


def db_pmf(a, b):
    bc = 0.0
    for x, y in zip(a, b):
        fx, fy = float(x), float(y)
        if fx > 0 and fy > 0:
            bc += math.sqrt(fx * fy)
    return -math.log(bc) if bc > 0 else float("inf")


def tv_pmf(a, b):
    return sum((abs(x - y) for x, y in zip(a, b)), Fraction(0)) / 2


def check_constants():
    assert LAMBDA == Fraction(14, 15)
    assert ETA == Fraction(29, 30)
    assert DELTA_BSC == Fraction(1, 58)
    assert MU_BSC == Fraction(28, 29)
    assert abs(float(KAPPA) - 3.163e-9) < 5e-12
    # BSC channel on A/C matches K restricted to visible outputs
    # P(A|A)=57/60, P(A|A,visible)=57/58 etc.
    assert Fraction(57, 60) / ETA == Fraction(57, 58)
    assert Fraction(1, 60) / ETA == Fraction(1, 58)


def walsh_binary_coeffs(diff_J: dict, m: int):
    # diff_J is a signed dict on {A,C}^m. Return list of (mask, hat) where
    # hat(b) = sum_x diff_J(x) * (-1)^{<b,phi(x)>}, phi(A)=0,phi(C)=1.
    # Use brute force (small m).
    # Build vector
    # index by tuple
    coeffs = {}
    for mask in range(1 << m):
        s = Fraction(0)
        for x, vx in diff_J.items():
            parity = 0
            for i in range(m):
                if ((mask >> i) & 1) and x[i] == Cc:
                    parity ^= 1
            s += vx * (Fraction(-1, 1) if parity else Fraction(1, 1))
        coeffs[mask] = s
    return coeffs


def l2_from_walsh(coeffs: dict, m: int) -> Fraction:
    # ||D||_2^2 = 2^{-m} sum_b hat(b)^2
    return sum((v * v for v in coeffs.values()), Fraction(0)) / Fraction(1 << m, 1)


def bsc_l2_from_walsh(coeffs: dict, m: int) -> Fraction:
    # ||BSC^{⊗m} D||_2^2 = 2^{-m} sum_b mu^{2|b|} hat(b)^2
    total = Fraction(0)
    for mask, v in coeffs.items():
        k = mask.bit_count()
        total += (MU_BSC ** (2 * k)) * v * v
    return total / Fraction(1 << m, 1)


def check_family_identities():
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        # D identity
        prod_lcm = fam["prod"]
        d2 = {}
        aL = tuple([A] * L)
        cL = tuple([Cc] * L)
        d2[aL] = Fraction(4 * L - 12, prod_lcm)
        d2[cL] = Fraction(4 * L + 4, prod_lcm)
        for r in range(1, L):
            w1 = tuple([A] * r + [Cc] * (L - r))
            w2 = tuple([Cc] * r + [A] * (L - r))
            d2[w1] = d2.get(w1, Fraction(0)) + Fraction(-4, prod_lcm)
            d2[w2] = d2.get(w2, Fraction(0)) + Fraction(-4, prod_lcm)
        # compare
        keys = set(d) | set(d2)
        for k in keys:
            assert d.get(k, Fraction(0)) == d2.get(k, Fraction(0)), (L, B, k)
        # sum zero
        assert sum(d.values(), Fraction(0)) == 0
        # TV
        tv = tv_signed(d)
        assert tv == Fraction(8 * L - 8, prod_lcm)
        # distributions sum to 1
        assert sum(pS.values(), Fraction(0)) == 1
        assert sum(pG.values(), Fraction(0)) == 1
        assert all(v >= 0 for v in pS.values())
        assert all(v >= 0 for v in pG.values())
    print("family identities: OK")


def check_product_spectral_bound():
    # For each J, ||BSC^{⊗J} D_J||_2^2 >= mu^{2|J|} ||D_J||_2^2
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        fam = build_family(L, B)
        d = diff_dist(fam)
        for J in all_subsets(L):
            m = len(J)
            dJ = project_to_J(d, J)
            # direct L2 of projected difference
            l2_direct = l2_signed(dJ)
            # apply BSC
            bsc_dJ = apply_bsc_to_dist(dJ, m)
            l2_bsc = l2_signed(bsc_dJ)
            # Walsh check (only for small m)
            if m <= 10:
                coeffs = walsh_binary_coeffs(dJ, m)
                l2_w = l2_from_walsh(coeffs, m)
                assert abs(float(l2_w - l2_direct)) < 1e-10, (L, B, J, float(l2_w), float(l2_direct))
                l2_bsc_w = bsc_l2_from_walsh(coeffs, m)
                assert abs(float(l2_bsc_w - l2_bsc)) < 1e-10, (L, B, J)
                # spectral lower bound
                worst = (MU_BSC ** (2 * m)) * l2_w
                # l2_bsc_w >= worst (since every mode >= mu^{2m})
                assert float(l2_bsc_w - worst) >= -1e-10, (L, B, J, float(l2_bsc_w), float(worst))
                # upper bound too
                # <= l2_w (since mu <= 1)
                assert float(l2_w - l2_bsc_w) >= -1e-10
            # direct spectral bound without walsh (just mu^{2m})
            worst_direct = (MU_BSC ** (2 * m)) * l2_direct
            assert float(l2_bsc - worst_direct) >= -1e-9, (L, B, J, float(l2_bsc), float(worst_direct))
    print("product spectral bound: OK")


def check_averaged_bound():
    # D_B(q_S,q_g) >= (1/8) E_J[mu^{2|J|} ||D_J||_2^2] and also >= (1/8)E_J ||BSC^{⊗J}D_J||_2^2
    for L, B in [(3, 24), (4, 24), (4, 32)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        db = db_from_dists(qS, qG)
        h2 = hellinger2_from_dists(qS, qG)
        # compute E_J ||BSC D_J||_2^2 and E_J mu^{2|J|} ||D_J||_2^2
        e_bsc = 0.0
        e_worst = 0.0
        e_h2 = 0.0
        e_tv2 = 0.0
        for J in all_subsets(L):
            m = len(J)
            pj = float(p_J(J, L))
            dJ = project_to_J(d, J)
            bsc_dJ = apply_bsc_to_dist(dJ, m)
            l2_bsc = float(l2_signed(bsc_dJ))
            l2_dJ = float(l2_signed(dJ))
            e_bsc += pj * l2_bsc
            e_worst += pj * float((MU_BSC ** (2 * m))) * l2_dJ
            # also H2/TV on this J for sanity
            pSJ = apply_bsc_to_dist(project_to_J(pS, J), m)
            pGJ = apply_bsc_to_dist(project_to_J(pG, J), m)
            h2j = hellinger2_from_dists(pSJ, pGJ)
            tvj = float(tv_signed({k: pSJ.get(k, Fraction(0)) - pGJ.get(k, Fraction(0)) for k in set(pSJ) | set(pGJ)}))
            e_h2 += pj * h2j
            e_tv2 += pj * tvj * tvj
        # chain: db >= h2/2 (approx via float), h2 = E_J H2_J, and H2_J >= TV_J^2 >= ||.||_2^2/4
        # so db >= e_h2/2 >= e_tv2/2 >= e_bsc/8 >= e_worst/8
        assert db >= e_h2 / 2 - 1e-9, (L, B, db, e_h2)
        assert e_h2 >= e_tv2 - 1e-9
        assert e_tv2 >= e_bsc / 4 - 1e-9
        assert e_bsc >= e_worst - 1e-9
        # main product/conditional lower bound
        assert db >= e_worst / 8 - 1e-8, (L, B, db, e_worst / 8)
        print(f"  L={L} B={B}: D_B={db:.6e}  H2/2={e_h2/2:.6e}  TV2/2={e_tv2/2:.6e}  L2bsc/8={e_bsc/8:.6e}  worst/8={e_worst/8:.6e}")
    print("averaged bound: OK")


def check_bc_chain_rule():
    # BC conditional chain rule identity (product/conditional decomposition):
    # BC(P_{1..m},Q_{1..m}) = sum_{z1} sqrt(P1(z1)Q1(z1)) BC(P_{2..|z1}, Q_{2..|z1})
    for L, B in [(3, 24), (4, 24)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        for J in [tuple(range(L)), (0, 2) if L >= 3 else (0, 1)]:
            m = len(J)
            if m < 2:
                continue
            pSJ = project_to_J(pS, J)
            pGJ = project_to_J(pG, J)
            qSJ = apply_bsc_to_dist(pSJ, m)
            qGJ = apply_bsc_to_dist(pGJ, m)
            # direct BC
            keys = set(qSJ) | set(qGJ)
            bc_direct = sum((math.sqrt(float(qSJ.get(k, Fraction(0))) * float(qGJ.get(k, Fraction(0)))) for k in keys), 0.0)
            # chain rule on first coordinate of J
            # marginal on first coord
            m1 = {}
            m2 = {}
            for z, pz in qSJ.items():
                m1[z[0]] = m1.get(z[0], Fraction(0)) + pz
            for z, qz in qGJ.items():
                m2[z[0]] = m2.get(z[0], Fraction(0)) + qz
            bc_chain = 0.0
            for z1 in (A, Cc):
                p1 = float(m1.get(z1, Fraction(0)))
                q1 = float(m2.get(z1, Fraction(0)))
                if p1 <= 0 or q1 <= 0:
                    continue
                # conditional distributions on remaining coords
                cP = {}
                cQ = {}
                for z, pz in qSJ.items():
                    if z[0] == z1:
                        cP[z[1:]] = cP.get(z[1:], Fraction(0)) + pz / m1[z1]
                for z, qz in qGJ.items():
                    if z[0] == z1:
                        cQ[z[1:]] = cQ.get(z[1:], Fraction(0)) + qz / m2[z1]
                keys2 = set(cP) | set(cQ)
                bc_cond = sum((math.sqrt(float(cP.get(k, Fraction(0))) * float(cQ.get(k, Fraction(0)))) for k in keys2), 0.0)
                bc_chain += math.sqrt(p1 * q1) * bc_cond
            assert abs(bc_direct - bc_chain) < 1e-10, (L, B, J, bc_direct, bc_chain)
    print("BC chain rule: OK")


def check_obstruction_scaling():
    # The product spectral lower bound gives factor mu^{2|J|} in worst mode.
    # Average |J| = eta*L, so E[mu^{2|J|}] = (eta*mu^2 + 1-eta)^L is exponentially small in L.
    # Also clean D_B ~ 4L/B^3 while the L2 product bound is even smaller / wrong scale.
    for L in [3, 4, 5, 10, 100, 1000]:
        # E[mu^{2|J|}] where J is Bernoulli(eta)^L
        factor = float((ETA * MU_BSC * MU_BSC + (Fraction(1, 1) - ETA)) ** L)
        # should be exponentially small in L
        assert factor < 1.0
        if L >= 100:
            assert factor < 0.01
        if L >= 1000:
            assert factor < 1e-25
    # show the per-coordinate base
    base = float(ETA * MU_BSC * MU_BSC + (Fraction(1, 1) - ETA))
    assert abs(base - (29 / 30 * (28 / 29) ** 2 + 1 / 30)) < 1e-12
    # base ~ 0.934483...
    assert 0.93 < base < 0.94
    print(f"worst-mode base E[mu^{{2*1_J}}] per coord = {base:.12f} (exponentially small in L: base^L)")
    print("obstruction scaling: OK")


def check_small_table():
    rows = [(3, 24), (4, 24), (4, 32), (5, 40)]
    print("\nL  B   D_B(clean)    D_B(full)     D_B(Acnt)     H2/2(full)    worst-prod/8  ratio full/clean")
    for L, B in rows:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        db_clean = db_from_dists(pS, pG)
        db_full = db_from_dists(qS, qG)
        aS, aG = noisy_A_count_dist(pS, pG, L)
        db_ac = db_pmf(aS, aG)
        h2 = hellinger2_from_dists(qS, qG)
        # worst product bound
        e_worst = 0.0
        for J in all_subsets(L):
            m = len(J)
            pj = float(p_J(J, L))
            dJ = project_to_J(d, J)
            l2_dJ = float(l2_signed(dJ))
            e_worst += pj * float((MU_BSC ** (2 * m))) * l2_dJ
        print(f"{L}  {B:<3d} {db_clean: .6e} {db_full: .6e} {db_ac: .6e} {h2/2: .6e} {e_worst/8: .6e} {db_full/db_clean: .6f}")
    print("small table: OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_constants()
    check_family_identities()
    check_product_spectral_bound()
    check_averaged_bound()
    check_bc_chain_rule()
    check_obstruction_scaling()
    check_small_table()

    if args.mutate:
        # Mutation: claim the worst-product lower bound is within constant factor of clean D_B.
        # This is false because mu^{2|J|} makes it exponentially small in L.
        L, B = 5, 40
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        db_clean = db_from_dists(pS, pG)
        e_worst = 0.0
        for J in all_subsets(L):
            m = len(J)
            pj = float(p_J(J, L))
            dJ = project_to_J(d, J)
            e_worst += pj * float((MU_BSC ** (2 * m))) * float(l2_signed(dJ))
        bad = e_worst / 8 >= 0.5 * db_clean
        print(f"mutation: worst/8={e_worst/8:.6e} clean={db_clean:.6e} ratio={e_worst/8/db_clean:.6e} bad={bad}")
        if not bad:
            print("MUTATION FAIL")
            raise SystemExit(1)
        print("mutation incorrectly passed")

    print("OK")


if __name__ == "__main__":
    main()
