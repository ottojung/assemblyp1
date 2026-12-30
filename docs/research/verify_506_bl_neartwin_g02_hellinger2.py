#!/usr/bin/env python3
"""Verifier for bl-neartwin-g02-hellinger2-506.md (exactly epsilon=1/20)."""
from __future__ import annotations

import argparse
import math
from decimal import Decimal, getcontext
from fractions import Fraction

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
    s = 0.0
    for k in keys:
        pk = float(p.get(k, Fraction(0)))
        qk = float(q.get(k, Fraction(0)))
        s += (math.sqrt(pk) - math.sqrt(qk)) ** 2
    return 0.5 * s


def lecam_from_dists(p: dict, q: dict) -> float:
    # Delta(P,Q) = sum (P-Q)^2/(P+Q)
    keys = set(p) | set(q)
    s = 0.0
    for k in keys:
        pk = float(p.get(k, Fraction(0)))
        qk = float(q.get(k, Fraction(0)))
        denom = pk + qk
        if denom > 0:
            s += (pk - qk) * (pk - qk) / denom
    return s


def pearson_chi2(p: dict, q: dict) -> float:
    # chi^2(P||Q) = sum (P-Q)^2/Q over Q>0
    keys = set(p) | set(q)
    s = 0.0
    for k in keys:
        pk = float(p.get(k, Fraction(0)))
        qk = float(q.get(k, Fraction(0)))
        if qk > 0:
            s += (pk - qk) * (pk - qk) / qk
        elif pk > 0:
            return float("inf")
    return s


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
    out = {}
    for x, px in dist.items():
        z = tuple(x[i] for i in J)
        out[z] = out.get(z, Fraction(0)) + px
    return out


def apply_bsc_to_dist(dist: dict, m: int) -> dict:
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


def tv_pmf(a, b):
    return sum((abs(x - y) for x, y in zip(a, b)), Fraction(0)) / 2


def db_pmf(a, b):
    bc = 0.0
    for x, y in zip(a, b):
        fx, fy = float(x), float(y)
        if fx > 0 and fy > 0:
            bc += math.sqrt(fx * fy)
    return -math.log(bc) if bc > 0 else float("inf")


def h2_pmf(a, b):
    s = 0.0
    for x, y in zip(a, b):
        fx, fy = float(x), float(y)
        s += (math.sqrt(fx) - math.sqrt(fy)) ** 2
    return 0.5 * s


def lecam_pmf(a, b):
    s = 0.0
    for x, y in zip(a, b):
        fx, fy = float(x), float(y)
        denom = fx + fy
        if denom > 0:
            s += (fx - fy) * (fx - fy) / denom
    return s


def check_constants():
    assert LAMBDA == Fraction(14, 15)
    assert ETA == Fraction(29, 30)
    assert DELTA_BSC == Fraction(1, 58)
    assert MU_BSC == Fraction(28, 29)
    assert abs(float(KAPPA) - 3.163e-9) < 5e-12
    assert Fraction(57, 60) / ETA == Fraction(57, 58)
    assert Fraction(1, 60) / ETA == Fraction(1, 58)
    print("constants: OK")


def check_family_identities():
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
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
        keys = set(d) | set(d2)
        for k in keys:
            assert d.get(k, Fraction(0)) == d2.get(k, Fraction(0)), (L, B, k)
        assert sum(d.values(), Fraction(0)) == 0
        tv = tv_signed(d)
        assert tv == Fraction(8 * L - 8, prod_lcm)
        assert sum(pS.values(), Fraction(0)) == 1
        assert sum(pG.values(), Fraction(0)) == 1
        assert all(v >= 0 for v in pS.values())
        assert all(v >= 0 for v in pG.values())
    print("family identities: OK")


def check_lecam_sandwich():
    # For every tested distribution pair: TV^2 <= H^2? and Delta/4 <= H^2 <= Delta/2
    # Also TV^2/2 <= H^2/2 and Delta/4 >= TV^2/2
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        tv = float(tv_signed(d))
        h2 = hellinger2_from_dists(pS, pG)
        lc = lecam_from_dists(pS, pG)
        assert lc / 4 <= h2 + 1e-12
        assert h2 <= lc / 2 + 1e-12
        assert lc / 4 >= tv * tv / 2 - 1e-12
        # also noisy
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        dq = {k: qS.get(k, Fraction(0)) - qG.get(k, Fraction(0)) for k in set(qS) | set(qG)}
        tvq = float(tv_signed(dq))
        h2q = hellinger2_from_dists(qS, qG)
        lcq = lecam_from_dists(qS, qG)
        assert lcq / 4 <= h2q + 1e-12
        assert h2q <= lcq / 2 + 1e-12
        assert lcq / 4 >= tvq * tvq / 2 - 1e-12
        # A-count
        aS, aG = noisy_A_count_dist(pS, pG, L)
        tva = float(tv_pmf(aS, aG))
        h2a = h2_pmf(aS, aG)
        lca = lecam_pmf(aS, aG)
        assert lca / 4 <= h2a + 1e-12
        assert h2a <= lca / 2 + 1e-12
        assert lca / 4 >= tva * tva / 2 - 1e-12
    print("Le Cam sandwich: OK")


def check_conditional_decomposition():
    # H^2(q_S,q_g) = E_J H^2(r_{S,J},r_{g,J}) and same for TV, Le Cam.
    for L, B in [(3, 24), (4, 24)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        h2_full = hellinger2_from_dists(qS, qG)
        lc_full = lecam_from_dists(qS, qG)
        dq = {k: qS.get(k, Fraction(0)) - qG.get(k, Fraction(0)) for k in set(qS) | set(qG)}
        tv_full = float(tv_signed(dq))
        eh2 = 0.0
        elc = 0.0
        etv = 0.0
        for J in all_subsets(L):
            pj = float(p_J(J, L))
            m = len(J)
            rS = apply_bsc_to_dist(project_to_J(pS, J), m)
            rG = apply_bsc_to_dist(project_to_J(pG, J), m)
            eh2 += pj * hellinger2_from_dists(rS, rG)
            elc += pj * lecam_from_dists(rS, rG)
            dr = {k: rS.get(k, Fraction(0)) - rG.get(k, Fraction(0)) for k in set(rS) | set(rG)}
            etv += pj * float(tv_signed(dr))
        assert abs(h2_full - eh2) < 1e-9, (L, B, h2_full, eh2)
        assert abs(lc_full - elc) < 1e-9, (L, B, lc_full, elc)
        assert abs(tv_full - etv) < 1e-9, (L, B, tv_full, etv)
        print(f"  L={L} B={B}: H2 full={h2_full:.6e} E_J H2={eh2:.6e}  LC full={lc_full:.6e} E_J LC={elc:.6e}")
    print("conditional decomposition: OK")


def check_spectral_chi_square_identity():
    # Pearson chi-square of r_{S,J}-r_{g,J} relative to uniform on {A,C}^m:
    # chi^2_{unif}(r_S-r_G?) better use ||r_S-r_G||_2^2 = 2^{-m} sum_b mu^{2|b|} |hat D_J(b)|^2
    # and Delta <= chi^2(r_S||r_G?) not directly. Instead check the L2 identity and
    # the Le Cam/L2 sandwich: for midpoint m_J = (r_S+r_G)/2,
    # ||r_S-r_G||_2^2 / (2*||m_J||_inf) <= Delta(r_S,r_G) <= ||r_S-r_G||_2^2 / (2*min_{z:m_J(z)>0} m_J(z)).
    # Also Delta >= ||r_S-r_G||_2^2 since P+Q <= 2? no, P+Q can be small. Actually (P-Q)^2/(P+Q) >= (P-Q)^2/2.
    # So Delta >= ||P-Q||_2^2/2. And Delta <= ||P-Q||_2^2 / min_{P+Q>0}(P+Q).
    for L, B in [(3, 24), (4, 24)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        for J in all_subsets(L):
            m = len(J)
            rS = apply_bsc_to_dist(project_to_J(pS, J), m)
            rG = apply_bsc_to_dist(project_to_J(pG, J), m)
            diff = {k: rS.get(k, Fraction(0)) - rG.get(k, Fraction(0)) for k in set(rS) | set(rG)}
            l2 = float(l2_signed(diff))
            lc = lecam_from_dists(rS, rG)
            # lower: Delta >= ||diff||_2^2 / 2 (since P+Q <= 2)
            assert lc >= l2 / 2 - 1e-10, (L, B, J, lc, l2)
            # upper: Delta <= ||diff||_2^2 / min_{P+Q>0}(P+Q)
            min_denom = min((float(rS.get(k, Fraction(0)) + rG.get(k, Fraction(0))) for k in set(rS) | set(rG)
                             if float(rS.get(k, Fraction(0)) + rG.get(k, Fraction(0))) > 0), default=1.0)
            assert lc <= l2 / min_denom + 1e-10, (L, B, J, lc, l2, min_denom)
    print("L2/Le Cam pointwise sandwich: OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_constants()
    check_family_identities()
    check_lecam_sandwich()
    check_conditional_decomposition()
    check_spectral_chi_square_identity()

    # Table
    print()
    print("L B  D_B(clean)  D_B(noisy)  D_B(Acnt)  H2(clean)  H2(noisy)  LC(clean)  LC(noisy)  TV(clean)  TV^2/2(clean)  worst-L2/8  noisy/clean")
    for L, B in [(3, 24), (4, 24), (4, 32), (5, 40)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        qS = apply_channel_to_dist(pS, L)
        qG = apply_channel_to_dist(pG, L)
        aS, aG = noisy_A_count_dist(pS, pG, L)
        db_clean = db_from_dists(pS, pG)
        db_noisy = db_from_dists(qS, qG)
        db_ac = db_pmf(aS, aG)
        h2_clean = hellinger2_from_dists(pS, pG)
        h2_noisy = hellinger2_from_dists(qS, qG)
        lc_clean = lecam_from_dists(pS, pG)
        lc_noisy = lecam_from_dists(qS, qG)
        tv_clean = float(tv_signed(d))
        # worst L2 lower bound
        e_worst = 0.0
        for J in all_subsets(L):
            m = len(J)
            pj = float(p_J(J, L))
            dJ = project_to_J(d, J)
            e_worst += pj * float((MU_BSC ** (2 * m))) * float(l2_signed(dJ))
        print(f"{L} {B:>2}  {db_clean:.6e}  {db_noisy:.6e}  {db_ac:.6e}  {h2_clean:.6e}  {h2_noisy:.6e}  {lc_clean:.6e}  {lc_noisy:.6e}  {tv_clean:.6e}  {tv_clean*tv_clean/2:.6e}  {e_worst/8:.6e}  {db_noisy/db_clean:.6f}")

    # asymptotic scaling obstruction (TV vs H2 vs D_B)
    print()
    print("Scaling (clean): D_B/TV^2 and D_B/H2 and H2/LC")
    for L, B in [(3, 24), (4, 32), (5, 40)]:
        fam = build_family(L, B)
        pS, pG = clean_pS_pg(fam)
        d = diff_dist(fam)
        db = db_from_dists(pS, pG)
        h2 = hellinger2_from_dists(pS, pG)
        lc = lecam_from_dists(pS, pG)
        tv = float(tv_signed(d))
        print(f"  L={L} B={B}: D_B/TV^2={db/(tv*tv):.6f}  D_B/H2={db/h2:.6f}  H2/LC={h2/lc:.6f}  (TV^2={tv*tv:.6e})")

    if args.mutate:
        # False claim: the worst-mode chi-square/L2 lower bound is within a 0.1 factor
        # of clean D_B for the g0=2 family (i.e. "sharp enough" as a uniform bound).
        # Actual ratio at L=5,B=40 is ~0.083, so the threshold 0.1 is already violated.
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
        ratio = (e_worst / 8) / db_clean
        # False claim:
        if ratio >= 0.1:
            print("MUTATION FAIL: false constant-factor worst-mode claim was not caught")
            raise SystemExit(1)
        print(f"MUTATION FAIL: caught false worst-mode constant-factor claim (ratio {ratio:.6f} < 0.1)")
        raise SystemExit(1)

    print("OK")


if __name__ == "__main__":
    main()
