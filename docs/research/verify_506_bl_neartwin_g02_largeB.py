#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g02-largeB-506.md.

Constructs an actual g0=2 (gcd(h,h')=2), k=1 two-block genomic pair at
concrete L=3_000_000_000 with much larger B (crossing and super-crossing
regimes) so the A-count lower bound falls below kappa*L/B^3, then checks
the resulting near-twin gap. Also records the family-level gap structure.

Stdlib only, deterministic. --mutate changes kappa and is caught.
"""
from __future__ import annotations

import math
import sys
from collections import Counter, deque
from decimal import Decimal, getcontext


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def constants(mutate: bool = False):
    C = 300_000_000_000_000
    v5 = 45472 / 855
    c_B = math.log(2) / (684 * v5)
    kappa = 18.08 / (C * c_B)
    G0 = 0.0111 * C
    Q_LC = 4.2e-4 * C
    Q_B = 2.1e7
    lam = 14 / 15
    if mutate:
        kappa = kappa * 1.01
    return C, c_B, kappa, G0, Q_LC, Q_B, lam


def db_ps_pg_decimal(Bs: int, Ls: int, ps: int, qs: int, pps: int, qps: int, hs: int, hps: int):
    """D_B(p_S,p_g) for a two-block candidate, exact-Decimal arithmetic."""
    getcontext().prec = 120
    s1 = Decimal((ps - Ls + 1) * (pps - Ls + 1)).sqrt()
    s2 = Decimal((qs - Ls + 1) * (qps - Ls + 1)).sqrt()
    num = s1 + s2 + Decimal(2 * (Ls - 1))
    den = Decimal(hs * hps).sqrt()
    bc = num / den
    db = -bc.ln()
    cA = (ps - Ls + 1) * hps - (pps - Ls + 1) * hs
    cC = (qs - Ls + 1) * hps - (qps - Ls + 1) * hs
    cM = hps - hs
    tv = (Decimal(abs(cA)) + Decimal(abs(cC)) + Decimal(2 * (Ls - 1) * abs(cM))) / (
        Decimal(2) * Decimal(hs) * Decimal(hps)
    )
    return db, tv, bc, cA, cC, cM


def windows_cyclic(word: str, L: int):
    n = len(word)
    return [
        word[i % n : i % n + L] if i % n + L <= n else word[i % n :] + word[: (i % n + L) % n]
        for i in range(n)
    ]


def is_singleton_fiber_two_block(p: int, q: int, L: int) -> bool:
    """Mechanical singleton-fibre check for two-block A^p C^q, p,q >= L."""
    S = "A" * p + "C" * q
    wins = windows_cyclic(S, L)
    adj = {}
    in_deg = Counter()
    out_deg = Counter()
    for w in wins:
        u, v = w[:-1], w[1:]
        adj.setdefault(u, Counter())[v] += 1
        out_deg[u] += 1
        in_deg[v] += 1
    nodes = set(out_deg) | set(in_deg)
    for v in nodes:
        if in_deg[v] != out_deg[v]:
            return False
        adj.setdefault(v, Counter())
    start = "A" * (L - 1)
    seen = set()
    dq = deque([start])
    while dq:
        x = dq.popleft()
        if x in seen:
            continue
        seen.add(x)
        for y, m in adj[x].items():
            if m > 0 and y not in seen:
                dq.append(y)
    if not (seen == nodes):
        return False
    a_v = "A" * (L - 1)
    c_v = "C" * (L - 1)
    if adj[a_v].get(a_v, 0) != p - L + 1:
        return False
    if adj[c_v].get(c_v, 0) != q - L + 1:
        return False
    if adj[a_v].get("A" * (L - 2) + "C", 0) != 1:
        return False
    if adj[c_v].get("C" * (L - 2) + "A", 0) != 1:
        return False
    if sum(adj[a_v].values()) != (p - L + 1) + 1:
        return False
    if sum(adj[c_v].values()) != (q - L + 1) + 1:
        return False
    for v in nodes:
        if v in (a_v, c_v):
            continue
        outs = [(y, m) for y, m in adj[v].items() if m > 0]
        if len(outs) != 1 or outs[0][1] != 1:
            return False
    return True


def family_params(B: int, L: int):
    """g0=2 two-block family parameters (same shape as g02-candidate)."""
    h = B - 2
    hp = B - 6
    p = B // 2 + 1
    q = B // 2 - 3
    pp = B // 2 - 1
    qp = B // 2 - 5
    prod = h * hp
    g0 = math.gcd(h, hp)
    lcm_lengths = prod // g0
    return h, hp, p, q, pp, qp, prod, g0, lcm_lengths


def run(mutate: bool = False) -> None:
    C, c_B, kappa, G0, Q_LC, Q_B, lam = constants(mutate)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)
    check("G0", abs(G0 - 3.33e12) < 1e9)

    L = 3_000_000_000
    check("L > 2.2e9", L > 2_200_000_000)

    # --- Main concrete candidate: B=2^63 (crossing regime) ---
    B_pow = 63
    B = 2 ** B_pow
    h, hp, p, q, pp, qp, prod, g0, lcm_lengths = family_params(B, L)

    # Structural identities
    check("g0=2", g0 == 2)
    check("lengths", h == p + q and hp == pp + qp)
    check("h=B-2,h'=B-6", h == B - 2 and hp == B - 6)
    check("p,q,p',q'>=L", min(p, q, pp, qp) >= L)
    check("B > L", B > L)
    check("gcd(p,q)=1", math.gcd(p, q) == 1)
    check("gcd(p',q')=1", math.gcd(pp, qp) == 1)
    check("k=1: p != p'", p != pp)
    check("different lengths", h != hp)
    check("prod = 2*lcm_lengths", prod == 2 * lcm_lengths)

    # D formula
    num_A = (p - L + 1) * hp - (pp - L + 1) * h
    num_C = (q - L + 1) * hp - (qp - L + 1) * h
    num_M = hp - h
    check("D A^L coeff = 4L-12", num_A == 4 * L - 12)
    check("D C^L coeff = 4L+4", num_C == 4 * L + 4)
    check("D mixed coeff = -4", num_M == -4)
    check("D sum zero", num_A + num_C + 2 * (L - 1) * num_M == 0)
    tv_clean_num = abs(num_A) + abs(num_C) + 2 * (L - 1) * abs(num_M)
    check("TV clean numerator 16L-16", tv_clean_num == 16 * L - 16)

    # R1 via A-count projection (Hoeffding) - same L, so same Gamma lower.
    tail_A = math.exp(-0.005 * L)
    tail_r = math.exp(-0.000072 * L)
    check("tail A small", tail_A < 1e-100)
    check("tail r small", tail_r < 1e-100)
    tv_proj_prod_lower = 3.52 * L - 29
    check("TV proj lower > 3.5L", tv_proj_prod_lower > 3.5 * L)
    gamma_lower = (tv_proj_prod_lower ** 2) / 8
    check("R1 via A-count: Gamma lower > 1.39e19", gamma_lower > 1.39e19)
    check("R1 margin", gamma_lower > G0)

    # Gap computation for B=2^63 (log2 arithmetic; B is too large for float powers).
    log2_gamma_lower = math.log2(gamma_lower)
    # prod = (B-2)(B-6) ~ B^2, lcm = prod/2 ~ B^2/2.
    # Use exact log2 via Decimal for precision.
    getcontext().prec = 80
    log2_lcm_exact = Decimal(prod // 2).ln() / Decimal(2).ln()
    log2_db_lower = float(Decimal(str(log2_gamma_lower)) - 2 * log2_lcm_exact)
    log2_near_twin = math.log2(kappa * L) - 3 * B_pow
    log2_clean_approx = math.log2(4 * L) - 3 * B_pow  # 4L/B^3 family asymptotic

    # Key new point: A-count lower bound falls BELOW near-twin threshold.
    check("B=2^63: A-count lower bound below near-twin threshold", log2_db_lower < log2_near_twin)
    # But only barely (crossing regime).
    check("B=2^63: lower bound within 2 bits of threshold", log2_near_twin - log2_db_lower < 2.0)
    check("B=2^63: lower bound within 2 bits of threshold (positive gap)", log2_near_twin - log2_db_lower > 0.0)
    # Clean upper bound still above threshold.
    check("B=2^63: clean asymptotic above threshold", log2_clean_approx > log2_near_twin)
    # Gap structure: lower < threshold < clean_upper (asymptotic).
    check("B=2^63: gap ordering", log2_db_lower < log2_near_twin < log2_clean_approx)

    # Crossing formula: A-count lower bound < threshold iff B > C_cross*L/kappa.
    # C_cross = (3.52^2/8) / ? Wait: D_B lower >= gamma_lower/lcm^2 = (3.52L-29)^2/(8*lcm^2).
    # lcm = prod/2 = (B-2)(B-6)/2 ~ B^2/2.
    # So D_B lower >= (3.52L)^2/(8 * B^4/4) = (3.52L)^2 * 4 / (8*B^4) = (3.52L)^2/(2*B^4) = 12.3904*L^2/(2*B^4) = 6.1952*L^2/B^4.
    # Threshold = kappa*L/B^3.
    # Lower < threshold iff 6.1952*L^2/B^4 < kappa*L/B^3 iff 6.1952*L < kappa*B iff B > 6.1952*L/kappa.
    C_cross = (3.52 ** 2) / 2  # = 6.1952
    check("C_cross", abs(C_cross - 6.1952) < 1e-9)
    B_cross = C_cross * L / kappa
    check("crossing B ~ 5.88e18", 5.8e18 < B_cross < 6.0e18)
    check("2^62 below crossing", float(2 ** 62) < B_cross)
    check("2^63 above crossing", float(2 ** 63) > B_cross)
    check("B=2^63 is above crossing", B > B_cross)

    # --- Second concrete candidate: B=2^64 (clearly above crossing) ---
    B2_pow = 64
    B2 = 2 ** B2_pow
    h2, hp2, p2, q2, pp2, qp2, prod2, g02, lcm2 = family_params(B2, L)
    check("B2 g0=2", g02 == 2)
    check("B2 structural", min(p2, q2, pp2, qp2) >= L and math.gcd(p2, q2) == 1 and math.gcd(pp2, qp2) == 1)
    log2_lcm2 = Decimal(prod2 // 2).ln() / Decimal(2).ln()
    log2_db_lower2 = float(Decimal(str(log2_gamma_lower)) - 2 * log2_lcm2)
    log2_near_twin2 = math.log2(kappa * L) - 3 * B2_pow
    log2_clean2 = math.log2(4 * L) - 3 * B2_pow
    check("B=2^64: lower below threshold", log2_db_lower2 < log2_near_twin2)
    check("B=2^64: clean above threshold", log2_clean2 > log2_near_twin2)
    check("B=2^64: gap ordering", log2_db_lower2 < log2_near_twin2 < log2_clean2)
    # gap widens by ~1 bit in lower-vs-threshold when B doubles
    gap1 = log2_near_twin - log2_db_lower
    gap2 = log2_near_twin2 - log2_db_lower2
    check("B=2^64 gap larger than B=2^63 gap", gap2 > gap1)
    check("gap grows by ~1 bit per doubling of B", 0.8 < (gap2 - gap1) < 1.2)

    # --- Large-B regime (B=2^20000, g0=1-like scale) ---
    B3_pow = 20000
    # No need to construct integer B; use log2 arithmetic.
    log2_near_twin3 = math.log2(kappa * L) - 3 * B3_pow
    log2_clean3 = math.log2(4 * L) - 3 * B3_pow
    # lcm ~ B^2/2, so log2(lcm) ~ 2*B3_pow - 1
    log2_lcm3_approx = 2 * B3_pow - 1
    log2_db_lower3 = log2_gamma_lower - 2 * log2_lcm3_approx
    check("B=2^20000: lower below threshold", log2_db_lower3 < log2_near_twin3)
    check("B=2^20000: clean above threshold", log2_clean3 > log2_near_twin3)
    check("B=2^20000: huge gap lower-vs-threshold", log2_near_twin3 - log2_db_lower3 > 1000)
    check("B=2^20000: clean above threshold by ~30 bits", 25 < log2_clean3 - log2_near_twin3 < 35)

    # --- Clean D_B(p_S,p_g) small-B exact Decimal check (same family) ---
    for Bs in [10**6, 10**7, 10**8]:
        Ls = 1000
        Bs = Bs - (Bs % 4)
        hs, hps, ps, qs, pps, qps, prods, g0s, lcms = family_params(Bs, Ls)
        if min(ps, qs, pps, qps) < Ls:
            continue
        check(f"small family g0={g0s} B={Bs}", g0s == 2)
        db, tv, bc, cA, cC, cM = db_ps_pg_decimal(Bs, Ls, ps, qs, pps, qps, hs, hps)
        check(f"D coeff A small B={Bs}", cA == 4 * Ls - 12)
        check(f"D coeff C small B={Bs}", cC == 4 * Ls + 4)
        check(f"D coeff M small B={Bs}", cM == -4)
        ratio_db = db * Decimal(Bs ** 3) / Decimal(Ls)
        check(f"D_B(p_S,p_g)*B^3/L near 4 for B={Bs}", Decimal("3.96") < ratio_db < Decimal("4.04"))
        check(f"TV*B^2/L near 8 for B={Bs}", Decimal("7.96") < tv * Decimal(Bs ** 2) / Decimal(Ls) < Decimal("8.04"))
        check(f"BC < 1 for B={Bs}", bc < Decimal("1"))

    # --- R2 / B-marker arithmetic for g0=2, L=3e9 ---
    g0_param = 2
    check("R2 range g0=2", g0_param < math.sqrt(L / 5.5e8))
    check("drift inequality g0=2 m=1", L > 1 * (Q_B * g0_param * g0_param - 4))
    B_marker = G0 * g0_param * g0_param / (kappa * L)
    check("B marker ~1.4e12", 1.3e12 < B_marker < 1.5e12)
    check("actual B=2^63 above marker", float(B) > B_marker)
    # Crossing is much larger than marker.
    check("crossing >> marker", B_cross > 1e6 * B_marker)

    # --- Mechanical small-B actual-pair check ---
    for Bs in [24, 28, 32]:
        Ls = 3
        hs, hps, ps, qs, pps, qps, prods, g0s, lcms = family_params(Bs, Ls)
        if min(ps, qs, pps, qps) < Ls:
            continue
        S = "A" * ps + "C" * qs
        G = "A" * pps + "C" * qps
        check(f"small len S B={Bs}", len(S) == hs)
        check(f"small len g B={Bs}", len(G) == hps)
        check(f"small gcd B={Bs}", math.gcd(len(S), len(G)) == 2)
        check(f"small primitive S B={Bs}", math.gcd(ps, qs) == 1)
        check(f"small primitive g B={Bs}", math.gcd(pps, qps) == 1)
        wS = Counter(windows_cyclic(S, Ls))
        wG = Counter(windows_cyclic(G, Ls))
        check(f"small total S B={Bs}", sum(wS.values()) == hs)
        check(f"small total g B={Bs}", sum(wG.values()) == hps)
        expS = Counter()
        expS["A" * Ls] = ps - Ls + 1
        expS["C" * Ls] = qs - Ls + 1
        for r in range(1, Ls):
            expS["A" * r + "C" * (Ls - r)] += 1
            expS["C" * r + "A" * (Ls - r)] += 1
        expG = Counter()
        expG["A" * Ls] = pps - Ls + 1
        expG["C" * Ls] = qps - Ls + 1
        for r in range(1, Ls):
            expG["A" * r + "C" * (Ls - r)] += 1
            expG["C" * r + "A" * (Ls - r)] += 1
        check(f"small multiset S B={Bs}", wS == expS)
        check(f"small multiset g B={Bs}", wG == expG)
        all_keys = set(wS) | set(wG)
        cA = (ps - Ls + 1) * hps - (pps - Ls + 1) * hs
        cC = (qs - Ls + 1) * hps - (qps - Ls + 1) * hs
        cM = hps - hs
        check(f"small D A B={Bs}", cA == 4 * Ls - 12)
        check(f"small D C B={Bs}", cC == 4 * Ls + 4)
        check(f"small D M B={Bs}", cM == -4)
        for x in all_keys:
            diff = wS.get(x, 0) * hps - wG.get(x, 0) * hs
            if x == "A" * Ls:
                check(f"small D A actual B={Bs}", diff == cA)
            elif x == "C" * Ls:
                check(f"small D C actual B={Bs}", diff == cC)
            else:
                check(f"small D mixed actual B={Bs} {x}", diff == cM)
        check(f"small singleton S B={Bs}", is_singleton_fiber_two_block(ps, qs, Ls))
        check(f"small singleton g B={Bs}", is_singleton_fiber_two_block(pps, qps, Ls))


    print("OK")


def main() -> None:
    run(mutate=False)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--mutate":
        try:
            run(mutate=True)
        except AssertionError:
            print("MUTATION FAIL")
            raise SystemExit(1)
        raise SystemExit(1)
    main()
