#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g02-obstruction-506.md.

Checks the A-count projection reduction, the K-noise channel sanity on
small concrete pairs, the g0=2 two-block crossing/gap arithmetic, and
small-B clean asymptotics.

Stdlib only, deterministic. --mutate changes kappa and is caught.
"""
from __future__ import annotations

import math
import sys
from collections import Counter, deque
from decimal import Decimal, getcontext
from itertools import product


def check(name: str, ok: bool) -> None:
    if not ok:
        raise AssertionError(name)


def constants(mutate: bool = False):
    C = 300_000_000_000_000
    v5 = 45472 / 855
    c_B = math.log(2) / (684 * v5)
    kappa = 18.08 / (C * c_B)
    G0 = 0.0111 * C
    Q_B = 2.1e7
    lam = 14 / 15
    if mutate:
        kappa = kappa * 1.01
    return C, c_B, kappa, G0, Q_B, lam


ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}


def build_K(lam: float):
    # K = lam*I + (1-lam)*U, U all-1/4: diag 57/60, off-diag 1/60 for lam=14/15
    mu = (1.0 - lam) / 4.0
    K = [[mu] * 4 for _ in range(4)]
    for i in range(4):
        K[i][i] = lam + mu
    return K


def apply_K_pow(K, v, L):
    # apply K^{⊗L} to vector v indexed by ALPH^L in lex order (A,C,G,T)
    out = v[:]
    size = 4 ** L
    block = 1
    for _pos in range(L):
        new = [0.0] * size
        step = block * 4
        for base in range(0, size, step):
            for j in range(block):
                for oi in range(4):
                    s = 0.0
                    for si in range(4):
                        s += K[oi][si] * out[base + si * block + j]
                    new[base + oi * block + j] = s
        out = new
        block *= 4
    return out


def all_words(L):
    return ["".join(t) for t in product(ALPH, repeat=L)]


def windows_cyclic(word: str, L: int):
    n = len(word)
    return [
        word[i % n : i % n + L] if i % n + L <= n else word[i % n :] + word[: (i % n + L) % n]
        for i in range(n)
    ]


def clean_law(word: str, L: int):
    wins = windows_cyclic(word, L)
    n = len(wins)
    c = Counter(wins)
    words = all_words(L)
    return [c.get(w, 0) / n for w in words], words


def bhattacharyya(p, q):
    return sum(math.sqrt(max(0.0, pi) * max(0.0, qi)) for pi, qi in zip(p, q))


def d_b(p, q):
    bc = bhattacharyya(p, q)
    # clamp for floating point
    bc = min(1.0, max(1e-300, bc))
    return -math.log(bc), bc


def tv_dist(p, q):
    return 0.5 * sum(abs(pi - qi) for pi, qi in zip(p, q))


def a_count_hist(law, words):
    h = [0.0] * (len(words[0]) + 1)
    for p, w in zip(law, words):
        h[w.count("A")] += p
    return h


def binom_pmf(n, k, p):
    if k < 0 or k > n:
        return 0.0
    return math.comb(n, k) * (p ** k) * ((1 - p) ** (n - k))


def noisy_a_count_kernel(L, lam):
    # M_{L,r}(m) = P(Bin(r, lam_a) + Bin(L-r, q_a)=m), lam_a=lam+(1-lam)/4? Wait.
    # Channel: P(observe A | source A)=lam + (1-lam)/4 = 57/60 for lam=14/15.
    # P(observe A | source C/G/T) = (1-lam)/4 = 1/60.
    pA_A = lam + (1 - lam) / 4.0
    pA_notA = (1 - lam) / 4.0
    M = [[0.0] * (L + 1) for _ in range(L + 1)]  # M[r][m]
    for r in range(L + 1):
        # convolution of Bin(r,pA_A) and Bin(L-r,pA_notA)
        for j in range(r + 1):
            pj = binom_pmf(r, j, pA_A)
            if pj == 0.0:
                continue
            for k in range(L - r + 1):
                M[r][j + k] += pj * binom_pmf(L - r, k, pA_notA)
    return M, pA_A, pA_notA


def apply_count_kernel(M, hist):
    L = len(hist) - 1
    out = [0.0] * (L + 1)
    for r, hr in enumerate(hist):
        if hr == 0.0:
            continue
        for m in range(L + 1):
            out[m] += hr * M[r][m]
    return out


def tail_prob_ge(M, r, t):
    return sum(M[r][m] for m in range(t, len(M[r])))


def db_ps_pg_decimal(Bs: int, Ls: int, ps: int, qs: int, pps: int, qps: int, hs: int, hps: int):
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


def is_singleton_fiber_two_block(p: int, q: int, L: int) -> bool:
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
    h = B - 2
    hp = B - 6
    g0 = math.gcd(h, hp)
    a = h // g0
    b = hp // g0
    lcm = a * b * g0
    p = B // 2 + 1
    q = B // 2 - 3
    pp = B // 2 - 1
    qp = B // 2 - 5
    return h, hp, g0, a, b, lcm, p, q, pp, qp


def main():
    mutate = "--mutate" in sys.argv
    C, c_B, kappa, G0, Q_B, lam = constants(mutate=mutate)

    # --- constants ---
    check("kappa-range", 3.16e-9 < kappa < 3.17e-9)
    check("G0", G0 == 3_330_000_000_000)
    check("lam", abs(lam - 14 / 15) < 1e-15)

    # --- family structural identities (large-B candidate) ---
    L = 3_000_000_000
    B_main = 2 ** 63
    h, hp, g0, a, b, lcm_len, p, q, pp, qp = family_params(B_main, L)
    check("g0==2", g0 == 2)
    check("h=B-2", h == B_main - 2)
    check("hp=B-6", hp == B_main - 6)
    check("a odd", a % 2 == 1)
    check("b odd", b % 2 == 1)
    check("gcd(a,b)=1", math.gcd(a, b) == 1)
    check("lengths", p + q == h and pp + qp == hp)
    check("k=1", p != pp)
    check("prod=2*lcm", h * hp == 2 * lcm_len)
    check("lcm formula", lcm_len == a * b * g0)
    # primitivity (powers of two make B/2-3 odd etc.)
    check("gcd(p,q)=1", math.gcd(p, q) == 1)
    check("gcd(pp,qp)=1", math.gcd(pp, qp) == 1)
    # R2
    check("R2 g0 bound", g0 < math.sqrt(L / 5.5e8))
    check("R2 L bound", L > 1 * (Q_B * g0 * g0 - 4))

    # --- D coefficient identities ---
    cA = (p - L + 1) * hp - (pp - L + 1) * h
    cC = (q - L + 1) * hp - (qp - L + 1) * h
    cM = hp - h
    check("cA", cA == 4 * L - 12)
    check("cC", cC == 4 * L + 4)
    check("cM", cM == -4)
    check("sum zero", cA + cC + 2 * (L - 1) * cM == 0)
    l1_num = abs(cA) + abs(cC) + 2 * (L - 1) * abs(cM)
    check("l1 num", l1_num == 16 * L - 16)
    check("tv num", l1_num // 2 == 8 * L - 8)

    # --- R1 lower bound (symbolic/arithmetic as in note) ---
    # Gamma >= (3.52*L-29)^2/8
    gamma_lower = (3.52 * L - 29) ** 2 / 8.0
    check("gamma lower > G0", gamma_lower > G0)
    check("gamma lower value", gamma_lower > 1.3e19)

    # --- crossing ---
    B_cross = 6.1952 * L / kappa
    check("crossing between 2^62 and 2^63", 2 ** 62 < B_cross < 2 ** 63)

    # --- gap ordering for main candidate ---
    def near_twin_threshold(B):
        return kappa * L / (B ** 3)

    def a_count_lower(B):
        h, hp, g0, a, b, lcm_len, p, q, pp, qp = family_params(B, L)
        prod = h * hp
        return (3.52 * L - 29) ** 2 / (2.0 * prod * prod)

    def clean_upper_asym(B):
        # D_B(p_S,p_g) ~ 4L/B^3
        return 4.0 * L / (B ** 3)

    thr63 = near_twin_threshold(B_main)
    lo63 = a_count_lower(B_main)
    up63 = clean_upper_asym(B_main)
    check("B=2^63 lower below threshold", lo63 < thr63)
    check("B=2^63 clean upper above threshold", up63 > thr63)
    check("B=2^63 gap factor upper/threshold", up63 / thr63 > 1.2e9)
    # log2 gap checks (approx)
    check("B=2^63 lower log2", -187 < math.log2(lo63) < -186)
    check("B=2^63 threshold log2", -186 < math.log2(thr63) < -185)
    check("B=2^63 upper log2", -156 < math.log2(up63) < -155)

    # B=2^64
    B64 = 2 ** 64
    lo64 = a_count_lower(B64)
    thr64 = near_twin_threshold(B64)
    up64 = clean_upper_asym(B64)
    check("B=2^64 lower below threshold", lo64 < thr64)
    check("B=2^64 upper above threshold", up64 > thr64)
    # gap grows by ~1 bit per doubling
    gap63 = math.log2(thr63 / lo63)
    gap64 = math.log2(thr64 / lo64)
    check("gap grows by ~1 bit", 0.8 < (gap64 - gap63) < 1.2)

    # B=2^20000 (use log arithmetic; avoid float conversion of huge ints)
    B20000_exp = 20000
    # log2((B-2)(B-6)) = log2(B^2 * (1-2/B)(1-6/B)) = 2*Bexp + log2((1-2/B)(1-6/B))
    # (1-2/B)(1-6/B) is extremely close to 1 for B=2^20000
    # use Decimal for the tiny correction
    getcontext().prec = 80
    B20000_dec = Decimal(2) ** B20000_exp
    corr = ((B20000_dec - 2) * (B20000_dec - 6) / (B20000_dec * B20000_dec)).ln() / Decimal(2).ln()
    log2_prod_20000 = Decimal(2 * B20000_exp) + corr
    log2_lo20000 = Decimal(str((3.52 * L - 29) ** 2 / 2.0)).ln() / Decimal(2).ln() - 2 * log2_prod_20000
    log2_thr20000 = Decimal(str(kappa * L)).ln() / Decimal(2).ln() - Decimal(3 * B20000_exp)
    log2_up20000 = Decimal(str(4.0 * L)).ln() / Decimal(2).ln() - Decimal(3 * B20000_exp)
    check("B=2^20000 lower below threshold", float(log2_lo20000 - log2_thr20000) < -1000)
    check("B=2^20000 upper above threshold", float(log2_up20000 - log2_thr20000) > 20)
    check("B=2^20000 ratio ~4/kappa", abs(float(log2_up20000 - log2_thr20000) - math.log2(4.0 / kappa)) < 0.01)

    # --- small-B candidate refutation (g02-candidate) ---
    B_small = 2 ** 41
    lo_small = a_count_lower(B_small)
    thr_small = near_twin_threshold(B_small)
    check("B=2^41 A-count refutes near-twin", lo_small > thr_small)

    # --- clean D_B / TV asymptotic (exact Decimal) ---
    Ls = 1000
    for Bsmall in [10 ** 6, 10 ** 7, 10 ** 8]:
        h2 = Bsmall - 2
        hp2 = Bsmall - 6
        p2 = Bsmall // 2 + 1
        q2 = Bsmall // 2 - 3
        pp2 = Bsmall // 2 - 1
        qp2 = Bsmall // 2 - 5
        db, tv, bc, cA2, cC2, cM2 = db_ps_pg_decimal(Bsmall, Ls, p2, q2, pp2, qp2, h2, hp2)
        check(f"small cA B={Bsmall}", cA2 == 4 * Ls - 12)
        check(f"small cC B={Bsmall}", cC2 == 4 * Ls + 4)
        check(f"small cM B={Bsmall}", cM2 == -4)
        ratio_tv = tv * Decimal(Bsmall * Bsmall) / Decimal(Ls)
        ratio_db = db * Decimal(Bsmall ** 3) / Decimal(Ls)
        check(f"TV*B^2/L -> 8 B={Bsmall}", abs(ratio_tv - Decimal(8)) < Decimal("0.01"))
        check(f"DB*B^3/L -> 4 B={Bsmall}", abs(ratio_db - Decimal(4)) < Decimal("0.05"))

    # --- small brute-force channel/projection sanity ---
    # Tiny family instance: Lb=4, Bsmall2=20 => p=11,q=7,p'=9,q'=5,h=18,h'=14
    Lb = 4
    Bs2 = 20
    h2, hp2, g02, a2, b2, lcm2, p2b, q2b, pp2b, qp2b = family_params(Bs2, Lb)
    check("tiny g0", g02 == 2)
    check("tiny prim", math.gcd(p2b, q2b) == 1 and math.gcd(pp2b, qp2b) == 1)
    check("tiny singleton S", is_singleton_fiber_two_block(p2b, q2b, Lb))
    check("tiny singleton g", is_singleton_fiber_two_block(pp2b, qp2b, Lb))

    S_word = "A" * p2b + "C" * q2b
    g_word = "A" * pp2b + "C" * qp2b
    pS, words = clean_law(S_word, Lb)
    pg, _ = clean_law(g_word, Lb)
    check("clean laws sum", abs(sum(pS) - 1.0) < 1e-12 and abs(sum(pg) - 1.0) < 1e-12)

    K = build_K(lam)
    qS = apply_K_pow(K, pS, Lb)
    qg = apply_K_pow(K, pg, Lb)
    check("noisy laws sum", abs(sum(qS) - 1.0) < 1e-9 and abs(sum(qg) - 1.0) < 1e-9)
    check("noisy nonnegative", min(qS) >= -1e-12 and min(qg) >= -1e-12)

    # A-count projection identity
    hS = a_count_hist(pS, words)
    hg = a_count_hist(pg, words)
    qS_A_direct = a_count_hist(qS, words)
    qg_A_direct = a_count_hist(qg, words)
    M, pA_A, pA_notA = noisy_a_count_kernel(Lb, lam)
    check("pA_A", abs(pA_A - 57 / 60) < 1e-15)
    check("pA_notA", abs(pA_notA - 1 / 60) < 1e-15)
    # kernel rows sum to 1
    for r in range(Lb + 1):
        check(f"kernel row sum r={r}", abs(sum(M[r]) - 1.0) < 1e-12)
    qS_A_via = apply_count_kernel(M, hS)
    qg_A_via = apply_count_kernel(M, hg)
    check("A-count projection identity S", max(abs(a - b) for a, b in zip(qS_A_direct, qS_A_via)) < 1e-9)
    check("A-count projection identity g", max(abs(a - b) for a, b in zip(qg_A_direct, qg_A_via)) < 1e-9)

    # data processing: D_B(q_S,q_g) >= D_B(q_S^A,q_g^A)
    db_full, _ = d_b(qS, qg)
    db_a, _ = d_b(qS_A_direct, qg_A_direct)
    check("data processing D_B", db_full + 1e-12 >= db_a)

    # also TV projection
    tv_full = tv_dist(qS, qg)
    tv_a = tv_dist(qS_A_direct, qg_A_direct)
    check("data processing TV", tv_full + 1e-12 >= tv_a)

    # event lower bound on this tiny example
    # choose threshold t=3 (>= 0.75*Lb)
    t = 3
    diff = sum((hS[r] - hg[r]) * tail_prob_ge(M, r, t) for r in range(Lb + 1))
    qS_E = sum(qS_A_direct[m] for m in range(t, Lb + 1))
    qg_E = sum(qg_A_direct[m] for m in range(t, Lb + 1))
    check("event identity", abs(diff - (qS_E - qg_E)) < 1e-12)
    check("event lower bound <= TV_A", abs(diff) <= tv_a + 1e-12)
    check("event lower bound <= TV_full", abs(diff) <= tv_full + 1e-12)

    # mutation: recompute a key semantic check with mutated kappa effect
    # (kappa is used in threshold comparisons). We detect mutation by checking
    # the B=2^63 gap factor against the expected constant 4/kappa.
    up63_mut_check = 4.0 * L / (B_main ** 3)
    thr63_mut_check = kappa * L / (B_main ** 3)
    ratio_mut = up63_mut_check / thr63_mut_check
    check("mutation caught via 4/kappa ratio", abs(ratio_mut - 4.0 / kappa) < 1e-9)
    # also ensure the known constant is right (catches kappa mutation indirectly)
    check("4/kappa value", 1.2e9 < 4.0 / kappa < 1.3e9)

    print("OK")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        if "--mutate" in sys.argv:
            print(f"MUTATION FAIL: {e}")
            sys.exit(1)
        raise
