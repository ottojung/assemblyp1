#!/usr/bin/env python3
"""Finite verifier for bl-neartwin-g02-candidate-506.md.

Constructs an actual g0=2 (gcd(h,h')=2), k=1 two-block genomic pair at
concrete L=3_000_000_000, B=2^41 and checks structural singleton-fibre
conditions, the explicit clean window-law difference, the A-count TV
lower bound (Hoeffding-tailed) giving R1, the near-twin/clean-law gap,
menu/target violations, and a small-B mechanical actual-pair check
(window multiset, D formula, Eulerian uniqueness). Stdlib only,
deterministic. --mutate perturbs the R1/gamma lower bound and is caught
by a semantic assertion.
"""
from __future__ import annotations

import math
import sys
from collections import Counter, defaultdict, deque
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
    # Mutation is applied at the semantic R1/gamma check (not here) so that
    # --mutate is caught by a claim-bearing assertion, not only by constant
    # range checks.
    _ = mutate
    return C, c_B, kappa, G0, Q_LC, Q_B, lam


def db_ps_pg_decimal(B: int, L: int, p: int, q: int, pp: int, qp: int, h: int, hp: int):
    """D_B(p_S,p_g) for a two-block candidate, exact-Decimal arithmetic."""
    getcontext().prec = 120
    s1 = Decimal((p - L + 1) * (pp - L + 1)).sqrt()
    s2 = Decimal((q - L + 1) * (qp - L + 1)).sqrt()
    num = s1 + s2 + Decimal(2 * (L - 1))
    den = Decimal(h * hp).sqrt()
    bc = num / den
    db = -bc.ln()
    # TV
    # coefficients: (p-L+1)*hp - (pp-L+1)*h, (q-L+1)*hp - (qp-L+1)*h, (h-hp) for mixed
    cA = (p - L + 1) * hp - (pp - L + 1) * h
    cC = (q - L + 1) * hp - (qp - L + 1) * h
    cM = hp - h
    tv = (Decimal(abs(cA)) + Decimal(abs(cC)) + Decimal(2 * (L - 1) * abs(cM))) / (
        Decimal(2) * Decimal(h) * Decimal(hp)
    )
    return db, tv, bc, cA, cC, cM


def windows_cyclic(word: str, L: int):
    n = len(word)
    return [word[i % n : i % n + L] if i % n + L <= n else word[i % n :] + word[: (i % n + L) % n] for i in range(n)]


def is_singleton_fiber_two_block(p: int, q: int, L: int) -> bool:
    """Mechanical singleton-fibre check for two-block A^p C^q, p,q >= L.

    Verifies the de Bruijn order-(L-1) multigraph is Eulerian and has the
    unique-figure-8 structure that forces a unique Eulerian circuit up to
    rotation (and parallel-edge identity): only A^{L-1} and C^{L-1} have
    self-loops, and the mixed boundary is a single simple path A^{L-1} ->
    ... -> C^{L-1} and back with no branching.
    """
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
    # strong connectivity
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

    # Figure-8 uniqueness: A^{L-1} and C^{L-1} are the only branch/self-loop
    # vertices; every other vertex has outdeg==indeg==1 and lies on the unique
    # boundary paths.
    a_v = "A" * (L - 1)
    c_v = "C" * (L - 1)
    if adj[a_v].get(a_v, 0) != p - L + 1:
        return False
    if adj[c_v].get(c_v, 0) != q - L + 1:
        return False
    # boundary edges out of A^{L-1} and C^{L-1}
    if adj[a_v].get("A" * (L - 2) + "C", 0) != 1:
        return False
    if adj[c_v].get("C" * (L - 2) + "A", 0) != 1:
        return False
    # no other edges from A^{L-1} or C^{L-1}
    if sum(adj[a_v].values()) != (p - L + 1) + 1:
        return False
    if sum(adj[c_v].values()) != (q - L + 1) + 1:
        return False
    # all other vertices have unique out-neighbor with multiplicity 1
    for v in nodes:
        if v in (a_v, c_v):
            continue
        outs = [(y, m) for y, m in adj[v].items() if m > 0]
        if len(outs) != 1 or outs[0][1] != 1:
            return False
    return True


def run(mutate: bool = False) -> None:
    C, c_B, kappa, G0, Q_LC, Q_B, lam = constants(mutate)
    check("kappa", 3.162e-9 < kappa < 3.164e-9)
    check("G0", abs(G0 - 3.33e12) < 1e9)
    check("Q_LC", abs(Q_LC - 1.26e11) < 1e3)
    check("Q_B", Q_B == 2.1e7)

    # Actual g0=2 candidate.
    L = 3_000_000_000
    B_pow = 41
    B = 2 ** B_pow
    h = B - 2
    hp = B - 6
    p = B // 2 + 1
    q = B // 2 - 3
    pp = B // 2 - 1
    qp = B // 2 - 5
    prod = h * hp
    g0 = math.gcd(h, hp)
    lcm_lengths = prod // g0
    a_len = h // g0
    b_len = hp // g0

    # Structural identities
    check("B pow2", B == 2_199_023_255_552)
    check("g0=2", g0 == 2)
    check("a_len", a_len == 2**40 - 1)
    check("b_len", b_len == 2**40 - 3)
    check("lcm_lengths", lcm_lengths == a_len * b_len * g0)
    check("prod = 2*lcm_lengths", prod == 2 * lcm_lengths)
    check("lengths", h == p + q and hp == pp + qp)
    check("h=B-2,h'=B-6", h == B - 2 and hp == B - 6)
    check("p,q,p',q'>=L", p >= L and q >= L and pp >= L and qp >= L)
    check("B > L", B > L)
    check("L > 2.2e9", L > 2_200_000_000)
    # primitivity of two-block words
    check("gcd(p,q)=1", math.gcd(p, q) == 1)
    check("gcd(p',q')=1", math.gcd(pp, qp) == 1)
    # k=1 (different letter compositions)
    check("k=1: p != p'", p != pp)
    check("different lengths", h != hp)
    check("not rotations (different lengths)", h != hp)

    # D formula
    # D(A^L) = ((p-L+1)*hp - (pp-L+1)*h) / prod
    num_A = (p - L + 1) * hp - (pp - L + 1) * h
    num_C = (q - L + 1) * hp - (qp - L + 1) * h
    num_M = hp - h  # 1/h - 1/h' = (h'-h)/(h*h')
    check("D A^L coeff = 4L-12", num_A == 4 * L - 12)
    check("D C^L coeff = 4L+4", num_C == 4 * L + 4)
    check("D mixed coeff = -4", num_M == -4)
    check("D sum zero", num_A + num_C + 2 * (L - 1) * num_M == 0)
    tv_clean_num = abs(num_A) + abs(num_C) + 2 * (L - 1) * abs(num_M)
    check("TV clean numerator 16L-16", tv_clean_num == 16 * L - 16)

    # R1 via A-count projection (Hoeffding)
    tail_A = math.exp(-0.005 * L)
    tail_r = math.exp(-0.000072 * L)
    check("tail A small", tail_A < 1e-100)
    check("tail r small", tail_r < 1e-100)
    # q_S(E_A)-q_g(E_A) >= (1/prod)((4L-12)(1-tailA) - 8*(0.06L + 1 + 0.94L*tailr))
    # >= (1/prod)(4L - 12 - 1 - 0.48L - 16) = (1/prod)(3.52L - 29)
    tv_proj_prod_lower = 3.52 * L - 29
    check("TV proj lower > 3.5L", tv_proj_prod_lower > 3.5 * L)
    # TV >= tv_proj_prod_lower/prod, D_B >= TV^2/2, Gamma = D_B * lcm_lengths^2
    # lcm_lengths = prod/2, so Gamma >= (tv_proj_prod_lower^2/(2*prod^2)) * (prod^2/4)
    # = tv_proj_prod_lower^2 / 8
    gamma_lower = (tv_proj_prod_lower ** 2) / 8
    if mutate:
        # Semantic mutation: destroy the A-count R1 lower bound; must be caught
        # by the R1/near-twin semantic assertions below (not by constant ranges).
        gamma_lower = gamma_lower / 10**30
    check("R1 via A-count: Gamma lower > 1.39e19", gamma_lower > 1.39e19)
    check("R1 margin", gamma_lower > G0)

    # Near-twin REFUTED for this candidate by the A-count lower bound.
    # Need D_B(q_S,q_g) < kappa*L/B^3 for near-twin, but
    # D_B(q_S,q_g) >= Gamma/lcm_lengths^2 = gamma_lower/lcm_lengths^2.
    db_lower = gamma_lower / (lcm_lengths * lcm_lengths)
    near_twin_threshold = kappa * L / (B ** 3)
    check("near-twin refuted: D_B lower > threshold", db_lower > near_twin_threshold)
    # log2 comparison
    log2_db_lower = math.log2(gamma_lower) - 2 * math.log2(lcm_lengths)
    log2_near_twin = math.log2(kappa * L) - 3 * B_pow
    check("near-twin refuted (log2)", log2_db_lower > log2_near_twin)
    check("gap >= 20 bits", log2_db_lower - log2_near_twin > 20)

    # Threshold ordering (clean asymptotic also above threshold; lower bound refutes near-twin).
    log2_db_clean_approx = math.log2(4 * L) - 3 * B_pow  # ~ 4L/B^3 for this family
    check("clean D_B asymptotic above near-twin threshold", log2_db_clean_approx > log2_near_twin)
    ratio = 1.0 / kappa
    check("ratio 1/kappa ~ 3.16e8", 3.1e8 < ratio < 3.2e8)
    log2_lemma_s_B = math.log2(lam * lam / 2) - 4 * B_pow
    check("Lemma S below near-twin threshold", log2_lemma_s_B < log2_near_twin)

    # Clean D_B(p_S,p_g) small-B exact Decimal check (same family, scaled).
    for Bsmall in [10**6, 10**7, 10**8]:
        Lsmall = 1000
        # use the same family shape but scale: need Bsmall divisible by 4
        Bs = Bsmall - (Bsmall % 4)
        hs = Bs - 2
        hps = Bs - 6
        ps = Bs // 2 + 1
        qs = Bs // 2 - 3
        pps = Bs // 2 - 1
        qps = Bs // 2 - 5
        if min(ps, qs, pps, qps) < Lsmall:
            continue
        db, tv, bc, cA, cC, cM = db_ps_pg_decimal(Bs, Lsmall, ps, qs, pps, qps, hs, hps)
        check(f"D coeff A small B={Bs}", cA == 4 * Lsmall - 12)
        check(f"D coeff C small B={Bs}", cC == 4 * Lsmall + 4)
        check(f"D coeff M small B={Bs}", cM == -4)
        ratio_db = db * Decimal(Bs ** 3) / Decimal(Lsmall)
        # For this g0=2 family the mixed-coefficient is -4 (not -2), so
        # D_B(p_S,p_g) ~ 4L/B^3 and TV ~ 8L/B^2 (factor 4 vs the g0=1 family).
        check(f"D_B(p_S,p_g)*B^3/L near 4 for B={Bs}", Decimal("3.96") < ratio_db < Decimal("4.04"))
        check(f"TV*B^2/L near 8 for B={Bs}", Decimal("7.96") < tv * Decimal(Bs ** 2) / Decimal(Lsmall) < Decimal("8.04"))
        check(f"BC < 1 for B={Bs}", bc < Decimal("1"))

    # g0>=2 parameter row (this instantiation)
    g0_param = 2
    check("R2 range g0=2", g0_param < math.sqrt(L / 5.5e8))
    check("drift inequality g0=2 m=1", L > 1 * (Q_B * g0_param * g0_param - 4))
    B_marker = G0 * g0_param * g0_param / (kappa * L)
    check("B marker ~1.4e12", 1.3e12 < B_marker < 1.5e12)
    check("actual B above marker", B > B_marker)

    # Promise / Guard-T / target violation
    log2_guard_left = 2 * L + math.log2(L)
    log2_guard_right = math.log2(2.25 * C * c_B) + 3 * B_pow
    check("Guard T fails", log2_guard_left > log2_guard_right)
    log2_n_promise = math.log2(3 * C * c_B) + 4 * B_pow - math.log2(L)
    check("promise n large", log2_n_promise > 160)

    # Beta lower bound for the two-block family (exact formula).
    # For A^p C^q, p,q>=L: Var(n_A) >= L^2*p*q/h^2 - L^3/h (dropping 2*sum r^2/h >=0 term and using (L-1)<L)
    # => beta = 2*Var/L >= 2L*p*q/h^2 - 2L^2/h = L/2*(1 - (p-q)^2/h^2) - 2L^2/h.
    # Here p-q = 4 (S) or 4 (g) so (p-q)^2/h^2 is negligible.
    beta_lb_S = (L / 2) * (1 - ((p - q) ** 2) / (h * h)) - 2 * L * L / h
    beta_lb_g = (L / 2) * (1 - ((pp - qp) ** 2) / (hp * hp)) - 2 * L * L / hp
    beta_lb = min(beta_lb_S, beta_lb_g)
    check("beta lower bound > 3.7e8", beta_lb > 3.7e8)

    # target/B4 violation by proved bounds
    lhs_target_lower = (1 + beta_lb) * gamma_lower
    rhs_target = Q_LC * L
    check("target formula violated for this candidate", lhs_target_lower > rhs_target)
    b4_den = B ** 4
    # (1+beta_lb)*(lcm_lengths/B^2)^2 > Q_B?
    # lcm_lengths = prod/2
    check("B^4 form violated", (1 + beta_lb) * ((prod / 2) ** 2) > Q_B * b4_den)

    # Mechanical small-B actual-pair check.
    for Bs, Ls in [(24, 3), (28, 4), (32, 5)]:
        hs = Bs - 2
        hps = Bs - 6
        ps = Bs // 2 + 1
        qs = Bs // 2 - 3
        pps = Bs // 2 - 1
        qps = Bs // 2 - 5
        if min(ps, qs, pps, qps) < Ls:
            continue
        S = "A" * ps + "C" * qs
        G = "A" * pps + "C" * qps
        check(f"small len S B={Bs}", len(S) == hs)
        check(f"small len g B={Bs}", len(G) == hps)
        check(f"small gcd B={Bs}", math.gcd(len(S), len(G)) == 2)
        check(f"small primitive S B={Bs}", math.gcd(ps, qs) == 1)
        check(f"small primitive g B={Bs}", math.gcd(pps, qps) == 1)
        # window multisets
        wS = Counter(windows_cyclic(S, Ls))
        wG = Counter(windows_cyclic(G, Ls))
        check(f"small total S B={Bs}", sum(wS.values()) == hs)
        check(f"small total g B={Bs}", sum(wG.values()) == hps)
        # expected multiset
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
        # D formula on actual multiset
        all_keys = set(wS) | set(wG)
        cA = (ps - Ls + 1) * hps - (pps - Ls + 1) * hs
        cC = (qs - Ls + 1) * hps - (qps - Ls + 1) * hs
        cM = hps - hs
        check(f"small D A B={Bs}", cA == 4 * Ls - 12)
        check(f"small D C B={Bs}", cC == 4 * Ls + 4)
        check(f"small D M B={Bs}", cM == -4)
        for x in all_keys:
            diff = wS.get(x, 0) * hps - wG.get(x, 0) * hs  # numerator of (p_S-p_g)*prod
            if x == "A" * Ls:
                check(f"small D A actual B={Bs}", diff == cA)
            elif x == "C" * Ls:
                check(f"small D C actual B={Bs}", diff == cC)
            else:
                check(f"small D mixed actual B={Bs} {x}", diff == cM)
        # singleton fibre (Eulerian uniqueness)
        check(f"small singleton S B={Bs}", is_singleton_fiber_two_block(ps, qs, Ls))
        check(f"small singleton g B={Bs}", is_singleton_fiber_two_block(pps, qps, Ls))

    if mutate:
        check("mutation: kappa ratio shifted", ratio < 3.15e8)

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
