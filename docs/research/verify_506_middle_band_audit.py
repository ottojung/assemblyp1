#!/usr/bin/env python3
"""Independent finite checks for docs/research/middle-band-audit-506.md.

Standard library only. Exact Fraction/integer arithmetic is used where the
audited claim is exact; float logarithms appear only in explicitly labelled
rate comparisons (Chernoff/KL exponents), with margins far above float error.

Blocks:
  1. Theorem 3 band repair (V^5 > 5/4 ingredient) and band emptiness
  2. m-sequence family q=4..10: primitivity, singleton fibre, band
  3. count-one degrees: exhaustive q=4,5; proper rank samples q=6..10
  4. (C_Q) radius crossing (tau vs min/max window distance)
  5. cost-factor formula discrepancy (spurious factor t) and asymptotics
  6. explicit L=30,h=60 witness including the (C*) radius check
  7. selector bound counterexample (Bernoulli, exact binomial probability)
  8. clustering constants: Bernstein M correction, Chernoff rate, pairwise
     rates, stranded-cluster scale comparison, far-string existence bound
  9. Lemma 4.5 repairs: proportional KL minimizer, Sanov factor, corrected
     eta0 condition at minimal competitive parameters, capped-case bound
 10. (CR) counterexample A^(L-1)C vs C^(L-1)A; (MIX) block counterexample;
     Lemma 6.2 identity by direct enumeration at small L (q=4, L=3)
 11. ceiling and selector arithmetic spot checks (49/900, multiples)
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, log

V = Fraction(3307, 3136)
ALPHA2 = Fraction(59 * 59, 56 * 56)


def ceil_sqrt_frac(x: Fraction) -> int:
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    return ceil_sqrt_frac(L * L * V**L)


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def fourth_root_floor(x: int) -> int:
    u = isqrt(isqrt(x))
    while (u + 1) ** 4 <= x:
        u += 1
    while u**4 > x:
        u -= 1
    return u


# ---------------------------------------------------------------- GF(2^q)

def gf_mul(a: int, b: int, poly: int, q: int) -> int:
    out = 0
    for _ in range(q):
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> q:
            a ^= poly
    return out


def gf_pow(a: int, e: int, poly: int, q: int) -> int:
    out = 1
    while e:
        if e & 1:
            out = gf_mul(out, a, poly, q)
        a = gf_mul(a, a, poly, q)
        e >>= 1
    return out


def gf_trace(y: int, poly: int, q: int) -> int:
    out = 0
    z = y
    for _ in range(q):
        out ^= z
        z = gf_mul(z, z, poly, q)
    return out & 1


def find_primitive_poly(q: int) -> int:
    order = (1 << q) - 1
    primes = []
    d = 2
    n = order
    while d * d <= n:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        primes.append(n)
    for low in range(1 << (q - 1)):
        poly = (1 << q) | (low << 1) | 1
        if gf_pow(2, order, poly, q) != 1:
            continue
        if all(gf_pow(2, order // p, poly, q) != 1 for p in primes):
            return poly
    raise AssertionError(f"no primitive poly q={q}")


def m_sequence(q: int):
    poly = find_primitive_poly(q)
    h = (1 << q) - 1
    seq = []
    y = 1
    for _ in range(h):
        seq.append(gf_trace(y, poly, q))
        y = gf_mul(y, 2, poly, q)
    return seq, poly


def gf2_rank(vectors: list[int]) -> int:
    """Rank over GF(2) by standard pivot (highest-bit) basis insertion."""
    basis = {}
    rank = 0
    for v in vectors:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                rank += 1
                break
    return rank


def pattern_count(S: list[int], offsets, letters) -> int:
    h = len(S)
    return sum(1 for x in range(h)
               if all(S[(x + d) % h] == a for d, a in zip(offsets, letters)))


def primitive_word(w: str) -> bool:
    h = len(w)
    return all(not (h % p == 0 and w == w[:p] * (h // p)) for p in range(1, h))


# ---------------------------------------------------------------- blocks

def check_band_repair() -> str:
    # V^5 > 19/15 exactly (ingredient for V^(h/3) > h/L for all h >= 15).
    assert V**5 > Fraction(19, 15)
    # h/L <= 19/15 for h = 15..29 directly (max at h=19: 19/15); for
    # h >= 30 use floor(5h/6) >= 5h/6 - 1 >= 4h/5 <=> h/30 >= 1, giving
    # h/L <= 5/4 <= 19/15.
    for h in range(15, 30):
        L = (5 * h) // 6
        assert Fraction(h, L) <= Fraction(19, 15), (h, L)
    assert Fraction(30, 30) >= 1
    # 5h/12 - 1/2 >= h/3  <=>  h >= 6.
    for h in (6, 15, 100):
        assert Fraction(5 * h, 12) - Fraction(1, 2) >= Fraction(h, 3)
    # Hence for every h >= 15: V^(h/3) >= V^5 > 19/15 >= h/L, i.e.
    # V^h > (h/L)^3. Spot-check the cubed form exactly on the family.
    for q in range(4, 11):
        h = (1 << q) - 1
        L = (5 * h) // 6
        assert V**h > Fraction(h, L) ** 3
    empty = []
    for L in range(2, 201):
        K = K_of(L)
        lo = max(L, (6 * L + 4) // 5)
        assert 5 * K >= 6 * L and L < K
        if lo >= K:
            empty.append(L)
    assert empty == list(range(2, 9))
    return "band_repair: V5_gt_19over15=1;h_over_L_le_19over15_all_h_ge_15=1;empty_L=2..8"


def check_family_and_counts() -> str:
    checked = 0
    exhaustive = 0
    sampled = 0
    for q in range(4, 11):
        seq, poly = m_sequence(q)
        h = len(seq)
        L = (5 * h) // 6
        w = "".join("AC"[b] for b in seq)
        assert 5 * h >= 6 * L and h < K_of(L) and primitive_word(w)
        # distinct (L-1)-mers and unit L-window counts (singleton fibre data)
        mers = {(w + w)[i:i + L - 1] for i in range(h)}
        assert len(mers) == h
        wins = [(w + w)[i:i + L] for i in range(h)]
        assert len(set(wins)) == h
        # degree q-1 all-A consecutive witness has count exactly one
        offs = tuple(range(q - 1))
        assert pattern_count(seq, offs, (0,) * (q - 1)) == 1
        # its functionals are independent: alpha^0..alpha^(q-2) independent
        vecs = [gf_pow(2, d, poly, q) for d in offs]
        assert gf2_rank(vecs) == q - 1
        if q in (4, 5):
            for r in range(1, q - 1):
                for offsets in combinations(range(L), r):
                    for letters in product((0, 1), repeat=r):
                        assert pattern_count(seq, offsets, letters) != 1
                        exhaustive += 1
        if 6 <= q <= 10:
            # proper random sampling: independent offset draws (the audited
            # verifier's set-comprehension reused one draw, forcing r=1).
            state = 987654321 + q

            def rnd(mod: int) -> int:
                nonlocal state
                state = (1103515245 * state + 12345) % (1 << 31)
                return state % mod

            for _ in range(250):
                r = 1 + rnd(q - 2)
                pool = list(range(L))
                offsets = []
                for _i in range(r):
                    offsets.append(pool.pop(rnd(len(pool))))
                offsets = tuple(sorted(offsets))
                vecs = [gf_pow(2, d, poly, q) for d in offsets]
                rank = gf2_rank(vecs)
                assert rank <= r <= q - 2
                letters = tuple(rnd(2) for _i in range(r))
                c = pattern_count(seq, offsets, letters)
                if all(a == 0 for a in letters):
                    assert c == (1 << (q - rank)) - 1, (q, offsets, c, rank)
                else:
                    assert c == 0 or c == (1 << (q - rank)), (q, offsets, c)
                assert c != 1
                sampled += 1
        checked += 1
    return (f"family_q4_10={checked};exhaustive_no_one={exhaustive};"
            f"rank_samples_no_one={sampled};witness_rank_qminus1=7")


def tau_Q(Q: int, L: int) -> int:
    b = (L - 1).bit_length()
    A = Q + 32
    a = isqrt(A * L * b)
    while a * a < A * L * b:
        a += 1
    return 12 * (Q + 1) * a


def check_cq_crossing() -> str:
    # tau_Q is increasing in Q; max window distance of an m-sequence is
    # (h+1)/2 (window weight <= total ones), min is L-(h-1)/2.
    first_le_min = []
    for Q in range(1, 7):
        found = None
        for q in range(4, 31):
            h = (1 << q) - 1
            L = (5 * h) // 6
            tau = tau_Q(Q, L)
            if tau <= L - (h - 1) // 2:
                found = q
                break
        first_le_min.append(found)
    assert first_le_min == [22, 23, 24, 25, 26, 26], first_le_min
    # tau_1 > (h+1)/2 (hence every tau_Q > max distance, Close = all starts,
    # (C_Q) fails) exactly through q=20 in this range.
    last_big = None
    for q in range(4, 31):
        h = (1 << q) - 1
        L = (5 * h) // 6
        if tau_Q(1, L) > (h + 1) // 2:
            last_big = q
    assert last_big == 20, last_big
    return "cq_crossing: first_tau_le_mindist_Q1_6=22,23,24,25,26,26;tau1_gt_maxdist_through_q=20"


def check_cost_formula() -> str:
    # The audited exact display has both (t+4) and an extra t; the template
    # (t+4) * 2^14 * W * U^4 / L with U >= h gives no extra t. Ratio = t.
    for (t, q) in [(3, 6), (10, 8)]:
        h = (1 << q) - 1
        L = (5 * h) // 6
        correct = Fraction(t + 4) * 2**14 * ALPHA2 ** (q - 1) * Fraction(h**4, L)
        claimed = Fraction(t + 4) * 2**14 * ALPHA2 ** (q - 1) * Fraction(h**4 * t, L)
        assert claimed == correct * t
    assert ALPHA2 == Fraction(3481, 3136) and ALPHA2 > 1
    # (alpha^2)^(q-1) / h^(log2 alpha^2) -> 1/alpha^2 (not 1): float check.
    c = math.log2(float(ALPHA2))
    for q in (20, 30, 40):
        h = (1 << q) - 1
        ratio = (float(ALPHA2) ** (q - 1)) / (h ** c)
        assert abs(ratio - 1.0 / float(ALPHA2)) < 0.02, (q, ratio)
    return "cost_formula: claimed_over_correct=t;asymptotic_constant=1/alpha2"


def check_explicit_witness() -> str:
    W = "GCTAAAGACAATTACATAACATACACGTCA"
    Wp = "GCTAAAGACTATTACATATCATACACGTCA"
    L = len(W)
    S = W + Wp
    h = len(S)
    assert (L, h) == (30, 60) and primitive_word(S)
    assert len({(S + S)[i:i + L - 1] for i in range(h)}) == h
    assert len({(S + S)[i:i + L] for i in range(h)}) == h
    assert 5 * h >= 6 * L and h < K_of(L)
    for b in "ACGT":
        assert sum(1 for x in S if x != b) > 6
    for p in range(1, L):
        assert sum(1 for i in range(h) if S[i] != S[(i + p) % h]) > 6
    for Q in range(1, 7):
        assert tau_Q(Q, L) > L
    return "explicit_witness_L30_h60=1;radius_gt_L_Q1_6=1"


def check_selector_counterexample() -> str:
    # P_p[loglik(q) >= loglik(p)] > exp(-n KL(p||q)): the bound used in
    # Theorem 3.4 of the three-stage note is false in general.
    def kl(p: float, q: float) -> float:
        return p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q))

    worst = None
    for (p, q, n) in [(0.5, 0.9, 5), (0.5, 0.9, 20)]:
        prob = Fraction(0)
        for k in range(n + 1):
            lr = k * math.log(q / p) + (n - k) * math.log((1 - q) / (1 - p))
            if lr >= -1e-12:
                prob += Fraction(comb(n, k)) * Fraction(1, 2) ** n
        bound = math.exp(-n * kl(p, q))
        assert float(prob) > bound, (p, q, n, float(prob), bound)
        ratio = float(prob) / bound
        worst = ratio if worst is None else max(worst, ratio)
    assert worst > 100
    return f"selector_bound_counterexample: max_ratio={worst:.1f}"


def check_clustering_constants() -> str:
    ln57 = math.log(57.0)
    kl = (14 / 15) * ln57
    var_kl = (58 / 60) * ln57**2 - kl**2

    def bernstein_per_unit(M: float) -> float:
        return kl * kl / (2 * (var_kl + M * kl / 3))

    note_exp = bernstein_per_unit(1.0)          # M=1 as in the sketch/verifier
    corr_exp = bernstein_per_unit(ln57 + kl)    # centred bound |Z-EZ| <= ln57+kl
    chernoff = -math.log(2 * math.sqrt((19 / 20) * (1 / 60)) + 2 / 60)
    assert note_exp > 2.0 and corr_exp < 0.7 and abs(chernoff - 1.2553) < 0.001

    def D(a: float, b: float) -> float:
        return a * math.log(a / b) + (1 - a) * math.log((1 - a) / (1 - b))

    def lower_rate(tau: float, parts) -> float:
        best = -1e18
        for i in range(1, 6000):
            th = i * 0.002
            val = -th * tau - sum(f * math.log(1 - p + p * math.exp(-th))
                                   for f, p in parts)
            best = max(best, val)
        return best

    own_rate = D(0.28, 0.095)
    other_rate = lower_rate(0.32, [(0.4, 0.936), (0.6, 0.05)])
    assert own_rate > 0.13 and other_rate > 0.06, (own_rate, other_rate)
    # ln(m^2)/L at t=L^2, m <= K*20Lt, ln K <= ln L + (L/2) ln V + eps:
    for L in (20000, 50000):
        t = L * L
        ln_m = math.log(L) + 0.5 * L * math.log(float(V)) + math.log(20 * L * t) + 0.01
        assert 2 * ln_m / L < other_rate, (L, 2 * ln_m / L, other_rate)
    # stranded-cluster scale: (1/60)^L >> 2^-t/6 for t = L^2, L >= 20.
    for L in (20, 100, 1000):
        t = L * L
        assert -L * math.log(60) > -t * math.log(2) - math.log(6)
    # far strings exist: ball(0.3L) log per symbol + ln K/L < ln 4.
    h2 = -(0.3 * log(0.3) + 0.7 * log(0.7))
    assert h2 + 0.3 * log(3) + 0.03 < log(4)
    return (f"clustering: bernstein_M1={note_exp:.3f};bernstein_corr={corr_exp:.3f};"
            f"chernoff={chernoff:.4f};pair_rates=({own_rate:.3f},{other_rate:.3f})")


def check_sanov_repair() -> str:
    # Proportional minimizer: (2h, 2*1) gives the same law as (h, 1).
    for h in (15, 240):
        q1 = [Fraction(1, h)] * h
        q2 = [Fraction(2, 2 * h)] * h
        assert q1 == q2
    G = 64
    capped_failures = 0
    for (L, h, t) in [(200, 240, 3), (200, K_of(200), 3),
                      (200, K_of(200), 10), (1000, 1200, 10)]:
        n = ceil_div(G * h**4 * t, L)
        U = fourth_root_floor((n * L) // (G * t))
        assert U >= h
        m = min(n // U, K_of(L) * math.ceil(20 * L * t))
        eta_note = (t * log(2) + log(h) + 3) / m
        eta_needed = (t * log(2) + log(6) + (h - 1) * log(m + 1)) / m
        assert eta_note < eta_needed - 1 / (2 * h * h)
        assert m / (2 * h) >= eta_needed + 1 / (2 * h * h)
        if m / (2 * h) < 32 * t * h / L:
            capped_failures += 1
    assert capped_failures == 2  # the two h=K(200) (capped) cases
    return "sanov_repair: proportional_KL0=1;corrected_eta0_works=4;capped_bound_failures=2"


def check_cr_and_mix() -> str:
    # (CR) counterexample: S=A^(L-1)C, T=C^(L-1)A, u=(1,-1,0,0).
    # Var_S = Var_T = 43L/450, E diff = (28/15)(L-2),
    # KL(q_S||q_T) <= (14/15) ln 57 * L (joint KL data processing).
    kl_per = (14 / 15) * math.log(57.0)
    for L in range(4, 201):
        diff = Fraction(28, 15) * (L - 2)
        rhs = diff * diff / (2 * Fraction(43, 450) * L)
        assert float(rhs) > kl_per * L, L
    for L in (4, 10, 30):
        assert primitive_word("A" * (L - 1) + "C")
        assert primitive_word("C" * (L - 1) + "A")
    # (MIX) counterexample family: block A^m C^m, L=m, u=(1,-1,0,0):
    # Var(f_u) >= Var_x(mu_x), and Var_x(mu_x)/L is unbounded (~0.29 m).
    for m in (20, 40, 80):
        h = 2 * m
        L = m
        S = [0] * m + [1] * m
        g = {0: Fraction(14, 15), 1: Fraction(-14, 15)}
        mus = [sum(g[S[(x + i) % h]] for i in range(L)) for x in range(h)]
        mean = sum(mus) / h
        var_mu = sum((mu - mean) ** 2 for mu in mus) / h
        assert var_mu / L > Fraction(m, 5), (m, float(var_mu / L))
    return "cr_counterexample_L4_200=1;mix_block_VarMu_over_L_unbounded=1"


def check_lemma62_direct() -> str:
    # Direct enumeration of q_S over all 4^3 reads for q=4 m-sequence, L=3:
    # Var(f_u) computed from the read law equals L*V + L*rho0*(h-L)/(h-1).
    seq, _poly = m_sequence(4)
    h = len(seq)
    L = 3
    F = {(a, a): Fraction(19, 20) for a in range(4)}
    for a in range(4):
        for b in range(4):
            F[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
    us = [[Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],
          [Fraction(2), Fraction(-1), Fraction(-1), Fraction(0)],
          [Fraction(3), Fraction(1), Fraction(-2), Fraction(-2)]]
    for u in us:
        assert sum(u) == 0
        dist = {}
        for x in range(h):
            win = [seq[(x + i) % h] for i in range(L)]
            for y0 in range(4):
                for y1 in range(4):
                    for y2 in range(4):
                        y = (y0, y1, y2)
                        p = Fraction(1, h) * F[(win[0], y0)] * F[(win[1], y1)] * F[(win[2], y2)]
                        dist[y] = dist.get(y, Fraction(0)) + p
        assert sum(dist.values()) == 1
        mean = sum(p * sum(u[c] for c in y) for y, p in dist.items())
        var_direct = sum(p * (sum(u[c] for c in y) - mean) ** 2
                         for y, p in dist.items())
        pi = {a: Fraction(sum(1 for v in seq if v == a), h) for a in (0, 1)}
        g = {a: Fraction(14, 15) * u[a] for a in (0, 1)}
        gpi = sum(pi[a] * g[a] for a in (0, 1))
        rho0 = sum(pi[a] * g[a] ** 2 for a in (0, 1)) - gpi * gpi
        V_u = Fraction(0)
        for a in (0, 1):
            ea = sum(F[(a, b)] * u[b] ** 2 for b in range(4))
            V_u += pi[a] * (ea - g[a] ** 2)
        expect = L * V_u + L * rho0 * Fraction(h - L, h - 1)
        assert var_direct == expect, (u, var_direct, expect)
        assert var_direct <= 2 * L * max(v * v for v in u)
    return "lemma62_direct_enumeration_q4_L3=3_cases"


def check_ceiling_selector() -> str:
    G = 64
    cases = 0
    for L in [2, 9, 30, 200]:
        for t in [3, 10]:
            for B in [L, 2 * L, 10 * L]:
                n = ceil_div(G * B**4 * t, L)
                U = fourth_root_floor((n * L) // (G * t))
                assert U >= B and U**4 * G * t <= n * L
                cases += 1
    assert cases == 24
    # concrete U^4 L unaffordable example (L=200 > Gt=192, B=L, t=3)
    L, t = 200, 3
    n = ceil_div(G * L**4 * t, L)
    U = fourth_root_floor((n * L) // (G * t))
    assert L > G * t and U**4 * L > n * L
    ratio = Fraction(14, 15) ** 2 / (8 * 2)
    assert ratio == Fraction(49, 900)
    mult1 = math.log(2) / float(ratio)
    multK = (3 * math.log(2) + math.log(K_of(200))) / (float(ratio) * 3)
    assert abs(mult1 - 12.73) < 0.01 and abs(multK - 77.7) < 0.1
    return f"ceiling_cases={cases};kappa_49over900=1;mult_M1={mult1:.2f};mult_MK200={multK:.1f}"


def main() -> int:
    out = [
        check_band_repair(),
        check_family_and_counts(),
        check_cq_crossing(),
        check_cost_formula(),
        check_explicit_witness(),
        check_selector_counterexample(),
        check_clustering_constants(),
        check_sanov_repair(),
        check_cr_and_mix(),
        check_lemma62_direct(),
        check_ceiling_selector(),
    ]
    print("\n".join(out))
    print("OK: middle-band audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
