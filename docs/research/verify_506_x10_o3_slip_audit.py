#!/usr/bin/env python3
"""Independent exact verifier for docs/research/x10-o3-slip-506.md (#506 M2, O3).

Written from scratch for this audit; no code shared with the packet verifier
verify_506_x10_o3_slip.py.  Every word is a Python int bitset (bit j = letter j);
every count is an exact integer; no floats, no randomness, no stdlib beyond
sys, itertools and math.  Every published count is asserted against a literal
PINS table, every block failure is fatal (CheckError propagates out of main),
and --mutate runs semantic mutations that must each be detected.

Blocks (labels as in the note):
  A  SLIP-SHAPE: e_x = F_k(x) for x<K, e_x = F_K(x) for x>=K, b = Delta ++ e
  B  SLIP-NORM: q|k => start half zero, tail = (k/q)*cut_K;
       q|K => tail half zero, start = (K/q)*cut_k
  C  TAIL-K: D_K = Lin_TT(K) + Q_TT(K) by direct block split of C2-DEFECT
  D  pinned cut identities E_K = a*cut_k + bcoef*cut_K + c*cut_rho (Sec. 4.3)
  E  exact scan L=G: no primitive E-zero outside locus(g12), none outside
       locus(g12), none outside locus(g1) u locus(g2)
  F  off-stratum witness (2,2,12,3,(0,1)): D_K=9, D_{K+q}=11, E_K=2,
       cut_rho=0, not E-zero
  G  K-window: E_s = 0 on W_K = [1, min(K+q, G-q-1)] implies D_K = 0
  M  --mutate: semantic mutations, each must be caught
"""

import sys
import math
from itertools import product

DEEP = "--deep" in sys.argv
MUTATE = "--mutate" in sys.argv


class CheckError(Exception):
    pass


def check(cond, msg, ctx=None):
    if not cond:
        raise CheckError("%s %r" % (msg, ctx))


# ---------------------------------------------------------------------------
# exact engine: words as bitsets over the q-cycle; indices mod q
# ---------------------------------------------------------------------------


def to_bits(p):
    """Convert tuple p to int bitset: bit j = p[j]."""
    x = 0
    for j, t in enumerate(p):
        if t:
            x |= 1 << j
    return x


def rot_bits(x, s, M):
    s %= M
    if s == 0:
        return x
    return ((x << s) | (x >> (M - s))) & ((1 << M) - 1)


def cut_bits(x, s, M):
    return (x ^ rot_bits(x, s, M)).bit_count()


def minperiod(p):
    q = len(p)
    for g in range(1, q + 1):
        if q % g == 0 and all(p[c] == p[(c + g) % q] for c in range(q)):
            return g
    return q


def cutq(p, g):
    q = len(p)
    return sum(1 for c in range(q) if p[c] != p[(c + g) % q])


def build_instance(q, D0, G, k, pp):
    d = q * D0
    m = G + d
    K = G - k
    rho = G % q
    w = [pp[j % q] for j in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    b = [(v + z)[j] - w[j] for j in range(m)]
    e = [z[x] - P[x] for x in range(G)]
    Delta = [pp[(a + rho) % q] - pp[a] for a in range(q)]
    return d, m, K, rho, to_bits(w), to_bits(P), to_bits(v), to_bits(z), b, e, Delta


def n11_list(word, s):
    M = len(word)
    return sum(1 for j in range(M) if word[j] == 1 and word[(j + s) % M] == 1)


def D_full(q, D0, G, k, pp):
    """Full D vector via the 2m-circle bitset engine."""
    d, m, K, rho, wB, PB, vB, zB, b, e, Delta = build_instance(q, D0, G, k, pp)
    M = 2 * m
    w_int = to_bits([pp[j % q] for j in range(m)])
    S_int = w_int | (vB << m) | (zB << (m + d))
    T_int = w_int | (w_int << m)
    W = [cut_bits(T_int, s, M) - cut_bits(S_int, s, M) for s in range(M)]
    check(all(x % 2 == 0 for x in W), "D_full:odd", (q, D0, G, k, pp))
    return [x // 2 for x in W], d, m, K, rho, b, e, Delta


def is_Ezero(D, G, q, erange=0):
    return all(D[s + q] == D[s] for s in range(1, G - q + erange))


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------

PIN_INSTANCES = [(2, 1, 12, 3), (3, 1, 19, 4), (4, 1, 25, 6), (5, 1, 31, 7)]


def block_A():
    """SLIP-SHAPE: e = F_k on [0,K), F_K on [K,G), b = Delta ++ e."""
    n = 0
    for (q, D0, G, k) in PIN_INSTANCES:
        for pp in product((0, 1), repeat=q):
            d, m, K, rho, wB, PB, vB, zB, b, e, Delta = build_instance(q, D0, G, k, pp)
            P = [pp[j % q] for j in range(G)]
            z = [P[(x + k) % G] for x in range(G)]
            for x in range(G):
                if x < K:
                    want = pp[(x + k) % q] - pp[x % q]
                else:
                    want = pp[(x - K) % q] - pp[x % q]
                check(e[x] == want, "A:slip", (q, D0, G, k, pp, x, e[x], want))
                n += 1
            check(b[:d] == Delta, "A:delta", (q, D0, G, k, pp))
            check(b[d:] == e, "A:e", (q, D0, G, k, pp))
            n += 2
    return n


def block_B():
    """SLIP-NORM: exact norm identities in both orientations."""
    n = 0
    for (q, D0, G, k) in [(4, 1, 25, 4), (4, 1, 25, 8), (6, 1, 37, 6)]:
        K = G - k
        check(k % q == 0, "B:qdivk", (q, G, k))
        for pp in product((0, 1), repeat=q):
            d, m, K2, rho, wB, PB, vB, zB, b, e, Delta = build_instance(q, D0, G, k, pp)
            check(sum(x * x for x in e[:K2]) == 0, "B:startzero", (q, G, k, pp))
            mult = k // q
            cK = cutq(pp, K2)
            check(sum(x * x for x in e[K2:]) == mult * cK, "B:tailnorm",
                  (q, G, k, pp))
            n += 2
    for (q, D0, G, k) in [(4, 1, 25, 5), (4, 1, 25, 9), (6, 1, 37, 7)]:
        K = G - k
        check(K % q == 0, "B:qdivK", (q, G, k))
        for pp in product((0, 1), repeat=q):
            d, m, K2, rho, wB, PB, vB, zB, b, e, Delta = build_instance(q, D0, G, k, pp)
            check(sum(x * x for x in e[K2:]) == 0, "B:tailzero", (q, G, k, pp))
            mult = K2 // q
            ck = cutq(pp, k)
            check(sum(x * x for x in e[:K2]) == mult * ck, "B:startnorm",
                  (q, G, k, pp))
            n += 2
    return n


def tail_sum(q, D0, G, k, pp):
    """Return (D_K, Lin_TT(K)+Q_TT(K)) with the tail block [m-k, m)."""
    D, d, m, K, rho, b, e, Delta = D_full(q, D0, G, k, pp)
    w = [pp[t % q] for t in range(m)]
    lin_tt = sum(b[j] * (w[(j - K) % m] + w[(j + K) % m]) for j in range(m - k, m))
    q_tt = sum(b[j] * b[j + K] for j in range(m - k, m) if j + K < m)
    return D[K], lin_tt + q_tt


def block_ENG():
    """The bitset engine against the definitional ordered 11-pair count."""
    n = 0
    for (q, D0, G, k) in PIN_INSTANCES:
        for pp in product((0, 1), repeat=q):
            D, d, m, K, rho, b, e, Delta = D_full(q, D0, G, k, pp)
            w = [pp[j % q] for j in range(m)]
            v = w[G:m]
            P = w[:G]
            z = [P[(x + k) % G] for x in range(G)]
            S = w + v + z
            T = w + w
            for s in range(m):
                check(D[s] == n11_list(S, s) - n11_list(T, s), "ENG:def",
                      (q, D0, G, k, pp, s, D[s], n11_list(S, s) - n11_list(T, s)))
                n += 1
    return n


def block_C_wide():
    """TAIL-K on the stratum over a wider family: q <= 5, D0 <= 2,
    G in [5qD0+2, 6qD0+3], every k in [q,G), every stratum word."""
    n = 0
    for q in (2, 3, 4, 5):
        for D0 in (1, 2):
            for G in range(5 * q * D0 + 2, 6 * q * D0 + 4):
                for k in range(q, G):
                    g1 = math.gcd(q, k)
                    for bits_ in product((0, 1), repeat=g1):
                        pp = tuple(bits_[i % g1] for i in range(q))
                        dk, tt = tail_sum(q, D0, G, k, pp)
                        check(dk == tt, "C:tailKwide", (q, D0, G, k, pp, dk, tt))
                        n += 1
    return n


# C  TAIL-K: D_K = Lin_TT(K) + Q_TT(K) on the stratum locus(g1).  NOT for
# every p: off the stratum b is not supported on [0,d) u [m-k,m), so the
# middle part of e contributes extra terms.  Repair R-O3SL-1 narrows the
# lemma; exact counterexamples are asserted below.
def block_C():
    n = 0
    # R-O3SL-1 counterexamples (TAIL-K as stated "for every p" is false):
    check(tail_sum(2, 1, 4, 3, (0, 1)) == (1, 0), "C:cex-small", tail_sum(2, 1, 4, 3, (0, 1)))
    check(tail_sum(2, 1, 12, 3, (0, 1)) == (9, 2), "C:cex-o3", tail_sum(2, 1, 12, 3, (0, 1)))
    for (q, D0, G, k) in PIN_INSTANCES:
        K = G - k
        g1 = math.gcd(q, k)
        for bits in product((0, 1), repeat=g1):
            pp = tuple(bits[i % g1] for i in range(q))
            D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
            w = [pp[t % q] for t in range(m)]
            # START-VANISH at s=K (every p): Lin_SS + Q_SS = 0
            lin_ss = sum(Delta[j] * (w[(j - K) % m] + w[(j + K) % m]) for j in range(d))
            q_ss = sum(Delta[j] * Delta[j + K] for j in range(d) if j + K < d)
            check(lin_ss + q_ss == 0, "C:startvanish", (q, D0, G, k, pp, lin_ss + q_ss))
            # CROSS at s=K (every p): Q_ST = Q_TS = 0
            q_st = sum(Delta[j] * b[j + K] for j in range(d) if m - K <= j + K < m)
            q_ts = sum(b[j] * Delta[j + K] for j in range(m - K, m) if j + K < d)
            check(q_st == 0, "C:Qst", (q, D0, G, k, pp, q_st))
            check(q_ts == 0, "C:Qts", (q, D0, G, k, pp, q_ts))
            # On the stratum, D_K = Lin_TT + Q_TT (tail block is [m-k, m)):
            lin_tt = sum(b[j] * (w[(j - K) % m] + w[(j + K) % m]) for j in range(m - k, m))
            q_tt = sum(b[j] * b[j + K] for j in range(m - k, m) if j + K < m)
            check(D[K2] == lin_tt + q_tt, "C:tailK", (q, D0, G, k, pp, D[K2], lin_tt + q_tt))
            n += 4
    return n


CUT_IDS = [
    (3, 1, 19, 5, 0, 0, 0),
    (4, 1, 25, 6, 3, -2, 0),   # 2*E_K = 3*cut_k - 2*cut_K
    (5, 1, 31, 7, 3, -3, 0),   # 2*E_K = 3*cut_k - 3*cut_K
    (6, 1, 37, 8, 2, -2, 0),   # 2*E_K = 2*cut_k - 2*cut_K
]


def block_D():
    """Pinned cut identities: 2*E_K = a*cut_k + bcoef*cut_K + c*cut_rho."""
    n = 0
    for idx, (q, D0, G, k, a, bcoef, c) in enumerate(CUT_IDS):
        K = G - k
        rho = G % q
        for pp in product((0, 1), repeat=q):
            D, d, m, K2, rho2, b, e, Delta = D_full(q, D0, G, k, pp)
            EK2 = 2 * (D[K2 + q] - D[K2])
            ck = cutq(pp, k)
            cK = cutq(pp, K2)
            cr = cutq(pp, rho)
            check(EK2 == a * ck + bcoef * cK + c * cr, "D:cutid",
                  (idx, q, G, k, pp, EK2, a * ck + bcoef * cK + c * cr))
            n += 1
    return n


def scan_family(qmax, mut=None):
    prim = (lambda p: minperiod(p) == 1) if mut == "primitive_filter" else (
        lambda p: minperiod(p) == q)
    erange = -1 if mut == "erange_short" else 0
    einvert = (mut == "einvert")
    per_q = {}
    for q in range(2, qmax + 1):
        pq = {"Ezero": 0, "primitive_nonzero_rho": 0, "not_locus": 0, "not_union": 0}
        for G in (6 * q + 1, 6 * q + 2, 6 * q + 3):
            rho = G % q
            for k in range(1, G):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, G - k)
                g12 = math.gcd(g1, g2)
                for pp in product((0, 1), repeat=q):
                    D, d, m, K, rho2, b, e, Delta = D_full(q, 1, G, k, pp)
                    ez = all(D[s + q] == D[s] for s in range(1, G - q + erange))
                    if einvert:
                        ez = not ez
                    if not ez:
                        continue
                    mp = minperiod(pp)
                    pq["Ezero"] += 1
                    # Sec. 6.1: no E-zero word has D_K != 0 (D-ZERO then gives it)
                    check(D[K] == 0, "E:DK", (q, G, k, pp, K, D[K]))
                    if rho != 0 and prim(pp):
                        pq["primitive_nonzero_rho"] += 1
                    if g12 % mp:
                        pq["not_locus"] += 1
                    if g1 % mp and g2 % mp:
                        pq["not_union"] += 1
        check(pq["primitive_nonzero_rho"] == 0, "E:primitive", (q, pq))
        check(pq["not_locus"] == 0, "E:locus", (q, pq))
        check(pq["not_union"] == 0, "E:union", (q, pq))
        per_q[q] = pq["Ezero"]
    return per_q


def block_E():
    qmax = 10 if DEEP else 7
    per_q = scan_family(qmax)
    pin("E_deep" if DEEP else "E", per_q)
    return per_q


def block_F():
    """Off-stratum witness: (2,2,12,3,(0,1)): D_K=9, D_{K+q}=11, E_K=2, cut_rho=0."""
    q, D0, G, k, pp = 2, 1, 12, 3, (0, 1)
    K = G - k
    D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
    check(D[K2] == 9, "F:DK", D[K2])
    check(D[K2 + q] == 11, "F:DKq", D[K2 + q])
    check(D[K2 + q] - D[K2] == 2, "F:EK", D[K2 + q] - D[K2])
    check(cutq(pp, G % q) == 0, "F:cutrho", cutq(pp, G % q))
    check(not is_Ezero(D, G, q), "F:Ezero", D)
    return 1


def block_G():
    """K-window: E_s = 0 on W_K implies D_K = 0 in the scanned family."""
    n = 0
    for q in (2, 3, 4, 5):
        for D0 in (1, 2):
            for G in range(5 * q * D0 + 2, 6 * q * D0 + 4):
                for k in range(1, G):
                    K = G - k
                    if min(k, K) < q:
                        continue
                    hi = min(K + q, G - q - 1)
                    if hi < 1:
                        continue
                    for pp in product((0, 1), repeat=q):
                        D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
                        if all(D[s + q] == D[s] for s in range(1, hi + 1)):
                            n += 1
                            check(D[K2] == 0, "G:KS", (q, D0, G, k, pp, K2, D[K2]))
    return n


# ---------------------------------------------------------------------------
# mutations
# ---------------------------------------------------------------------------


def expect_failure(name, fn):
    try:
        fn()
    except CheckError:
        return True
    raise CheckError("M:not caught " + name)


_G_STATE = {"mode": None}


def block_G_mutated():
    """KS with the conclusion D_K = 1 instead of D_K = 0 (statement-level)."""
    n = 0
    for q in (2, 3, 4, 5):
        for D0 in (1, 2):
            for G in range(5 * q * D0 + 2, 6 * q * D0 + 4):
                for k in range(1, G):
                    K = G - k
                    if min(k, K) < q:
                        continue
                    hi = min(K + q, G - q - 1)
                    if hi < 1:
                        continue
                    for pp in product((0, 1), repeat=q):
                        D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
                        if all(D[s + q] == D[s] for s in range(1, hi + 1)):
                            n += 1
                            check(D[K2] == 1, "M9:KS1", (q, D0, G, k, pp, K2, D[K2]))
    return n


def block_A_shifted():
    """SLIP-SHAPE with the split at K+1 instead of K (should fail)."""
    n = 0
    for (q, D0, G, k) in PIN_INSTANCES:
        for pp in product((0, 1), repeat=q):
            d, m, K, rho, wB, PB, vB, zB, b, e, Delta = build_instance(q, D0, G, k, pp)
            P = [pp[j % q] for j in range(G)]
            z = [P[(x + k) % G] for x in range(G)]
            for x in range(G):
                if x < K:
                    want = pp[(x + k) % q] - pp[x % q]
                else:
                    want = pp[(x - (K + 1)) % q] - pp[x % q]
                check(e[x] == want, "M1:slip", (q, D0, G, k, pp, x))
                n += 1
            check(b[:d] == Delta, "M1:delta", (q, D0, G, k, pp))
            check(b[d:] == e, "M1:e", (q, D0, G, k, pp))
            n += 2
    return n


def block_B_tailmult():
    """SLIP-NORM with K/q used instead of k/q for the tail multiplicity (should fail)."""
    n = 0
    for (q, D0, G, k) in [(4, 1, 25, 4), (4, 1, 25, 8), (6, 1, 37, 6)]:
        K = G - k
        check(k % q == 0, "B:qdivk", (q, G, k))
        for pp in product((0, 1), repeat=q):
            d, m, K2, rho, wB, PB, vB, zB, b, e, Delta = build_instance(q, D0, G, k, pp)
            check(sum(x * x for x in e[:K2]) == 0, "B2:startzero", (q, G, k, pp))
            mult = K2 // q  # wrong: should be k//q
            cK = cutq(pp, K2)
            check(sum(x * x for x in e[K2:]) == mult * cK, "B2:tailnorm",
                  (q, G, k, pp))
            n += 2
    return n


def block_D_coeff():
    """Cut identity with coefficient a incremented by 1 (should fail)."""
    n = 0
    for idx, (q, D0, G, k, a, bcoef, c) in enumerate(CUT_IDS):
        a2 = a + 1
        K = G - k
        rho = G % q
        for pp in product((0, 1), repeat=q):
            D, d, m, K2, rho2, b, e, Delta = D_full(q, D0, G, k, pp)
            EK2 = 2 * (D[K2 + q] - D[K2])
            ck = cutq(pp, k)
            cK = cutq(pp, K2)
            cr = cutq(pp, rho)
            check(EK2 == a2 * ck + bcoef * cK + c * cr, "M3:cutid",
                  (idx, q, G, k, pp))
            n += 1
    return n


def block_F_cutrho():
    """Witness with cut_rho expected to be 1 instead of 0 (should fail)."""
    q, D0, G, k, pp = 2, 1, 12, 3, (0, 1)
    K = G - k
    D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
    check(D[K2] == 9, "F2:DK", D[K2])
    check(D[K2 + q] == 11, "F2:DKq", D[K2 + q])
    check(D[K2 + q] - D[K2] == 2, "F2:EK", D[K2 + q] - D[K2])
    check(cutq(pp, G % q) == 1, "M6:cutrho", cutq(pp, G % q))
    check(not is_Ezero(D, G, q), "F2:Ezero", D)
    return 1


def block_F_DK8():
    """Witness with D_K expected to be 8 instead of 9 (should fail)."""
    q, D0, G, k, pp = 2, 1, 12, 3, (0, 1)
    K = G - k
    D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
    check(D[K2] == 8, "M7:wDK", D[K2])
    return 1


def block_C_shift():
    """TAIL-K checking D_{K+1} instead of D_K (should fail)."""
    n = 0
    for (q, D0, G, k) in PIN_INSTANCES:
        K = G - k
        s_check = K + 1
        for pp in product((0, 1), repeat=q):
            D, d, m, K2, rho, b, e, Delta = D_full(q, D0, G, k, pp)
            check(D[s_check] == 0, "M8:Dshift", (q, D0, G, k, pp, s_check, D[s_check]))
            n += 1
    return n


def block_E_einvert():
    """E-zero test with inverted condition (should fail)."""
    qmax = 7
    for q in range(2, qmax + 1):
        for G in (6 * q + 1, 6 * q + 2, 6 * q + 3):
            rho = G % q
            for k in range(1, G):
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, G - k)
                g12 = math.gcd(g1, g2)
                for pp in product((0, 1), repeat=q):
                    D, d, m, K, rho2, b, e, Delta = D_full(q, 1, G, k, pp)
                    ez = not all(D[s + q] == D[s] for s in range(1, G - q + 1))
                    if not ez:
                        continue
                    mp = minperiod(pp)
                    if rho != 0 and minperiod(pp) == q:
                        raise CheckError("M10: primitive E-zero at rho!=0", (q, pp))
                    if g12 % mp:
                        raise CheckError("M10:not_locus", (q, pp))
                    if g1 % mp and g2 % mp:
                        raise CheckError("M10:not_union", (q, pp))
    return 0


def block_M():
    caught = 0
    expect_failure("shape_shift", block_A_shifted); caught += 1
    expect_failure("norm_tail_mult", block_B_tailmult); caught += 1
    expect_failure("cut_coeff", block_D_coeff); caught += 1
    expect_failure("erange_short", lambda: scan_family(7, mut="erange_short")); caught += 1
    expect_failure("primitive_filter", lambda: scan_family(7, mut="primitive_filter")); caught += 1
    expect_failure("witness_cutrho", block_F_cutrho); caught += 1
    expect_failure("witness_DK", block_F_DK8); caught += 1
    expect_failure("tail_shift", block_C_shift); caught += 1
    expect_failure("ks_conclusion", block_G_mutated); caught += 1
    expect_failure("einvert", block_E_einvert); caught += 1
    return caught


# ---------------------------------------------------------------------------
# pins
# ---------------------------------------------------------------------------

PINS = {
    "ENG": 1848,  # bitset engine vs definitional 11-pair count, 4 pins x every p
    "A": 1712,   # SLIP-SHAPE (packet's block B count; engine is not rechecked here)
    "B": 384,    # SLIP-NORM
    "C": 40,     # TAIL-K on the stratum: 4 checks x 10 stratum words
    "C_wide": 11978,  # TAIL-K on the stratum, wider family (q <= 5, D0 <= 2)
    "D": 120,    # cut identities
    "E": {2: 90, 3: 150, 4: 174, 5: 186, 6: 330, 7: 258},
    "E_deep": {2: 90, 3: 150, 4: 174, 5: 186, 6: 330, 7: 258, 8: 342, 9: 438, 10: 426},
    "F": 1,
    "G": 7614,
    "M": 10,
}


def pin(key, value):
    want = PINS[key]
    check(value == want, "pin %s" % key, (value, want))


def main():
    pin("ENG", block_ENG())
    pin("A", block_A())
    pin("B", block_B())
    pin("C", block_C())
    pin("C_wide", block_C_wide())
    pin("D", block_D())
    per_q = block_E()
    pin("F", block_F())
    pin("G", block_G())
    if MUTATE:
        pin("M", block_M())
    print("OK", PINS)
    print("E totals:", per_q)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckError as exc:
        print("FAIL:", exc)
        sys.exit(1)
