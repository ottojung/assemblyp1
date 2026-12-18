#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-base7-506.md.

Written for the audit; no code is shared with the packet verifier
verify_506_x10_o3_base7.py.  Different method: the circular words S, T are
Python integers (bit t = letter t) and the defect is the *definitional*
count D = n_11(S, s) - n_11(T, s), n_11(x, s) = popcount(x & rotate(x, s)),
computed with bit rotation and popcount; the packet verifier works with
lists and the C2-DEFECT quadratic form, extracts the form by polarization
and evaluates it with a recursive subset sum.

Standard library only, exact integers, no randomness, no floating point.

Blocks
  EF  Lemma E-FIX in G-free form: e_t = F(t) for t < K, H(t) for t >= K,
      checked against the direct z_t - P_t for every t in [0,G), at
      (G,k) and at (G+q,k+q).
  A   Theorem FIX-K-GEN: the step identity, its sign, and both directions
      of the equality case for every K in (0, G-2d] (endpoint included).
  M   MONO-ALL: Delta D <= 0 for every k in [0,G); the equality case is
      checked in the proved range K <= G-2d and its failure is pinned in
      the band k < 2d.
  C   D-INV: D(G+q,d+q,k) = D(G,d,k) on the cube for 0 <= k <= d.
  D   CORNER-G: at d = q, k < q, D(G+q) <= D(G), equality iff p is
      k-invariant.
  E   BASE-1: at D0 = 1, G0 = 5q+rho, D_{G0} <= 0 on the cube and the
      off-orbit kernel is contained in {minperiod < q}.
  W   endpoint window: k in [2d, 2d+q), D <= 0 and the off-orbit kernel.
  F   reduction consequence: D(G,k) <= 0 for T > 5D0 in small ranges.
  X   extra probes for the audit findings: the T-dependence of the window,
      the descent arithmetic, kernel propagation along the descent, the
      pinned q=4 witness, and regressions of accepted values.
  R   self-checks: the bitmask defect against a slow list-based
      definitional count, and the pinned accepted counterexamples.

Usage:
  python3 docs/research/verify_506_x10_o3_base7_audit.py
  python3 docs/research/verify_506_x10_o3_base7_audit.py --extended
"""

import sys
from functools import lru_cache
from math import gcd

CHECKS = [0]
N_FORMS = 620


def ck(cond, msg=""):
    if not cond:
        raise AssertionError("check failed: " + msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- bit words
@lru_cache(maxsize=None)
def mask_bits(n):
    return (1 << n) - 1


@lru_cache(maxsize=None)
def repunit(q, n):
    """Sum of 2^(i q) over the blocks of length q that start below n."""
    x = 0
    for i in range(n // q):
        x |= 1 << (i * q)
    rem = n % q
    if rem:
        x |= ((1 << rem) - 1) << ((n // q) * q)
    return x


def repeat(pbits, q, n):
    """The length-n word of the q-periodic word pbits (bit t = p_t)."""
    full = n // q
    x = (pbits * ((1 << (full * q)) - 1) // ((1 << q) - 1)) if full else 0
    rem = n % q
    if rem:
        x |= (pbits & ((1 << rem) - 1)) << (full * q)
    return x & mask_bits(n)


def rotr(x, s, n):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & mask_bits(n)


def n11(x, s, n):
    return (x & rotr(x, s, n)).bit_count()


def defect(q, d, m, pbits, k):
    """Definitional D = n_11(S, G-d) - n_11(T, G-d), S = w v z, T = w w."""
    G = m - d
    w = repeat(pbits, q, m)
    P = w & mask_bits(G)
    v = w >> G
    z = rotr(P, k, G)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    N = 2 * m
    s = G - d
    return n11(S, s, N) - n11(T, s, N)


def slow_defect(q, d, m, pbits, k):
    """Straightforward list version, for the self-check block."""
    G = m - d
    w = [((pbits >> (t % q)) & 1) for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    N = 2 * m
    s = G - d
    return sum(S[t] * S[(t + s) % N] - T[t] * T[(t + s) % N] for t in range(N))


def minperiod(pbits, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(((pbits >> t) & 1) == ((pbits >> (t % per)) & 1)
                               for t in range(q)):
            return per
    return q


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def count_k(pbits, q, K):
    """#{a in Z_q : p_a = 1, p_{a-K} = 0}."""
    return sum(((pbits >> a) & 1) * (1 - ((pbits >> ((a - K) % q)) & 1))
               for a in range(q))


# ---------------------------------------------------------------- blocks
def block_EF(qmax, d0max):
    """Lemma E-FIX, G-free form, checked against the direct slip function."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    for k in range(1, G):
                        K = G - k
                        forms += 1
                        for pbits in range(1 << q):
                            # direct slip at (G,k)
                            w = repeat(pbits, q, m)
                            P = w & mask_bits(G)
                            z = rotr(P, k, G)
                            e_plus = z & ~P
                            e_minus = P & ~z
                            # closed form at (G,k)
                            pk = repeat(((pbits >> (k % q)) |
                                         (pbits << (q - k % q))) & mask_bits(q), q, G)
                            hk = repeat(((pbits >> ((k - rho) % q)) |
                                         (pbits << (q - (k - rho) % q))) & mask_bits(q), q, G)
                            lo = mask_bits(K)
                            hi = mask_bits(G) & ~lo
                            exp_plus = (pk & ~P & lo) | (hk & ~P & hi)
                            exp_minus = (P & ~pk & lo) | (P & ~hk & hi)
                            ck(e_plus == exp_plus and e_minus == exp_minus,
                               f"EF G={G} k={k} p={pbits}")
                            # the same closed form at (G+q, k+q)
                            G2 = G + q
                            m2 = m + q
                            w2 = repeat(pbits, q, m2)
                            P2 = w2 & mask_bits(G2)
                            z2 = rotr(P2, k + q, G2)
                            e2_plus = z2 & ~P2
                            e2_minus = P2 & ~z2
                            pk2 = repeat(((pbits >> ((k + q) % q)) |
                                          (pbits << (q - (k + q) % q))) & mask_bits(q), q, G2)
                            hk2 = repeat(((pbits >> ((k + q - rho) % q)) |
                                          (pbits << (q - (k + q - rho) % q))) & mask_bits(q), q, G2)
                            lo2 = mask_bits(K)
                            hi2 = mask_bits(G2) & ~lo2
                            exp2_plus = (pk2 & ~P2 & lo2) | (hk2 & ~P2 & hi2)
                            exp2_minus = (P2 & ~pk2 & lo2) | (P2 & ~hk2 & hi2)
                            ck(e2_plus == exp2_plus and e2_minus == exp2_minus,
                               f"EF2 G={G} k={k} p={pbits}")
    return forms


def block_A(qmax, d0max):
    """Theorem FIX-K-GEN: identity, sign, equality case in both directions."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    for K in range(1, G - 2 * d + 1):
                        k = G - K
                        forms += 1
                        for pbits in range(1 << q):
                            delta = (defect(q, d, m + q, pbits, k + q) -
                                     defect(q, d, m, pbits, k))
                            ck(delta == -2 * count_k(pbits, q, K),
                               f"A id q={q} D0={D0} rho={rho} T={T} K={K} p={pbits}")
                            ck(delta <= 0, f"A sign q={q} D0={D0} K={K} p={pbits}")
                            if delta == 0:
                                ck(gcd(q, K) % minperiod(pbits, q) == 0,
                                   f"A eq q={q} D0={D0} K={K} p={pbits}")
                            if gcd(q, K) % minperiod(pbits, q) == 0:
                                ck(delta == 0,
                                   f"A eq-conv q={q} D0={D0} K={K} p={pbits}")
    return forms


def cutA(pbits, q, k):
    return sum((((pbits >> c) & 1) - ((pbits >> ((c + k) % q)) & 1)) ** 2
               for c in range(q))


def block_N(qmax, d0max):
    """Corollary C-K-STEP-GEN, checked on every mask from the definition."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    for K in range(1, G - 2 * d + 1):
                        k = G - K
                        forms += 1
                        for pbits in range(1 << q):
                            ca = cutA(pbits, q, k)
                            ckb = cutA(pbits, q, k + q)
                            ck(ca == ckb, f"N cut_A period q={q} k={k} p={pbits}")
                            D1 = defect(q, d, m, pbits, k)
                            D2 = defect(q, d, m + q, pbits, k + q)
                            C1 = D1 + (T - D0) * ca
                            C2 = D2 + (T + 1 - D0) * ckb
                            cnt = count_k(pbits, q, K)
                            ck(C2 - C1 == ca - 2 * cnt,
                               f"N step q={q} D0={D0} rho={rho} T={T} K={K} p={pbits}")
                            ck(C2 - (T + 1) * (ca - 2 * cnt) == C1 - T * (ca - 2 * cnt),
                               f"N T-independence q={q} D0={D0} rho={rho} T={T} K={K} p={pbits}")
    return forms


def block_M(qmax, d0max):
    """MONO-ALL: the sign for every k in [0,G) (and the proved equality)."""
    forms = 0
    eq_outside = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    for k in range(0, G):
                        K = G - k
                        forms += 1
                        for pbits in range(1 << q):
                            delta = (defect(q, d, m + q, pbits, k + q) -
                                     defect(q, d, m, pbits, k))
                            ck(delta <= 0, f"M q={q} D0={D0} rho={rho} T={T} k={k} p={pbits}")
                            if K <= G - 2 * d:
                                if delta == 0:
                                    ck(gcd(q, K) % minperiod(pbits, q) == 0,
                                       f"M eq q={q} D0={D0} K={K} p={pbits}")
                            elif delta == 0 and gcd(q, K) % minperiod(pbits, q) != 0:
                                eq_outside += 1
    ck(eq_outside > 0, "M no equality-case failure outside the proved range")
    return forms


def block_C(qmax, d0max):
    """D-INV: D(G+q,d+q,k) = D(G,d,k) for 0 <= k <= d."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    for k in range(0, d + 1):
                        forms += 1
                        for pbits in range(1 << q):
                            ck(defect(q, d, G + d, pbits, k) ==
                               defect(q, d + q, G + q + d + q, pbits, k),
                               f"C q={q} D0={D0} rho={rho} T={T} k={k} p={pbits}")
    return forms


def block_D(qmax):
    """CORNER-G: at d = q, k < q, D(G+q) <= D(G), equality iff k-invariant."""
    forms = 0
    eq_nonzero = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(0, q):
                for T in (5, 6):
                    G = q * T + rho
                    forms += 1
                    for pbits in range(1 << q):
                        delta = (defect(q, q, G + q + q, pbits, k) -
                                 defect(q, q, G + q, pbits, k))
                        ck(delta <= 0, f"D sign q={q} rho={rho} k={k} T={T} p={pbits}")
                        if delta == 0:
                            ck(gcd(q, k) % minperiod(pbits, q) == 0,
                               f"D eq q={q} rho={rho} k={k} T={T} p={pbits}")
                            if pbits:
                                eq_nonzero += 1
    return forms, eq_nonzero


def block_E(qmax):
    """BASE-1: D0 = 1, G0 = 5q+rho, every k in [1,G0), every p."""
    forms = 0
    zeros = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            d = q
            G = 5 * q + rho
            m = G + d
            for k in range(1, G):
                forms += 1
                orb = orbit(q, G, k)
                for pbits in range(1 << q):
                    x = defect(q, d, m, pbits, k)
                    ck(x <= 0, f"E nonpositive q={q} rho={rho} k={k} p={pbits}")
                    if x == 0 and not orb:
                        zeros += 1
                        ck(minperiod(pbits, q) < q,
                           f"E kernel q={q} rho={rho} k={k} p={pbits}")
    return forms, zeros


def block_W(qmax, d0max):
    """Endpoint window: k in [2d, 2d+q), D <= 0 and the off-orbit kernel."""
    forms = 0
    kernel_zeros = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    m = G + d
                    for h in range(q):
                        k = 2 * d + h
                        if k < 1 or k >= G:
                            continue
                        forms += 1
                        orb = orbit(q, G, k)
                        for pbits in range(1 << q):
                            x = defect(q, d, m, pbits, k)
                            ck(x <= 0, f"W q={q} D0={D0} rho={rho} T={T} k={k} p={pbits}")
                            if x == 0 and not orb:
                                kernel_zeros += 1
                                ck(minperiod(pbits, q) < q,
                                   f"W kernel q={q} D0={D0} rho={rho} T={T} k={k} p={pbits}")
    return forms, kernel_zeros


def block_F(qmax, d0max, tmax):
    """Reduction consequence: D(G,k) <= 0 for T > 5D0, every k."""
    forms = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for t in range(1, tmax + 1):
                    T = 5 * D0 + t
                    G = q * T + rho
                    m = G + d
                    for k in range(0, G):
                        forms += 1
                        for pbits in range(1 << q):
                            ck(defect(q, d, m, pbits, k) <= 0,
                               f"F q={q} D0={D0} rho={rho} T={T} k={k} p={pbits}")
    return forms


# ---------------------------------------------------------------- extras
def block_X():
    """The audit's extra probes."""
    items = 0

    # X1: the window form depends on T: q=2, D0=1, rho=0, h=1.
    q, D0, rho, h = 2, 1, 0, 1
    d = q * D0
    vals = []
    for T in (5, 6, 7, 8):
        G = q * T + rho
        vals.append(tuple(defect(q, d, G + d, p, 2 * d + h) for p in range(1 << q)))
    ck(vals == [(0, -8, -8, 0), (0, -10, -10, 0), (0, -12, -12, 0), (0, -14, -14, 0)],
       f"X1 window T-dependence {vals}")
    items += 1

    # X2: descent arithmetic.  For every K in the middle range of some
    # scanned instance, T* = max(5D0, ceil((K+2d-rho)/q)) and k* in
    # [2d, 2d+q); T* can exceed 5D0+1, the largest scanned window T.
    beyond = 0
    witness = None
    for q in range(2, 7):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0 + 1, 5 * D0 + 7):
                    G = q * T + rho
                    for k in range(max(4 * d + rho + 1, 1), G - d + 1):
                        K = G - k
                        if not (d <= K < G - 4 * d - rho):
                            continue
                        Ts = max(5 * D0, -(-(K + 2 * d - rho) // q))
                        ks = q * Ts + rho - K
                        ck(K <= q * Ts + rho - 2 * d, f"X2 cond q={q} D0={D0} K={K}")
                        if Ts > 5 * D0:
                            ck(2 * d <= ks < 2 * d + q, f"X2 window q={q} D0={D0} K={K}")
                        if Ts > 5 * D0 + 1:
                            beyond += 1
                            if witness is None:
                                witness = (q, D0, rho, T, K, Ts, ks)
                        items += 1
    ck(beyond > 0, f"X2 T* never exceeds the scanned window range {witness}")

    # X3: kernel propagation along the descent.  A zero at a non-orbit
    # middle k forces a zero at the endpoint window and every chain term is
    # zero, and a zero at the window forces every chain term to be zero; no
    # non-orbit middle zero has minimal period q.
    zeros = 0
    bad = 0
    wzeros = 0
    for q in range(2, 5):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0 + 1, 5 * D0 + 4):
                    G = q * T + rho
                    m = G + d
                    for k in range(max(4 * d + rho + 1, 1), G - d + 1):
                        K = G - k
                        if not (d <= K < G - 4 * d - rho):
                            continue
                        Ts = max(5 * D0, -(-(K + 2 * d - rho) // q))
                        ks = q * Ts + rho - K
                        ck(orbit(q, G, k) == orbit(q, q * Ts + rho, ks),
                           f"X3 orbit q={q} D0={D0} rho={rho} T={T} k={k}")
                        chain = [(q * (T - t) + rho, k - t * q) for t in range(T - Ts + 1)]
                        for p in range(1 << q):
                            vals = [defect(q, d, Gt + d, p, kt) for (Gt, kt) in chain]
                            if vals[0] == 0:
                                zeros += 1
                                if vals[-1] != 0:
                                    bad += 1
                                if not orbit(q, G, k) and minperiod(p, q) == q:
                                    bad += 1
                            if vals[-1] == 0:
                                wzeros += 1
                                if any(v != 0 for v in vals):
                                    bad += 1
    ck(bad == 0, f"X3 propagation failures {bad}")
    ck(zeros > 0, "X3 no zeros scanned")
    ck(wzeros > 0, "X3 no window zeros scanned")

    # X4: the pinned witness q=4, D0=1, rho=2, T=5, k=1, p=1100 (mask 3).
    q, D0, rho, T, k, p = 4, 1, 2, 5, 1, 3
    d = q * D0
    G = q * T + rho
    K = G - k
    delta = defect(q, d, G + q + d, p, k + q) - defect(q, d, G + d, p, k)
    ck(delta == 0, "X4 delta")
    ck(K % q == 1, "X4 K mod q")
    ck(minperiod(p, q) == q, "X4 minperiod")
    ck(gcd(q, K) % minperiod(p, q) != 0, "X4 not in the equality case")
    ck(K > G - 2 * d, "X4 outside the FIX-K-GEN range")
    items += 1

    # X5: the descent T* of the pinned witness's own window is at most
    # 5D0+1 here, but X2 exhibits larger ones (the finding).
    return items


def block_R():
    """Self-checks of the bitmask defect and pinned accepted values."""
    items = 0
    for q in (2, 3):
        for d in range(1, 2 * q + 1):
            for m in range(d + 1, d + 7):
                G = m - d
                for k in range(0, G):
                    for p in range(1 << q):
                        ck(defect(q, d, m, p, k) == slow_defect(q, d, m, p, k),
                           f"R bitmask q={q} d={d} m={m} k={k} p={p}")
                        items += 1
    # R2: the pinned m = 19 G-difference counterexample: d=3, q=3,
    # u=010, G=16, k=14: D(G) = -8, D(G+q) = -9.
    q, d, k = 3, 3, 14
    G = 16
    u = 0b010
    ck(defect(q, d, G + d, u, k) == -8, "R2 D(G)")
    ck(defect(q, d, G + q + d, u, k) == -9, "R2 D(G+q)")
    # R3: q = 2, d = 4, rho = 1, T = 10, k = 19, p = 10: the G-difference is 0.
    q, d, rho, T, k = 2, 4, 1, 10, 19
    G = q * T + rho
    ck(defect(q, d, G + q + d, 0b10, k) - defect(q, d, G + d, 0b10, k) == 0,
       "R3 q=2 m=25")
    items += 3
    return items


# ---------------------------------------------------------------- main
def main():
    ext = "--extended" in sys.argv
    ef = block_EF(6 if ext else 5, 2)
    a = block_A(6 if ext else 5, 2)
    n = block_N(4, 2)
    mm = block_M(5, 2)
    c = block_C(5, 2)
    dd, deq = block_D(6)
    e, ezeros = block_E(14 if ext else 13)
    w, wzeros = block_W(6, 2)
    f = block_F(4, 2, 2)
    x = block_X()
    r = block_R()
    # exact form counts: the packet's own counts for the packet's ranges
    ck(a == (1940 if ext else 1160), f"A forms {a}")
    ck(mm == 1808, f"M forms {mm}")
    ck(c == 380, f"C forms {c}")
    ck(dd == 180, f"D forms {dd}")
    ck(e == (5421 if ext else 4364), f"E forms {e}")
    ck(w == 360, f"W forms {w}")
    ck(f == 1084, f"F forms {f}")
    ck(ef == (2940 if ext else 1752), f"EF forms {ef}")
    ck(n == N_FORMS, f"N forms {n}")
    ck(x > 3000, f"X items {x}")
    # the kernel branches are exercised, not vacuous
    ck(ezeros > 0 and wzeros > 0 and deq > 0,
       f"non-vacuous zeros E={ezeros} W={wzeros} D={deq}")
    print("EF E-FIX G-free forms:", ef)
    print("A  FIX-K-GEN forms:", a)
    print("N  C-K-STEP-GEN forms:", n)
    print("M  MONO-ALL forms:", mm)
    print("C  D-INV forms:", c)
    print("D  CORNER-G forms:", dd, "nonzero equalities:", deq)
    print("E  BASE-1 forms:", e, "off-orbit zeros:", ezeros)
    print("W  endpoint window forms:", w, "off-orbit zeros:", wzeros)
    print("F  reduction consequence forms:", f)
    print("X  extra probes:", x)
    print("R  self-check instances:", r)
    print("CHECKS:", CHECKS[0])
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
