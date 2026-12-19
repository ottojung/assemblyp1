#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-revz-506.md.

Written from scratch for the audit; no code shared with the packet verifier
verify_506_x10_o3_revz.py.  The engine is definitional: binary words are
bitmasks, the c = 2 defect is the difference of ordered circular pair counts
of 1s (bit rotation + popcount), and quadratic forms are compared through
their canonical multilinear coefficient vectors (exact integer Moebius
inversion), never pointwise against the packet's own formulas.

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every block count is pinned and asserted, every failure is
fatal, and --mutate runs semantic mutation tests.

Blocks:
  A  slip identities and the exact junction split at d = q (locus words)
  B  Lemma START-JUNCTION as an identity of forms (every p)
  C  Lemma END-JUNCTION at the locus, the g-periodic bracket, off-locus
     witness
  D  Theorem DEFECT-LOCUS on the exact window 1 <= s <= G-k, and the
     sharpness of the window
  E  Theorem REV-Z definitionally (L_s at the least G >= s+q+k)
  F  LIMIT-Z at small q: the prefix up to the tail index equals the locus
  G  Corollary E-FORCE-ALL: LIMIT-FORCE at S0 = 1 is FALSE (counterexample),
     the proved tail S0 does not fit the claimed range in general, and the
     corrected S0-conditioned statement holds in range
  M  --mutate: semantic mutations, each with its exact first witness
"""

from __future__ import annotations

import argparse
import sys
from math import gcd

CHECKS = 0
MUTATIONS = 0


class Failure(AssertionError):
    pass


def check(cond, msg):
    global CHECKS
    if not cond:
        raise Failure(msg)
    CHECKS += 1


def expect(got, want, what):
    check(got == want, "%s: got %r, want %r" % (what, got, want))


# ------------------------------------------------------------------ engine
def words(q):
    return range(1 << q)  # bit a of p is p_a


def letter(p, a, q):
    return (p >> (a % q)) & 1


def mask_of(p, q, n):
    """n-bit mask of the q-periodic word p."""
    out = 0
    for j in range(n):
        if letter(p, j, q):
            out |= 1 << j
    return out


def rot_mask(x, s, n):
    s %= n
    if s == 0:
        return x
    full = (1 << n) - 1
    return ((x << s) | (x >> (n - s))) & full


def pair_count(W, s, n):
    """Ordered pairs i -> i+s (mod n) with both letters 1."""
    return (W & rot_mask(W, s, n)).bit_count()


def instance(p, q, k, G):
    """d = q normal form: w, v, z as masks and S, T as 2m-bit masks."""
    m = G + q
    w = mask_of(p, q, m)
    P = w & ((1 << G) - 1)
    v = (w >> G) & ((1 << q) - 1)
    z = rot_mask(P, (-k) % G, G)
    S = w | (v << m) | (z << (m + q))
    T = w | (w << m)
    return m, w, v, z, S, T


def D_def(p, q, k, G, s):
    m, w, v, z, S, T = instance(p, q, k, G)
    n = 2 * m
    return pair_count(S, s, n) - pair_count(T, s, n)


def Bfun(p, q, rho):
    return [letter(p, a + rho, q) - letter(p, a, q) for a in range(q)]


def L1_formula(p, q, rho, s):
    B = Bfun(p, q, rho)
    t = sum(B[j] * (letter(p, j - s, q) + letter(p, j + s, q)) for j in range(q))
    t += sum(B[j] * B[(j - s) % q] for j in range(min(s, q)))
    if s < q:
        t += sum(B[j] * B[(j + s) % q] for j in range(q - s))
    return t


def L2_formula(p, q, rho, k, s):
    B = Bfun(p, q, rho)
    t = -sum(B[(-r) % q] * (letter(p, rho - r - s, q) + letter(p, rho - r + s, q))
             for r in range(1, k + 1))
    t += sum(B[(-r) % q] * B[(s - r) % q] for r in range(1, k + 1))
    return t


def bracket_formula(p, g, rho, s):
    B = Bfun(p, g, rho)
    return (sum(B[a] * (letter(p, a - s, g) + letter(p, a + s, g)) for a in range(g))
            + sum(B[a] * B[(a + s) % g] for a in range(g)))


def locus(p, q, k):
    g = gcd(q, k)
    return all(letter(p, i, q) == letter(p, i + g, q) for i in range(q))


def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(letter(p, i, q) == letter(p, i % per, q) for i in range(q)):
            return per
    return q


def primitive(p, q):
    return minperiod(p, q) == q


def non_orbit(k, q, rho):
    return k % q != 0 and (rho - k) % q != 0


# --------------------------------------------------- canonical form vectors
def form_vector(fn, q):
    """Canonical multilinear coefficients by exact Moebius inversion."""
    vals = [fn(p) for p in range(1 << q)]
    coeff = {}
    for S in range(1 << q):
        tot = 0
        T = S
        while True:
            if (S.bit_count() - T.bit_count()) & 1:
                tot -= vals[T]
            else:
                tot += vals[T]
            if T == 0:
                break
            T = (T - 1) & S
        if tot:
            coeff[S] = tot
    return coeff


def form_is_zero(fn, q):
    return not form_vector(fn, q)


# ------------------------------------------------------------------ blocks
def block_A(pins):
    """Slip identities and the exact split at d = q, all locus words."""
    n_split = 0
    for q in range(2, 6):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                G = rho + 4 * q
                m = G + q
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    B = Bfun(p, q, rho)
                    m0, w, v, z, S, T = instance(p, q, k, G)
                    A = v | (z << q)
                    b = [((A >> j) & 1) - ((w >> j) & 1) for j in range(m)]
                    # (i) Structure of b at the locus
                    check(all(b[j] == B[j] for j in range(q)), "b start run")
                    check(all(b[j] == 0 for j in range(q, m - k)), "b middle run")
                    check(all(b[m - r] == -B[(-r) % q] for r in range(1, k + 1)), "b end run")
                    for s in range(1, m):
                        # exact slip identities, every j, as one boolean each
                        check(all((w >> ((j - s) % m)) & 1 ==
                                  letter(p, j - s, q) + (B[(j - s) % q] if j < s else 0)
                                  for j in range(m)),
                              "left slip at q=%d k=%d rho=%d s=%d p=%d" % (q, k, rho, s, p))
                        check(all((w >> ((j + s) % m)) & 1 ==
                                  letter(p, j + s, q) - (B[(j + s - rho) % q] if j + s >= m else 0)
                                  for j in range(m)),
                              "right slip at q=%d k=%d rho=%d s=%d p=%d" % (q, k, rho, s, p))
                        main = sum(b[j] * letter(p, j - s, q) for j in range(m))
                        main += sum(b[j] * letter(p, j + s, q) for j in range(m))
                        Rt1 = sum(b[j] * B[(j - s) % q] for j in range(s))
                        Rt2 = -sum(b[j] * B[(j + s - rho) % q] for j in range(m - s, m))
                        Q = sum(b[j] * b[j + s] for j in range(m - s))
                        ss = sum(B[j] * B[(j + s) % q] for j in range(q) if j + s < q)
                        ee = sum(B[(-r) % q] * B[(s - r) % q] for r in range(s + 1, k + 1))
                        cross = sum(B[j] * b[j + s] for j in range(q) if m - k <= j + s < m)
                        check(main + Rt1 + Rt2 + Q == D_def(p, q, k, G, s),
                              "split sum != defect at q=%d k=%d rho=%d s=%d p=%d" % (q, k, rho, s, p))
                        check(Q == ss + ee + cross,
                              "Q split at q=%d k=%d rho=%d s=%d p=%d" % (q, k, rho, s, p))
                        n_split += 1
                        if s <= G - k:
                            check(cross == 0, "cross pair inside the window")
                            check(main + Rt1 + Rt2 + ss + ee ==
                                  L1_formula(p, q, rho, s) + L2_formula(p, q, rho, k, s),
                                  "pieces != L1+L2 at q=%d k=%d rho=%d s=%d p=%d"
                                  % (q, k, rho, s, p))
    expect(n_split, pins["A_split"], "block A split instances")
    return n_split


def block_B(pins):
    """START-JUNCTION as an identity of forms, every p."""
    n = 0
    for q in range(2, 9):
        for rho in range(q):
            for s in range(1, 3 * q + 1):
                n += 1
                check(form_is_zero(lambda p: L1_formula(p, q, rho, s), q),
                      "START-JUNCTION nonzero form at q=%d rho=%d s=%d" % (q, rho, s))
    expect(n, pins["B"], "block B cases")
    return n


def block_C(pins):
    """END-JUNCTION at the locus, the bracket form, the off-locus witness."""
    n_end = 0
    for q in range(2, 9):
        for k in range(1, 4 * q + 1):
            for rho in range(q):
                for s in range(1, 3 * q + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        n_end += 1
                        check(L2_formula(p, q, rho, k, s) == 0,
                              "END-JUNCTION fails at q=%d k=%d rho=%d s=%d p=%d"
                              % (q, k, rho, s, p))
    n_br = 0
    for g in range(1, 9):
        for rho in range(g):
            for s in range(1, 2 * g + 1):
                n_br += 1
                check(form_is_zero(lambda p: bracket_formula(p, g, rho, s), g),
                      "bracket nonzero at g=%d rho=%d s=%d" % (g, rho, s))
    # the end junction is false without the locus hypothesis
    check(L2_formula(0b10, 2, 1, 1, 1) == 1, "off-locus witness (q,k,rho,s,p)=(2,1,1,1,01)")
    expect(n_end, pins["C_end"], "block C end-junction instances")
    expect(n_br, pins["C_br"], "block C bracket cases")
    return n_end


def block_D(pins):
    """DEFECT-LOCUS on exactly 1 <= s <= G-k; and the window is sharp."""
    n = 0
    for q in range(2, 7):
        for k in range(1, 3 * q + 1):
            for rho in range(q):
                for G in (rho + 5 * q, rho + 6 * q):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        for s in range(1, G - k + 1):
                            n += 1
                            check(D_def(p, q, k, G, s) == 0,
                                  "DEFECT-LOCUS fails at q=%d k=%d rho=%d G=%d s=%d p=%d"
                                  % (q, k, rho, G, s, p))
    expect(n, pins["D"], "block D evaluations")
    # edge cases with k close to G: the window is short but nonempty
    n2 = 0
    for q in range(2, 5):
        for rho in range(q):
            G = rho + 4 * q
            for k in (G - 1, G - 2):
                if k < 1:
                    continue
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    for s in range(1, G - k + 1):
                        n2 += 1
                        check(D_def(p, q, k, G, s) == 0,
                              "DEFECT-LOCUS edge fails at q=%d k=%d rho=%d G=%d s=%d p=%d"
                              % (q, k, rho, G, s, p))
    expect(n2, pins["D_edge"], "block D edge evaluations")
    # sharpness: the first lag outside the window can be nonzero
    check(D_def(0b10, 2, 2, 13, 12) == 1,
          "window sharpness witness (q,k,rho,G,s,p)=(2,2,1,13,12,10)")
    return n


def least_G(q, rho, s, k):
    G = rho
    while G < s + q + k:
        G += q
    return G


def L_def(p, q, rho, k, s):
    G = least_G(q, rho, s, k)
    return D_def(p, q, k, G, s + q) - D_def(p, q, k, G, s)


def block_E(pins):
    """REV-Z definitionally at the least admissible G."""
    n = 0
    for q in range(2, 6):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                for s in range(1, 4 * q + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        n += 1
                        v = L_def(p, q, rho, k, s)
                        check(v == 0,
                              "REV-Z fails at q=%d rho=%d k=%d s=%d p=%d: %d"
                              % (q, rho, k, s, p, v))
    expect(n, pins["E"], "block E evaluations")
    return n


def tail_S0(q, rho, k):
    """Least lag of the audited TAIL-CUT family (least d = q D0 >= q+k, D0 >= 2)."""
    D0 = max(2, (q + k + q - 1) // q)
    d0 = q * D0
    s = 4 * d0 + 1
    while s % q != rho % q:
        s += 1
    return s


def block_F(pins):
    """LIMIT-Z at small q: the prefix up to the tail index equals the locus."""
    n_cases = 0
    n_zeros = 0
    for q in range(2, 5):
        for k in range(1, 2 * q + 1):
            if k % q == 0:
                continue
            for rho in range(q):
                if not non_orbit(k, q, rho):
                    continue
                S0 = tail_S0(q, rho, k)
                for p in words(q):
                    zeros = all(L_def(p, q, rho, k, s) == 0 for s in range(1, S0 + 1))
                    check(zeros == locus(p, q, k),
                          "prefix zero set at q=%d rho=%d k=%d S0=%d p=%d"
                          % (q, rho, k, S0, p))
                    n_cases += 1
                    if zeros:
                        n_zeros += 1
                expect(sum(1 for p in words(q) if locus(p, q, k)), 1 << gcd(q, k),
                       "locus size")
    expect(n_cases, pins["F_cases"], "block F word cases")
    expect(n_zeros, pins["F_zeros"], "block F zeros")
    return n_cases


def block_G(pins):
    """E-FORCE-ALL: S0 = 1 fails; the tail S0 does not fit the claimed range."""
    # (i) exact counterexample to LIMIT-FORCE(q,rho,k,1): p = 0011, q = 4,
    # rho = 0, k = 1, with an admissible instance of the claimed range.
    q, rho, k, p = 4, 2, 1, 0b1100
    check(primitive(p, q), "counterexample p primitive")
    check(non_orbit(k, q, rho), "counterexample k non-orbit")
    check(L_def(p, q, rho, k, 1) == 0, "counterexample L_1 = 0")
    d, G, L = 8, 46, 46
    m = G + d
    check(5 * m < 6 * L and L <= G and G >= q + k + 1,
          "counterexample instance in the claimed range and admissible")
    # (ii) the audited tail S0 does not always fit the claimed range
    q2, rho2, k2, G2 = 4, 2, 29, 46
    check(non_orbit(k2, q2, rho2), "tail witness k non-orbit")
    check(G2 >= q2 + k2 + 1, "tail witness in the claimed range")
    check(tail_S0(q2, rho2, k2) > G2 - q2 - k2,
          "tail S0 fits the claimed range (it must not)")
    # (iii) the corrected statement: S0 <= min(L-q-1, G-q-k) with LIMIT-FORCE
    # at the tail index; direct scan of the E-system.
    n_inst = 0
    n_prim = 0
    for q in range(2, 6):
        for D0 in (2, 3):
            d = q * D0
            for rho in range(q):
                for G in (rho + 12 * q, rho + 16 * q):
                    m = G + d
                    lmin = (5 * m) // 6 + 1
                    if lmin > G:
                        continue
                    for L in sorted({lmin, G}):
                        for k in range(1, 3 * q + 1):
                            if not non_orbit(k, q, rho):
                                continue
                            S0 = tail_S0(q, rho, k)
                            if not (S0 <= L - q - 1 and G >= S0 + q + k):
                                continue
                            check(5 * m < 6 * L and L <= G, "corrected instance admissible")
                            n_inst += 1
                            for p in words(q):
                                if not primitive(p, q):
                                    continue
                                n_prim += 1
                                check(not all(D_def(p, q, k, G, s + q) == D_def(p, q, k, G, s)
                                              for s in range(1, L - q)),
                                      "E-system zero at q=%d d=%d G=%d L=%d k=%d p=%d"
                                      % (q, d, G, L, k, p))
    expect(n_inst, pins["G_instances"], "block G corrected instances")
    expect(n_prim, pins["G_primitive"], "block G primitive words")
    return n_inst


def block_H(pins):
    """The packet's block G family reproduced exactly with this engine."""
    instances = 0
    n_prim = 0
    e_zeros = 0
    lag_valid = 0
    for q in range(2, 6):
        for D0 in (2, 3):
            d = q * D0
            for T in (16,):
                for rho in range(q):
                    G = rho + q * T
                    m = G + d
                    lmin = (5 * m) // 6 + 1
                    check(lmin <= G, "block H lmin <= G")
                    for L in sorted({lmin, G}):
                        for k in range(1, G):
                            if k % q == 0 or (G - k) % q == 0:
                                continue
                            if G < q + k + 1:
                                continue
                            check(5 * m < 6 * L and L <= G and 1 <= L - q - 1,
                                  "block H instance side conditions")
                            instances += 1
                            for p in words(q):
                                if not primitive(p, q):
                                    continue
                                n_prim += 1
                                mm, w, v, z, SW, TW = instance(p, q, k, G)
                                n = 2 * mm
                                top = max(L, L - q) + q
                                ds = [0] * (top + 1)
                                for s in range(1, top + 1):
                                    ds[s] = pair_count(SW, s, n) - pair_count(TW, s, n)
                                if all(ds[s + q] - ds[s] == 0 for s in range(1, L - q)):
                                    e_zeros += 1
                                if all(ds[s] == 0 for s in range(1, L)):
                                    lag_valid += 1
    expect(instances, pins["H_instances"], "block H instances")
    expect(n_prim, pins["H_primitive"], "block H primitive words")
    expect(e_zeros, 0, "block H E-system zeros")
    expect(lag_valid, 0, "block H lag-valid words")
    return instances


def block_I(pins):
    """Direct scan of the h >= 2d regime of ROTCLS-ALL (conclusion, not proof)."""
    instances = 0
    n_prim = 0
    e_zeros = 0
    lag_valid = 0
    for q in (2, 3, 4):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = rho + 12 * q + (4 * q if q == 2 else 0)
                m = G + d
                lmin = (5 * m) // 6 + 1
                if lmin > G - d:
                    continue
                for L in sorted({lmin, G - d}):
                    if not (5 * m < 6 * L and L <= G and m - L >= 2 * d):
                        continue
                    for k in range(1, 2 * q + 1):
                        if not non_orbit(k, q, rho):
                            continue
                        if G < q + k + 1:
                            continue
                        instances += 1
                        for p in words(q):
                            if not primitive(p, q):
                                continue
                            n_prim += 1
                            mm, w, v, z, SW, TW = instance(p, q, k, G)
                            n = 2 * mm
                            top = max(L, L - q) + q
                            ds = [0] * (top + 1)
                            for s in range(1, top + 1):
                                ds[s] = pair_count(SW, s, n) - pair_count(TW, s, n)
                            if all(ds[s + q] - ds[s] == 0 for s in range(1, L - q)):
                                e_zeros += 1
                            if all(ds[s] == 0 for s in range(1, L)):
                                lag_valid += 1
    expect(instances, pins["I_instances"], "block I instances")
    expect(n_prim, pins["I_primitive"], "block I primitive words")
    expect(e_zeros, 0, "block I E-system zeros")
    expect(lag_valid, 0, "block I lag-valid words")
    return instances


# ------------------------------------------------------------- mutations
def block_M(pins):
    global MUTATIONS
    caught = 0

    # M1: the window taken one step too wide (cross pairs not excluded).
    hit = None
    for q in range(2, 7):
        for k in range(1, 3 * q + 1):
            for rho in range(q):
                G = rho + 4 * q
                if G - k < 1:
                    continue
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    if D_def(p, q, k, G, G - k + 1) != 0:
                        hit = (q, k, rho, G, p)
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            break
    expect(hit, (2, 2, 1, 9, 0b01), "M1 witness (window one too wide)")
    caught += 1

    # M2: END-JUNCTION with B(r) instead of B(-r).
    hit = None
    for q in range(2, 7):
        for k in range(1, 3 * q + 1):
            for rho in range(q):
                for s in range(1, 2 * q + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        B = Bfun(p, q, rho)
                        t = -sum(B[r % q] * (letter(p, rho - r - s, q) + letter(p, rho - r + s, q))
                                 for r in range(1, k + 1))
                        t += sum(B[(-r) % q] * B[(s - r) % q] for r in range(1, k + 1))
                        if t != 0:
                            hit = (q, k, rho, s, p, t)
                            break
                    if hit:
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            break
    expect(hit, (3, 3, 1, 1, 0b001, -1), "M2 witness (B(r) instead of B(-r))")
    caught += 1

    # M3: the one-sided bracket.
    hit = None
    for g in range(2, 7):
        for rho in range(g):
            for s in range(1, 2 * g + 1):
                for p in words(g):
                    B = Bfun(p, g, rho)
                    t = sum(B[a] * 2 * letter(p, a - s, g) for a in range(g))
                    t += sum(B[a] * B[(a + s) % g] for a in range(g))
                    if t != 0:
                        hit = (g, rho, s, p, t)
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            break
    expect(hit, (3, 1, 1, 0b001, -1), "M3 witness (one-sided bracket)")
    caught += 1

    # M4: the split with the R_t1 sign slip flipped.
    hit = None
    for q in range(2, 6):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                G = rho + 4 * q
                m = G + q
                for s in range(1, min(G - k, m - 1) + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        B = Bfun(p, q, rho)
                        _, w, v, z, S, T = instance(p, q, k, G)
                        A = v | (z << q)
                        b = [((A >> j) & 1) - ((w >> j) & 1) for j in range(m)]
                        main = sum(b[j] * (letter(p, j - s, q) + letter(p, j + s, q))
                                   for j in range(m))
                        bad_t1 = -sum(b[j] * B[(j - s) % q] for j in range(s))
                        Rt2 = -sum(b[j] * B[(j + s - rho) % q] for j in range(m - s, m))
                        Q = sum(b[j] * b[j + s] for j in range(m - s))
                        if main + bad_t1 + Rt2 + Q != D_def(p, q, k, G, s):
                            hit = (q, k, rho, s, p)
                            break
                    if hit:
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            break
    check(hit is not None, "M4 found no witness")
    caught += 1

    # M5: LIMIT-FORCE at S0 = 1 asserted as a theorem.
    q, rho, k, p = 4, 2, 1, 0b1100
    check(L_def(p, q, rho, k, 1) == 0, "M5: LIMIT-FORCE(1) would need L_1 != 0")
    caught += 1

    # M6: the limit form read one q-step below the side condition.
    hit = None
    for q in range(2, 6):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                for s in range(2, 3 * q + 1):
                    G = least_G(q, rho, s, k) - q
                    if G <= 0:
                        continue
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        if D_def(p, q, k, G, s + q) - D_def(p, q, k, G, s) != 0:
                            hit = (q, k, rho, s, G, p)
                            break
                    if hit:
                        break
                if hit:
                    break
            if hit:
                break
        if hit:
            break
    check(hit is not None, "M6 found no witness")
    caught += 1

    expect(caught, pins["M"], "block M caught mutations")
    MUTATIONS = caught
    return caught


PINS = {
    "A_split": 15644,
    "B": 609,
    "C_end": 357984,
    "C_br": 408,
    "D": 109692,
    "D_edge": 126,
    "E": 12128,
    "F_cases": 360,
    "F_zeros": 68,
    "G_instances": 259,
    "G_primitive": 5486,
    "H_instances": 1553,
    "H_primitive": 32910,
    "I_instances": 34,
    "I_primitive": 320,
    "M": 6,
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    try:
        blocks = [("A", block_A), ("B", block_B), ("C", block_C),
                  ("D", block_D), ("E", block_E), ("F", block_F), ("G", block_G),
                  ("H", block_H), ("I", block_I)]
        if args.mutate:
            blocks.append(("M", block_M))
        for name, fn in blocks:
            fn(PINS)
            print("block %s: OK" % name)
    except Failure as error:
        print("FAIL: %s" % error)
        return 1
    print("OK (%d checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
