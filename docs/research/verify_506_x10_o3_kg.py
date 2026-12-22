#!/usr/bin/env python3
"""Exact verifier for x10-o3-kg-506.md (#506 milestone 2, exactly eps = 1/20).

Checks, with exact integer / Fraction arithmetic only:

  A  the C2-DEFECT formula against the definitional ordered 11-pair count on
     the 2m-circle, for every p and every s, on pinned instances;
  B  the stratum slip structure: b = Delta ++ e, e supported on [K,G),
     e_{K+i} = -Delta_i, and e_x = -Delta(x-rho) for x >= K;
  C  Theorem KG-band: for d = q, q | k and G >= 2k+q-1, on the stratum,
     sum_{s=K-q+1}^{G-q-1} E_s = cut_rho / 2 (so E-zero forces cut_rho = 0),
     for every p over a pinned family, plus the pinned sharp instance just
     outside the range where the identity fails;
  D  the exact Claim S scan (fast bit engine with early exit): no E-zero
     stratum word with b != 0 (D_m != 0), per-q counts pinned;
  E  the span census for q | k: cut_rho lies in the exact span of the E_s
     (Fraction elimination over the full cube), totals pinned, and one
     explicit certificate pinned coefficient by coefficient;
  M  semantic mutations (--mutate), each of which must be detected.

Every count is asserted against a PINS table; every block failure is fatal
(check raises CheckError, main returns nonzero).  Standard library only, no
randomness, no floating point in any decision.
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction
from itertools import product


class CheckError(Exception):
    pass


CHECKS = [0]


def check(cond, msg):
    if not cond:
        raise CheckError(msg)
    CHECKS[0] += 1


def expect(actual, pinned, name):
    if actual != pinned:
        raise CheckError(f"{name}: got {actual}, pinned {pinned}")
    CHECKS[0] += 1


# --------------------------------------------------------------------------
# basic engines
# --------------------------------------------------------------------------

def minperiod(bits):
    n = len(bits)
    for per in range(1, n + 1):
        if n % per == 0 and all(bits[i] == bits[i % per] for i in range(n)):
            return per
    return n


def build(q, rho, d, G, k, pat):
    """Words of the c = 2 normal form. pat has length q (one period of p)."""
    m = G + d
    p = [pat[t % q] for t in range(m)]
    P = p[:G]
    z = [P[(t + k) % G] for t in range(G)]
    v = p[G:m]
    V = v + z
    b = [V[j] - p[j] for j in range(m)]
    return m, p, V, b


def D_at(m, w, b, s):
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def D_all(m, w, b):
    return [D_at(m, w, b, s) for s in range(m + 1)]


def n11_definitional(word, s):
    """Ordered 11-pair count on the circle of len(word): #{i: X_i=X_{i+s}=1}."""
    n = len(word)
    return sum(1 for i in range(n) if word[i] and word[(i + s) % n])


def cut(pat, q, g):
    return sum(1 for c in range(q) if pat[c] != pat[(c + g) % q])


def cut_rho(pat, q, rho):
    return cut(pat, q, rho)


def mobius(f, q):
    """Multilinear coefficient vector (indexed by mask) of the function f on
    the cube, given as a dict pat-tuple -> value."""
    n = 1 << q
    mask = lambda pat: sum(v << i for i, v in enumerate(pat))
    vec = [Fraction(0)] * n
    for pat, val in f.items():
        vec[mask(pat)] = Fraction(val)
    for i in range(q):
        for msk in range(n):
            if msk >> i & 1:
                vec[msk] -= vec[msk ^ (1 << i)]
    return vec


def span_rank(vectors, n):
    """RREF basis of a list of Fraction vectors of length n.
    Returns (rank, basis) with basis a dict pivot -> normalized row."""
    basis = {}
    rank = 0
    for vec in vectors:
        v = list(vec)
        for piv in sorted(basis):
            if v[piv] != 0:
                f = v[piv]
                row = basis[piv]
                for j, val in enumerate(row):
                    if val:
                        v[j] -= f * val
        nz = [j for j in range(n) if v[j] != 0]
        if nz:
            piv = nz[0]
            inv = v[piv]
            v = [x / inv for x in v]
            basis[piv] = v
            rank += 1
    return rank, basis


def in_span(vec, basis):
    v = list(vec)
    for piv in sorted(basis):
        if v[piv] != 0:
            f = v[piv]
            row = basis[piv]
            for j, val in enumerate(row):
                if val:
                    v[j] -= f * val
    return all(x == 0 for x in v)


# --------------------------------------------------------------------------
# A: definitional cross-check of C2-DEFECT
# --------------------------------------------------------------------------

A_INSTANCES = [(2, 1, 2, 13, 1), (3, 1, 3, 16, 2), (4, 2, 4, 22, 5),
               (5, 1, 5, 31, 3)]


def block_A():
    n = 0
    for (q, rho, d, G, k) in A_INSTANCES:
        m, p, V, b = build(q, rho, d, G, k, (0,) * q)
        for pat in product((0, 1), repeat=q):
            m, p, V, b = build(q, rho, d, G, k, pat)
            S = p + V
            T = p + p
            D = D_all(m, p, b)
            for s in range(0, m + 1):
                check(D[s] == n11_definitional(S, s) - n11_definitional(T, s),
                      f"A: {q},{rho},{d},{G},{k},{pat},{s}")
                n += 1
    return n


# --------------------------------------------------------------------------
# B: the stratum slip structure
# --------------------------------------------------------------------------

B_INSTANCES = [(3, 1, 6, 19, 3), (4, 2, 4, 26, 4), (5, 1, 10, 31, 10),
               (6, 4, 6, 40, 6), (6, 1, 12, 37, 12), (2, 1, 2, 13, 4)]


def block_B():
    n = 0
    for (q, rho, d, G, k) in B_INSTANCES:
        g1 = math.gcd(q, k)
        K = G - k
        for pat1 in product((0, 1), repeat=g1):
            pat = tuple(pat1[t % g1] for t in range(q))
            m, p, V, b = build(q, rho, d, G, k, pat)
            Delta = [p[a + rho] - p[a] for a in range(q)]
            e = b[d:]
            check(b[:d] == [Delta[j % q] for j in range(d)], f"B: prefix {q},{k}")
            check(all(e[x] == 0 for x in range(min(K, G))), f"B: e=0 before K {q},{k}")
            for i in range(K, G):
                check(e[i] == -Delta[(i - rho) % q], f"B: e_K+i {q},{k},{i}")
            n += 1
    return n


# --------------------------------------------------------------------------
# C: Theorem KG-band
# --------------------------------------------------------------------------

C_FAMILY_QMAX = 7
C_T_VALUES = (6, 8)


def kg_band_sum(q, rho, T, k, pat):
    d = q
    G = q * T + rho
    m, p, V, b = build(q, rho, d, G, k, pat)
    K = G - k
    a = max(1, K - q + 1)
    W1 = sum(D_at(m, p, b, y) for y in range(G - q, G))
    W2 = sum(D_at(m, p, b, y) for y in range(a, a + q))
    return W1 - W2


def block_C():
    n = 0
    instances = 0
    for q in range(2, C_FAMILY_QMAX + 1):
        for rho in range(q):
            for T in C_T_VALUES:
                G = q * T + rho
                for k in range(q, G, q):
                    if 2 * k + q - 1 > G:
                        continue
                    instances += 1
                    for pat in product((0, 1), repeat=q):
                        check(kg_band_sum(q, rho, T, k, pat) * 2 == cut_rho(pat, q, rho),
                              f"C: {q},{rho},{T},{k},{pat}")
                        n += 1
    return n, instances


C_SHARP = (3, 1, 6, 18, (0, 0, 1))  # outside the proved range: band sum 0, cut_rho/2 = 1


def block_C_sharp():
    q, rho, T, k, pat = C_SHARP
    G = q * T + rho
    val = kg_band_sum(q, rho, T, k, pat)
    expect(val, 0, "C-sharp band sum")
    expect(cut_rho(pat, q, rho) // 2, 1, "C-sharp cut/2")
    check(val != cut_rho(pat, q, rho) // 2, "C-sharp must differ")
    check(2 * k + q - 1 > G, "C-sharp must be outside the range")


# --------------------------------------------------------------------------
# C2: the same band identity for D0 = 2, 3 (COMPUTED exact only)
# --------------------------------------------------------------------------

C2_QMAX = 5
C2_D0 = (2, 3)


def block_C2():
    n = 0
    instances = 0
    for q in range(2, C2_QMAX + 1):
        for D0 in C2_D0:
            d = q * D0
            for rho in range(q):
                for T in (5 * D0 + 2, 6 * D0):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G, q):
                        K = G - k
                        a = K - q + 1
                        if a < max(d, k):
                            continue
                        instances += 1
                        for pat in product((0, 1), repeat=q):
                            m, p, V, b = build(q, rho, d, G, k, pat)
                            W1 = sum(D_at(m, p, b, y) for y in range(G - q, G))
                            W2 = sum(D_at(m, p, b, y) for y in range(a, a + q))
                            check(2 * (W1 - W2) == cut_rho(pat, q, rho),
                                  f"C2: {q},{rho},{D0},{T},{k},{pat}")
                            n += 1
    return n, instances


# --------------------------------------------------------------------------
# D: exact Claim S scan (fast engine, early exit)
# --------------------------------------------------------------------------

def mask_of(word):
    v = 0
    for i, x in enumerate(word):
        if x:
            v |= 1 << i
    return v


def rot(x, s, n):
    s %= n
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def n11_fast(x, s, n):
    return (x & rot(x, s, n)).bit_count()


def scan_instance(q, rho, d, G, k):
    g1 = math.gcd(q, k)
    m = G + d
    n2 = 2 * m
    ezero = 0
    checked = 0
    for pat1 in product((0, 1), repeat=g1):
        pat = [pat1[t % g1] for t in range(q)]
        m, p, V, b = build(q, rho, d, G, k, pat)
        xs = mask_of(p + V)
        xt = mask_of(p + p)
        checked += 1
        ok = True
        for s in range(1, G - q):
            if n11_fast(xs, s, n2) - n11_fast(xt, s, n2) != \
               n11_fast(xs, s + q, n2) - n11_fast(xt, s + q, n2):
                ok = False
                break
        if ok:
            ezero += 1
            check(n11_fast(xs, m, n2) - n11_fast(xt, m, n2) == 0,
                  f"D: E-zero with b != 0 at {q},{rho},{d},{G},{k},{pat}")
    return checked, ezero


D_T = lambda D0: (5 * D0 + 2, 7 * D0)


def scan_family(qmax, D0max=2):
    rows = []
    for q in range(2, qmax + 1):
        inst = words = ez = 0
        for D0 in range(1, D0max + 1):
            d = q * D0
            for rho in range(q):
                for T in D_T(D0):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, G):
                        c, e = scan_instance(q, rho, d, G, k)
                        inst += 1
                        words += c
                        ez += e
        rows.append((q, inst, words, ez))
    return rows


# --------------------------------------------------------------------------
# E: span census for q | k
# --------------------------------------------------------------------------

E_QMAX = 6
E_D0 = (1, 2)
E_T = lambda D0: (6 * D0,)


def E_forms(q, rho, d, G, k):
    pats = list(product((0, 1), repeat=q))
    forms = {}
    for pat in pats:
        m, p, V, b = build(q, rho, d, G, k, pat)
        D = D_all(m, p, b)
        for s in range(1, G - q):
            forms.setdefault(s, {})[pat] = D[s + q] - D[s]
    return pats, forms


def span_census(qmax, D0s, Ts, rho_range=None):
    total = inspan = 0
    for q in range(2, qmax + 1):
        for D0 in D0s:
            d = q * D0
            for T in Ts(D0):
                for rho in range(q):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G, q):
                        pats, forms = E_forms(q, rho, d, G, k)
                        cols = [mobius(forms[s], q) for s in sorted(forms)]
                        target = mobius({pat: cut_rho(pat, q, rho) for pat in pats}, q)
                        rank, basis = span_rank(cols, len(target))
                        total += 1
                        if in_span(target, basis):
                            inspan += 1
    return total, inspan


def pinned_certificate():
    """q = 4, rho = 1, d = 4, G = 25, k = 4: 2(E_18+E_19+E_20) = cut_1."""
    q, rho, D0, T, k = 4, 1, 1, 6, 4
    d = q * D0
    G = q * T + rho
    pats, forms = E_forms(q, rho, d, G, k)
    for pat in pats:
        lhs = 2 * (forms[18][pat] + forms[19][pat] + forms[20][pat])
        check(lhs == cut_rho(pat, q, rho), f"E-pin: {pat}")
    return len(pats)


# --------------------------------------------------------------------------
# M: mutations
# --------------------------------------------------------------------------

def mut_C_band_shift():
    q, rho, T, k = 4, 1, 6, 4
    d = q
    G = q * T + rho
    K = G - k
    for pat in product((0, 1), repeat=q):
        m, p, V, b = build(q, rho, d, G, k, pat)
        W1 = sum(D_at(m, p, b, y) for y in range(G - q, G))
        W2 = sum(D_at(m, p, b, y) for y in range(K - q + 2, K + 2))
        check((W1 - W2) * 2 == cut_rho(pat, q, rho), "M: shifted band must fail")


def mut_C_wrong_cut():
    q, rho, T, k = 4, 1, 6, 4
    for pat in product((0, 1), repeat=q):
        val = kg_band_sum(q, rho, T, k, pat)
        check(val * 2 == cut(pat, q, rho + 1), "M: wrong cut must fail")


def mut_B_sign():
    q, rho, d, G, k = (3, 1, 6, 19, 3)
    K = G - k
    for pat in product((0, 1), repeat=q):
        m, p, V, b = build(q, rho, d, G, k, pat)
        Delta = [p[a + rho] - p[a] for a in range(q)]
        check(b[d + K] == Delta[K % q], "M: flipped sign must fail")


def mut_A_cyclic_quad():
    q, rho, d, G, k = (3, 1, 3, 16, 2)
    for pat in product((0, 1), repeat=q):
        m, p, V, b = build(q, rho, d, G, k, pat)
        s = 2
        lin = sum(b[j] * (p[(j - s) % m] + p[(j + s) % m]) for j in range(m))
        quad_cyclic = sum(b[j] * b[(j + s) % m] for j in range(m))
        check(lin + quad_cyclic == D_at(m, p, b, s), "M: cyclic quad must fail")


def mut_E_certificate():
    q, rho, D0, T, k = 4, 1, 1, 6, 4
    d = q * D0
    G = q * T + rho
    pats, forms = E_forms(q, rho, d, G, k)
    for pat in pats:
        lhs = 2 * (forms[18][pat] + forms[19][pat] + forms[20][pat]) + 1
        check(lhs == cut_rho(pat, q, rho), "M: certificate coefficient must fail")


MUTATIONS = [mut_C_band_shift, mut_C_wrong_cut, mut_B_sign, mut_A_cyclic_quad,
             mut_E_certificate]


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def run(mutate=False, deep=False):
    CHECKS[0] = 0
    if mutate:
        caught = 0
        for mut in MUTATIONS:
            try:
                mut()
            except CheckError:
                caught += 1
        expect(caught, len(MUTATIONS), "M: caught")
        print(f"M: {caught}/{len(MUTATIONS)} mutations caught")
        return

    n = block_A()
    expect(n, A_PIN, "A checks")

    n = block_B()
    expect(n, B_PIN, "B stratum words")

    n, inst = block_C()
    expect((n, inst), C_PIN, "C checks/instances")
    block_C_sharp()

    n, inst = block_C2()
    expect((n, inst), C2_PIN, "C2 checks/instances")

    qmax = 10 if deep else 8
    rows = scan_family(qmax)
    if deep:
        expect(rows, D_PIN_DEEP, "D rows (deep)")
    else:
        expect(rows, D_PIN, "D rows")

    qmax_e = 7 if deep else 6
    total, inspan = span_census(qmax_e, E_D0, E_T)
    if deep:
        expect((total, inspan), E_PIN_DEEP, "E census (deep)")
    else:
        expect((total, inspan), E_PIN, "E census")
    expect(pinned_certificate(), 1 << 4, "E pinned certificate words")

    print(f"OK ({CHECKS[0]} checks)")


A_PIN = 1840
B_PIN = 188
C_PIN = (8184, 147)
C2_PIN = (6836, 376)
# (q, instances, stratum words, E-zero words) for the family
# q <= 8, D0 in {1,2}, T in {5D0+2, 7D0}, every rho, every k;
# every E-zero word has b = 0 (D_m = 0).
D_PIN = [(2, 156, 464, 384), (3, 360, 1416, 936), (4, 648, 3808, 2040),
         (5, 1020, 7920, 3120), (6, 1476, 20064, 6552),
         (7, 2016, 38808, 8568), (8, 2640, 91520, 17088)]
D_PIN_DEEP = D_PIN + [(9, 3348, 192744, 27000), (10, 4140, 428800, 50640)]
E_PIN = (350, 350)
E_PIN_DEEP = (474, 474)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--deep", action="store_true")
    args = ap.parse_args(argv)
    try:
        run(mutate=args.mutate, deep=args.deep)
    except CheckError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
