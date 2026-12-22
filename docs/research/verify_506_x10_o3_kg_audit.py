#!/usr/bin/env python3
"""Independent exact audit verifier for x10-o3-kg-506.md (#506 milestone 2, eps = 1/20).

Written from scratch, no code shared with verify_506_x10_o3_kg.py.  Exact integer
and Fraction arithmetic only; no randomness; no floating point in any decision.

Audits the note's central theorem KG-band and its supporting computations:

  A  the C2-DEFECT formula against the definitional ordered 11-pair count on
     the 2m-circle, on pinned instances;
  B  the stratum slip structure b = Delta ++ e, e supported on [K,G),
     e_{K+i} = -Delta_i, e_x = -Delta(x-rho) for x >= K;
  C  Theorem KG-band: for d = q, q | k and G >= 2k+q-1, on the stratum,
     sum_{s=K-q+1}^{G-q-1} E_s = cut_rho / 2 (so E-zero forces cut_rho = 0),
     for every p over a pinned family, plus the pinned sharp instance just
     outside the range where the identity fails;
  D  the exact Claim S scan (independent bit engine): no E-zero stratum word
     with b != 0 (D_m != 0), per-q counts pinned;
  E  the span census for q | k: cut_rho lies in the exact span of the E_s
     (Fraction elimination over the full cube), totals pinned, and one
     explicit certificate pinned coefficient by coefficient;
  M  semantic mutations (--mutate), each of which must be detected (>= 10,
     including statement-level mutations).

Every count is asserted against a PINS table; every block failure is fatal
(check raises AuditError and main returns nonzero).  Standard library only.
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction
from itertools import product


class AuditError(Exception):
    pass


AUDITS = [0]


def check(cond, msg):
    if not cond:
        raise AuditError(msg)
    AUDITS[0] += 1


def expect(actual, pinned, name):
    if actual != pinned:
        raise AuditError(f"{name}: got {actual}, pinned {pinned}")
    AUDITS[0] += 1


# --------------------------------------------------------------------------
# engines (independent implementation)
# --------------------------------------------------------------------------

def least_period(word):
    """Least period of a finite word (the word is treated as one period)."""
    n = len(word)
    for per in range(1, n + 1):
        if n % per == 0 and all(word[i] == word[i % per] for i in range(n)):
            return per
    return n


def build_words(q, rho, d, G, k, pat):
    """c = 2 normal form words. pat length q is one period of p."""
    m = G + d
    p = [pat[t % q] for t in range(m)]
    P = p[:G]
    z = [P[(t + k) % G] for t in range(G)]
    v = p[G:m]
    V = v + z
    b = [V[j] - p[j] for j in range(m)]
    return m, p, V, b


def defect(m, w, b, s):
    """D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}."""
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def all_defects(m, w, b):
    return [defect(m, w, b, s) for s in range(m + 1)]


def cut_count(pat, q, g):
    return sum(1 for c in range(q) if pat[c] != pat[(c + g) % q])


def stratum_patterns(q, k):
    """Patterns pat of length q constant on gcd(q,k)-cycles (locus(g_1))."""
    g1 = math.gcd(q, k)
    out = []
    for pat1 in product((0, 1), repeat=g1):
        out.append(tuple(pat1[t % g1] for t in range(q)))
    return out


# --------------------------------------------------------------------------
# A: C2-DEFECT against definitional count
# --------------------------------------------------------------------------

A_INSTANCES = [(2, 1, 2, 13, 1), (3, 1, 3, 16, 2), (4, 2, 4, 22, 5),
               (5, 1, 5, 31, 3)]


def block_A():
    n = 0
    for (q, rho, d, G, k) in A_INSTANCES:
        for pat in product((0, 1), repeat=q):
            m, p, V, b = build_words(q, rho, d, G, k, pat)
            S = p + V
            T = p + p
            D = all_defects(m, p, b)
            n2 = 2 * m
            for s in range(0, m + 1):
                expected = pair11(S, s, n2) - pair11(T, s, n2)
                check(D[s] == expected,
                      f"A: {q},{rho},{d},{G},{k},{pat},{s}")
                n += 1
    return n


def pair11(word, s, n2):
    return sum(1 for i in range(n2) if word[i] and word[(i + s) % n2])


# --------------------------------------------------------------------------
# B: stratum slip structure
# --------------------------------------------------------------------------

B_INSTANCES = [(3, 1, 6, 19, 3), (4, 2, 4, 26, 4), (5, 1, 10, 31, 10),
               (6, 4, 6, 40, 6), (6, 1, 12, 37, 12), (2, 1, 2, 13, 4)]


def block_B():
    n = 0
    for (q, rho, d, G, k) in B_INSTANCES:
        K = G - k
        for pat in stratum_patterns(q, k):
            m, p, V, b = build_words(q, rho, d, G, k, pat)
            Delta = [p[a + rho] - p[a] for a in range(q)]
            e = b[d:]
            check(b[:d] == [Delta[j % q] for j in range(d)],
                  f"B: prefix {q},{k},{pat}")
            check(all(e[x] == 0 for x in range(min(K, G))),
                  f"B: e=0 before K {q},{k},{pat}")
            for x in range(K, G):
                check(e[x] == -Delta[(x - rho) % q],
                      f"B: e_K+x {q},{k},{x},{pat}")
            # e_x = -Delta(x-rho) also equivalently e_{K+i} = -Delta_i
            for i in range(K, G):
                check(e[i] == -Delta[(i - K) % q],
                      f"B: e_K+i {q},{k},{i},{pat}")
            n += 1
    return n


# --------------------------------------------------------------------------
# C: Theorem KG-band
# --------------------------------------------------------------------------

C_QMAX = 7
C_T_VALUES = (6, 8)


def kg_band_sum(q, rho, T, k, pat):
    d = q
    G = q * T + rho
    m, p, V, b = build_words(q, rho, d, G, k, pat)
    K = G - k
    a = max(1, K - q + 1)
    W1 = sum(defect(m, p, b, y) for y in range(G - q, G))
    W2 = sum(defect(m, p, b, y) for y in range(a, a + q))
    return W1 - W2


def block_C():
    n = 0
    instances = 0
    for q in range(2, C_QMAX + 1):
        for rho in range(q):
            for T in C_T_VALUES:
                G = q * T + rho
                for k in range(q, G, q):
                    if 2 * k + q - 1 > G:
                        continue
                    instances += 1
                    for pat in product((0, 1), repeat=q):
                        check(2 * kg_band_sum(q, rho, T, k, pat)
                              == cut_count(pat, q, rho),
                              f"C: {q},{rho},{T},{k},{pat}")
                        n += 1
    return n, instances


C_SHARP = (3, 1, 6, 18, (0, 0, 1))


def block_C_sharp():
    q, rho, T, k, pat = C_SHARP
    G = q * T + rho
    val = kg_band_sum(q, rho, T, k, pat)
    expect(val, 0, "C-sharp band sum")
    expect(cut_count(pat, q, rho) // 2, 1, "C-sharp cut/2")
    check(val != cut_count(pat, q, rho) // 2, "C-sharp must differ")
    check(2 * k + q - 1 > G, "C-sharp must be outside the range")


# --------------------------------------------------------------------------
# D: Claim S scan (independent bit engine)
# --------------------------------------------------------------------------

def mask_of(word):
    v = 0
    for i, x in enumerate(word):
        if x:
            v |= 1 << i
    return v


def rot_bits(x, s, n):
    s %= n
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def pair11_bits(x, s, n):
    return (x & rot_bits(x, s, n)).bit_count()


def scan_instance(q, rho, d, G, k):
    g1 = math.gcd(q, k)
    m = G + d
    n2 = 2 * m
    ezero = 0
    checked = 0
    for pat1 in product((0, 1), repeat=g1):
        pat = [pat1[t % g1] for t in range(q)]
        m, p, V, b = build_words(q, rho, d, G, k, pat)
        xs = mask_of(p + V)
        xt = mask_of(p + p)
        checked += 1
        is_ezero = True
        for s in range(1, G - q):
            if pair11_bits(xs, s, n2) - pair11_bits(xt, s, n2) != \
               pair11_bits(xs, s + q, n2) - pair11_bits(xt, s + q, n2):
                is_ezero = False
                break
        if is_ezero:
            ezero += 1
            check(pair11_bits(xs, m, n2) - pair11_bits(xt, m, n2) == 0,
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
    forms = {s: {} for s in range(1, G - q)}
    for pat in pats:
        m, p, V, b = build_words(q, rho, d, G, k, pat)
        D = all_defects(m, p, b)
        for s in range(1, G - q):
            forms[s][pat] = D[s + q] - D[s]
    return pats, forms


def mobius_q(f, q):
    """Multilinear (Mobius) coefficient vector indexed by mask over the q-cube."""
    n = 1 << q
    vec = [Fraction(0)] * n
    for pat, val in f.items():
        mask = 0
        for i, bit in enumerate(pat):
            if bit:
                mask |= 1 << i
        vec[mask] = Fraction(val)
    for i in range(q):
        step = 1 << i
        for msk in range(n):
            if msk & step:
                vec[msk] -= vec[msk ^ step]
    return vec


def span_census(qmax, D0s, Ts):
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
                        cols = [mobius_q(forms[s], q)
                                for s in sorted(forms)]
                        target = mobius_q(
                            {pat: cut_count(pat, q, rho) for pat in pats}, q)
                        # GF(2)-style independence is not right over Q; do
                        # exact Fraction RREF on the rational column space.
                        rank, basis = rational_rref(cols, len(target))
                        total += 1
                        if in_rational_span(target, basis):
                            inspan += 1
    return total, inspan


def rational_rref(vectors, ncols):
    """Exact Fraction RREF; returns (rank, dict pivot -> normalized row)."""
    basis = {}
    rank = 0
    for vec in vectors:
        v = [Fraction(x) for x in vec]
        for piv in sorted(basis):
            if v[piv] != 0:
                f = v[piv]
                row = basis[piv]
                for j in range(ncols):
                    if row[j]:
                        v[j] -= f * row[j]
        nz = [j for j in range(ncols) if v[j] != 0]
        if nz:
            piv = nz[0]
            inv = v[piv]
            v = [x / inv for x in v]
            basis[piv] = v
            rank += 1
    return rank, basis


def in_rational_span(vec, basis):
    v = [Fraction(x) for x in vec]
    for piv in sorted(basis):
        if v[piv] != 0:
            f = v[piv]
            row = basis[piv]
            for j in range(len(v)):
                if row[j]:
                    v[j] -= f * row[j]
    return all(x == 0 for x in v)


def pinned_certificate():
    """q = 4, rho = 1, d = 4, G = 25, k = 4: 2(E_18+E_19+E_20) = cut_1."""
    q, rho, D0, T, k = 4, 1, 1, 6, 4
    d = q * D0
    G = q * T + rho
    pats, forms = E_forms(q, rho, d, G, k)
    for pat in pats:
        lhs = 2 * (forms[18][pat] + forms[19][pat] + forms[20][pat])
        check(lhs == cut_count(pat, q, rho), f"E-pin: {pat}")
    return len(pats)


# --------------------------------------------------------------------------
# M: mutations (>= 10, including statement-level)
# --------------------------------------------------------------------------

def mut_C_band_shift():
    q, rho, T, k = 4, 1, 6, 4
    d = q
    G = q * T + rho
    K = G - k
    for pat in product((0, 1), repeat=q):
        m, p, V, b = build_words(q, rho, d, G, k, pat)
        W1 = sum(defect(m, p, b, y) for y in range(G - q, G))
        W2 = sum(defect(m, p, b, y) for y in range(K - q + 2, K + 2))
        check((W1 - W2) * 2 == cut_count(pat, q, rho),
              "M: shifted band must fail")


def mut_C_wrong_cut():
    q, rho, T, k = 4, 1, 6, 4
    for pat in product((0, 1), repeat=q):
        val = kg_band_sum(q, rho, T, k, pat)
        check(val * 2 == cut_count(pat, q, rho + 1),
              "M: wrong cut must fail")


def mut_B_sign():
    q, rho, d, G, k = (3, 1, 6, 19, 3)
    K = G - k
    for pat in product((0, 1), repeat=q):
        m, p, V, b = build_words(q, rho, d, G, k, pat)
        Delta = [p[a + rho] - p[a] for a in range(q)]
        check(b[d + K] == Delta[K % q], "M: flipped sign must fail")


def mut_A_cyclic_quad():
    q, rho, d, G, k = (3, 1, 3, 16, 2)
    for pat in product((0, 1), repeat=q):
        m, p, V, b = build_words(q, rho, d, G, k, pat)
        s = 2
        lin = sum(b[j] * (p[(j - s) % m] + p[(j + s) % m]) for j in range(m))
        quad_cyclic = sum(b[j] * b[(j + s) % m] for j in range(m))
        check(lin + quad_cyclic == defect(m, p, b, s),
              "M: cyclic quad must fail")


def mut_E_certificate():
    q, rho, D0, T, k = 4, 1, 1, 6, 4
    d = q * D0
    G = q * T + rho
    pats, forms = E_forms(q, rho, d, G, k)
    for pat in pats:
        lhs = 2 * (forms[18][pat] + forms[19][pat] + forms[20][pat]) + 1
        check(lhs == cut_count(pat, q, rho), "M: certificate coefficient must fail")


def mut_C_range_drop():
    """Statement-level: drop the G >= 2k+q-1 hypothesis; identity must fail
    somewhere (it does at the sharp instance)."""
    q, rho, T, k = 3, 1, 6, 18
    d = q
    G = q * T + rho
    pat = (0, 0, 1)
    check(2 * kg_band_sum(q, rho, T, k, pat) == cut_count(pat, q, rho),
          "M: range-dropped identity must fail at sharp instance")


def mut_D_counterexample():
    """Statement-level: assert a counterexample to Claim S exists in the
    scanned family; must fail (none exists)."""
    found = False
    for q in range(2, 9):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in D_T(D0):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, G):
                        g1 = math.gcd(q, k)
                        m = G + d
                        n2 = 2 * m
                        for pat1 in product((0, 1), repeat=g1):
                            pat = [pat1[t % g1] for t in range(q)]
                            m2, p, V, b = build_words(q, rho, d, G, k, pat)
                            xs = mask_of(p + V)
                            xt = mask_of(p + p)
                            ez = all(pair11_bits(xs, s, n2) - pair11_bits(xt, s, n2)
                                     == pair11_bits(xs, s + q, n2) - pair11_bits(xt, s + q, n2)
                                     for s in range(1, G - q))
                            if ez and pair11_bits(xs, m, n2) - pair11_bits(xt, m, n2) != 0:
                                found = True
                                break
                            if found:
                                break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    check(found, "M: Claim S counterexample must not exist")


def mut_C_wrong_stratum():
    """Statement-level: apply the band identity to a non-stratum pattern
    (not constant on gcd(q,k)); must fail."""
    q, rho, T, k = 4, 1, 6, 4
    d = q
    G = q * T + rho
    kk = 4
    # a pattern not constant on gcd(4,4)=4 cycles: any pattern is constant on
    # 4-cycles trivially; use q=6,k=6 so stratum = all patterns, instead use
    # q=4,k=2 (g1=2) with a period-4 pattern not period-2.
    q2, rho2, T2, k2 = 4, 1, 6, 2
    d2 = q2
    G2 = q2 * T2 + rho2
    for pat in product((0, 1), repeat=q2):
        if pat[0] != pat[2] or pat[1] != pat[3]:
            m, p, V, b = build_words(q2, rho2, d2, G2, k2, pat)
            K2 = G2 - k2
            a2 = max(1, K2 - q2 + 1)
            W1 = sum(defect(m, p, b, y) for y in range(G2 - q2, G2))
            W2 = sum(defect(m, p, b, y) for y in range(a2, a2 + q2))
            check((W1 - W2) * 2 == cut_count(pat, q2, rho2),
                  f"M: non-stratum pattern {pat} must fail")


def mut_E_outside_span():
    """Statement-level: the pinned certificate uses E_18+E_19+E_20; shifting
    it to E_17+E_18+E_19 must no longer equal cut_1."""
    q, rho, D0, T, k = 4, 1, 1, 6, 4
    d = q * D0
    G = q * T + rho
    pats, forms = E_forms(q, rho, d, G, k)
    for pat in pats:
        lhs = 2 * (forms[17][pat] + forms[18][pat] + forms[19][pat])
        check(lhs == cut_count(pat, q, rho),
              "M: wrong certificate must fail")


def mut_sharp_identity_holds():
    """Statement-level: at the sharp instance outside the KG-band range,
    the band identity sum E_s = cut_rho/2 must NOT hold (band sum 0,
    cut_rho/2 = 1)."""
    q, rho, T, k = 3, 1, 6, 18
    pat = (0, 0, 1)
    check(2 * kg_band_sum(q, rho, T, k, pat) == cut_count(pat, q, rho),
          "M: band identity must fail outside range")


MUTATIONS = [mut_C_band_shift, mut_C_wrong_cut, mut_B_sign, mut_A_cyclic_quad,
             mut_E_certificate, mut_C_range_drop, mut_D_counterexample,
             mut_C_wrong_stratum, mut_E_outside_span, mut_sharp_identity_holds]


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def run(mutate=False, deep=False):
    AUDITS[0] = 0
    if mutate:
        caught = 0
        for mut in MUTATIONS:
            try:
                mut()
            except AuditError:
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

    print(f"OK ({AUDITS[0]} checks)")


# C2 block (same band identity for D0 = 2, 3, computed exact only)
def block_C2():
    n = 0
    instances = 0
    for q in range(2, 6):
        for D0 in (2, 3):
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
                            m, p, V, b = build_words(q, rho, d, G, k, pat)
                            W1 = sum(defect(m, p, b, y) for y in range(G - q, G))
                            W2 = sum(defect(m, p, b, y) for y in range(a, a + q))
                            check(2 * (W1 - W2) == cut_count(pat, q, rho),
                                  f"C2: {q},{rho},{D0},{T},{k},{pat}")
                            n += 1
    return n, instances


A_PIN = 1840
B_PIN = 188
C_PIN = (8184, 147)
C2_PIN = (6836, 376)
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
    except AuditError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
