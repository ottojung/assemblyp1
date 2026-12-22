#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-band-506.md (#506 milestone 2).

Written from scratch for the O3-band audit (branch
``research/506-s50-o3bandaudit-20261222``); no code is shared with the packet
verifier ``verify_506_x10_o3_band.py``.  Standard library only, exact integer
arithmetic, no randomness, no floating point in any decision.

Method.  The packet computes the defect with bitsets on the ``2m`` circle.
Here every identity is instead recomputed as an exact *multilinear polynomial
identity* in the Boolean ring ``Z[p_0..p_{q-1}]/(p_i^2 - p_i)``: a form is a
dict from sorted monomials to integer coefficients, and the stratum
``locus(gcd(q,k))`` is parameterized by ``g = gcd(q,k)`` free variables
(``p_i = x_{i mod g}``).  A form identity proves the statement for every
binary word of the stratum at once.  Definitional pair counts
``n_11(S,s) - n_11(T,s)`` are checked against the ``C2-DEFECT`` formula by a
separate direct ``O(m^2)`` engine.  Every count is pinned in ``PINS``; every
failure raises ``AuditError`` (uncaught, so the process exits nonzero);
``--mutate`` reruns deliberately corrupted variants of the checks and requires
each of them to fail.
"""

import sys
from itertools import product
from math import gcd

DEEP = False

# ---------------------------------------------------------------------------
# pins (filled from the exact run; every block count is asserted)
# ---------------------------------------------------------------------------

PINS = {
    "BANDGEN": 408,
    "CLAIMS": 291,
    "DEF": 408,
    "EZERO": 1326,
    "IMPORT": 1544,
    "INST": 6,
    "KEDGE": (6792, (80, 248, 672, 1696, 4096)),
    "KEDGEF": 210,
    "PIECES": 10,
    "RANGE": 60,
    "SLIP": 244,
    "TOPWINDOW": 1839,
}

DEEP_PINS = {
    "BANDGEN": 408,
    "CLAIMS": 291,
    "DEF": 408,
    "EZERO": 1326,
    "IMPORT": 1544,
    "INST": 6,
    "KEDGE": (16392, (80, 248, 672, 1696, 4096, 9600)),
    "KEDGEF": 285,
    "PIECES": 10,
    "RANGE": 60,
    "SLIP": 244,
    "TOPWINDOW": 2205,
}


class AuditError(Exception):
    pass


def expect(tag, got, want):
    if got != want:
        raise AuditError("%s: got %r, want %r" % (tag, got, want))
    return got


# ---------------------------------------------------------------------------
# exact multilinear forms over the Boolean ring
# ---------------------------------------------------------------------------

def f_const(c):
    return {} if c == 0 else {(): c}


def f_var(i):
    return {(i,): 1}


def f_add(a, b):
    out = dict(a)
    for mono, coef in b.items():
        value = out.get(mono, 0) + coef
        if value:
            out[mono] = value
        elif mono in out:
            del out[mono]
    return out


def f_neg(a):
    return {mono: -coef for mono, coef in a.items()}


def f_sub(a, b):
    return f_add(a, f_neg(b))


def f_scale(a, c):
    if c == 0:
        return {}
    return {mono: coef * c for mono, coef in a.items()}


def _merge(left, right):
    """Union of two sorted monomials with the Boolean reduction p_i^2 = p_i."""
    i = j = 0
    out = []
    while i < len(left) and j < len(right):
        a, b = left[i], right[j]
        if a < b:
            out.append(a)
            i += 1
        elif b < a:
            out.append(b)
            j += 1
        else:
            out.append(a)
            i += 1
            j += 1
    out.extend(left[i:])
    out.extend(right[j:])
    return tuple(out)


def f_mul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            mono = _merge(ma, mb)
            value = out.get(mono, 0) + ca * cb
            if value:
                out[mono] = value
            elif mono in out:
                del out[mono]
    return out


def f_eq(a, b):
    return f_sub(a, b) == {}


def f_eval(a, bits):
    total = 0
    for mono, coef in a.items():
        term = coef
        for i in mono:
            term *= bits[i]
            if term == 0:
                break
        total += term
    return total


def f_sum(items):
    out = {}
    for item in items:
        out = f_add(out, item)
    return out


# ---------------------------------------------------------------------------
# the c = 2 normal form, in forms and in values
# ---------------------------------------------------------------------------

def normal_form(q, d, G, k, word):
    """m, w, b for a concrete binary q-periodic word."""
    m = G + d
    w = [word[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    vz = v + z
    b = [vz[j] - w[j] for j in range(m)]
    return m, w, b


def normal_form_forms(q, d, G, k, pforms):
    """m, w, b for p_i = pforms[i], as exact forms."""
    m = G + d
    w = [pforms[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    vz = v + z
    b = [f_sub(vz[j], w[j]) for j in range(m)]
    return m, w, b


def defect_form(m, w, b, s):
    """C2-DEFECT as a form: linear part on the m-circle + truncated Q."""
    lin = {}
    for j in range(m):
        lin = f_add(lin, f_mul(b[j], f_add(w[(j - s) % m], w[(j + s) % m])))
    quad = {}
    for j in range(m - s):
        quad = f_add(quad, f_mul(b[j], b[j + s]))
    return f_add(lin, quad)


def defect_value(q, d, G, k, word, s):
    m, w, b = normal_form(q, d, G, k, word)
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def n11(word, s):
    m = len(word)
    return sum(word[j] & word[(j + s) % m] for j in range(m))


def defect_definitional(q, d, G, k, word, s):
    m = G + d
    w = [word[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    return n11(S, s) - n11(T, s)


def cut(word, lag):
    q = len(word)
    return sum((word[c] - word[(c + lag) % q]) ** 2 for c in range(q))


def cut_form(pforms, lag):
    out = {}
    for c in range(len(pforms)):
        diff = f_sub(pforms[c], pforms[(c + lag) % len(pforms)])
        out = f_add(out, f_mul(diff, diff))
    return out


def stratum_forms(q, g):
    return [f_var(i % g) for i in range(q)]


def in_locus(word, g):
    return cut(word, g) == 0


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------

def block_definitional():
    """C2-DEFECT against the definitional ordered-pair count, all s."""
    count = 0
    for q, d, G, k in [(2, 2, 10, 2), (3, 3, 15, 3), (2, 5, 11, 3), (3, 4, 18, 5)]:
        m = G + d
        for word in product([0, 1], repeat=q):
            for s in range(1, m):
                expect("DEF %r" % ((q, d, G, k, word, s),),
                       defect_value(q, d, G, k, word, s),
                       defect_definitional(q, d, G, k, word, s))
                count += 1
    return count


def block_slip():
    """Stratum slip structure, and the repaired support of b."""
    count = 0
    support_witness = None
    for q, d, G, k in [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2), (3, 6, 23, 5),
                       (2, 4, 21, 18)]:
        m = G + d
        K = G - k
        g = gcd(q, k)
        for word in product([0, 1], repeat=q):
            if not in_locus(word, g):
                continue
            m2, w, b = normal_form(q, d, G, k, word)
            expect("SLIP m", m2, m)
            e = b[d:]
            Delta = [word[(j + G) % q] - word[j % q] for j in range(d)]
            for x in range(G):
                if x < K:
                    expect("SLIP zero %r" % ((q, d, G, k, word, x),), e[x], 0)
                else:
                    expect("SLIP value %r" % ((q, d, G, k, word, x),),
                           e[x], -Delta[(x - G) % q])
            # the note's support sentence "[0,d) u [K,G)" is wrong for b;
            # the true position support is inside [0,d) u [m-k,m).
            true_support = [j for j in range(m) if b[j] != 0]
            bad_old = [j for j in true_support if not (j < d or j >= K)]
            if bad_old:
                support_witness = (q, d, G, k, word, bad_old[0])
            count += G
    # the wrong sentence is refuted at a concrete instance: at
    # (2,4,21,19) positions [4,6) are claimed supported but b vanishes there.
    q, d, G, k = 2, 4, 21, 18
    m = G + d
    K = G - k
    word = (0, 1)
    m2, w, b = normal_form(q, d, G, k, word)
    outside_true = [j for j in range(m) if b[j] != 0 and (j < d or j >= K)]
    claimed_but_zero = [j for j in range(max(d, K), min(m - k, G)) if b[j] == 0]
    expect("SUP true support", bool(outside_true), True)
    expect("SUP claimed but zero", bool(claimed_but_zero), True)
    count += 2
    return count


def top_window_fails(word, q, d, G, k):
    D = [defect_value(q, d, G, k, word, y) for y in range(G - q, G)]
    return sum(D) != cut(word, G % q) // 2 or (2 * sum(D)) != cut(word, G % q)


def block_top_window_forms():
    """Lemma TOP-WINDOW as an exact form identity on the stratum."""
    count = 0
    qmax = 6 if DEEP else 5
    for q in range(2, qmax + 1):
        maxD0 = 2 if q <= 4 else 1
        for D0 in range(1, maxD0 + 1):
            d = q * D0
            classes = ([5 * D0, 5 * D0 + 1, 5 * D0 + 2, 6 * D0]
                       if q <= 4 else [6, 7])
            for T in classes:
                for rho in range(q):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G - q + 1):
                        g = gcd(q, k)
                        pf = stratum_forms(q, g)
                        m, w, b = normal_form_forms(q, d, G, k, pf)
                        window = f_sum(defect_form(m, w, b, y)
                                       for y in range(G - q, G))
                        expect("TW %r" % ((q, d, G, k, rho),),
                               f_scale(window, 2), cut_form(pf, rho))
                        count += 1
    return count


def block_top_window_pieces():
    """The slip pieces: sum V = 0 everywhere, sum U = 0 on the stratum."""
    count = 0
    for q, d, G, k in [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2), (3, 6, 23, 5),
                       (4, 4, 22, 4)]:
        g = gcd(q, k)
        pf = stratum_forms(q, g)
        m, w, b = normal_form_forms(q, d, G, k, pf)
        sV = {}
        sU = {}
        for y in range(G - q, G):
            V = {}
            U = {}
            for j in range(m):
                V = f_add(V, f_mul(b[j], f_add(w[(j - y) % m], w[(j + y) % m])))
            for j in range(m - y, m):
                U = f_sub(U, f_mul(b[j], w[(j + y - (G % q)) % m]))
            sV = f_add(sV, V)
            sU = f_add(sU, U)
        expect("PIECE V %r" % ((q, d, G, k),), sV, {})
        expect("PIECE U %r" % ((q, d, G, k),), sU, {})
        count += 2
    return count


def block_band_gen_forms():
    """Theorem BAND-GEN as an exact form identity on the stratum."""
    count = 0
    for q in (2, 3, 4):
        for D0 in ((1, 2) if q <= 3 else (1,)):
            d = q * D0
            for T in (5 * D0 + 2, 6 * D0):
                for rho in range(q):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G, q):
                        K = G - k
                        if K < q or G < 2 * k + q - 1:
                            continue
                        g = gcd(q, k)
                        pf = stratum_forms(q, g)
                        m, w, b = normal_form_forms(q, d, G, k, pf)
                        D = [defect_form(m, w, b, s) for s in range(m)]
                        band = f_sum(f_sub(D[s + q], D[s])
                                     for s in range(K - q + 1, G - q))
                        expect("BG %r" % ((q, d, G, k, rho),),
                               f_scale(band, 2), cut_form(pf, rho))
                        # the two windows of the proof
                        w1 = f_sum(D[y] for y in range(G - q, G))
                        w2 = f_sum(D[y] for y in range(K - q + 1, K + 1))
                        expect("BG w1 %r" % ((q, d, G, k, rho),),
                               f_scale(w1, 2), cut_form(pf, rho))
                        mq, wq, bq = normal_form_forms(q, q, G, k, pf)
                        Dq = [defect_form(mq, wq, bq, s) for s in range(mq)]
                        w2q = f_sum(Dq[y] for y in range(K - q + 1, K + 1))
                        expect("BG w2 %r" % ((q, d, G, k, rho),), w2, w2q)
                        expect("BG w2 zero %r" % ((q, d, G, k, rho),), w2q, {})
                        count += 4
    return count


def block_claim_s_band():
    """Corollary CLAIM-S-BAND on a family the packet does not scan."""
    instances = 0
    ezero = 0
    for q in range(2, 5):
        for D0 in range(1, 4):
            d = q * D0
            for T in (5 * D0 + 2, 6 * D0):
                for rho in range(q):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G, q):
                        K = G - k
                        if K < q or G < 2 * k + q - 1:
                            continue
                        instances += 1
                        m = G + d
                        for word in product([0, 1], repeat=q):
                            if not in_locus(word, gcd(q, k)):
                                continue
                            D = [defect_value(q, d, G, k, word, s)
                                 for s in range(0, m)]
                            if any(D[s + q] - D[s] for s in range(1, G - q)):
                                continue
                            ezero += 1
                            expect("CS cut %r" % ((q, d, G, k, word),),
                                   cut(word, G % q), 0)
                            _, _, b = normal_form(q, d, G, k, word)
                            expect("CS b %r" % ((q, d, G, k, word),),
                                   any(b), False)
    return instances, ezero


def block_k_edge():
    """Conjecture K-EDGE, recomputed exactly at d = q (per-q counts too)."""
    count = 0
    per_q = []
    for q in range(2, (8 if DEEP else 7)):
        d = q
        for T in (6, 7):
            for rho in range(q):
                G = q * T + rho
                for k in range(2 * q, G, q):
                    K = G - k
                    if K < 1 or K + q > G:
                        continue
                    for word in product([0, 1], repeat=q):
                        if not in_locus(word, gcd(q, k)):
                            continue
                        count += 1
                        expect("KE D_K %r" % ((q, G, k, word),),
                               defect_value(q, d, G, k, word, K), 0)
                        expect("KE E_K %r" % ((q, G, k, word),),
                               defect_value(q, d, G, k, word, K + q),
                               -cut(word, G % q))
        per_q.append(count - sum(per_q))
    return count, tuple(per_q)


def block_k_edge_forms():
    """Conjecture K-EDGE as an exact form identity on the stratum."""
    count = 0
    for q in range(2, (8 if DEEP else 7)):
        d = q
        for T in (6, 7):
            for rho in range(q):
                G = q * T + rho
                for k in range(2 * q, G, q):
                    K = G - k
                    if K < 1 or K + q > G:
                        continue
                    pf = stratum_forms(q, gcd(q, k))
                    m, w, b = normal_form_forms(q, d, G, k, pf)
                    DK = defect_form(m, w, b, K)
                    expect("KEF D_K %r" % ((q, G, k, rho),), DK, {})
                    expect("KEF E_K %r" % ((q, G, k, rho),),
                           f_sub(defect_form(m, w, b, K + q), DK),
                           f_neg(cut_form(pf, rho)))
                    count += 1
    return count


def block_instances():
    """Sharp band instance, off-stratum K-EDGE witness, support witness."""
    count = 0
    # sharp instance of Sec. 5.2 (outside the band range)
    q, d, G, k, word = 3, 3, 19, 18, (0, 0, 1)
    band = sum(defect_value(q, d, G, k, word, s + q)
               - defect_value(q, d, G, k, word, s)
               for s in range(1, G - q))
    expect("SHARP band", band, 0)
    expect("SHARP cut", cut(word, G % q), 2)
    expect("SHARP range", G < 2 * k + q - 1, True)
    count += 3
    # off-stratum witness of K-EDGE (the stratum hypothesis is needed)
    q, d, G, k, word = 2, 2, 12, 3, (0, 1)
    K = G - k
    expect("OFF D_K", defect_value(q, d, G, k, word, K), 9)
    expect("OFF E_K", defect_value(q, d, G, k, word, K + q)
           - defect_value(q, d, G, k, word, K), 2)
    expect("OFF cut", cut(word, G % q), 0)
    count += 3
    return count


def block_imports():
    """Spot checks of the imports at their audited scope."""
    count = 0
    # Lemma E-ID-BAND (d = q), as a form identity.
    for q in range(2, 5):
        d = q
        for rho in range(q):
            G = q * 7 + rho
            for k in range(1, 2 * q + 1):
                if k >= G:
                    continue
                pf = stratum_forms(q, q)
                m, w, b = normal_form_forms(q, d, G, k, pf)
                P = w[:G]
                z = [P[(x + k) % G] for x in range(G)]
                e = [f_sub(z[x], P[x]) for x in range(G)]
                Delta = [f_sub(pf[(j + rho) % q], pf[j]) for j in range(q)]
                for s in range(0, G - q + 1):
                    lhs = f_sub(defect_form(m, w, b, s + q),
                                defect_form(m, w, b, s))
                    band = f_sub(
                        f_sum(f_mul(e[x], e[x + s + q])
                              for x in range(G - s - q)),
                        f_sum(f_mul(e[x], e[x + s])
                              for x in range(G - s)))
                    bound = f_sub(
                        f_sum(f_mul(Delta[j], e[s + j]) for j in range(q)),
                        f_sum(f_mul(Delta[j], e[G - s - q + j])
                              for j in range(q)))
                    expect("EIDB %r" % ((q, rho, k, s),),
                           lhs, f_add(band, bound))
                    count += 1
    # Theorem D-IND, D_s(m) = D_s(m+q), as a form identity.
    for q in (2, 3):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = q * 8 + rho
                for k in (1, q, 2 * q):
                    if k >= G:
                        continue
                    for s in range(1, G - k + 1, 3):
                        pf = stratum_forms(q, q)
                        m1, w1, b1 = normal_form_forms(q, d, G, k, pf)
                        m2, w2, b2 = normal_form_forms(q, d + q, G, k, pf)
                        expect("DIND %r" % ((q, d, G, k, s),),
                               defect_form(m1, w1, b1, s),
                               defect_form(m2, w2, b2, s))
                        count += 1
    # Theorem D-ZERO, both directions, on small instances.
    for q, d, G, k in [(2, 2, 11, 3), (3, 3, 16, 4), (2, 4, 14, 2)]:
        m = G + d
        g12 = gcd(gcd(q, k), G)
        for word in product([0, 1], repeat=q):
            _, _, b = normal_form(q, d, G, k, word)
            full_zero = all(defect_value(q, d, G, k, word, s) == 0
                            for s in range(1, m + 1))
            expect("DZ b %r" % ((q, d, G, k, word),), any(b), not full_zero)
            expect("DZ locus %r" % ((q, d, G, k, word),),
                   in_locus(word, g12), not any(b))
            count += 2
    return count


def block_range_search():
    """Outside G >= 2k+q-1 but with a well-defined band (K >= q):
    does the band identity ever fail?  (The note's sharp instance has K = 1,
    where the band is not the E-system band.)"""
    instances = 0
    failures = 0
    for q in range(2, 4):
        for D0 in (1, 2):
            d = q * D0
            for T in (5 * D0, 6 * D0):
                for rho in range(q):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G, q):
                        K = G - k
                        if K < q or G >= 2 * k + q - 1:
                            continue
                        instances += 1
                        for word in product([0, 1], repeat=q):
                            if not in_locus(word, gcd(q, k)):
                                continue
                            band = sum(defect_value(q, d, G, k, word, s + q)
                                       - defect_value(q, d, G, k, word, s)
                                       for s in range(K - q + 1, G - q))
                            if 2 * band != cut(word, G % q):
                                failures += 1
    return instances, failures


# ---------------------------------------------------------------------------
# mutations of this verifier's own checks (each must be detected)
# ---------------------------------------------------------------------------

def mut_top_window_shift():
    q, d, G, k = 4, 4, 21, 2
    pf = stratum_forms(q, gcd(q, k))
    m, w, b = normal_form_forms(q, d, G, k, pf)
    window = f_sum(defect_form(m, w, b, y) for y in range(G - q + 1, G + 1))
    expect("MUT TW shift", f_scale(window, 2), cut_form(pf, G % q))


def mut_top_window_cut():
    q, d, G, k = 4, 4, 21, 2
    pf = stratum_forms(q, gcd(q, k))
    m, w, b = normal_form_forms(q, d, G, k, pf)
    window = f_sum(defect_form(m, w, b, y) for y in range(G - q, G))
    expect("MUT TW cut", f_scale(window, 2), cut_form(pf, (G + 1) % q))


def mut_top_window_half():
    q, d, G, k = 4, 4, 21, 2
    pf = stratum_forms(q, gcd(q, k))
    m, w, b = normal_form_forms(q, d, G, k, pf)
    window = f_sum(defect_form(m, w, b, y) for y in range(G - q, G))
    expect("MUT TW half", window, cut_form(pf, G % q))


def mut_band_sign():
    q, d, G, k = 2, 2, 13, 4
    pf = stratum_forms(q, gcd(q, k))
    m, w, b = normal_form_forms(q, d, G, k, pf)
    K = G - k
    D = [defect_form(m, w, b, s) for s in range(m)]
    band = f_sum(f_add(D[s + q], D[s]) for s in range(K - q + 1, G - q))
    expect("MUT band sign", f_scale(band, 2), cut_form(pf, G % q))


def mut_band_outside_range():
    q, d, G, k = 3, 3, 19, 18
    pf = stratum_forms(q, q)
    m, w, b = normal_form_forms(q, d, G, k, pf)
    band = f_sum(f_sub(defect_form(m, w, b, s + q), defect_form(m, w, b, s))
                 for s in range(1, G - q))
    expect("MUT band outside", f_scale(band, 2), cut_form(pf, G % q))


def mut_k_edge_off_stratum():
    q, d, G, k, word = 2, 2, 12, 3, (0, 1)
    K = G - k
    expect("MUT KE off", defect_value(q, d, G, k, word, K + q)
           - defect_value(q, d, G, k, word, K), -cut(word, G % q))


def mut_k_edge_value():
    q, d, G, k, word = 2, 2, 13, 2, (0, 1)
    K = G - k
    expect("MUT KE value", defect_value(q, d, G, k, word, K), 1)


def mut_slip_sign():
    q, d, G, k = 3, 3, 17, 3
    for word in product([0, 1], repeat=q):
        if not in_locus(word, gcd(q, k)):
            continue
        _, _, b = normal_form(q, d, G, k, word)
        e = b[d:]
        Delta = [word[(j + G) % q] - word[j % q] for j in range(d)]
        for x in range(G - k, G):
            expect("MUT slip", e[x], Delta[(x - G) % q])


def mut_dind_off_by():
    q, d, G, k, s = 2, 2, 16, 1, 3
    pf = stratum_forms(q, q)
    m1, w1, b1 = normal_form_forms(q, d, G, k, pf)
    m2, w2, b2 = normal_form_forms(q, d + q, G + 1, k, pf)
    expect("MUT DIND", defect_form(m1, w1, b1, s), defect_form(m2, w2, b2, s))


def mut_eidb_boundary():
    q, rho, k, s = 3, 1, 2, 1
    G = q * 7 + rho
    pf = stratum_forms(q, q)
    m, w, b = normal_form_forms(q, q, G, k, pf)
    P = w[:G]
    z = [P[(x + k) % G] for x in range(G)]
    e = [f_sub(z[x], P[x]) for x in range(G)]
    Delta = [f_sub(pf[(j + rho) % q], pf[j]) for j in range(q)]
    lhs = f_sub(defect_form(m, w, b, s + q), defect_form(m, w, b, s))
    band = f_sub(f_sum(f_mul(e[x], e[x + s + q]) for x in range(G - s - q)),
                 f_sum(f_mul(e[x], e[x + s]) for x in range(G - s)))
    bound = f_add(f_sum(f_mul(Delta[j], e[s + j]) for j in range(q)),
                  f_sum(f_mul(Delta[j], e[G - s - q + j]) for j in range(q)))
    expect("MUT EIDB", lhs, f_add(band, bound))


def mut_dzero_restricted():
    q, d, G, k, word = 5, 5, 6, 3, tuple((13 >> i) & 1 for i in range(5))
    m = G + d
    restricted = all(defect_value(q, d, G, k, word, s) == 0
                     for s in range(1, G))
    _, _, b = normal_form(q, d, G, k, word)
    expect("MUT DZ restricted", restricted and any(b), False)


MUTATIONS = [mut_top_window_shift, mut_top_window_cut, mut_top_window_half,
             mut_band_sign, mut_band_outside_range, mut_k_edge_off_stratum,
             mut_k_edge_value, mut_slip_sign, mut_dind_off_by,
             mut_eidb_boundary, mut_dzero_restricted]


def run_mutations():
    caught = 0
    for mutation in MUTATIONS:
        try:
            mutation()
        except AuditError:
            caught += 1
    expect("MUT caught", caught, len(MUTATIONS))
    return caught


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv):
    global DEEP
    for arg in argv[1:]:
        if arg not in ("--deep", "--mutate", "--counts"):
            raise AuditError("unknown argument %r" % arg)
    DEEP = "--deep" in argv
    mutate = "--mutate" in argv
    counting = "--counts" in argv

    counts = {}
    counts["DEF"] = block_definitional()
    counts["SLIP"] = block_slip()
    counts["PIECES"] = block_top_window_pieces()
    counts["TOPWINDOW"] = block_top_window_forms()
    counts["BANDGEN"] = block_band_gen_forms()
    counts["CLAIMS"], counts["EZERO"] = block_claim_s_band()
    counts["KEDGE"] = block_k_edge()
    counts["KEDGEF"] = block_k_edge_forms()
    counts["INST"] = block_instances()
    counts["RANGE"], range_failures = block_range_search()
    expect("RANGE failures", range_failures, 0)
    counts["IMPORT"] = block_imports()

    pins = DEEP_PINS if DEEP else PINS
    if not counting:
        for name in sorted(counts):
            expect("PIN " + name, counts[name], pins[name])

    if mutate:
        counts["MUT"] = run_mutations()

    for name in sorted(counts):
        print("%-10s %s" % (name, counts[name]))
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
