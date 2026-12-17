#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law-506.md.

Written from the definitions for this audit; it shares no code with the
author's verifier verify_506_x10_o4_law.py.  Every exact law is an
integer/rational polynomial; every logarithm is a rigorous fixed-point
interval (integer arithmetic, atanh series with a geometric tail
bound), so every KL bracket below is a proved interval for the exact
rational laws, not a float estimate.

Blocks:
  [A] my 4-state chain law against brute-force enumeration of all noisy
      chain contents, and my pooled window law against brute force at
      L = 6;
  [B] Lemma L1 (the two-component decomposition) against my pooled
      window law, including e = 3, 5, 6, e = L and marker-coincidence
      cases; the per-start marker identity;
  [C] Lemma I1 (cycle law + mixture) against my pooled window law;
  [D] the all-e diagonal table L*KL at L = 8..32 of the note (Section 3);
  [E] the exact anchor L*KL at L = 256, e = 64 (Section 5);
  [F] the exact anchor L*KL at L = 2048, e = 1 (Section 4), with my own
      4-state cycle DP;
  [G] the zero atom split by orientation, exactly, at L = 32 and
      L = 1024 (the F-A5 numbers);
  [H] the exact mean equality off the diagonal and the diagonal gap;
  [I] the reverse-orientation KL at L = 64, e = 1 (Section 2);
  [J] the float evidence (e = L/4 diagonal to L = 8192; e = 1 at
      L = 4096, 8192), labelled as float only;
  [K] text facts of the note and of its O4 gap-map entry.

The exact computations are bounded by L = 32 (full window DP), L = 256
(m = 4 decomposition window DP) and L = 2048 (e = 1 cycle DP); the
float computations are labelled evidence only.  No randomness.
"""

from fractions import Fraction
import itertools
import pathlib
import sys

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


COMP = {'A': 'T', 'T': 'A', 'C': 'G', 'G': 'C'}
LETTERS = 'ACGT'


def rc(w):
    return [COMP[x] for x in reversed(w)]


def h_word(L, d):
    w = ['A'] * L
    w[0] = 'T'
    w[d % L] = 'C'
    w[(d + 1) % L] = 'G'
    return w


def padd(p, q):
    if len(p) < len(q):
        p, q = q, p
    r = list(p)
    for i, y in enumerate(q):
        r[i] += y
    return r


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                if y:
                    r[i + j] += x * y
    return r


def chain_law(b, e, r):
    """Integer-weight law (units 1/60^m) of the number of adjacent
    (T,C) pairs on the chain b[r], b[r+e], ... (until L).

    Own 4-state DP: the state is the previous noisy letter; a step
    multiplies by the substitution weight of the next letter and shifts
    the count by one exactly on a (T,C) transition.
    """
    pos = list(range(r, len(b), e))
    m = len(pos)
    # states[a][k]: weight with previous noisy letter a and count k
    states = [[0] * m for _ in range(4)]
    for a in range(4):
        states[a][0] = 57 if b[pos[0]] == LETTERS[a] else 1
    for j in range(1, m):
        t = b[pos[j]]
        nxt_states = [[0] * m for _ in range(4)]
        for prev in range(4):
            src = states[prev]
            for nxt in range(4):
                w = 57 if t == LETTERS[nxt] else 1
                shift = 1 if (LETTERS[prev] == 'T' and LETTERS[nxt] == 'C') else 0
                dst = nxt_states[nxt]
                for k in range(m - 1):
                    c = src[k]
                    if c:
                        dst[k + shift] += c * w
        states = nxt_states
    out = [0] * m
    for a in range(4):
        for k in range(m):
            out[k] += states[a][k]
    return out


def window_law(truth, e):
    """Pooled law over the 2L windows (all starts, both orientations) of
    the count C_e, as exact Fractions.  Uses only the audited chain
    decomposition of the model (independent residue chains), each chain
    computed by chain_law and convolved."""
    L = len(truth)
    m = L // e
    acc = [0] * (L + 1)
    for orient in (truth, rc(truth)):
        for t in range(L):
            b = [orient[(t + i) % L] for i in range(L)]
            poly = [1]
            for r in range(e):
                poly = pmul(poly, chain_law(b, e, r))
            for k, w in enumerate(poly):
                acc[k] += w
    den = 2 * L * 60 ** L
    return [Fraction(w, den) for w in acc]


def brute_window_law(truth, e):
    """Direct enumeration of every noisy read word (L <= 6 only)."""
    L = len(truth)
    acc = [0] * (L + 1)
    for orient in (truth, rc(truth)):
        for t in range(L):
            b = [orient[(t + i) % L] for i in range(L)]
            for Y in itertools.product('ACGT', repeat=L):
                w = 1
                for i in range(L):
                    w *= 57 if Y[i] == b[i] else 1
                cnt = sum(1 for i in range(L - e)
                          if Y[i] == 'T' and Y[i + e] == 'C')
                acc[cnt] += w
    den = 2 * L * 60 ** L
    return [Fraction(w, den) for w in acc]


def laws_equal(p, q):
    n = max(len(p), len(q))
    return all((p[k] if k < len(p) else 0) == (q[k] if k < len(q) else 0)
               for k in range(n))


# ------------------------------------------------------------- block [A]
def block_A():
    for L in (4, 6):
        for e in range(1, L + 1):
            m = L // e
            if m * e != L:
                continue
            for d in (1, min(2, L // 2)):
                S = h_word(L, d)
                for orient in (S, rc(S)):
                    for r in range(e):
                        pos = [r + j * e for j in range(m)]
                        got = chain_law(orient, e, r)
                        want = [0] * m
                        for letters in itertools.product('ACGT', repeat=m):
                            w = 1
                            for j, a in enumerate(letters):
                                w *= 57 if orient[pos[j]] == a else 1
                            cnt = sum(1 for j in range(m - 1)
                                      if letters[j] == 'T'
                                      and letters[j + 1] == 'C')
                            want[cnt] += w
                        check(got == want,
                              'A chain L=%d e=%d r=%d m=%d' % (L, e, r, m))
    for L in (6,):
        for e in (1, 2, 3):
            for d in (1, min(2, L // 2)):
                check(laws_equal(window_law(h_word(L, d), e),
                                 brute_window_law(h_word(L, d), e)),
                      'A window L=%d e=%d d=%d' % (L, e, d))


# ------------------------------------------------------------- block [B]
def marker_avg(L, e, d, reverse):
    """Start average of the marker product, filled to three chains.
    Own implementation from the note's definition."""
    m = L // e
    S = h_word(L, d)
    if reverse:
        base = rc(S)
        fill = [Fraction(w, 60 ** m) for w in chain_law(['T'] * m, 1, 0)]
        marks = 'ACG'
    else:
        base = S
        fill = [Fraction(w, 60 ** m) for w in chain_law(['A'] * m, 1, 0)]
        marks = 'TCG'
    acc = None
    for t in range(L):
        b = [base[(t + i) % L] for i in range(L)]
        hit = sorted({p % e for p in range(L) if b[p] in marks})
        prod = [Fraction(1)]
        for r in hit:
            prod = pmul(prod, [Fraction(w, 60 ** m)
                               for w in chain_law(b, e, r)])
        for _ in range(3 - len(hit)):
            prod = pmul(prod, fill)
        if acc is None:
            acc = [Fraction(0)] * len(prod)
        for k, w in enumerate(prod):
            acc[k] += w / L
    return acc


def bulk(m, letter, n):
    g = [Fraction(w, 60 ** m) for w in chain_law([letter] * m, 1, 0)]
    out = [Fraction(1)]
    for _ in range(n):
        out = pmul(out, g)
    return out


def l1_rhs(L, e, d):
    m = L // e
    u = marker_avg(L, e, d, False)
    v = marker_avg(L, e, d, True)
    f = pmul(u, bulk(m, 'A', e - 3))
    r = pmul(v, bulk(m, 'T', e - 3))
    n = max(len(f), len(r))
    f += [Fraction(0)] * (n - len(f))
    r += [Fraction(0)] * (n - len(r))
    return [(a + b) / 2 for a, b in zip(f, r)]


def block_B():
    cases = []
    for L in (6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 32, 48, 64):
        for e in (3, 4, 5, 6, 8):
            if L % e == 0 and e >= 3 and L // e >= 1:
                ds = {1, min(2, L // 2), e % L, (L // 4 + 1) % L}
                ds = {max(1, min(d, L // 2)) for d in ds}
                for d in sorted(ds):
                    cases.append((L, e, d))
    # e = L (m = 1), a boundary of the lemma's hypothesis
    cases += [(8, 8, 1), (8, 8, 4)]
    # marker-coincidence cases: e | d or e | (d+1), forward and reverse
    cases += [(12, 3, 2), (12, 3, 3), (12, 3, 5), (12, 6, 5), (24, 6, 5),
              (24, 6, 6), (24, 6, 11)]
    seen = set()
    for (L, e, d) in cases:
        if (L, e, d) in seen:
            continue
        seen.add((L, e, d))
        if e < 3 or L % e or e > L:
            continue
        check(laws_equal(window_law(h_word(L, d), e), l1_rhs(L, e, d)),
              'B Lemma L1 L=%d e=%d d=%d' % (L, e, d))
    # per-start marker identity (forward): window law at t equals
    # marker product x bulk^(e-k) with k the number of marker chains
    for (L, e, d) in ((12, 3, 2), (16, 4, 5), (24, 6, 6)):
        m = L // e
        S = h_word(L, d)
        gA = [Fraction(w, 60 ** m) for w in chain_law(['A'] * m, 1, 0)]
        for t in (0, 1, L // 3):
            b = [S[(t + i) % L] for i in range(L)]
            hit = sorted({p % e for p in range(L) if b[p] in 'TCG'})
            prod = [Fraction(1)]
            for r in hit:
                prod = pmul(prod, [Fraction(w, 60 ** m)
                                   for w in chain_law(b, e, r)])
            prod = pmul(prod, bulk(m, 'A', e - len(hit)))
            # direct full product over all e chains of this window
            poly = [1]
            for r in range(e):
                poly = pmul(poly, [Fraction(w, 60 ** m)
                                   for w in chain_law(b, e, r)])
            check(laws_equal(prod, poly),
                  'B per-start L=%d e=%d d=%d t=%d' % (L, e, d, t))


# --------------------------------------------------- rigorous logarithms
_LN2 = {}


def _atanh_fixed(Z, S):
    """Fixed-point atanh(Z/S), Z/S in [0,1/3).  Returns (V, terms) with
    |V/S - atanh(Z/S)| <= 4*terms/S + 1/S (geometric tail included)."""
    q = (Z * Z) // S
    total = 0
    term = Z
    j = 0
    while term:
        total += term // (2 * j + 1)
        term = (term * q) // S
        j += 1
    return total, j


def ln2_fixed(prec):
    if prec not in _LN2:
        S = 10 ** prec
        Z = S // 3
        V, j = _atanh_fixed(Z, S)
        _LN2[prec] = (2 * V, 8 * j + 8)     # (value, error in units of 1/S)
    return _LN2[prec]


def ln_fixed(n, prec):
    """Rigorous fixed point of ln n: returns (A, err) with
    |A/10^prec - ln n| <= err/10^prec."""
    E = n.bit_length() - 1
    num = n - (1 << E)
    den = n + (1 << E)
    S = 10 ** prec
    Z = (num * S) // den
    V, j = _atanh_fixed(Z, S)
    l2, e2 = ln2_fixed(prec)
    return 2 * V + E * l2, (8 * j + 8) + E * e2 + 8


def kl_box(p, q, prec):
    """Rigorous bracket (lo, hi) of KL(p||q) as Fractions.  All masses
    positive on supp p."""
    import math
    Den = 1
    for x in list(p) + list(q):
        if x:
            Den = math.lcm(Den, x.denominator)
    N = [int(x * Den) for x in p]
    M = [int(x * Den) for x in q]
    check(sum(N) == Den and sum(M) == Den, 'KL laws normalised')
    check(all((n == 0) or (m > 0) for n, m in zip(N, M)),
          'KL absolute continuity')
    S = 10 ** prec
    total = 0
    maxerr = 0
    for n, m in zip(N, M):
        if n:
            A, ea = ln_fixed(n, prec)
            B, eb = ln_fixed(m, prec)
            maxerr = max(maxerr, ea, eb)
            total += n * (A - B)
    err = 2 * maxerr * Den
    return (Fraction(total - err, Den * S), Fraction(total + err, Den * S))


# ------------------------------------------------------- e = 1 cycle DP
def psub(p, q):
    n = max(len(p), len(q))
    r = [0] * n
    for i, x in enumerate(p):
        r[i] += x
    for i, x in enumerate(q):
        r[i] -= x
    return r


def cycle_law_e1(b):
    """Exact integer cycle law (sums to 60^L) of the number of adjacent
    (T,C) pairs around the circle, for the truth b.

    Own rank-2 transfer-matrix computation: with M_i[a][c] =
    K(a|b_i) x^[a=T][c=C] = D_i (J + (x-1) e_T e_C^T) and
    J + (x-1) e_T e_C^T = U V^T, U = [1, (x-1)e_T], V = [1, e_C],
    the trace of the product is computed through the 2x2 matrices
    G_i = V^T D_i U = [[60, (x-1) w_T], [w_C, 0]].
    """
    L = len(b)
    w0 = [57 if b[0] == a else 1 for a in LETTERS]
    # G = G_1 ... G_{L-1}, row-major 2x2 polynomials
    G = [[1], [0], [0], [1]]
    for i in range(1, L):
        wT = 57 if b[i] == 'T' else 1
        wC = 57 if b[i] == 'C' else 1
        g00, g01, g10, g11 = G
        n00 = padd([60 * x for x in g00], [wC * x for x in g01])
        n01 = psub([0] + [wT * x for x in g00], [wT * x for x in g00])
        n10 = padd([60 * x for x in g10], [wC * x for x in g11])
        n11 = psub([0] + [wT * x for x in g10], [wT * x for x in g10])
        G = [n00, n01, n10, n11]
    g00, g01, g10, g11 = G
    # H = D_0 U G (4x2); trace = sum_a H[a][0] + [a == C] H[a][1]
    total = [0]
    for a in range(4):
        wa = w0[a]
        u1 = [wa]
        u2 = [-wa, wa] if LETTERS[a] == 'T' else [0]
        h0 = padd(pmul(u1, g00), pmul(u2, g10))
        h1 = padd(pmul(u1, g01), pmul(u2, g11))
        total = padd(total, h0)
        if LETTERS[a] == 'C':
            total = padd(total, h1)
    return total


def e1_pooled_law(L, d):
    """Pooled start- and orientation-averaged one-read law at e = 1 from
    the cycle law and the mixture identity
    P_lin(k) = P_cyc(k)(L-k)/L + P_cyc(k+1)(k+1)/L (derived in block C)."""
    S = h_word(L, d)
    c1 = cycle_law_e1(S)
    c2 = cycle_law_e1(rc(S))
    n = max(len(c1), len(c2))
    c1 += [0] * (n - len(c1))
    c2 += [0] * (n - len(c2))
    den = 2 * L * 60 ** L
    out = []
    for k in range(n):
        num = (c1[k] + c2[k]) * (L - k)
        if k + 1 < n:
            num += (c1[k + 1] + c2[k + 1]) * (k + 1)
        out.append(Fraction(num, den))
    return out


def block_C():
    # cycle DP against brute force on small circles
    for L in (4, 5, 6, 7):
        for d in (1, L // 2):
            S = h_word(L, d)
            for truth in (S, rc(S)):
                got = cycle_law_e1(truth)
                want = [0] * L
                for Y in itertools.product('ACGT', repeat=L):
                    w = 1
                    for i in range(L):
                        w *= 57 if Y[i] == truth[i] else 1
                    cnt = sum(1 for i in range(L)
                              if Y[i] == 'T' and Y[(i + 1) % L] == 'C')
                    want[cnt] += w
                check(laws_equal(got, want), 'C cycle brute L=%d d=%d' % (L, d))
    # Lemma I1 against the pooled window law
    for L in (8, 12, 16, 32):
        for d in (1, L // 4 + 1, L // 2):
            check(laws_equal(window_law(h_word(L, d), 1), e1_pooled_law(L, d)),
                  'C Lemma I1 L=%d d=%d' % (L, d))


TABLE = {
    8: {1: '2.81625', 2: '1.87201'},
    12: {1: '5.09771', 2: '3.68020', 3: '2.76200'},
    16: {1: '7.58768', 2: '5.84481', 3: '4.63644', 4: '3.73886'},
    24: {1: '12.99264', 2: '10.76193', 3: '9.08030', 4: '7.75362',
         5: '6.67428', 6: '5.77598'},
    32: {1: '18.82923', 2: '16.24924', 3: '14.19853', 4: '12.51432',
         5: '11.09914', 6: '9.88942', 7: '8.84129', 8: '7.92312'},
}


def block_D():
    from decimal import Decimal
    for L, row in TABLE.items():
        d0 = L // 4 + 1
        p_truth = h_word(L, d0)
        for e, text in row.items():
            check(1 <= e <= L // 4, 'D table e range L=%d e=%d' % (L, e))
            check(1 <= d0 <= L // 2, 'D table D-prime range L=%d' % L)
            p = window_law(p_truth, e)
            q = window_law(h_word(L, e), e)
            lo, hi = kl_box(p, q, 80)
            half = Fraction(Decimal(text) - Decimal('5e-6'))
            half_hi = Fraction(Decimal(text) + Decimal('5e-6'))
            check(lo * L >= half and hi * L <= half_hi,
                  'D L=%d e=%d interval [%s, %s] does not round to %s'
                  % (L, e, float(lo * L), float(hi * L), text))


def block_E():
    from decimal import Decimal
    L, e = 256, 64
    p = window_law(h_word(L, L // 4 + 1), e)
    q = window_law(h_word(L, e), e)
    lo, hi = kl_box(p, q, 80)
    mid = (lo + hi) / 2 * L
    dmid = Decimal(mid.numerator) / Decimal(mid.denominator)
    check(abs(dmid - Decimal('95.0622683')) < Decimal('1e-6'),
          'E L=256 e=64 value %s' % dmid)
    check(lo * L >= Fraction(Decimal('95.062268') - Decimal('5e-7')) and
          hi * L <= Fraction(Decimal('95.062268') + Decimal('5e-7')),
          'E L=256 e=64 rounds to the note value')


def block_F():
    from decimal import Decimal
    L = 2048
    p = e1_pooled_law(L, L // 4 + 1)
    q = e1_pooled_law(L, 1)
    lo, hi = kl_box(p, q, 160)
    mid = (lo + hi) / 2 * L
    dmid = Decimal(mid.numerator) / Decimal(mid.denominator)
    check(abs(dmid - Decimal('974.886250494')) < Decimal('1e-9'),
          'F L=2048 e=1 value %s' % dmid)
    width = (hi - lo) * L
    check(width < Fraction(1, 10 ** 100),
          'F L=2048 e=1 interval width %s' % float(width))


def block_F2():
    from decimal import Decimal
    L = 4096
    p = e1_pooled_law(L, L // 4 + 1)
    q = e1_pooled_law(L, 1)
    lo, hi = kl_box(p, q, 120)
    mid = (lo + hi) / 2 * L
    dmid = Decimal(mid.numerator) / Decimal(mid.denominator)
    check(abs(dmid - Decimal('1109.8428627876212')) < Decimal('1e-9'),
          'F2 L=4096 e=1 value %s' % dmid)
    check(dmid > Decimal('974.886250494'),
          'F2 exact rise from L=2048 to L=4096')


def _orientation_laws(L, d):
    """(forward, reverse) start-averaged linear laws at e = 1."""
    out = []
    for truth in (h_word(L, d), rc(h_word(L, d))):
        c = cycle_law_e1(truth)
        n = len(c)
        law = []
        for k in range(n):
            num = c[k] * (L - k)
            if k + 1 < n:
                num += c[k + 1] * (k + 1)
            law.append(Fraction(num, L * 60 ** L))
        out.append(law)
    return out


def block_G():
    from decimal import Decimal
    # L = 32 exact: forward dominates the zero atom at e = 1
    L, e = 32, 1
    for d in (L // 4 + 1, 1):
        fw, rv = _orientation_laws(L, d)
        check(fw[0] > rv[0], 'G forward dominates L=32 d=%d' % d)
    # L = 1024: the F-A5 numbers, exactly
    L = 1024
    d = L // 4 + 1
    fw, rv = _orientation_laws(L, d)
    pooled = [(a + b) / 2 for a, b in zip(fw, rv)]
    check(abs(float(fw[0]) - 0.729) < 5e-4, 'G fw zero %s' % float(fw[0]))
    check(float(rv[0]) < 1e-8, 'G rv zero %s' % float(rv[0]))
    check(abs(float(pooled[0]) - 0.365) < 5e-4, 'G pooled zero %s'
          % float(pooled[0]))


def block_H():
    L, e = 16, 2
    d0 = L // 4 + 1
    m1 = sum(Fraction(k) * w for k, w in enumerate(window_law(h_word(L, d0), e)))
    m2 = sum(Fraction(k) * w for k, w in enumerate(window_law(h_word(L, 3), e)))
    check(m1 == m2, 'H mean equality L=16 e=2')
    for (L, e) in ((16, 2), (32, 4)):
        d0 = L // 4 + 1
        me = sum(Fraction(k) * w for k, w in enumerate(window_law(h_word(L, e), e)))
        md = sum(Fraction(k) * w for k, w in enumerate(window_law(h_word(L, d0), e)))
        check(me - md == Fraction(98 * (L - e), 225 * L),
              'H diagonal gap L=%d e=%d' % (L, e))


def block_I():
    from decimal import Decimal
    L = 64
    d0 = L // 4 + 1
    fp, rp = _orientation_laws(L, d0)
    fq, rq = _orientation_laws(L, 1)
    lo, hi = kl_box(rp, rq, 80)
    mid = (lo + hi) / 2 * L
    dmid = Decimal(mid.numerator) / Decimal(mid.denominator)
    check(abs(dmid - Decimal('4.4e-6')) < Decimal('1e-7'),
          'I reverse L*KL at L=64 e=1: %s' % dmid)


# -------------------------------------------------------- float evidence
def float_chain(b, e, r, m):
    import numpy as np
    return np.array(chain_law(b, e, r), dtype=float) / 60.0 ** m


def float_marker_avg(L, e, d, reverse):
    import numpy as np
    m = L // e
    S = h_word(L, d)
    base = rc(S) if reverse else S
    marks = 'ACG' if reverse else 'TCG'
    fill_truth = ['T'] * m if reverse else ['A'] * m
    fill = float_chain(fill_truth, 1, 0, m)
    acc = None
    for t in range(L):
        b = [base[(t + i) % L] for i in range(L)]
        hit = sorted({p % e for p in range(L) if b[p] in marks})
        prod = np.array([1.0])
        for r in hit:
            prod = np.convolve(prod, float_chain(b, e, r, m))
        for _ in range(3 - len(hit)):
            prod = np.convolve(prod, fill)
        if acc is None:
            acc = np.zeros(len(prod))
        acc[:len(prod)] += prod / L
    return acc


def float_bulk(m, letter, n):
    import numpy as np
    g = float_chain([letter] * m, 1, 0, m)
    out = np.array([1.0])
    for _ in range(n):
        out = np.convolve(out, g)
    return out


def float_l1_law(L, e, d):
    import numpy as np
    m = L // e
    u = float_marker_avg(L, e, d, False)
    v = float_marker_avg(L, e, d, True)
    f = np.convolve(u, float_bulk(m, 'A', e - 3))
    r = np.convolve(v, float_bulk(m, 'T', e - 3))
    n = max(len(f), len(r))
    f = np.pad(f, (0, n - len(f)))
    r = np.pad(r, (0, n - len(r)))
    return (f + r) / 2


def float_kl(p, q):
    import numpy as np
    p = np.asarray(p, dtype=float)
    q = np.asarray(q, dtype=float)
    mask = p > 0
    return float(np.sum(p[mask] * np.log(p[mask] / q[mask])))


def float_cycle_e1(b):
    """Float version of the rank-2 cycle DP, with normalised weights
    (57/60 and 1/60), so the result is the cycle law itself."""
    import numpy as np
    L = len(b)
    w0 = np.array([57.0 / 60 if b[0] == a else 1.0 / 60 for a in LETTERS])
    g00 = np.zeros(L + 2)
    g01 = np.zeros(L + 2)
    g10 = np.zeros(L + 2)
    g11 = np.zeros(L + 2)
    g00[0] = 1.0
    g11[0] = 1.0
    for i in range(1, L):
        wT = 57.0 / 60 if b[i] == 'T' else 1.0 / 60
        wC = 57.0 / 60 if b[i] == 'C' else 1.0 / 60
        n00 = g00 + wC * g01
        n01 = wT * (np.concatenate(([0.0], g00[:-1])) - g00)
        n10 = g10 + wC * g11
        n11 = wT * (np.concatenate(([0.0], g10[:-1])) - g10)
        g00, g01, g10, g11 = n00, n01, n10, n11
    total = np.zeros(L + 2)
    for a in range(4):
        wa = w0[a]
        u2 = np.array([-wa, wa]) if LETTERS[a] == 'T' else np.array([0.0])
        h0 = wa * g00
        conv = np.convolve(u2, g10)
        nn = min(len(h0), len(conv))
        h0[:nn] += conv[:nn]
        h1 = wa * g01
        conv = np.convolve(u2, g11)
        nn = min(len(h1), len(conv))
        h1[:nn] += conv[:nn]
        total += h0
        if LETTERS[a] == 'C':
            total += h1
    return total


def float_e1_pooled(L, d):
    import numpy as np
    tot = None
    for truth in (h_word(L, d), rc(h_word(L, d))):
        c = float_cycle_e1(truth)
        if tot is None:
            tot = np.zeros(len(c))
        tot[:len(c)] += c / 2
    k = np.arange(len(tot))
    out = tot * (L - k) / L
    out[:-1] += tot[1:] * (k[1:]) / L
    return out


def block_J():
    # exact vs float at the validated points
    for L in (64, 128, 256):
        e = L // 4
        ex = l1_rhs(L, e, L // 4 + 1)
        fl = float_l1_law(L, e, L // 4 + 1)
        n = max(len(ex), len(fl))
        dev = max(abs(float(ex[k] if k < len(ex) else 0) -
                      float(fl[k] if k < len(fl) else 0)) for k in range(n))
        check(dev < 1e-12, 'J float vs exact L=%d dev=%.2e' % (L, dev))
    # e = L/4 diagonal float table
    want = {256: 95.06, 512: 187.80, 1024: 313.24, 2048: 447.18,
            4096: 541.85, 8192: 564.86}
    last = 0.0
    for L, target in want.items():
        e = L // 4
        val = L * float_kl(float_l1_law(L, e, L // 4 + 1),
                          float_l1_law(L, e, e))
        check(abs(val - target) < 0.02, 'J e=L/4 L=%d val %.2f vs %s'
              % (L, val, target))
        check(val > last, 'J e=L/4 rising at L=%d' % L)
        last = val
    # e = 1 float at 4096 and 8192
    for L, target in ((4096, 1109.8), (8192, 996.0)):
        val = L * float_kl(float_e1_pooled(L, L // 4 + 1),
                          float_e1_pooled(L, 1))
        check(abs(val - target) < 0.2, 'J e=1 L=%d val %.1f vs %s'
              % (L, val, target))


def block_K():
    here = pathlib.Path(__file__).resolve().parent
    note = (here / 'x10-o4-law-506.md').read_text(encoding='utf-8')
    gmap = (here / 'm2-gap-map-506.md').read_text(encoding='utf-8')
    check('O4 stays **OPEN**' in note, 'K note O4 open')
    check('(Info-Upper) is neither proved nor' in note, 'K note status')
    check('**conjecture**' in note, 'K note conjecture label')
    check('computed float' in note, 'K note float label')
    check('x10-o4-law-506.md' in gmap, 'K gap-map pointer')


def main():
    if '--quick' not in sys.argv:
        block_A()
        block_B()
        block_C()
        block_D()
        block_E()
        block_F()
        block_F2()
        block_G()
        block_H()
        block_I()
        block_J()
        block_K()
    import resource
    print('OK: %d exact checks passed (peak RSS %.0f MB)'
          % (CHECKS, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024))


if __name__ == '__main__':
    main()
