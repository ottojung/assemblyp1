#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law-506.md.

Checks, with exact integer/rational laws (standard library and
`fractions.Fraction` only; logarithms as `Decimal` intervals with an
explicit margin at 60 digits):

  [A] the residue-chain count law against brute-force enumeration of all
      noisy windows at L = 4, 6;
  [B] the pooled window law against brute-force enumeration at L = 8,
      e = 2, for d = 2 and d = D' = 3;
  [C] Lemma L1 (the exact two-component decomposition) against the
      pooled window law at (L,e) = (16,4), (32,4), (32,8), (48,4),
      (64,8), (64,16), (256,64);
  [D] Lemma I1 (cycle DP + mixture) against the pooled window law at
      L = 8, 16, 32, e = 1;
  [E] the all-e diagonal table L*KL at L = 8..32 (Section 3 of the note);
  [F] the exact diagonal L*KL at L = 256, e = 64 (95.062268);
  [G] the exact anchor L*KL at L = 2048, e = 1 (974.886250494; about
      two minutes);
  [H] the zero-atom split by orientation at L = 32, e = 1;
  [I] exact off-diagonal mean equality at L = 16, e = 2;
  [J] text facts of the note and of the O4 gap-map entry.

No randomness.  Peak memory is a few tens of megabytes (at L = 2048 the
cycle DP keeps a handful of integer polynomials of length 2049).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import sys

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


COMP = {'A': 'T', 'T': 'A', 'C': 'G', 'G': 'C'}


# ------------------------------------------------------------ exact laws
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


def chain_int(b, e, r, m):
    """Integer-weight law (units 1/60 per letter) of the chain r
    (positions r, r+e, ..., r+(m-1)e) of the window b.  Sums to 60^m."""
    pos = [r + j * e for j in range(m)]
    pT = 57 if b[pos[0]] == 'T' else 1
    st0 = [60 - pT]
    st1 = [pT]
    for j in range(1, m):
        p = pos[j]
        wT = 57 if b[p] == 'T' else 1
        wC = 57 if b[p] == 'C' else 1
        w0 = 60 - wT - wC
        n1 = padd([wT * x for x in st0], [wT * x for x in st1])
        n0 = padd([(w0 + wC) * x for x in st0], [w0 * x for x in st1])
        n0 = padd(n0, [0] + [wC * x for x in st1])
        st0, st1 = n0, n1
    return padd(st0, st1)


def h_word(L, d):
    w = ['A'] * L
    w[0] = 'T'
    w[d % L] = 'C'
    w[(d + 1) % L] = 'G'
    return w


def window_int(truth, e):
    """Unnormalised pooled law over all 2L windows/orientations; sums to
    2L*60^L.  Returns a list of integers."""
    L = len(truth)
    acc = [0] * (L + 1)
    for orient in (truth, [COMP[x] for x in reversed(truth)]):
        for t in range(L):
            b = [orient[(t + i) % L] for i in range(L)]
            comp = [1]
            for r in range(e):
                verts = list(range(r, L, e))
                comp = pmul(comp, chain_int(b, e, r, len(verts)))
            for k, w in enumerate(comp):
                acc[k] += w
    return acc


def laws_equal(p, q):
    n = max(len(p), len(q))
    return all((p[k] if k < len(p) else 0) == (q[k] if k < len(q) else 0)
               for k in range(n))


def window_law(truth, e):
    W = window_int(truth, e)
    den = 2 * len(truth) * 60 ** len(truth)
    return [Fraction(w, den) for w in W]


# ------------------------------------------------------------ logarithms
getcontext().prec = 60
MARGIN = Decimal(10) ** -50


def log_iv(x):
    """Interval for ln x, x a positive Fraction; correctly rounded ln."""
    v = Decimal(x.numerator).ln() - Decimal(x.denominator).ln()
    return v - MARGIN, v + MARGIN


def kl_iv(p, q):
    lo = Decimal(0)
    hi = Decimal(0)
    for a, c in zip(p, q):
        if a:
            da = Decimal(a.numerator) / Decimal(a.denominator)
            l1 = log_iv(a)
            l2 = log_iv(c)
            lo += da * (l1[0] - l2[1])
            hi += da * (l1[1] - l2[0])
    return lo, hi


# --------------------------------------------------- marker decomposition
def marker_avg(e, m, d, reverse):
    """Average over starts of the marker product, filled to 3 chains,
    normalised to sum 1.  Exact Fractions."""
    L = m * e
    S = h_word(L, d)
    if reverse:
        b0 = [COMP[S[(-i - 1) % L]] for i in range(L)]
        g = [Fraction(w, 60 ** m) for w in chain_int(['T'] * m, 1, 0, m)]
    else:
        b0 = S
        g = [Fraction(w, 60 ** m) for w in chain_int(['A'] * m, 1, 0, m)]
    acc = None
    for t in range(L):
        b = [b0[(t + i) % L] for i in range(L)]
        letters = 'ACG' if reverse else 'TCG'
        chains = sorted({p % e for p in range(L) if b[p] in letters})
        prod = [Fraction(1)]
        for r in chains:
            prod = pmul(prod, [Fraction(w, 60 ** m)
                               for w in chain_int(b, e, r, m)])
        for _ in range(3 - len(chains)):
            prod = pmul(prod, g)
        if acc is None:
            acc = [Fraction(0)] * len(prod)
        for k, w in enumerate(prod):
            acc[k] += w / L
    return acc


def bulk(m, letter, n):
    g = [Fraction(w, 60 ** m) for w in chain_int([letter] * m, 1, 0, m)]
    out = [Fraction(1)]
    for _ in range(n):
        out = pmul(out, g)
    return out


def decomposed_law(L, e, d):
    """Lemma L1 right-hand side, exact Fractions."""
    m = L // e
    u = marker_avg(e, m, d, False)
    v = marker_avg(e, m, d, True)
    fF = pmul(u, bulk(m, 'A', e - 3))
    fR = pmul(v, bulk(m, 'T', e - 3))
    n = max(len(fF), len(fR))
    fF += [Fraction(0)] * (n - len(fF))
    fR += [Fraction(0)] * (n - len(fR))
    return [(a + b) / 2 for a, b in zip(fF, fR)]


# ------------------------------------------------------------- cycle DP
def cycle_int(b):
    """Exact integer law of the e = 1 cycle count; sums to 60^L."""
    L = len(b)
    total = [0]
    for a in 'ACGT':
        wa = 57 if b[0] == a else 1
        if a == 'T':
            s0, s1 = [0], [wa]
        else:
            s0, s1 = [wa], [0]
        for i in range(1, L):
            wT = 57 if b[i] == 'T' else 1
            wC = 57 if b[i] == 'C' else 1
            w0 = 60 - wT - wC
            n1 = [wT * x for x in padd(s0, s1)]
            n0 = padd([(w0 + wC) * x for x in s0], [w0 * x for x in s1])
            n0 = padd(n0, [0] + [wC * x for x in s1])
            s0, s1 = n0, n1
        if a == 'C':
            total = padd(total, [0] + s1)
            total = padd(total, s0)
        else:
            total = padd(total, padd(s0, s1))
    return total


def e1_law(L, d):
    """Pooled start-averaged law at e = 1 via the cycle DP and Lemma I1."""
    S = h_word(L, d)
    c1 = cycle_int(S)
    c2 = cycle_int([COMP[x] for x in reversed(S)])
    n = max(len(c1), len(c2))
    c1 += [0] * (n - len(c1))
    c2 += [0] * (n - len(c2))
    den = 2 * 60 ** L
    cyc = [Fraction(a + b, den) for a, b in zip(c1, c2)]
    out = []
    for k in range(len(cyc)):
        val = cyc[k] * Fraction(L - k, L)
        if k + 1 < len(cyc):
            val += cyc[k + 1] * Fraction(k + 1, L)
        out.append(val)
    return out


# ----------------------------------------------------------------- blocks
def block_A():
    for L in (4, 6):
        for e in range(1, L // 2 + 1):
            for d in (1, min(2, L // 2)):
                S = h_word(L, d)
                for rev in (False, True):
                    b = ([COMP[S[(-i - 1) % L]] for i in range(L)] if rev
                         else S)
                    brute = {}
                    for Y in itertools.product('ACGT', repeat=L):
                        w = 1
                        for i in range(L):
                            w *= 57 if Y[i] == b[i] else 1
                        cnt = sum(1 for i in range(L - e)
                                  if Y[i] == 'T' and Y[i + e] == 'C')
                        brute[cnt] = brute.get(cnt, 0) + w
                    dp = [1]
                    for r in range(e):
                        verts = list(range(r, L, e))
                        dp = pmul(dp, chain_int(b, e, r, len(verts)))
                    expect = [brute.get(k, 0) for k in range(len(dp))]
                    check(dp == expect, 'A chain law L=%d e=%d d=%d rev=%s'
                          % (L, e, d, rev))


def block_B():
    L, e = 8, 2
    for d in (2, 3):
        S = h_word(L, d)
        brute = [0] * (L + 1)
        for orient in (S, [COMP[x] for x in reversed(S)]):
            for t in range(L):
                b = [orient[(t + i) % L] for i in range(L)]
                for Y in itertools.product('ACGT', repeat=L):
                    w = 1
                    for i in range(L):
                        w *= 57 if Y[i] == b[i] else 1
                    cnt = sum(1 for i in range(L - e)
                              if Y[i] == 'T' and Y[i + e] == 'C')
                    brute[cnt] += w
        den = 2 * L * 60 ** L
        brute = [Fraction(w, den) for w in brute]
        check(laws_equal(window_law(S, e), brute), 'B window law L=%d e=%d d=%d'
              % (L, e, d))


def block_C():
    for (L, e) in ((16, 4), (32, 4), (32, 8), (48, 4), (64, 8), (64, 16),
                   (256, 64)):
        d0 = L // 4 + 1
        for d in (d0, e):
            check(laws_equal(window_law(h_word(L, d), e), decomposed_law(L, e, d)),
                  'C Lemma L1 L=%d e=%d d=%d' % (L, e, d))


def block_D():
    for L in (8, 16, 32):
        d0 = L // 4 + 1
        for d in (1, d0):
            check(laws_equal(window_law(h_word(L, d), 1), e1_law(L, d)),
                  'D Lemma I1 L=%d d=%d' % (L, d))


TABLE = {
    8: {1: '2.81625', 2: '1.87201'},
    12: {1: '5.09771', 2: '3.68020', 3: '2.76200'},
    16: {1: '7.58768', 2: '5.84481', 3: '4.63644', 4: '3.73886'},
    24: {1: '12.99264', 2: '10.76193', 3: '9.08030', 4: '7.75362',
         5: '6.67428', 6: '5.77598'},
    32: {1: '18.82923', 2: '16.24924', 3: '14.19853', 4: '12.51432',
         5: '11.09914', 6: '9.88942', 7: '8.84129', 8: '7.92312'},
}


def block_E():
    for L, row in TABLE.items():
        for e, text in row.items():
            p = window_law(h_word(L, L // 4 + 1), e)
            q = window_law(h_word(L, e), e)
            lo, hi = kl_iv(p, q)
            value = (lo + hi) / 2 * L
            check('%.5f' % value == text,
                  'E L=%d e=%d interval [%s,%s] misses %s'
                  % (L, e, lo * L, hi * L, text))


def block_F():
    L, e = 256, 64
    p = decomposed_law(L, e, L // 4 + 1)
    q = decomposed_law(L, e, e)
    lo, hi = kl_iv(p, q)
    value = (lo + hi) / 2 * L
    check(abs(value - Decimal('95.0622683')) < Decimal('1e-6') and
          abs((hi - lo) * L) < Decimal('1e-30'), 'F L=256 e=64')


def block_G():
    L = 2048
    p = e1_law(L, L // 4 + 1)
    q = e1_law(L, 1)
    lo, hi = kl_iv(p, q)
    value = (lo + hi) / 2 * L
    check(abs(value - Decimal('974.8862505')) < Decimal('1e-6') and
          abs((hi - lo) * L) < Decimal('1e-40'), 'G L=2048 e=1')


def block_H():
    L, e = 32, 1
    S = h_word(L, L // 4 + 1)
    for d in (L // 4 + 1, 1):
        S = h_word(L, d)
        fw = 1
        rv = 1
        bf = S
        br = [COMP[x] for x in reversed(S)]
        for b, acc in ((bf, 'f'), (br, 'r')):
            z = [Fraction(1)]
            for r in range(e):
                verts = list(range(r, L, e))
                z = pmul(z, [Fraction(w, 60 ** len(verts))
                             for w in chain_int(b, e, r, len(verts))])
            val = z[0]
            if acc == 'f':
                fw = val
            else:
                rv = val
        pooled = (fw + rv) / 2
        check(pooled > 0 and fw > rv, 'H zero atom split d=%d' % d)


def block_I():
    L, e = 16, 2
    d0 = L // 4 + 1
    means = []
    for d in (d0, 3):
        law = window_law(h_word(L, d), e)
        means.append(sum(Fraction(k) * w for k, w in enumerate(law)))
    check(means[0] == means[1], 'I mean equality L=16 e=2 d=3')


def block_J():
    import pathlib
    here = pathlib.Path(__file__).resolve().parent
    note = (here / 'x10-o4-law-506.md').read_text(encoding='utf-8')
    gmap = (here / 'm2-gap-map-506.md').read_text(encoding='utf-8')
    check('O4 stays **OPEN**' in note, 'J note O4 open')
    check('(Info-Upper) is neither proved nor' in note, 'J note status')
    check('x10-o4-law-506.md' in gmap, 'J gap-map pointer')
    check(note.count('conjecture') >= 3, 'J note labels')


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_H()
    block_I()
    block_J()
    if '--quick' not in sys.argv:
        block_G()
    print('OK: %d exact checks passed' % CHECKS)


if __name__ == '__main__':
    main()
