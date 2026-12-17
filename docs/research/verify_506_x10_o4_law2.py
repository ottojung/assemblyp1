#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law2-506.md.

Own implementation from the definitions (standard library only: exact
integers and `fractions.Fraction`, logarithms in 512-bit fixed point with
a proved error bound).  No randomness.

Blocks:
  [A] residue-chain law against brute-force enumeration at small L;
  [B] Lemma L1 (two-component decomposition) against the full pooled
      window law at several (L,e,d);
  [C] the exact e = L/4 anchors (a subset by default; all tabulated L
      behind --full), and [C2] the exact e = L/8, L/16, L/32 anchors at
      L = 8192;
  [D] the exact e = 1 anchors L = 1024, 2048 (4096 behind --full);
      the exact L = 8192 e = 1 run was killed by the environment's
      resource limit in every attempt and is not checked;
  [E] the exact chi-square at e = L/4 is Theta(1), not O(1/L);
  [F] the large-L float map of L*KL over e (evidence only), validated
      against the exact values at small L;
  [G] text facts of the note and of the O4 gap-map entry.

Peak memory is a few hundred megabytes (long exact runs keep O(L)
integer polynomials).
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
LETTERS = 'ACGT'
FULL = '--full' in sys.argv
MAP = '--map' in sys.argv

# ---------------------------------------------------------- fixed-point logs
S = 512


def ln2_fixed():
    one = 1 << S
    z = one // 3
    z2 = (z * z) >> S
    t = z
    s = 0
    k = 0
    while t:
        s += t // (2 * k + 1)
        t = (t * z2) >> S
        k += 1
    return 2 * s, 4 * (k + 1)


LN2, LN2_ERR = ln2_fixed()


def ln_fixed(a):
    """(value, err): |value/2^S - ln a| <= err/2^S for a >= 1 integer."""
    assert a >= 1
    if a == 1:
        return 0, 0
    s = a.bit_length() - 1
    r = (a << S) >> s
    one = 1 << S
    z = ((r - one) << S) // (r + one)
    z2 = (z * z) >> S
    t = z
    acc = 0
    k = 0
    while t:
        acc += t // (2 * k + 1)
        t = (t * z2) >> S
        k += 1
    return s * LN2 + 2 * acc, s * LN2_ERR + 3 * k + 16


def kl_interval(num, den):
    """Rigorous Fraction interval of KL(p||q), p_k = num[0][k]/den,
    q_k = num[1][k]/den (same den, q > 0 on the support of p)."""
    n, b = num
    assert len(n) == len(b)
    tot = 0
    err = 0
    for x, y in zip(n, b):
        if x:
            assert y > 0
            lx, ex = ln_fixed(x)
            ly, ey = ln_fixed(y)
            tot += x * (lx - ly)
            err += x * (ex + ey)
    return Fraction(tot - err, den << S), Fraction(tot + err, den << S)


# ------------------------------------------------------------- exact laws
def h_word(L, d):
    w = ['A'] * L
    w[0] = 'T'
    w[d % L] = 'C'
    w[(d + 1) % L] = 'G'
    return w


def chain_int(b, e, s, m):
    """Integer law (units 1/60) of the chain starting at s, m positions;
    sums to 60^m."""
    pos = [s + j * e for j in range(m)]
    pT = 57 if b[pos[0] % len(b)] == 'T' else 1
    st0 = [60 - pT]
    st1 = [pT]
    for j in range(1, m):
        p = pos[j] % len(b)
        wT = 57 if b[p] == 'T' else 1
        wC = 57 if b[p] == 'C' else 1
        w0 = 60 - wT - wC
        n = len(st0)
        st1 = st1 + [0] * (n - len(st1))
        n1 = [wT * (a + c) for a, c in zip(st0, st1)]
        n0 = [(w0 + wC) * a + w0 * c for a, c in zip(st0, st1)] + [0]
        for i, c in enumerate(st1):
            n0[i + 1] += wC * c
        st0, st1 = n0, n1
    n = len(st0)
    st1 = st1 + [0] * (n - len(st1))
    return [a + c for a, c in zip(st0, st1)]


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                if y:
                    r[i + j] += x * y
    return r


def padd(p, q):
    if len(p) < len(q):
        p, q = q, p
    r = list(p)
    for i, y in enumerate(q):
        r[i] += y
    return r


def poly_pow(p, n):
    """Exact coefficients of p(x)^n, p[0] > 0, by the log-derivative
    recurrence k p0 q_k = sum_j ((n+1)j - k) p_j q_{k-j}."""
    deg = len(p) - 1
    out = [0] * (deg * n + 1)
    out[0] = p[0] ** n
    for k in range(1, len(out)):
        s = 0
        for j in range(1, min(k, deg) + 1):
            s += ((n + 1) * j - k) * p[j] * out[k - j]
        den = k * p[0]
        assert s % den == 0
        out[k] = s // den
    return out


def window_int(truth, e):
    """Unnormalised pooled law over all 2L windows; sums to 2L*60^L."""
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


def window_law(truth, e):
    W = window_int(truth, e)
    den = 2 * len(truth) * 60 ** len(truth)
    return [Fraction(w, den) for w in W]


# --------------------------------------------------- marker decomposition
def marker_int(e, m, d, reverse):
    """L*60^{3m}-scaled start-averaged marker product, filled to 3 chains."""
    L = m * e
    S = h_word(L, d)
    if reverse:
        b0 = [COMP[S[(-i - 1) % L]] for i in range(L)]
        fill = chain_int(['T'] * m, 1, 0, m)
        marks = [(L - 1) % L, (L - d - 1) % L, (L - d - 2) % L]
    else:
        b0 = S
        fill = chain_int(['A'] * m, 1, 0, m)
        marks = [0, d % L, (d + 1) % L]
    acc = [0]
    ch = {}
    for t in range(L):
        chains = sorted({(p - t) % e for p in marks})
        prod = [1]
        for r in chains:
            key = (t + r) % L
            if key not in ch:
                ch[key] = chain_int(b0, e, key, m)
            prod = pmul(prod, ch[key])
        for _ in range(3 - len(chains)):
            prod = pmul(prod, fill)
        if len(acc) < len(prod):
            acc += [0] * (len(prod) - len(acc))
        for k, w in enumerate(prod):
            acc[k] += w
    return acc


def law_int(L, e, d, reverse):
    m = L // e
    u = marker_int(e, m, d, reverse)
    g = chain_int(['T'] * m if reverse else ['A'] * m, 1, 0, m)
    b = poly_pow(g, e - 3)
    return pmul(u, b), L * 60 ** (3 * m) * 60 ** (m * (e - 3))


def pooled_int(L, e, d):
    fn, fd = law_int(L, e, d, False)
    rn, rd = law_int(L, e, d, True)
    assert fd == rd
    n = max(len(fn), len(rn))
    fn += [0] * (n - len(fn))
    rn += [0] * (n - len(rn))
    return [a + b for a, b in zip(fn, rn)], 2 * fd


# ------------------------------------------------------------- cycle DP
def psub(p, q):
    n = max(len(p), len(q))
    r = [0] * n
    for i, x in enumerate(p):
        r[i] += x
    for i, x in enumerate(q):
        r[i] -= x
    return r


def cycle_law_e1(b):
    """Exact integer cycle law (sums to 60^L) of adjacent (T,C) pairs."""
    L = len(b)
    w0 = [57 if b[0] == a else 1 for a in LETTERS]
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
    total = [0]
    for a in range(4):
        wa = w0[a]
        if LETTERS[a] == 'T':
            h0 = [wa * x for x in padd(g00, psub([0] + g10, g10))]
            h1 = [wa * x for x in padd(g01, psub([0] + g11, g11))]
        else:
            h0 = [wa * x for x in g00]
            h1 = [wa * x for x in g01]
        total = padd(total, h0)
        if LETTERS[a] == 'C':
            total = padd(total, h1)
    return total


def e1_pooled_int(L, d):
    """(numerators, denominator 2L*60^L) of the pooled e = 1 law."""
    S = h_word(L, d)
    c1 = cycle_law_e1(S)
    c2 = cycle_law_e1([COMP[x] for x in reversed(S)])
    n = max(len(c1), len(c2))
    c1 += [0] * (n - len(c1))
    c2 += [0] * (n - len(c2))
    out = []
    for k in range(n):
        num = (c1[k] + c2[k]) * (L - k)
        if k + 1 < n:
            num += (c1[k + 1] + c2[k + 1]) * (k + 1)
        out.append(num)
    return out, 2 * L * 60 ** L


# ---------------------------------------------------------------- blocks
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


def laws_equal(p, q):
    n = max(len(p), len(q))
    return all((p[k] if k < len(p) else 0) == (q[k] if k < len(q) else 0)
               for k in range(n))


def block_B():
    for (L, e) in ((16, 4), (32, 4), (32, 8), (64, 8), (64, 16), (256, 64)):
        d0 = L // 4 + 1
        for d in (d0, e):
            q, den = pooled_int(L, e, d)
            rhs = [Fraction(x, den) for x in q]
            check(laws_equal(window_law(h_word(L, d), e), rhs),
                  'B Lemma L1 L=%d e=%d d=%d' % (L, e, d))


# exact anchors, e = L/4 (pooled): printed with 6 decimals
M4 = {256: '95.062268', 512: '187.804105', 1024: '313.236204',
      2048: '447.182270', 4096: '541.851337', 8192: '564.859146',
      16384: '547.953082', 19200: '543.418619', 20000: '542.304881',
      28800: '533.619272', 32768: '531.112093', 65536: '521.831394'}


def block_C():
    Ls = [256, 1024, 8192] if not FULL else sorted(M4)
    for L in Ls:
        e = L // 4
        p, den = pooled_int(L, e, L // 4 + 1)
        q, den2 = pooled_int(L, e, e)
        assert den == den2
        lo, hi = kl_interval((p, q), den)
        text = '%.6f' % float((lo + hi) / 2 * L)
        check(text == M4[L] and '%.6f' % float(lo * L) == M4[L]
              and '%.6f' % float(hi * L) == M4[L], 'C L=%d %s' % (L, text))


# exact L*KL at L = 8192 for e = L/8, L/16, L/32 (pooled law)
M_DIV = {8: '732.8482950688', 16: '844.3722484650', 32: '913.0888258589'}


def block_C2():
    L = 8192
    divs = [8, 16] if not FULL else sorted(M_DIV)
    for div in divs:
        e = L // div
        p, den = pooled_int(L, e, L // 4 + 1)
        q, den2 = pooled_int(L, e, e)
        assert den == den2
        lo, hi = kl_interval((p, q), den)
        text = '%.10f' % float((lo + hi) / 2 * L)
        check(text == M_DIV[div] and '%.10f' % float(lo * L) == M_DIV[div]
              and '%.10f' % float(hi * L) == M_DIV[div],
              'C2 L=8192 e=L/%d %s' % (div, text))


E1 = {1024: '689.327435', 2048: '974.886250', 4096: '1109.842863'}


def block_D():
    Ls = [1024, 2048] if not FULL else [1024, 2048, 4096]
    for L in Ls:
        p, den = e1_pooled_int(L, L // 4 + 1)
        q, den2 = e1_pooled_int(L, 1)
        assert den == den2
        lo, hi = kl_interval((p, q), den)
        check('%.6f' % float(lo * L) == E1[L] and
              '%.6f' % float(hi * L) == E1[L], 'D L=%d' % L)


def block_E():
    # exact chi-square at the e = L/4 diagonal (pooled law)
    want = {256: 0.8347956, 512: 0.8273536, 1024: 0.7241620}
    for L, w in want.items():
        e = L // 4
        p, den = pooled_int(L, e, L // 4 + 1)
        q, den2 = pooled_int(L, e, e)
        assert den == den2
        chi2 = Fraction(0)
        for a, b in zip(p, q):
            if a or b:
                assert b > 0
                chi2 += Fraction((a - b) ** 2, b * den)
        check(abs(float(chi2) - w) < 1e-6 and L * float(chi2) > 200,
              'E chi2 L=%d %s' % (L, float(chi2)))


def chain_char(letters, x):
    """E[x^K] of one chain (complex x) with letters as the truth."""
    m = len(letters)
    pT = 1 / 60 + (14 / 15 if letters[0] == 'T' else 0)
    st0 = 1 - pT
    st1 = pT
    for j in range(1, m):
        b = letters[j]
        wT = 1 / 60 + (14 / 15 if b == 'T' else 0)
        wC = 1 / 60 + (14 / 15 if b == 'C' else 0)
        w0 = 1 - wT - wC
        n1 = wT * (st0 + st1)
        n0 = (w0 + wC) * st0 + (w0 + wC * x) * st1
        st1 = n1
        st0 = n0
    return st0 + st1


def marker_char(e, m, d, reverse, theta):
    import cmath
    L = m * e
    u = marker_int(e, m, d, reverse)
    den = L * 60 ** (3 * m)
    x = cmath.exp(1j * theta)
    acc = 0j
    xk = 1 + 0j
    for k, w in enumerate(u):
        if w:
            acc += (w / den) * xk
        xk *= x
    return acc


def law_char(L, e, d, theta, reverse=False):
    import cmath
    m = L // e
    x = cmath.exp(1j * theta)
    b = ['T'] * m if reverse else ['A'] * m
    bulk = chain_char(b, x) ** (e - 3)
    return marker_char(e, m, d, reverse, theta) * bulk


def pooled_char(L, e, d, theta):
    return (law_char(L, e, d, theta, False) +
            law_char(L, e, d, theta, True)) / 2


def float_kl(L, e, d0, d1, N=None):
    import numpy as np
    N = N or (1 << max(12, (2 * L).bit_length()))
    th = 2 * np.pi * np.arange(N) / N
    cf = np.array([pooled_char(L, e, d0, t) for t in th])
    cg = np.array([pooled_char(L, e, d1, t) for t in th])
    p = np.fft.ifft(cf).real
    q = np.fft.ifft(cg).real
    p = np.clip(p, 0, None)
    q = np.clip(q, 1e-300, None)
    p = p / p.sum()
    q = q / q.sum()
    mask = p > 1e-18
    return float(np.sum(p[mask] * np.log(p[mask] / q[mask])))


MAP_L = [1 << k for k in (12, 14, 16)]


def block_F():
    # validate the float engine against exact small cases
    for (L, e) in ((64, 16), (256, 64)):
        exact = M4.get(L)
        if exact is None:
            p, den = pooled_int(L, e, L // 4 + 1)
            q, den2 = pooled_int(L, e, e)
            lo, hi = kl_interval((p, q), den)
            exact = float((lo + hi) / 2 * L)
        got = float_kl(L, e, L // 4 + 1, e)
        check(abs(got * L - float(exact)) < 1e-6 * max(1, abs(float(exact))),
              'F float engine L=%d' % L)
    # the map itself (evidence only): values are printed in the note
    if MAP:
        for L in MAP_L:
            for div in (4, 8, 16, 32):
                e = L // div
                v = float_kl(L, e, L // 4 + 1, e) * L
                print('  map L=%6d e=L/%-2d  L*KL=%.3f' % (L, div, v),
                      flush=True)
        for L in MAP_L:
            for e in (1, 2):
                v = float_kl(L, e, L // 4 + 1, e) * L
                print('  map L=%6d e=%-5d  L*KL=%.3f' % (L, e, v),
                      flush=True)


def block_G():
    import pathlib
    here = pathlib.Path(__file__).resolve().parent
    note = (here / 'x10-o4-law2-506.md').read_text(encoding='utf-8')
    gmap = (here / 'm2-gap-map-506.md').read_text(encoding='utf-8')
    check('O4 stays **OPEN**' in note, 'G note O4 open')
    check('(Info-Upper)' in note and 'conjecture' in note, 'G note labels')
    check('x10-o4-law2-506.md' in gmap, 'G gap-map pointer')


def main():
    block_A()
    block_B()
    block_C()
    block_C2()
    block_D()
    block_E()
    block_F()
    block_G()
    print('OK: %d exact checks passed' % CHECKS)


if __name__ == '__main__':
    main()
