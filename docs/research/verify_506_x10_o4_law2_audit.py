#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law2-506.md.

Written from the definitions; shares no code with the author's verifier
`verify_506_x10_o4_law2.py`.  The exact integer laws are built by an own
2-state chain DP (dense lists here, the author uses the same mathematical
decomposition), the power of the bulk polynomial is generated one
coefficient at a time by an own implementation of the log-derivative
recurrence and cross-checked against direct convolution, the `e = 1`
cycle law is an own first-letter-conditioned transfer DP, and the
logarithms are 140-digit `Decimal` values with an explicit margin (a
different method from the author's 512-bit fixed point).

Blocks:
  [A] chain law against brute-force enumeration of every noisy chain;
  [B] the power recurrence against direct convolution;
  [C] Lemma L1 against the full pooled window DP at small (L,e,d);
  [D] the exact e = L/4 family at L = 256..65536 (all rows of the
      note's table) with rigorous margins;
  [E] the exact L = 8192 values at e = L/32, L/16, L/8, L/4;
  [F] the exact e = 1 values at L = 1024, 2048 (4096 behind --full);
  [G] the exact Taylor data at e = L/4: chi-square, T_2, KL/T_2,
      third-order term and max |p/q - 1|;
  [H] text facts of the note and of the O4 gap-map entry.

Standard library only (no numpy, no shared code).  Peak memory stays
O(L) coefficients; the default run is a few minutes.
"""

from decimal import Decimal, getcontext
import itertools
import sys

getcontext().prec = 140

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1
    print('  ok %3d: %s' % (CHECKS, msg), flush=True)


COMP = {'A': 'T', 'T': 'A', 'C': 'G', 'G': 'C'}

FULL = '--full' in sys.argv


# --------------------------------------------------------------- polynomials
def padd(a, b):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return r


def pscale(p, c):
    return [c * x for x in p]


def pshift(p, s):
    return [0] * s + p


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return r


def h_word(L, d):
    w = ['A'] * L
    w[0] = 'T'
    w[d % L] = 'C'
    w[(d + 1) % L] = 'G'
    return w


def rc(w):
    return [COMP[w[(-i - 1) % len(w)]] for i in range(len(w))]


def chain_law(letters):
    """Exact integer polynomial law (units 1/60 per position) of the number
    of (T,C) adjacencies in a noisy chain with truth `letters`.

    State = whether the last noisy letter is T.  The polynomial sums to
    60**len(letters).
    """
    def wts(ch):
        wt = 57 if ch == 'T' else 1
        wc = 57 if ch == 'C' else 1
        return wt, wc, 60 - wt - wc

    wt, wc, wo = wts(letters[0])
    p1 = [wt]                 # last letter T
    p0 = [wo + wc]            # last letter not T
    for ch in letters[1:]:
        wt, wc, wo = wts(ch)
        # from "not T": current T goes to state 1, C/O stay in state 0
        # from "T": current C scores one pair, current T stays in state 1
        n1 = padd(pscale(p0, wt), pscale(p1, wt))
        n0 = padd(padd(pscale(p0, wo + wc), pscale(p1, wo)),
                  pshift(pscale(p1, wc), 1))
        p0, p1 = n0, n1
    return padd(p0, p1)


def pow_coeffs(p, n, length):
    """Generate p(x)^n coefficient by coefficient from the log-derivative
    recurrence k p_0 q_k = sum_{j=1..g} ((n+1) j - k) p_j q_{k-j}."""
    g = len(p) - 1
    p0 = p[0]
    q = p0 ** n
    yield q
    hist = ([q] + [0] * (g - 1)) if g else []   # hist[j-1] = q_{k-j}
    for k in range(1, length):
        s = 0
        for j in range(1, min(k, g) + 1):
            s += ((n + 1) * j - k) * p[j] * hist[j - 1]
        q = s // (k * p0)
        yield q
        if g:
            hist = [q] + hist[:-1]


def pow_direct(p, n):
    q = [1]
    for _ in range(n):
        q = pmul(q, p)
    return q


# ------------------------------------------------------- marker decomposition
def marker_law(e, m, d, reverse):
    """Sum over the L starts of the 3-chain marker product (exact)."""
    L = m * e
    S = h_word(L, d)
    if reverse:
        word = rc(S)
        marks = [(L - 1) % L, (L - d - 1) % L, (L - d - 2) % L]
        fill = chain_law(['T'] * m)
    else:
        word = S
        marks = [0, d % L, (d + 1) % L]
        fill = chain_law(['A'] * m)
    acc = [0]
    cache = {}
    for t in range(L):
        chains = sorted({(p - t) % e for p in marks})
        prod = [1]
        for r in chains:
            key = (t + r) % L
            if key not in cache:
                cache[key] = chain_law([word[(key + j * e) % L]
                                        for j in range(m)])
            prod = pmul(prod, cache[key])
        for _ in range(3 - len(chains)):
            prod = pmul(prod, fill)
        acc = padd(acc, prod)
    return acc


def law_parts(L, e, d):
    """(forward numerator, reverse numerator, denominator), exact."""
    m = L // e
    u = marker_law(e, m, d, False)
    v = marker_law(e, m, d, True)
    gA = chain_law(['A'] * m)
    gT = chain_law(['T'] * m)
    hA = pow_direct(gA, e - 3)
    hT = pow_direct(gT, e - 3)
    den = L * 60 ** (3 * m) * 60 ** (m * (e - 3))
    return pmul(u, hA), pmul(v, hT), den


def pooled_law(L, e, d):
    f, r, den = law_parts(L, e, d)
    n = max(len(f), len(r))
    f = f + [0] * (n - len(f))
    r = r + [0] * (n - len(r))
    return [a + b for a, b in zip(f, r)], 2 * den


def window_law(truth, e):
    """Pooled law over all 2L windows, exact Fractions, own full DP."""
    L = len(truth)
    acc = [0] * (L + 1)
    for orient in (truth, rc(truth)):
        for t in range(L):
            b = [orient[(t + i) % L] for i in range(L)]
            prod = [1]
            for r in range(e):
                verts = list(range(r, L, e))
                prod = pmul(prod, chain_law([b[p] for p in verts]))
            for k, w in enumerate(prod):
                acc[k] += w
    den = 2 * L * 60 ** L
    return acc, den


# --------------------------------------------------------------- logarithms
from fractions import Fraction

LN2 = Decimal(2).ln()
KEEP = 512
MARGIN = Decimal(10) ** -132
S = 128
SCALE = Decimal(2) ** S


def dec_log(x):
    """(value, error): |value - ln x| <= error for a positive integer x."""
    if x == 1:
        return Decimal(0), Decimal(0)
    n = x.bit_length()
    t = max(0, n - KEEP)
    top = x >> t
    val = Decimal(top).ln() + Decimal(t) * LN2
    err = 1 / Decimal(top) + (Decimal(t) + 400) * MARGIN
    return val, err


# ------------------------------------------------------------------ e = 1
def circle_law(word):
    """Exact integer polynomial law (sums to 60^L) of the number of (T,C)
    edges around the noisy circle, by conditioning on the first letter."""
    L = len(word)
    total = [0] * (L + 1)
    for first in 'ACGT':
        w0 = 57 if word[0] == first else 1
        if first == 'T':
            p1, p0 = [1], [0]
        else:
            p1, p0 = [0], [1]
        for i in range(1, L):
            wt = 57 if word[i] == 'T' else 1
            wc = 57 if word[i] == 'C' else 1
            wo = 60 - wt - wc
            m = max(len(p0), len(p1))
            if len(p0) < m:
                p0 = p0 + [0] * (m - len(p0))
            if len(p1) < m:
                p1 = p1 + [0] * (m - len(p1))
            n1 = [wt * (a + b) for a, b in zip(p0, p1)]
            n0 = [(wo + wc) * a + wo * b for a, b in zip(p0, p1)] + [0]
            n0[1:] = [x + wc * b for x, b in zip(n0[1:], p1)]
            p0, p1 = n0, n1
        for k, x in enumerate(p0):
            total[k] += w0 * x
        if first == 'C':
            for k, x in enumerate(p1):
                total[k + 1] += w0 * x
        else:
            for k, x in enumerate(p1):
                total[k] += w0 * x
    return total


def e1_pooled(L, d):
    """(numerators, denominator 2L*60^L) of the pooled e = 1 linear law."""
    c1 = circle_law(h_word(L, d))
    c2 = circle_law(rc(h_word(L, d)))
    c = padd(c1, c2)
    out = []
    for k in range(len(c) - 1):
        out.append(c[k] * (L - k) + c[k + 1] * (k + 1))
    return out, 2 * L * 60 ** L


def kl_margin(num_a, num_b, den):
    """KL between num_a/den and num_b/den as (Fraction midpoint, error).

    The logarithms are Decimal values; the accumulation is exact integer
    arithmetic at the fixed scale 2^S, so no huge integer is ever
    converted to Decimal."""
    acc = 0
    err = 0
    for a, b in zip(num_a, num_b):
        if a:
            assert b > 0, 'support mismatch'
            la, ea = dec_log(a)
            lb, eb = dec_log(b)
            di = int((la - lb) * SCALE)
            acc += a * di
            err += a * (int(ea * SCALE) + int(eb * SCALE) + 3)
    return Fraction(acc, den << S), Fraction(err, den << S)


# ------------------------------------------------------------ streaming KL
def stream_kl_stats(L, e, d0, d1, stats=False):
    """Exact-law streaming KL and (optionally) Taylor statistics.

    The bulk hA = gA_m^(e-3) and hT = gT_m^(e-3) is generated one
    coefficient at a time; the marker laws are O(m)-support, so only a
    rolling window of h is needed.  All coefficients are exact integers.
    """
    m = L // e
    u0 = marker_law(e, m, d0, False)
    v0 = marker_law(e, m, d0, True)
    u1 = marker_law(e, m, d1, False)
    v1 = marker_law(e, m, d1, True)
    gA = chain_law(['A'] * m)
    gT = chain_law(['T'] * m)
    N = e - 3
    hdeg = (m - 1) * N
    genA = pow_coeffs(gA, N, hdeg + 1)
    genT = pow_coeffs(gT, N, hdeg + 1)
    wu = max(len(u0), len(u1)) - 1
    wv = max(len(v0), len(v1)) - 1
    winA = [0] * (wu + 1)
    winT = [0] * (wv + 1)
    den = 2 * L * 60 ** L
    acc = 0
    kerr = 0
    kpos = 0
    kneg = 0
    cpos = 0
    cneg = 0
    chi = 0
    t3 = 0
    best = (0, 1)
    sump = 0
    SH = 200
    for k in range(L - e + 1):
        hA = next(genA) if k <= hdeg else 0
        hT = next(genT) if k <= hdeg else 0
        winA = [hA] + winA[:-1]
        winT = [hT] + winT[:-1]
        a0 = 0
        for j, x in enumerate(u0):
            if x:
                a0 += x * winA[j]
        b0 = 0
        for j, x in enumerate(v0):
            if x:
                b0 += x * winT[j]
        a1 = 0
        for j, x in enumerate(u1):
            if x:
                a1 += x * winA[j]
        b1 = 0
        for j, x in enumerate(v1):
            if x:
                b1 += x * winT[j]
        p = a0 + b0
        q = a1 + b1
        sump += p
        if p == 0 and q == 0:
            continue
        assert q > 0, 'zero q with positive p at k=%d' % k
        lp, ep = dec_log(p)
        lq, eq = dec_log(q)
        di = int((lp - lq) * SCALE)
        acc += p * di
        kerr += p * (int(ep * SCALE) + int(eq * SCALE) + 3)
        if stats:
            if p >= q:
                kpos += p * di
                cpos += ((p - q) ** 2 << SH) // q
            else:
                kneg += p * di
                cneg += ((p - q) ** 2 << SH) // q
            chi += ((p - q) ** 2 << SH) // q
            t3 += ((p - q) ** 3 << SH) // (q * q)
            if abs(p - q) * best[1] > best[0] * q:
                best = (abs(p - q), q)
    assert sump == den, 'normalisation %d != %d' % (sump, den)
    out = {'kl': Fraction(acc, den << S), 'err': Fraction(kerr, den << S)}
    if stats:
        out.update({'chi': Fraction(chi, den << SH),
                    't3': Fraction(t3, 6 * den << SH),
                    'kpos': Fraction(kpos, den << S),
                    'kneg': Fraction(kneg, den << S),
                    'cpos': Fraction(cpos, den << SH),
                    'cneg': Fraction(cneg, den << SH),
                    'maxratio': Fraction(best[0], best[1])})
    return out


# ------------------------------------------------------------------- blocks
def block_A():
    for L in (3, 4, 5, 6):
        for d in (1, min(2, L // 2)):
            S = h_word(L, d)
            for rev in (False, True):
                b = rc(S) if rev else S
                brute = {}
                for Y in itertools.product('ACGT', repeat=L):
                    w = 1
                    for i in range(L):
                        w *= 57 if Y[i] == b[i] else 1
                    cnt = sum(1 for i in range(L - 1)
                              if Y[i] == 'T' and Y[i + 1] == 'C')
                    brute[cnt] = brute.get(cnt, 0) + w
                got = chain_law(b)
                n = max(len(got), max(brute) + 1)
                check([brute.get(k, 0) for k in range(n)] ==
                      got + [0] * (n - len(got)),
                      'A chain law L=%d d=%d rev=%s' % (L, d, rev))


def block_B():
    for p, n in (([3, 5, 7], 4), ([2, 1, 4, 6], 5), ([5, 3], 7),
                 ([4, 1, 1, 2], 3), ([6, 2, 3, 1, 4], 2)):
        direct = pow_direct(p, n)
        streamed = list(pow_coeffs(p, n, len(direct)))
        check(streamed == direct, 'B power p=%s n=%d' % (p, n))


def eq_poly(a, b):
    n = max(len(a), len(b))
    return all((a[k] if k < len(a) else 0) == (b[k] if k < len(b) else 0)
               for k in range(n))


def block_C():
    for (L, e) in ((16, 4), (32, 4), (32, 8), (64, 8), (64, 16)):
        for d in (L // 4 + 1, e):
            q, den = pooled_law(L, e, d)
            acc, wden = window_law(h_word(L, d), e)
            check(den == wden and eq_poly(q, acc),
                  'C Lemma L1 L=%d e=%d d=%d' % (L, e, d))


M4 = {256: '95.0622683203188', 512: '187.8041052754311',
      1024: '313.2362041191416', 2048: '447.1822696305277',
      4096: '541.8513372019565', 8192: '564.8591463703361',
      16384: '547.9530823661215', 19200: '543.4186188413827',
      20000: '542.3048813575261', 28800: '533.6192717595521',
      32768: '531.1120933662135', 65536: '521.8313945016137'}


def close(fr, text, tol):
    """Exact check |fr - text| <= tol for decimal strings."""
    return abs(fr - Fraction(Decimal(text))) <= Fraction(Decimal(tol))


def fmt(fr, digits):
    """Exact decimal rounding of a Fraction (half up)."""
    if fr < 0:
        return '-' + fmt(-fr, digits)
    scale = 10 ** digits
    scaled = fr * scale
    n = scaled.numerator // scaled.denominator
    rest = scaled - n
    if rest >= Fraction(1, 2):
        n += 1
    s = str(n)
    if digits:
        s = s.rjust(digits + 1, '0')
        s = s[:-digits] + '.' + s[-digits:]
    return s


M4_EXACT = {256: '95.0622683203187', 512: '187.8041052754311',
            1024: '313.2362041191416', 2048: '447.1822696305277',
            4096: '541.8513372019565', 8192: '564.8591463703361',
            16384: '547.9530823661215', 19200: '543.4186188413826',
            20000: '542.3048813575261', 28800: '533.6192717595522',
            32768: '531.1120933662134', 65536: '521.8313945016136'}


def block_D():
    for L in sorted(M4):
        e = L // 4
        got = stream_kl_stats(L, e, L // 4 + 1, e)
        val = got['kl'] * L
        check(fmt(val, 13) == M4_EXACT[L] and
              abs(val - Fraction(Decimal(M4[L]))) <= Decimal('1.01e-13') and
              got['err'] * L < Fraction(1, 10 ** 20),
              'D e=L/4 L=%d  exact L*KL=%s  note=%s  (margin %.1e)' %
              (L, fmt(val, 13), M4[L], float(got['err'] * L)))


M_DIV = {8: '732.8482950688', 16: '844.3722484650', 32: '913.0888258589'}


def block_E():
    L = 8192
    for div in sorted(M_DIV, reverse=True):
        e = L // div
        got = stream_kl_stats(L, e, L // 4 + 1, e)
        val = got['kl'] * L
        check(fmt(val, 10) == M_DIV[div],
              'E L=8192 e=L/%d  L*KL=%s' % (div, fmt(val, 10)))


E1 = {1024: '689.3274350342168', 2048: '974.8862504942775',
      4096: '1109.8428627876212'}


def block_F():
    # the e = 1 linear law against the full window law at small L
    for L in (8, 16):
        for d in (1, L // 4 + 1):
            lin, den = e1_pooled(L, d)
            acc, wden = window_law(h_word(L, d), 1)
            check(den == wden and eq_poly(lin, acc),
                  'F e=1 linear law vs window L=%d d=%d' % (L, d))
    # exact anchors; the L = 4096 run needs about ten extra minutes (--full)
    Ls = [1024, 2048] if not FULL else [1024, 2048, 4096]
    for L in Ls:
        p, den = e1_pooled(L, L // 4 + 1)
        q, den2 = e1_pooled(L, 1)
        assert den == den2
        kl, err = kl_margin(p, q, den)
        val = kl * L
        check(abs(val - Fraction(Decimal(E1[L]))) <= Decimal('1.01e-13') and
              err * L < Fraction(1, 10 ** 20),
              'F e=1 L=%d  L*KL=%s  note=%s' % (L, fmt(val, 13), E1[L]))


TAYLOR = {
    1024: ('0.724162', '0.305895', '0.8448', None, None),
    2048: ('0.552957', '0.218351', '0.7898', '-0.133903', '2.0252'),
    4096: ('0.347554', '0.132288', '0.7613', '-0.089337', '2.0252'),
    8192: ('0.174513', '0.068953', '0.7902', '-0.038692', '2.0252'),
}


def block_G():
    for L in sorted(TAYLOR):
        e = L // 4
        got = stream_kl_stats(L, e, L // 4 + 1, e, stats=True)
        chi, kl, ratio, t3, mx = TAYLOR[L]
        check(close(got['chi'], chi, '0.51e-6'),
              'G chi^2 L=%d = %s' % (L, fmt(got['chi'], 6)))
        check(close(got['kl'], kl, '0.51e-6'),
              'G KL L=%d = %s' % (L, fmt(got['kl'], 6)))
        check(close(got['kl'] / (got['chi'] / 2), ratio, '0.51e-4'),
              'G KL/T_2 L=%d = %s' % (L, fmt(got['kl'] / (got['chi'] / 2), 4)))
        if t3 is not None:
            check(close(-got['t3'], t3, '0.51e-6'),
                  'G third-order term L=%d = %s' % (L, fmt(-got['t3'], 6)))
            check(close(got['maxratio'], mx, '0.51e-4'),
                  'G max|p/q-1| L=%d = %s' % (L, fmt(got['maxratio'], 4)))
        if L == 1024:
            check(close(got['kpos'], '0.4368', '0.51e-4')
                  and close(-got['kneg'], '0.1309', '0.51e-4')
                  and close(got['cpos'], '0.5349', '0.51e-4')
                  and close(got['cneg'], '0.1892', '0.51e-4'),
                  'G L=1024 positive/negative split  KL+ %s KL- %s chi+ %s chi- %s'
                  % (fmt(got['kpos'], 4), fmt(-got['kneg'], 4),
                     fmt(got['cpos'], 4), fmt(got['cneg'], 4)))
    # the O(1/L) reading of chi^2 is not proved: the note says so
    here = __import__('pathlib').Path(__file__).resolve().parent
    check('not proved' in (here / NOTE).read_text(encoding='utf-8'),
          'G note labels chi^2 O(1/L) unproved')


def block_H():
    import pathlib
    here = pathlib.Path(__file__).resolve().parent
    note = (here / 'x10-o4-law2-506.md').read_text(encoding='utf-8')
    gmap = (here / 'm2-gap-map-506.md').read_text(encoding='utf-8')
    check('O4 stays **OPEN**' in note, 'H note keeps O4 OPEN')
    check('(Info-Upper)' in note, 'H note names (Info-Upper)')
    check('x10-o4-law2-506.md' in gmap, 'H gap-map pointer')
    check('resource-limited' in note and '~996.0' in note,
          'H e=1 L=8192 labelled resource-limited/float')


NOTE = 'x10-o4-law2-506.md'


def main():
    t0 = __import__('time').time()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    print('OK: %d exact checks passed in %.1f s' %
          (CHECKS, __import__('time').time() - t0))


if __name__ == '__main__':
    main()
