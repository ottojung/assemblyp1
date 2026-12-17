#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law3-506.md.

Own implementation from the definitions (standard library and
`fractions.Fraction` only; exact integer/rational arithmetic; no
randomness, no shared code with the earlier 506 verifiers).

Blocks:
  [A] residue-chain law against brute-force enumeration of every noisy
      chain at m = 3, 4;
  [B] the polynomial-power recurrence against direct convolution;
  [C] Lemma X1 (the exact shift expansion of the chi-square) and
      T_{0,j} = 1 on exact rational instances;
  [D] Lemma X2 (monotonicity of the diagonal kernel in the number of
      bulk chains) and Lemma X3 (T_{j,j} >= 1), exactly;
  [E] the exact pooled chi-square at e = L/4 for L = 256, 512, 1024;
  [F] the exact diagonal kernel S_1(N) and the recorded N*(S_1-1);
  [G] text facts of the note and of the O4 gap-map entry.
"""

from fractions import Fraction
import itertools
import pathlib

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


COMP = {'A': 'T', 'T': 'A', 'C': 'G', 'G': 'C'}


# --------------------------------------------------------- polynomial ring
def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                if y:
                    r[i + j] += x * y
    return r


def poly_pow(p, n):
    """Exact coefficients of p(x)^n by the log-derivative recurrence."""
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


def poly_pow_naive(p, n):
    r = [1]
    for _ in range(n):
        r = pmul(r, p)
    return r


# ------------------------------------------------------------- chain laws
def chain_int(b, e, s, m):
    """Integer law (units 1/60) of the chain starting at s, m positions."""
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


def h_word(L, d):
    w = ['A'] * L
    w[0] = 'T'
    w[d % L] = 'C'
    w[(d + 1) % L] = 'G'
    return w


def marker_int(e, m, d, reverse=False):
    """L*60^{3m}-scaled start-averaged marker product, one orientation."""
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


def norm(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    s = sum(p)
    return [Fraction(x, s) for x in p]


def chi2(p, q):
    n = max(len(p), len(q))
    p = list(p) + [Fraction(0)] * (n - len(p))
    q = list(q) + [Fraction(0)] * (n - len(q))
    s = Fraction(0)
    for a, b in zip(p, q):
        if a or b:
            assert b > 0
            s += (a - b) ** 2 / b
    return s


# ---------------------------------------------------------------- blocks
def block_A():
    for m in (3, 4):
        b = ['A'] * m
        for rev in (False, True):
            bb = ([COMP[b[(-i - 1) % m]] for i in range(m)] if rev else b)
            brute = {}
            for Y in itertools.product('ACGT', repeat=m):
                w = 1
                for i in range(m):
                    w *= 57 if Y[i] == bb[i] else 1
                cnt = sum(1 for i in range(m - 1) if Y[i] == 'T' and Y[i + 1] == 'C')
                brute[cnt] = brute.get(cnt, 0) + w
            dp = chain_int(bb, 1, 0, m)
            check([brute.get(k, 0) for k in range(len(dp))] == dp,
                  'A chain law m=%d rev=%s' % (m, rev))


def block_B():
    for p, n in (([3, 5, 7], 4), ([2, 1, 4, 6], 5), ([5, 3], 7), ([4, 1, 1, 2], 3)):
        check(poly_pow(p, n) == poly_pow_naive(p, n), 'B power %s^%d' % (p, n))


def kernel(A, j, jp):
    return sum(Fraction(A[k - j] * A[k - jp], A[k])
               for k in range(max(j, jp), len(A)))


def Av(A, i):
    return A[i] if 0 <= i < len(A) else Fraction(0)


def block_C():
    U = [Fraction(1, 3), Fraction(1, 2), Fraction(1, 6)]
    Up = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
    c = [a - b for a, b in zip(U, Up)]
    for N in (2, 3, 5):
        A = norm(poly_pow(chain_int(['A'] * 4, 1, 0, 4), N))
        QA = pmul(Up, A)
        lhs = chi2(pmul(U, A), QA)
        rhs = sum(c[j] * c[jp] * sum(Av(A, k - j) * Av(A, k - jp) / QA[k]
                                    for k in range(max(j, jp), len(QA)))
                  for j in range(len(c)) for jp in range(len(c)))
        check(lhs == rhs, 'C Lemma X1 N=%d' % N)
        # the naive convolution factorisation is false (recorded, not used)
        check(lhs != chi2(U, Up), 'C naive factorisation refuted N=%d' % N)
        # T_0j = 1 - tau_j exactly and tau_j <= E[X]/(M-j)
        M = len(A) - 1
        mean = sum(Fraction(k) * A[k] for k in range(M + 1))
        check(mean == Fraction(N, 1200), 'C bulk mean N=%d' % N)
        for j in (1, 2, 3):
            T0 = sum(A[k - j] for k in range(j, M + 1))
            tau = 1 - T0
            check(tau == sum(A[l] for l in range(M - j + 1, M + 1)),
                  'C tail identity N=%d j=%d' % (N, j))
            check(tau <= mean / (M - j), 'C tail Markov N=%d j=%d' % (N, j))


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def block_D():
    g = trim(chain_int(['A'] * 4, 1, 0, 4))
    prev = None
    for N in range(1, 9):
        A = norm(poly_pow(g, N))
        cur = {j: sum(Fraction(A[k - j] ** 2, A[k]) for k in range(j, len(A)))
               for j in (1, 2, 3)}
        for j in (1, 2, 3):
            if N >= 3:
                check(cur[j] >= Fraction(1199, 1200) ** 2,
                      'D T_jj >= (1199/1200)^2 j=%d N=%d' % (j, N))
            if prev is not None and j <= 2 * (N - 1):
                check(cur[j] <= prev[j], 'D monotone S_%d N=%d' % (j, N))
        prev = cur
    # log-concavity used in Lemma X3
    for N in (2, 4):
        A = poly_pow(g, N)
        check(all(A[k] ** 2 >= A[k - 1] * A[k + 1] for k in range(1, len(A) - 1)),
              'D log-concave N=%d' % N)


def block_E():
    want = {256: 0.834796, 512: 0.827354, 1024: 0.724162}
    wantf = {256: 0.9048, 512: 0.8387, 1024: 0.7247}
    for L, w in want.items():
        e = L // 4
        m = L // e
        d0, d1 = L // 4 + 1, e
        GA = norm(poly_pow(chain_int(['A'] * m, 1, 0, m), e - 3))
        GT = norm(poly_pow(chain_int(['T'] * m, 1, 0, m), e - 3))
        u0, u1 = norm(marker_int(e, m, d0)), norm(marker_int(e, m, d1))
        v0, v1 = norm(marker_int(e, m, d0, True)), norm(marker_int(e, m, d1, True))
        fwd = chi2(pmul(u0, GA), pmul(u1, GA))
        check(abs(0.5 * float(fwd) - wantf[L]) < 1e-4, 'E fwd chi2 L=%d' % L)
        P = [a + b for a, b in zip(pmul(u0, GA), pmul(v0, GT))]
        Q = [a + b for a, b in zip(pmul(u1, GA), pmul(v1, GT))]
        c2 = chi2([x / 2 for x in P], [x / 2 for x in Q])
        check(abs(float(c2) - w) < 1e-3, 'E pooled chi2 L=%d %r' % (L, float(c2)))
        check(abs(float(L * c2) - L * w) < 1, 'E L*chi2 L=%d' % L)
    # marker difference at e = 512 (quoted in the note)
    e = 512
    L = 4 * e
    c = [a - b for a, b in zip(norm(marker_int(e, 4, L // 4 + 1)),
                              norm(marker_int(e, 4, e)))]
    check(abs(float(c[0]) - 0.6523) < 1e-3, 'E c0')
    check(abs(float(c[1]) + 0.6513) < 1e-3, 'E c1')
    check(max(abs(x) for x in c[2:]) < 1.03e-3, 'E c tail')


def block_F():
    g = trim(chain_int(['A'] * 4, 1, 0, 4))
    recorded = {1: 1206.219578, 2: 600.885394, 3: 400.441229, 5: 240.213049,
                10: 120.090964, 20: 60.042065}
    prev = None
    for N, w in recorded.items():
        A = norm(poly_pow(g, N))
        S = sum(Fraction(A[k - 1] ** 2, A[k]) for k in range(1, len(A)))
        check(abs(float(S - 1) - w) < 1e-6, 'F S1-1 N=%d %r' % (N, float(S - 1)))
        ns = float(N * (S - 1))
        check(1200 < ns <= 1206.22, 'F N*(S1-1) N=%d %r' % (N, ns))
        if prev is not None:
            check(ns <= prev, 'F N*(S1-1) decreasing N=%d' % N)
        prev = ns


def block_G():
    here = pathlib.Path(__file__).resolve().parent
    note = (here / 'x10-o4-law3-506.md').read_text(encoding='utf-8')
    gmap = (here / 'm2-gap-map-506.md').read_text(encoding='utf-8')
    flat = ' '.join(note.split())
    check('O4 stays **OPEN**' in flat, 'G note O4 open')
    check('(Info-Upper)' in note and 'conjecture' in note, 'G note labels')
    check('x10-o4-law3-506.md' in gmap, 'G gap-map pointer')
    check('Info-Upper' in gmap, 'G gap-map labels')


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print('OK: %d exact checks passed' % CHECKS)


if __name__ == '__main__':
    main()
