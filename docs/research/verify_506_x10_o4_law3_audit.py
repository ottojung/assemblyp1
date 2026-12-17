#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-law3-506.md.

Own implementation from the definitions (standard library only; exact
integer/rational arithmetic; the chi-square is summed as a rigorous
fixed-point interval with integer floor/ceil, never as accumulated
Fractions).  No code is shared with the target verifier
verify_506_x10_o4_law3.py or with any earlier 506 verifier.

Blocks:
  [A] the residue-chain decomposition against a direct DP over the whole
      read (independent of the marker/chain bookkeeping), exact;
  [B] Lemma C0 (`KL <= log(1+chi^2) <= chi^2`), exactly by clearing
      denominators (no floating point), plus the counterexample to the
      note's Jensen line;
  [C] Lemma X1 (exact shift expansion) on exact instances;
  [D] Lemma X2 (comparison bound) on exact instances, with the
      positivity of `U'_0`, `V'_0` checked;
  [E] Lemma X3 (tail identity, Markov bound, positive dependence,
      log-concavity at m = 4);
  [F] the exact pooled chi-square at e = L/4 (L = 256..2048);
  [G] the kernel table S_1(N) and the corrected Gaussian constant
      1/Var(gA_4) = 12960000/10793 (not 1200);
  [H] the refuted naive factorisation, own counterexample;
  [I] text facts of the repaired note.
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
LETTERS = 'ACGT'


def kw(truth, noisy):
    return 57 if truth == noisy else 1


def h_word(L, d):
    w = ['A'] * L
    w[0] = 'T'
    w[d % L] = 'C'
    w[(d + 1) % L] = 'G'
    return w


def rc(w):
    return [COMP[x] for x in reversed(w)]


# ------------------------------------------------------------ polynomial ring
def _pack(p, shift):
    v = 0
    for x in reversed(p):
        v = (v << shift) | x
    return v


def _unpack(v, shift, length):
    mask = (1 << shift) - 1
    out = []
    for _ in range(length):
        out.append(v & mask)
        v >>= shift
    return out


def mul(a, b):
    """Exact convolution by Kronecker substitution (integers)."""
    if not a or not b:
        return []
    sa = max(a).bit_length()
    sb = max(b).bit_length()
    shift = sa + sb + 4 + len(b).bit_length()
    v = _pack(a, shift) * _pack(b, shift)
    return _unpack(v, shift, len(a) + len(b) - 1)


def mul_small(a, b):
    if len(b) > len(a):
        a, b = b, a
    out = [0] * (len(a) + len(b) - 1)
    for j, y in enumerate(b):
        if y:
            for i, x in enumerate(a):
                if x:
                    out[i + j] += x * y
    return out


def power(p, n):
    if len(p) <= 4:
        r = [1]
        for _ in range(n):
            r = mul_small(r, p)
        return r
    r = [1]
    base = list(p)
    while n:
        if n & 1:
            r = mul(r, base)
        n >>= 1
        if n:
            base = mul(base, base)
    return r


def fmul(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return r


# ---------------------------------------------------------------- chain laws
def chain_law(truth):
    """Exact integer law (units 1/60^m) of # adjacent (T,C) pairs in a noisy
    chain with the given truth letters."""
    m = len(truth)
    acc = {}
    for ys in itertools.product(LETTERS, repeat=m):
        w = 1
        for i in range(m):
            w *= kw(truth[i], ys[i])
        c = sum(1 for i in range(m - 1) if ys[i] == 'T' and ys[i + 1] == 'C')
        acc[c] = acc.get(c, 0) + w
    M = max(acc)
    return [acc.get(k, 0) for k in range(M + 1)]


def marker_sum(L, e, d, reverse):
    """u_d (or v_d): sum over starts of the three-chain marker product."""
    m = L // e
    S = h_word(L, d)
    b0 = rc(S) if reverse else S
    fill_letter = 'T' if reverse else 'A'
    fill = chain_law([fill_letter] * m)
    marks = ((L - 1) % L, (L - d - 1) % L, (L - d - 2) % L) if reverse \
        else (0, d % L, (d + 1) % L)
    cache = {}
    acc = [0]
    for t in range(L):
        prod = [1]
        nch = 0
        seen = set()
        for p in marks:
            r = (p - t) % e
            if r in seen:
                continue
            seen.add(r)
            key = (t + r) % L
            truth = tuple(b0[(key + j * e) % L] for j in range(m))
            if truth not in cache:
                cache[truth] = chain_law(truth)
            nch += 1
            prod = mul_small(prod, cache[truth])
        for _ in range(3 - nch):
            prod = mul_small(prod, fill)
        if len(acc) < len(prod):
            acc += [0] * (len(prod) - len(acc))
        for k, w in enumerate(prod):
            acc[k] += w
    return acc


def pooled_int(L, e, d):
    """Integer polynomial 60^L * P_d (pooled over starts and orientations)."""
    m = L // e
    gA = chain_law(['A'] * m)
    gT = chain_law(['T'] * m)
    GA = power(gA, e - 3)
    GT = power(gT, e - 3)
    u = marker_sum(L, e, d, False)
    v = marker_sum(L, e, d, True)
    a = mul(u, GA)
    b = mul(v, GT)
    n = max(len(a), len(b))
    a += [0] * (n - len(a))
    b += [0] * (n - len(b))
    return [x + y for x, y in zip(a, b)]


# ------------------------------------------------------------- chi-square
def chi2_exact(p, q):
    sp, sq = sum(p), sum(q)
    s = Fraction(0)
    for k in range(max(len(p), len(q))):
        a = p[k] if k < len(p) else 0
        b = q[k] if k < len(q) else 0
        if a or b:
            assert b > 0
            s += Fraction((a * sq - b * sp) ** 2, b)
    return s / (sp * sp * sq)


def chi2_interval(p, q, bits=256):
    """Rigorous interval for chi^2(p/sum p || q/sum q) by integer floor/ceil."""
    sp, sq = sum(p), sum(q)
    scale = 1 << bits
    lo = hi = 0
    for k in range(max(len(p), len(q))):
        a = p[k] if k < len(p) else 0
        b = q[k] if k < len(q) else 0
        if not a and not b:
            continue
        assert b > 0
        N = a * sq - b * sp
        if N == 0:
            continue
        num = N * N * scale
        lo += num // b
        hi += -((-num) // b)
    den = scale * sp * sp * sq
    return Fraction(lo, den), Fraction(hi, den)


def kl_exact(p, q):
    """Exact KL as a Fraction only where the logs cancel; here used only to
    build the exact test in [B] via integer powers, not called directly."""
    raise NotImplementedError


# --------------------------------------------------------- full read window
def full_window_law(L, e, d):
    """Exact law of C_e for one read averaged over starts and orientations,
    by a direct DP over the whole read with the last e letters as state."""
    S = h_word(L, d)
    acc = {}
    for orient in (S, rc(S)):
        for t in range(L):
            b = [orient[(t + i) % L] for i in range(L)]
            st = {}
            for ys in itertools.product(LETTERS, repeat=e):
                w = 1
                for i in range(e):
                    w *= kw(b[i], ys[i])
                if w:
                    st[(ys, 0)] = st.get((ys, 0), 0) + w
            for i in range(e, L):
                nst = {}
                for (s, c), w in st.items():
                    for y in LETTERS:
                        ww = w * kw(b[i], y)
                        inc = 1 if (s[0] == 'T' and y == 'C') else 0
                        key = (s[1:] + (y,), c + inc)
                        nst[key] = nst.get(key, 0) + ww
                st = nst
            for (s, c), w in st.items():
                acc[c] = acc.get(c, 0) + w
    M = max(acc)
    return [acc.get(k, 0) for k in range(M + 1)]


# ---------------------------------------------------------------- blocks
def block_A():
    """Residue-chain decomposition against the direct full-read DP."""
    for L, e in ((12, 3), (16, 4)):
        d0, d1 = L // 4 + 1, e
        for d in (d0, d1):
            fw = full_window_law(L, e, d)
            ch = pooled_int(L, e, d)
            n = max(len(fw), len(ch))
            f = [Fraction(x, sum(fw)) for x in fw] + [Fraction(0)] * (n - len(fw))
            c = [Fraction(x, sum(ch)) for x in ch] + [Fraction(0)] * (n - len(ch))
            check(f == c, 'A chain decomposition L=%d e=%d d=%d' % (L, e, d))
    check(chain_law(['A'] * 4) == [12949201, 10798, 1], 'A gA_4 coefficients')
    check(sum(chain_law(['A'] * 4)) == 60 ** 4, 'A gA_4 total 60^4')


def exp_kl_le_one_plus_chi2_exact(p, q):
    """Exact check of KL(p||q) <= log(1+chi^2(p||q)) by clearing denominators.

    e^{KL} = prod (p_k/q_k)^{p_k}.  With p_k = a_k/D, q_k = b_k/E:
    e^{KL} <= 1+chi2  <=>  prod (a_k E)^{a_k} D^{2D}
                          <= Num^D prod (b_k D)^{a_k},
    Num = sum_k a_k^2 E / b_k  (so 1+chi2 = Num/D^2).
    """
    from math import gcd
    D = 1
    for x in p:
        D = D * x.denominator // gcd(D, x.denominator)
    E = 1
    for x in q:
        E = E * x.denominator // gcd(E, x.denominator)
    a = [int(x * D) for x in p]
    b = [int(x * E) for x in q]
    assert sum(a) == D and sum(b) == E
    Num = Fraction(0)
    for x, y in zip(a, b):
        if x:
            assert y > 0
            Num += Fraction(x * x * E, y)
    nN, nD = Num.numerator, Num.denominator
    lhs = 1
    for x, y in zip(a, b):
        if x:
            lhs *= (x * E) ** x
    lhs *= D ** (2 * D) * nD ** D
    rhs = nN ** D
    for x, y in zip(a, b):
        if x:
            rhs *= (y * D) ** x
    return lhs <= rhs


def block_B():
    cases = [
        ([Fraction(1, 3), Fraction(1, 2), Fraction(1, 6)],
         [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]),
        ([Fraction(1, 2), Fraction(1, 2)],
         [Fraction(9, 10), Fraction(1, 10)]),
        ([Fraction(9, 10), Fraction(1, 10)],
         [Fraction(1, 2), Fraction(1, 2)]),
        ([Fraction(1, 5), Fraction(3, 10), Fraction(1, 2)],
         [Fraction(2, 5), Fraction(1, 5), Fraction(2, 5)]),
    ]
    for p, q in cases:
        check(exp_kl_le_one_plus_chi2_exact(p, q), 'B C0 KL<=log(1+chi2) %r' % (p,))
        check(chi2_exact(p, q) >= 0, 'B C0 chi2 nonnegative')
    # the note's Jensen line with weights q computes
    # sum_k q_k log((p_k/q_k)^2) = -2 KL(q||p), not 2 KL(p||q)
    import math
    p, q = cases[0]
    s = sum(float(y) * (2 * math.log(float(x) / float(y))) for x, y in zip(p, q) if y)
    kl_qp = sum(float(y) * math.log(float(y) / float(x)) for x, y in zip(p, q) if x)
    kl_pq = sum(float(x) * math.log(float(x) / float(y)) for x, y in zip(p, q) if x)
    check(abs(s + 2 * kl_qp) < 1e-12 and s < 0, 'B Jensen line is -2 KL(q||p)')
    check(abs(s - 2 * kl_pq) > 1e-3, 'B Jensen line is not 2 KL(p||q)')


def block_C():
    """Lemma X1: chi2(U*A||U'*A) = sum c_j c_j' K_{j,j'} exactly."""
    g = chain_law(['A'] * 4)
    cases = [
        ([Fraction(1, 3), Fraction(1, 2), Fraction(1, 6)],
         [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)], 2),
        ([Fraction(1, 2), Fraction(1, 5), Fraction(3, 10)],
         [Fraction(2, 5), Fraction(1, 5), Fraction(2, 5)], 3),
        ([Fraction(3, 10), Fraction(1, 10), Fraction(3, 5)],
         [Fraction(1, 10), Fraction(1, 2), Fraction(2, 5)], 4),
    ]
    for U, Up, N in cases:
        A = power(g, N)
        tot = sum(A)
        An = [Fraction(x, tot) for x in A]
        c = [x - y for x, y in zip(U, Up)]
        QA = fmul(Up, An)
        lhs = chi2_exact(fmul(U, An), QA)
        rhs = Fraction(0)
        for j in range(len(c)):
            for jp in range(len(c)):
                K = Fraction(0)
                for k in range(max(j, jp), len(QA)):
                    aj = An[k - j] if k - j < len(An) else Fraction(0)
                    ajp = An[k - jp] if k - jp < len(An) else Fraction(0)
                    K += aj * ajp / QA[k]
                rhs += c[j] * c[jp] * K
        check(lhs == rhs, 'C Lemma X1 N=%d' % N)


def block_D():
    """Lemma X2: chi2(P||Q) <= (1/U'_0) sum c c' T(A) + (1/V'_0) ... exactly."""
    for L, e in ((12, 3), (16, 4)):
        d0, d1 = L // 4 + 1, e
        m = L // e
        gA = chain_law(['A'] * m)
        gT = chain_law(['T'] * m)
        GA = power(gA, e - 3)
        GT = power(gT, e - 3)
        def nz(x):
            s = sum(x)
            return [Fraction(y, s) for y in x]
        u0 = nz(marker_sum(L, e, d0, False))
        u1 = nz(marker_sum(L, e, d1, False))
        v0 = nz(marker_sum(L, e, d0, True))
        v1 = nz(marker_sum(L, e, d1, True))
        GAn = nz(GA)
        GTn = nz(GT)
        c = [x - y for x, y in zip(u0, u1)]
        dv = [x - y for x, y in zip(v0, v1)]
        P = [(a + b) / 2 for a, b in zip(fmul(u0, GAn), fmul(v0, GTn))]
        Q = [(a + b) / 2 for a, b in zip(fmul(u1, GAn), fmul(v1, GTn))]
        lhs = chi2_exact(P, Q)
        check(u1[0] > 0 and v1[0] > 0, 'D U0,V0 positive L=%d' % L)
        rhs = Fraction(0)
        for j in range(len(c)):
            for jp in range(len(c)):
                T = sum(Fraction(GAn[k - j] * GAn[k - jp], GAn[k])
                        for k in range(max(j, jp), len(GAn)))
                rhs += c[j] * c[jp] * T / u1[0]
        for j in range(len(dv)):
            for jp in range(len(dv)):
                T = sum(Fraction(GTn[k - j] * GTn[k - jp], GTn[k])
                        for k in range(max(j, jp), len(GTn)))
                rhs += dv[j] * dv[jp] * T / v1[0]
        check(lhs <= rhs, 'D Lemma X2 L=%d (%s <= %s)' % (L, lhs, rhs))


def block_E():
    """Lemma X3 at m = 4."""
    g = chain_law(['A'] * 4)
    for N in range(1, 9):
        A = power(g, N)
        tot = sum(A)
        An = [Fraction(x, tot) for x in A]
        M = max(k for k in range(len(An)) if An[k] > 0)
        check(M == 2 * N, 'E support M=2N at N=%d' % N)
        mean = sum(k * An[k] for k in range(M + 1))
        check(mean == Fraction(N, 1200), 'E mean N/1200 N=%d' % N)
        # log-concavity, exactly (the note claims the verifier checks N <= 8)
        check(all(An[k] ** 2 >= An[k - 1] * An[k + 1] for k in range(1, M)),
              'E log-concave N=%d' % N)
        # R_j(k) = A_{k-j}/A_k is nondecreasing (proof premise)
        for j in (1, 2, 3):
            if j > M:
                continue
            R = [Fraction(An[k - j], An[k]) if k >= j else Fraction(0)
                 for k in range(M + 1)]
            check(all(R[k] <= R[k + 1] for k in range(M)), 'E R_%d increasing N=%d' % (j, N))
        if N < 3:
            continue
        for j in (0, 1, 2, 3):
            for jp in (0, 1, 2, 3):
                T = sum(Fraction(An[k - j] * An[k - jp], An[k])
                        for k in range(max(j, jp), M + 1))
                check(T >= Fraction(1199, 1200) ** 2,
                      'E T_%d%d >= (1199/1200)^2 N=%d' % (j, jp, N))
        for j in (1, 2, 3):
            tau = sum(An[l] for l in range(M - j + 1, M + 1))
            check(tau == 1 - sum(An[k - j] for k in range(j, M + 1)),
                  'E tail identity N=%d j=%d' % (N, j))
            check(tau <= mean / (M - j), 'E Markov N=%d j=%d' % (N, j))


def block_F():
    """Exact pooled chi-square at e = L/4, L = 256..2048 (own method)."""
    want = {256: 0.834796, 512: 0.827354, 1024: 0.724162, 2048: 0.552957}
    for L in (256, 512, 1024, 2048):
        e = L // 4
        P = pooled_int(L, e, L // 4 + 1)
        Q = pooled_int(L, e, e)
        lo, hi = chi2_interval(P, Q)
        check(hi - lo < Fraction(1, 10 ** 60), 'F interval width L=%d' % L)
        check(abs(float((lo + hi) / 2) - want[L]) < 5 * 10 ** -7,
              'F chi2 rounds to the printed 6 decimals L=%d' % L)
        check(abs(float(L * (lo + hi) / 2) - L * want[L]) < 1,
              'F L*chi2 L=%d' % L)


def block_G():
    """Kernel table and the corrected Gaussian constant."""
    g = chain_law(['A'] * 4)
    tot = sum(g)
    p = [Fraction(x, tot) for x in g]
    mean = sum(i * x for i, x in enumerate(p))
    var = sum((i - mean) ** 2 * x for i, x in enumerate(p))
    check(mean == Fraction(1, 1200), 'G mean gA_4')
    check(var == Fraction(10793, 12960000), 'G Var(gA_4) = 10793/12960000')
    check(var != Fraction(1, 1200), 'G Var is not 1/1200')
    check(Fraction(1, var) == Fraction(12960000, 10793), 'G 1/Var = 12960000/10793')
    check(Fraction(1, var) != 1200, 'G 1/Var(gA_4) != 1200')
    recorded = {1: 1206.219578, 2: 600.885394, 3: 400.441229, 5: 240.213049,
                10: 120.090964, 20: 60.042065}
    prev = None
    lim = Fraction(1, var)
    for N in range(1, 41):
        A = power(g, N)
        tt = 60 ** (4 * N)
        S = Fraction(sum(Fraction(A[k - 1] ** 2, A[k]) for k in range(1, len(A))), tt)
        check(S >= 1, 'G S_1 >= 1 N=%d' % N)
        if N in recorded:
            check(abs(float(S - 1) - recorded[N]) < 1e-6, 'G recorded S1-1 N=%d' % N)
        ns = N * (S - 1)
        check(ns > lim, 'G N*(S1-1) > 1/Var N=%d' % N)
        if prev is not None:
            check(ns <= prev, 'G N*(S1-1) decreasing N=%d' % N)
        prev = ns

def block_H():
    """The naive factorisation is false: own exact counterexample."""
    U = [Fraction(1, 3), Fraction(1, 2), Fraction(1, 6)]
    Up = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
    g = chain_law(['A'] * 4)
    for N in (2, 3, 5):
        A = power(g, N)
        An = [Fraction(x, sum(A)) for x in A]
        check(chi2_exact(fmul(U, An), fmul(Up, An)) != chi2_exact(U, Up),
              'H naive factorisation false N=%d' % N)


def block_I():
    here = pathlib.Path(__file__).resolve().parent
    note = (here / 'x10-o4-law3-506.md').read_text(encoding='utf-8')
    flat = ' '.join(note.split())
    for needle in ('O4 stays **OPEN**', '(Info-Upper)', 'conjecture',
                   'not proved', 'R-X3-'):
        check(needle in note or needle in flat, 'I note contains %r' % needle)
    check('1/Var(gA_4)' in note, 'I note states the corrected 1/Var constant')
    check('1200 = 1/Var' not in note, 'I the false 1200 = 1/Var is gone')


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    print('OK: %d exact checks passed' % CHECKS)


if __name__ == '__main__':
    main()
