#!/usr/bin/env python3
"""Exact verifier for x10-o4-whole-506.md (#506 milestone 2, exactly eps = 1/20,
gap-map leaf O4, E22, first piece RES \\ H_R1).

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.  Every block failure is fatal and the total
check count is asserted per mode.  ``--long`` widens the sampled scans; the
semantic mutation block runs by default.

Blocks:
[A] channel constants, the exact inverse channel and its eigen-structure;
[B] the explicit piece word S at L = 2000 and its exact combinatorial data;
[C] the exact false-match weight FW(S, A^9 T) and the rejection exponent of
    the whole-read 10-mer threshold;
[D] the multiplicity criterion for a false 10-mer;
[E] anagram invariance of the expected max-shift score profile;
[F] exact order-k spectrum inversion amplification;
[G] the deterministic classification half on examples;
[H] real semantic mutations (caught) and non-vacuity controls.
"""

import sys
from fractions import Fraction
from collections import Counter

LONG = '--long' in sys.argv

CHECKS = 0


def pin(name, got, want):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise SystemExit("FAIL %s: got %r want %r" % (name, got, want))


def ok(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL %s" % name)


# ---------------------------------------------------------------- read law
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
DIAG = Fraction(19, 20)
OFF = Fraction(1, 60)
LETTERS = 'ACGT'


def kfac(a, b):
    return DIAG if a == b else OFF


def kmat():
    return [[kfac(a, b) for b in LETTERS] for a in LETTERS]


def inverse_kernel():
    return [[Fraction(59, 56) if a == b else Fraction(-1, 56)
             for b in LETTERS] for a in LETTERS]


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]


def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y)))
             for j in range(len(Y[0]))] for i in range(len(X))]


# ---------------------------------------------------------------- words
def windows(w, k):
    n = len(w)
    return [''.join(w[(i + j) % n] for j in range(k)) for i in range(n)]


def least_period(w):
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w == w[:p] * (n // p):
            return p
    return n


def is_primitive(w):
    return least_period(w) == len(w)


def kmult(w, k):
    return Counter(windows(w, k))


def pair_count(w, d, a, b):
    n = len(w)
    return sum(1 for i in range(n) if w[i] == a and w[(i + d) % n] == b)


def defect(w, q):
    n = len(w)
    return sum(1 for i in range(n) if w[i] != w[(i + q) % n])


def divisors(n):
    out = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            if d != n // d:
                out.append(n // d)
        d += 1
    return sorted(out)


def r1mult_data(w):
    """(fails, witness, non-loop out-multiplicity) for R1mult(G9(D(w)))."""
    m9 = kmult(w, 9)
    m10 = kmult(w, 10)
    worst = (None, -1)
    for e in m9:
        succ = Counter()
        for U, c in m10.items():
            if U[:9] == e:
                succ[U[9]] += c
        nonloop = sum(c for x, c in succ.items() if x != e[0])
        if nonloop > worst[1]:
            worst = (e, nonloop)
    return (worst[1] > 1, worst[0], worst[1])


def word_with(L, cpos, gpos):
    w = ['A'] * L
    for p in cpos:
        w[p % L] = 'C'
    for p in gpos:
        w[p % L] = 'G'
    return ''.join(w)


def false_match_weight(w, U):
    """FW(w,U) = sum_{p in Z_L} prod_i K(w[p+i], U[i])."""
    L = len(w)
    tot = Fraction(0)
    for p in range(L):
        pr = Fraction(1)
        for i in range(len(U)):
            pr *= kfac(w[(p + i) % L], U[i])
        tot += pr
    return tot


def bernstein_g(mu, L):
    return (mu - Fraction(1, 2)) ** 2 / (
        2 * L * mu + Fraction(2, 3) * L * (mu - Fraction(1, 2)))


def main():
    # ======================================================== [A]
    K = kmat()
    for a in LETTERS:
        pin('K row sum %s' % a, sum(K[LETTERS.index(a)]), Fraction(1))
    for a in LETTERS:
        for b in LETTERS:
            pin('K(%s,%s)' % (a, b), K[LETTERS.index(a)][LETTERS.index(b)],
                DIAG if a == b else OFF)
    pin('alpha+beta = diagonal', ALPHA + BETA, Fraction(19, 20))
    pin('4 alpha + beta = 1', 4 * ALPHA + BETA, Fraction(1))
    M = inverse_kernel()
    prod = matmul(M, K)
    for i in range(4):
        for j in range(4):
            pin('M K entry', prod[i][j], Fraction(1) if i == j else Fraction(0))
    for i in range(4):
        for j in range(4):
            want = (Fraction(1) if i == j else Fraction(0)) - ALPHA
            want = want / BETA
            pin('inverse formula', M[i][j], want)
    pin('M ones', matvec(M, [1, 1, 1, 1]), [Fraction(1)] * 4)
    pin('M (1,-1,0,0)', matvec(M, [1, -1, 0, 0]),
        [Fraction(15, 14), Fraction(-15, 14), Fraction(0), Fraction(0)])
    pin('M (0,0,1,-1)', matvec(M, [0, 0, 1, -1]),
        [Fraction(0), Fraction(0), Fraction(15, 14), Fraction(-15, 14)])
    pin('row sum of squares M', sum(x * x for x in M[0]), Fraction(871, 784))

    # ======================================================== [B]
    L = 2000
    P = [0, 100, 400, 600]
    S = word_with(L, P, [p + 50 for p in P])
    pin('|S|', len(S), L)
    cnt = Counter(S)
    pin('counts(S)', (cnt['A'], cnt['C'], cnt['G'], cnt['T']), (1992, 4, 4, 0))
    m9 = kmult(S, 9)
    m10 = kmult(S, 10)
    pin('distinct 9-mers', len(m9), 19)
    pin('distinct 10-mers', len(m10), 21)
    pin('max 9-mer multiplicity', max(m9.values()), 1928)
    pin('mult A^9', m9['A' * 9], 1928)
    pin('9-mer multiplicity histogram',
        dict(Counter(m9.values())), {4: 18, 1928: 1})
    pin('unique 9-mers', sum(1 for v in m9.values() if v == 1), 0)
    pin('least period', least_period(S), L)
    fails, wit, mult = r1mult_data(S)
    ok('R1mult fails', fails)
    pin('R1mult witness', wit, 'A' * 9)
    pin('R1mult non-loop out-multiplicity', mult, 8)
    pin('successors of A^9', dict(Counter(
        {U[9]: c for U, c in m10.items() if U[:9] == 'A' * 9})),
        {'A': 1920, 'C': 4, 'G': 4})
    for a in 'ACGT':
        ok('no multiplicity in {1,2,3}: %s' % a, cnt[a] not in (1, 2, 3))
    runs = []
    i = 0
    while i < L:
        j = i
        while j < L and S[j] == S[i]:
            j += 1
        runs.append((S[i], j - i))
        i = j
    pin('number of runs', len(runs), 16)
    pin('A-run lengths', [r[1] for r in runs if r[0] == 'A'],
        [49, 49, 49, 249, 49, 149, 49, 1349])
    pin('max C/G run', max(r[1] for r in runs if r[0] in 'CG'), 1)
    ok('L/8 > 1', L // 8 > 1)
    ok('e^7 < 2000', sum(Fraction(7) ** i / _fact(i) for i in range(40)) < 2000)
    ok('2000/7 < 361', Fraction(2000, 7) < 361)
    small_div = [q for q in divisors(L) if q <= 18]
    pin('divisors of 2000 at most 18', small_div, [1, 2, 4, 5, 8, 10, 16])
    dq = {q: defect(S, q) for q in small_div}
    pin('D_q values', dq, {1: 16, 2: 16, 4: 16, 5: 16, 8: 16, 10: 16, 16: 16})
    for q in small_div:
        ok('NP1 exclusion at q=%d' % q, dq[q] > 2)
    diff = None
    for d in range(1, L):
        if pair_count(S, d, 'C', 'G') != pair_count(S, d, 'G', 'C'):
            diff = (d, pair_count(S, d, 'C', 'G'), pair_count(S, d, 'G', 'C'))
            break
    pin('first C-G/G-C difference', diff, (50, 4, 1))

    # ======================================================== [C]
    U = 'A' * 9 + 'T'
    ok('A^9T is not a window', U not in set(windows(S, 10)))
    fw = false_match_weight(S, U)
    pin('FW(S, A^9T)', fw, Fraction(38909342926931, 1920000000000))
    ok('FW > 1/2', fw > Fraction(1, 2))
    pin('FW decimal bracket', (fw > Fraction(20), fw < Fraction(21)), (True, True))
    mu = fw
    pin('per-read mean mu', mu, Fraction(38909342926931, 1920000000000))
    gexp = bernstein_g(mu, L)
    pin('Bernstein exponent g(mu)', gexp,
        Fraction(1440152628585807918005078761,
                 395974071571773440000000000000))
    pin('floor of L g', int(L * gexp), 7)
    ok('g > 1/300', gexp > Fraction(1, 300))
    ok('g < 1/250', gexp < Fraction(1, 250))
    ok('Lg >= 3 ln 2 (ln 2 < 7/10)', L * gexp >= 3 * Fraction(7, 10))
    # exp(-n g) <= 2^-u whenever u ln 2 <= n g; at n >= L and ln 2 < 7/10 this
    # holds for every u <= 10 (exact integer pin below).
    umax = 0
    while Fraction(umax + 1) * Fraction(7, 10) <= L * gexp:
        umax += 1
    pin('u range at n = L', umax, 10)
    ok('covers u = 3', umax >= 3)
    # the u = 3 gate: n >= 3*(7/10)/g, i.e. n >= 578
    n3 = 1
    while Fraction(n3) * gexp < 3 * Fraction(7, 10):
        n3 += 1
    pin('u = 3 gate', n3, 578)

    # ======================================================== [D]
    e = 'A' * 9
    c = 'T'
    succ_count = m10[e + c]
    pin('D10(A^9 T)', succ_count, 0)
    lower = (m9[e] - succ_count) * DIAG ** 9 * OFF
    pin('criterion value', lower, Fraction(1928) * DIAG ** 9 * OFF)
    ok('criterion lower bound', fw >= lower)
    ok('criterion > 1/2', lower > Fraction(1, 2))
    ok('m = 47 is below', 47 * DIAG ** 9 * OFF < Fraction(1, 2))
    ok('m = 48 is above', 48 * DIAG ** 9 * OFF > Fraction(1, 2))
    ok('m = 63 with a quarter successor is below',
       (63 - Fraction(63, 4)) * DIAG ** 9 * OFF < Fraction(1, 2))
    ok('m = 64 with a quarter successor is above',
       (64 - Fraction(64, 4)) * DIAG ** 9 * OFF > Fraction(1, 2))

    # ======================================================== [E]
    def expected_score(Sw, g):
        ms = Counter(Sw)
        cg = Counter(g)
        n = len(Sw)
        return Fraction(n, 60) + BETA * Fraction(
            sum(cg[a] * ms[a] for a in LETTERS), n)

    L8 = 8
    S8 = 'AAAACCCC'
    g8 = 'AACCAACC'
    ok('anagram', sorted(S8) == sorted(g8))
    ok('not a rotation', g8 not in (S8[i:] + S8[:i] for i in range(L8)))
    pin('anagram mean', expected_score(S8, g8), expected_score(S8, S8))
    pin('balanced anagram mean', expected_score(S8, g8), Fraction(58, 15))
    for a in LETTERS:
        direct = Fraction(1, 60) + BETA * Fraction(Counter(S8)[a], L8)
        pin('positional mean %s' % a, direct,
            sum(kfac(s, a) for s in S8) / L8)
    h8 = 'AAAACCCG'
    ok('non-anagram', sorted(h8) != sorted(S8))
    pin('non-anagram mean', expected_score(S8, h8), Fraction(17, 5))
    ok('non-anagram lower mean', expected_score(S8, h8) < expected_score(S8, S8))
    # a non-anagram can tie: the constant word on a most frequent letter
    pin('constant word mean', expected_score(S8, 'A' * L8),
        expected_score(S8, S8))
    pin('constant word mean value', expected_score(S8, 'A' * L8),
        Fraction(58, 15))
    # exhaustive one-read instance: Pr[max-shift score of g8 >= that of S8]
    ge = 0
    tot = 0
    for tup in _product(LETTERS, L8):
        read = ''.join(tup)
        tot += 1
        if _maxscore(read, g8) >= _maxscore(read, S8):
            ge += 1
    pin('one-read instance total', tot, 65536)
    pin('Pr[max_g >= max_S]', Fraction(ge, tot), Fraction(2521, 4096))

    # ======================================================== [F]
    pin('amplification k=9', Fraction(15, 14) ** 18,
        Fraction(1477891880035400390625, 426878854210636742656))
    ok('amplification k=9 > 3', Fraction(15, 14) ** 18 > 3)
    ok('amplification k=9 < 7/2', Fraction(15, 14) ** 18 < Fraction(7, 2))
    ok('amplification k=10 > 39/10', Fraction(15, 14) ** 20 > Fraction(39, 10))
    ok('amplification k=10 < 4', Fraction(15, 14) ** 20 < 4)
    A400 = Fraction(15, 14) ** 800
    ok('amplification k=400 > 10^20', A400 > 10 ** 20)
    ok('reads at k=400 > 10^20', 4 * 2000 * A400 > 10 ** 20)
    ok('reads at k=9 < 10^5', 4 * 2000 * Fraction(15, 14) ** 18 < 10 ** 5)

    # ======================================================== [G]
    W_sing = 'A' * 99 + 'C'
    pin('SING letter', Counter(W_sing)['C'], 1)
    pin('A^99C period', least_period(W_sing), 100)
    ok('A^99C has a unique 9-mer',
        any(v == 1 for v in kmult(W_sing, 9).values()))
    W_A = 'A' * 20
    failsA, _, multA = r1mult_data(W_A)
    ok('A^20 passes R1mult', not failsA)
    pin('A^20 non-loop multiplicity', multA, 0)
    ok('A^20 imprimitive', not is_primitive(W_A))

    # ======================================================== [H]
    def caught(fn):
        try:
            fn()
        except SystemExit:
            return True
        return False

    def mut_window():
        # A^10 IS a window, so the pinned FW for the non-window A^9T must differ
        pin('mut FW(A^10)', false_match_weight(S, 'A' * 10),
            Fraction(38909342926931, 1920000000000))

    ok('mutation: window U changes FW', caught(mut_window))

    def mut_count():
        pin('mut C count', Counter(S)['C'], 5)

    ok('mutation: C count', caught(mut_count))

    def mut_div():
        # q = 50 is a divisor and D_50 = 8, not the pinned 16
        pin('mut D_50', defect(S, 50), 16)

    ok('mutation: D_50 differs', caught(mut_div))

    def mut_anagram():
        pin('mut non-anagram mean', expected_score(S8, h8),
            expected_score(S8, S8))

    ok('mutation: non-anagram breaks the identity', caught(mut_anagram))

    def mut_amp():
        pin('mut k=9 amplification > 1e20',
            Fraction(15, 14) ** 18 > 10 ** 20, True)

    ok('mutation: k=9 is not > 1e20', caught(mut_amp))
    # non-vacuity control: the same test at k=400 is not caught
    try:
        pin('control k=400 amplification > 1e20', A400 > 10 ** 20, True)
        control_pass = True
    except SystemExit:
        control_pass = False
    ok('control: k=400 passes', control_pass)
    # a semantic mutation of the piece word: moving one block by one changes
    # the 9-mer multiset while keeping the letter counts
    S_mut = word_with(L, [0, 100, 400, 645], [50, 150, 450, 650])
    ok('mutation: moved block changes 9-mer multiset', kmult(S_mut, 9) != m9)
    ok('mutation: moved block keeps counts', Counter(S_mut) == cnt)

    # ======================================================== total
    if LONG:
        fws = {x: false_match_weight(S, 'A' * 9 + x) for x in LETTERS}
        for x in LETTERS:
            ok('long FW > 1/2 %s' % x, fws[x] > Fraction(1, 2))
        pin('long argmax', max(fws, key=fws.get), 'A')
        pin('long FW(A^10)', fws['A'], false_match_weight(S, 'A' * 10))
        pin('long distinct 10-mers', len(m10), 21)
        pin('long windows', len(windows(S, 10)), L)
    else:
        tot = Fraction(0)
        for p in range(0, L, 200):
            pr = Fraction(1)
            for i in range(10):
                pr *= kfac(S[(p + i) % L], U[i])
            tot += pr
        ok('sampled partial sum <= FW', tot <= fw)
        ok('sampled partial sum positive', tot > 0)

    if LONG:
        assert CHECKS == 163, CHECKS
    else:
        assert CHECKS == 157, CHECKS
    print('OK: %d exact checks' % CHECKS)
    print('mode: %s' % ('--long' if LONG else 'default'))


def _fact(i):
    out = 1
    for j in range(2, i + 1):
        out *= j
    return out


def _product(letters, k):
    out = ['']
    for _ in range(k):
        out = [p + c for p in out for c in letters]
    return out


def _maxscore(read, w):
    n = len(w)
    best = -1
    for r in range(n):
        sc = sum(1 for i in range(n) if read[i] == w[(i + r) % n])
        if sc > best:
            best = sc
    return best


if __name__ == '__main__':
    main()
