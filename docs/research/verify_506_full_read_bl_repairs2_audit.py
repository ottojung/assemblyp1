#!/usr/bin/env python3
"""Independent audit verifier for
docs/research/full-read-bl-repairs2-audit-506.md (#506, milestone 2).

Written by the auditor from the definitions; it imports no shipped verifier.
Standard library only; exact integer/Fraction arithmetic; no floating point
in any decision; seeded random words are exact enumerations, not Monte Carlo
estimates.

Checks
  A. The corrected primitive-DNA census: the recorded L <= 14 table against
     the independent closed forms and the exact partition, the corrected
     U2 values, the shipped first-symbol columns, the AAACAACAAC instance,
     a reflection mate in U2, and an explicit L = 100 truth with R1 and (H).
     The R1-dependent columns at L = 11..14 are the recorded run of
     verify_506_full_read_bl_repairs2_audit_census.c (the auditor's own two
     enumerations, FKM and exhaustive, agree there); the Python FKM
     enumeration below reproduces every column for L <= 10.
  B. The corrected count-2 kernel lister against brute force (all count-2
     words L = 4..7), at most two admissible values per orbit, the 2^g class
     bound, the odd-cofactor singleton property, the L = 12,16,18 witnesses,
     and seeded random count-2 words up to L = 48.
  C. The pair-list constants: T_sep <= (4/3) M 4^9 L^9, C(9) in
     (1662,1663), 160*17 + 1663*27 = 47621 <= 10^5, the two K inequalities,
     the Corollary 5.4 analogue, Q_L, and 2^44 >= 10^13.
  D. The phase display: for the L = 30 reflection mates, hat A'_b =
     eps_k hat F_b checked exactly as A'_b * F_X = A' * F_b in
     Z[x]/(x^L-1), |eps_k| = 1, and the uncorrected display failing for
     b = A,G; the convolution reduction with the second run on reversed
     vectors covering every value, and the symmetry counterexample.
  E. Coverage constants of the X10' map: C_BL, the SHORT tag and composition
     inequalities, c_q, and the arithmetic of the L < 400 row.
"""
from __future__ import annotations

import collections
import itertools
import math
import random
from fractions import Fraction

LET = 'ACGT'
FAILURES: list[str] = []


def check(cond, msg):
    if cond:
        print('[ok] ' + msg)
    else:
        FAILURES.append(msg)
        print('[FAIL] ' + msg)


# ------------------------------------------------------------------ helpers
def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def is_primitive(w):
    w = tuple(w)
    return len(set(rotations(w))) == len(w)


def singletons(w):
    c = [0] * 4
    for x in w:
        c[x] += 1
    return [a for a in range(4) if c[a] == 1]


def canon(w):
    return min(rotations(tuple(w)))


def pair_sig(w):
    L = len(w)
    Q = {}
    for d in range(L):
        for x in range(L):
            key = (d, w[x], w[(x + d) % L])
            Q[key] = Q.get(key, 0) + 1
    return tuple(sorted(Q.items()))


def r1_true(w):
    """R1 of the coverage map: at most one non-loop out-edge per vertex,
    counted with multiplicity, a loop being source == target."""
    L = len(w)
    k = min(9, L)
    if k < 9:
        return True  # a primitive word's k=L graph is one cycle
    out: dict[tuple, int] = {}
    for i in range(L):
        src = tuple(w[(i + j) % L] for j in range(8))
        tgt = tuple(w[(i + 1 + j) % L] for j in range(8))
        if src == tgt:
            continue
        out[src] = out.get(src, 0) + 1
        if out[src] >= 2:
            return False
    return True


def r1_shipped(w):
    """The audited census helper: discard every exit a with a == v[0]."""
    L = len(w)
    k = min(9, L)
    if k < 9:
        return True
    out: dict[tuple, int] = {}
    for i in range(L):
        src = tuple(w[(i + j) % L] for j in range(8))
        if w[(i + 8) % L] == w[i]:
            continue
        out[src] = out.get(src, 0) + 1
        if out[src] >= 2:
            return False
    return True


# ------------------------------------------------------------------ A / B
# Recorded corrected census of full-read-bl-repairs2-506.md Sec. 1.3:
# L, total, R1, singleton, no singleton, exactly one, not R1 & singleton, U2
CENSUS = [
    (2, 6, 6, 6, 0, 0, 0, 0),
    (3, 20, 20, 20, 0, 12, 0, 0),
    (4, 60, 60, 54, 6, 12, 0, 0),
    (5, 204, 204, 180, 24, 84, 0, 0),
    (6, 670, 670, 572, 98, 252, 0, 0),
    (7, 2340, 2340, 1884, 456, 972, 0, 0),
    (8, 8160, 8160, 6228, 1932, 3876, 0, 0),
    (9, 29120, 29120, 20324, 8796, 14628, 0, 0),
    (10, 104754, 104742, 65196, 39558, 51948, 0, 12),
    (11, 381300, 381120, 205836, 175464, 175836, 24, 156),
    (12, 1397740, 1397224, 641444, 756296, 574740, 192, 324),
    (13, 5162220, 5158680, 1978836, 3183384, 1832436, 1080, 2460),
    (14, 19172790, 19158654, 6058428, 13114362, 5740188, 5424, 8712),
]

# Recorded shipped first-symbol census R1 / U2 (superseded values).
SHIPPED = {12: (1397536, 132), 13: (5161764, 192), 14: (19169130, 1980)}

# The auditor's own census run (verify_..._audit_census.c, FKM mode,
# identical in exhaustive mode for L <= 14):
# L total R1 sing nosing one nrs u2 shipR1 shipU2
AUDIT_CENSUS = [
    (2, 6, 6, 6, 0, 0, 0, 0, 6, 0),
    (3, 20, 20, 20, 0, 12, 0, 0, 20, 0),
    (4, 60, 60, 54, 6, 12, 0, 0, 60, 0),
    (5, 204, 204, 180, 24, 84, 0, 0, 204, 0),
    (6, 670, 670, 572, 98, 252, 0, 0, 670, 0),
    (7, 2340, 2340, 1884, 456, 972, 0, 0, 2340, 0),
    (8, 8160, 8160, 6228, 1932, 3876, 0, 0, 8160, 0),
    (9, 29120, 29120, 20324, 8796, 14628, 0, 0, 29120, 0),
    (10, 104754, 104742, 65196, 39558, 51948, 0, 12, 104754, 0),
    (11, 381300, 381120, 205836, 175464, 175836, 24, 156, 381300, 0),
    (12, 1397740, 1397224, 641444, 756296, 574740, 192, 324, 1397536, 132),
    (13, 5162220, 5158680, 1978836, 3183384, 1832436, 1080, 2460, 5161764, 192),
    (14, 19172790, 19158654, 6058428, 13114362, 5740188, 5424, 8712, 19169130, 1980),
]


def mobius(n):
    r, p, m = 1, 2, n
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    if m > 1:
        r = -r
    return r


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def primitive_words(L):
    return sum(mobius(d) * 4 ** (L // d) for d in divisors(L))


HMAX = 14
HD = [[0] * (HMAX + 1) for _ in range(5)]
HD[0][0] = 1
for _q in range(1, 5):
    for _t in range(HMAX + 1):
        # no letter exactly once: pick c != 1 positions for one letter
        HD[_q][_t] = sum(math.comb(_t, c) * HD[_q - 1][_t - c]
                         for c in [0] + list(range(2, _t + 1)))


def formula_total(L):
    return primitive_words(L) // L


def formula_nosingleton(L):
    return (HD[4][L] - 4 ** L + primitive_words(L)) // L


def formula_any_singleton(L):
    return (4 ** L - HD[4][L]) // L


def formula_exactly_one(L):
    return 4 * HD[3][L - 1]


def fkm_necklaces(n, q=4):
    a = [0] * (n + 1)

    def gen(t, p):
        if t > n:
            if n % p == 0:
                yield tuple(a[1:n + 1]), p
        else:
            a[t] = a[t - p]
            yield from gen(t + 1, p)
            for j in range(a[t - p] + 1, q):
                a[t] = j
                yield from gen(t + 1, t)

    yield from gen(1, 1)


def block_A_B():
    # the recorded table against the auditor's own census run
    ok = True
    for row, arow in zip(CENSUS, AUDIT_CENSUS):
        L = row[0]
        ok &= arow[0] == L and arow[1:8] == row[1:]
    check(ok, 'recorded L<=14 census equals the auditor census run '
              '(own FKM enumeration; exhaustive agrees) (exact)')

    # closed forms
    okf = True
    for (L, tot, r1, sing, nos, one, nrs, u2) in CENSUS:
        okf &= (tot == formula_total(L) and sing == formula_any_singleton(L)
                and nos == formula_nosingleton(L)
                and one == formula_exactly_one(L))
    check(okf, 'L<=14 census: total, singleton, no-singleton and exactly-one '
               'columns equal the independent closed forms (exact)')

    okp = all(tot == r1 + nrs + u2 and sing + nos == tot
              for (L, tot, r1, sing, nos, one, nrs, u2) in CENSUS)
    check(okp, 'L<=14 census: total = R1 + (not R1, singleton) + U2 and '
               'total = singleton + no singleton (exact partition)')

    u2 = [row[7] for row in CENSUS]
    check(u2 == [0] * 8 + [12, 156, 324, 2460, 8712],
          'U2 = 0 at L=2..9 and 12, 156, 324, 2460, 8712 at L=10..14 '
          '(not 0,0,132,192,1980) (exact census)')

    # shipped columns
    check([(r[8], r[9]) for r in AUDIT_CENSUS if r[0] in SHIPPED] ==
          [SHIPPED[12], SHIPPED[13], SHIPPED[14]],
          'the shipped first-symbol R1/U2 at L=12..14 are 1397536/132, '
          '5161764/192, 19169130/1980 (superseded) (exact)')
    check(all(r[8] == r[1] for r in AUDIT_CENSUS if r[0] <= 11),
          'the shipped first-symbol test accepts every primitive class '
          'L<=11 (its R1 column is the total) (exact)')

    # Python FKM to L<=10 reproduces every column
    per_L = {}
    shipped = {}
    for L in range(2, 11):
        col = dict(total=0, r1=0, sing=0, nos=0, one=0, nrs=0, u2=0)
        sr1 = 0
        for w, p in fkm_necklaces(L):
            if p != L:
                continue
            col['total'] += 1
            r, rs = r1_true(w), r1_shipped(w)
            sr1 += int(rs)
            s = singletons(w)
            col['r1'] += int(r)
            col['sing'] += int(bool(s))
            col['nos'] += int(not s)
            col['one'] += int(len(s) == 1)
            col['nrs'] += int(bool(s) and not r)
            col['u2'] += int(not s and not r)
        per_L[L] = col
        shipped[L] = sr1
    ok = all(tuple(per_L[L][k] for k in
                   ('total', 'r1', 'sing', 'nos', 'one', 'nrs', 'u2')) == row[1:]
             for L, row in [(r[0], r) for r in CENSUS] if L <= 10)
    check(ok, 'Python FKM census with the true R1 reproduces every recorded '
              'column for L<=10 (exact exhaustive)')

    # AAACAACAAC
    w = bytes([0, 0, 0, 1, 0, 0, 1, 0, 0, 1])
    check(len(w) == 10 and is_primitive(w) and not singletons(w),
          'AAACAACAAC (L=10) is primitive with no singleton (exact)')
    check(not r1_true(w),
          'AAACAACAAC is NOT R1 by source == target (exact)')
    check(r1_shipped(w),
          'the shipped first-symbol predicate accepts AAACAACAAC (exact)')

    # reflection mate L=30: in U2 at L<100
    S = [1] * 30
    for p in (0, 9, 19):
        S[p] = 2
    check(is_primitive(S) and not singletons(S) and not r1_true(S),
          'reflection mate L=30 is primitive, has no singleton and is not R1 '
          '(so it is in U2 at L<100) (exact)')

    # explicit L=100 truth with R1 and (H): "R1 forces h > L" is false
    W100 = [int(x) for x in
            '3 0 3 3 1 1 1 0 2 2 1 3 1 1 1 3 3 2 0 0 3 1 1 1 1 2 2 1 0 2 3 0 2 '
            '0 0 1 2 0 2 3 2 3 2 3 2 2 3 3 0 2 3 0 1 2 1 0 0 0 0 1 3 3 1 2 2 1 '
            '2 2 3 0 2 2 0 3 1 1 0 1 2 1 2 3 1 0 1 0 0 2 3 2 0 1 0 3 1 1 2 2 1 '
            '2'.split()]
    check(len(W100) == 100 and is_primitive(W100) and r1_true(W100),
          'explicit L=100 word is primitive and R1 (exact)')
    ka = 5
    beta = Fraction(29, 813)
    pw = [beta ** h for h in range(ka + 1)]
    Wmax = max(sum(pw[sum(1 for i in range(ka)
                          if W100[(x + i) % 100] != W100[(x + d + i) % 100])]
                   for x in range(100)) for d in range(1, 100))
    check(Wmax <= Fraction(100, 10),
          'the L=100 word satisfies (H): max_d W_d = %.6f <= L/10 = 10 '
          '(exact Fraction)' % float(Wmax))
    check(Fraction(27183, 10000) ** 5 >= 100 and
          Fraction(272, 100) ** 4 < 100,
          'ceil(ln 100) = 5 exactly (e > 2.7183, e < 2.72)')


# ------------------------------------------------------- C. count-2 lister
def kernel_orbits(w, X, Delta):
    """Admissible kernel coefficients per orbit from Theorem 3.1 with the
    particular solution normalised by P_X = A.  A'_b(x_j) = P_b(x_j) +
    (-1)^j c_b.  Written from the definitions, independently of the shipped
    verifier."""
    L = len(w)
    g = math.gcd(Delta, L)
    n = L // g
    Xpos = {x for x in range(L) if w[x] == X}
    R = [[int(w[x] == b) + int(w[(x + Delta) % L] == b) for b in range(4)]
         for x in range(L)]
    orbits = []
    for r0 in range(g):
        pos = [(r0 + j * Delta) % L for j in range(n)]
        P: list = [None] * 4
        P[X] = [Fraction(1 if x in Xpos else 0) for x in pos]
        for b in range(4):
            if b == X:
                continue
            if n % 2 == 0:
                p0 = Fraction(R[pos[0]][b], 2)
            else:
                # unique cyclic solution: 2 p0 = R_{n-1} - R_{n-2} + ... + R_0
                p0 = Fraction(sum((1 if (n - 1 - j) % 2 == 0 else -1) *
                                  R[pos[j]][b] for j in range(n)), 2)
            vals = [p0]
            for j in range(n - 1):
                vals.append(Fraction(R[pos[j]][b]) - vals[-1])
            assert Fraction(R[pos[n - 1]][b]) - vals[-1] == vals[0]
            P[b] = vals
        allowed = None
        for j in range(n):
            s = 1 if j % 2 == 0 else -1
            if pos[j] in Xpos:
                here = {tuple(s * (Fraction(int(X == b)) - P[b][j])
                              for b in range(4))}
            else:
                here = {tuple(s * (Fraction(int(a == b)) - P[b][j])
                              for b in range(4)) for a in range(4)}
            allowed = here if allowed is None else allowed & here
            if not allowed:
                break
        Pv = [tuple(P[b][j] for b in range(4)) for j in range(n)]
        orbits.append((pos, sorted(allowed) if allowed else [], Pv))
    return g, n, orbits


def list_class(w, X, Delta):
    L = len(w)
    g, n, orbits = kernel_orbits(w, X, Delta)
    sig = pair_sig(w)
    out = set()
    for combo in itertools.product(*[cs for _, cs, _ in orbits]):
        arr = [[0] * 4 for _ in range(L)]
        ok = True
        for (pos, _, Pv), c in zip(orbits, combo):
            for j, x in enumerate(pos):
                s = 1 if j % 2 == 0 else -1
                v = [Pv[j][b] + s * c[b] for b in range(4)]
                if any(t < 0 or t > 1 for t in v):
                    ok = False
                    break
                arr[x] = [int(t) for t in v]
            if not ok:
                break
        if not ok or not all(sum(row) == 1 for row in arr):
            continue
        word = tuple(next(b for b in range(4) if arr[x][b] == 1)
                     for x in range(L))
        if pair_sig(word) == sig:
            out.add(canon(word))
    return out, orbits


def block_C():
    for L in range(4, 8):
        groups = collections.defaultdict(set)
        for x in itertools.product(range(4), repeat=L):
            groups[pair_sig(x)].add(canon(x))
        mx = 0
        maxorbit = 0
        checked = 0
        ok = True
        for x in itertools.product(range(4), repeat=L):
            cnt = collections.Counter(x)
            twos = [a for a in cnt if cnt[a] == 2]
            if not twos:
                continue
            X = twos[0]
            pos = [i for i in range(L) if x[i] == X]
            Delta = (pos[1] - pos[0]) % L
            cls, orbs = list_class(x, X, Delta)
            g = math.gcd(Delta, L)
            ok &= cls == groups[pair_sig(x)]
            ok &= max(len(cs) for _, cs, _ in orbs) <= 2
            ok &= len(cls) <= 2 ** g
            if L // g % 2 == 1:
                ok &= len(cls) == 1
            maxorbit = max(maxorbit, max(len(cs) for _, cs, _ in orbs))
            checked += 1
            mx = max(mx, len(cls))
        check(ok, 'count-2 kernel lister == brute force for all count-2 words '
                  'L=%d (%d words, max class %d, max per-orbit %d; per-orbit '
                  '<= 2, |class| <= 2^g, odd cofactor singleton) (exact '
                  'exhaustive)' % (L, checked, mx, maxorbit))

    witnesses = {
        (12, (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)): 3,
        (16, (0, 1, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 1, 3, 1)): 4,
        (18, (0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2)): 6,
    }
    for (L, wv), expected in witnesses.items():
        pos = [i for i in range(L) if wv[i] == 0]
        cls, _ = list_class(wv, 0, (pos[1] - pos[0]) % L)
        check(len(cls) == expected,
              'count-2 witness L=%d has pair class %d (exact)'
              % (L, expected))

    rnd = random.Random(508)
    checked = enum = odd = 0
    maxorbit = 0
    ok = True
    for _ in range(80):
        L = rnd.randrange(4, 49)
        wv = [rnd.randrange(4) for _ in range(L)]
        X = rnd.randrange(4)
        pos = rnd.sample(range(L), 2)
        for i in range(L):
            if i not in pos and wv[i] == X:
                wv[i] = (X + 1) % 4
        wv[pos[0]] = X
        wv[pos[1]] = X
        if not is_primitive(wv):
            continue
        Delta = (pos[1] - pos[0]) % L
        if Delta == 0:
            continue
        g, n, orbs = kernel_orbits(tuple(wv), X, Delta)
        checked += 1
        maxorbit = max(maxorbit, max(len(cs) for _, cs, _ in orbs))
        ok &= max(len(cs) for _, cs, _ in orbs) <= 2
        if n % 2 == 1:
            cls, _ = list_class(tuple(wv), X, Delta)
            ok &= cls == {canon(tuple(wv))}
            odd += 1
        elif g <= 6:
            cls, _ = list_class(tuple(wv), X, Delta)
            ok &= len(cls) <= 2 ** g
            enum += 1
    check(ok, 'seeded random count-2 words L<=48: %d checked, max per-orbit '
              '%d, odd-cofactor singletons %d, full enumerations g<=6 %d all '
              '<= 2^g (exact)' % (checked, maxorbit, odd, enum))


# ------------------------------------------------------------- D. the phase
def polymul_mod(a, b, L):
    out = [0] * L
    for x in range(L):
        if not a[x]:
            continue
        for y in range(L):
            if b[y]:
                out[(x + y) % L] += a[x] * b[y]
    return out


def conj_poly(a):
    L = len(a)
    return [a[(-x) % L] for x in range(L)]


def ind(w, L, a):
    return [1 if w[x] == a else 0 for x in range(L)]


def block_D():
    L = 30
    S = [1] * L
    S2 = [1] * L
    p = 0
    for gg in (9, 10, 11):
        S[p] = 2
        p += gg
    p = 0
    for gg in (9, 11, 10):
        S2[p] = 2
        p += gg
    check(pair_sig(S) == pair_sig(S2) and canon(tuple(S)) != canon(tuple(S2)),
          'L=30 reflection mates have equal pair data and are distinct '
          'rotation classes (exact)')
    X = 2  # C
    A = ind(S, L, X)
    Ap = ind(S2, L, X)
    check(polymul_mod(Ap, conj_poly(Ap), L) ==
          polymul_mod(A, conj_poly(A), L),
          "L=30 mates: |hat A'| = |hat F_X| (equal autocorrelation), so every "
          'phase eps_k = hat A\'/hat F_X has |eps_k| = 1 (exact)')
    corr_ok = True
    differing = []
    for b in range(4):
        Ab = ind(S, L, b)
        Apb = ind(S2, L, b)
        corr_ok &= polymul_mod(Apb, A, L) == polymul_mod(Ap, Ab, L)
        if Apb != Ab:
            differing.append(b)
    check(corr_ok, "L=30 mates: hat A'_b = eps_k hat F_b for every letter b, "
                   'checked exactly as A\'_b * F_X = A\' * F_b in '
                   'Z[x]/(x^L-1) (exact)')
    check(differing == [1, 2],
          "L=30 mates: the uncorrected display hat A'_b = hat F_b fails for "
          'b=C,G (the phase eps_k is not 1) (exact)')


def conv(u, v):
    N = len(u)
    return [sum(u[x] * v[z - x] for x in range(N) if 0 <= z - x < N)
            for z in range(2 * N - 1)]


def embed(u, v):
    return ([0 if x else 1 for x in u] +
            [2 if y else 3 for y in reversed(v)])


def pair_counts(w):
    L = len(w)
    Q = [[[0] * 4 for _ in range(4)] for _ in range(L)]
    for d in range(L):
        for x in range(L):
            Q[d][w[x]][w[(x + d) % L]] += 1
    return Q


def block_F():
    rnd = random.Random(509)
    ok = True
    for _ in range(20):
        N = rnd.choice([3, 4, 5, 6, 7])
        u = [rnd.randrange(2) for _ in range(N)]
        v = [rnd.randrange(2) for _ in range(N)]
        c = conv(u, v)
        Q = pair_counts(embed(u, v))
        fwd = {2 * N - 1 - d: Q[d][0][2] for d in range(N, 2 * N)}
        Q2 = pair_counts(embed(list(reversed(u)), list(reversed(v))))
        rev = {d - 1: Q2[d][0][2] for d in range(N, 2 * N)}
        allv = dict(fwd)
        allv.update(rev)
        ok &= sorted(allv) == list(range(2 * N - 1))
        ok &= all(allv[z] == c[z] for z in range(2 * N - 1))
    check(ok, 'convolution: forward run covers z in [0,N-1], the second run '
              'on reversed vectors covers z in [N-1,2N-2]; all values agree '
              'for 20 seeded random u,v (exact)')
    u = [1, 0]
    c = conv(u, u)
    check(c[0] != c[2],
          'the "by symmetry u*v = v*u" step is false: u=v=[1,0] gives '
          '(u*v)(0)=1 != (u*v)(2)=0 (exact)')


# --------------------------------------------------------- C. the constants
def C_of_r(r):
    alpha = Fraction(59, 56)
    return 4 * (2 * r * r * alpha ** (2 * r) + 2 * alpha ** r / 3)


def block_E():
    C9 = C_of_r(9)
    check(Fraction(1662) < C9 < Fraction(1663),
          'C(9) = %.6f in (1662,1663) (exact)' % float(C9))

    ok = True
    for L in (1, 2, 3, 10, 100, 1600):
        sept = sum(4 ** r * L ** r for r in range(3, 10))
        ok &= sept <= Fraction(4, 3) * 4 ** 9 * L ** 9
    check(ok, 'sum_{r=3}^9 4^r L^r <= (4/3) 4^9 L^9, so '
              'T_sep <= M sum_{r=3}^9 4^r L^r = O(M 4^9 L^9) (exact)')

    ok = True
    for L in (2, 3, 10, 100, 1000):
        M = L ** 5
        Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
        N_all = (M * (M - 1) // 2) * Q
        ok &= 2 * N_all <= 9 * 4 ** 9 * L ** 18
        ok &= 9 * 4 ** 9 < 2 ** 22
    check(ok, 'M <= L^5: 2 N_all <= 9*4^9 L^18 < 2^22 L^18, hence '
              'log2(2N_all) < 22 + 18 log2 L (exact integers)')
    check(Fraction(68) <= 26 * 3 + Fraction(63, 69) * Fraction(69, 100),
          'K=27: 68 <= 26t + (27 - 1800/69) ln L at t=3, ln L >= 69/100, '
          'so t+46+22+18(100/69)lnL <= 27(t+lnL) (exact)')
    # the note displays (16-100/69); the consequence needs (17-100/69),
    # which is larger, so the displayed stronger premise is sufficient
    check(Fraction(17) - Fraction(100, 69) >
          Fraction(16) - Fraction(100, 69) and
          Fraction(47) <= 16 * 3 + (17 - Fraction(100, 69)) * Fraction(69, 100),
          'K=17: 47 <= 16t + (17 - 100/69) ln L (so the displayed '
          '(16 - 100/69) line, being stronger, is sufficient), hence '
          '160(t+47+(100/69)lnL) <= 160*17(t+lnL) (exact)')
    check(160 * 17 + 1663 * 27 == 47621 and 47621 <= 10 ** 5,
          '160*17 + 1663*27 = 47621 <= 10^5 = 10^13 * 10^-8, so C0 = 10^13 '
          'survives T_sep (exact)')
    check(2 ** 44 >= 10 ** 13, '2^44 >= 10^13 (u = t+44 gives delta/C0)')

    ok = True
    for L in (2, 3, 30, 100):
        Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
        ok &= 2 * Q <= 18 * 4 ** 9 * L ** 8
    check(ok and 18 * 4 ** 9 < 2 ** 23,
          'M <= 2: 2 N_all = 2 Q_L <= 18*4^9 L^8 < 2^23 L^8, hence '
          'log2(2N_all) < 23 + 8 log2 L (exact integers)')
    check(Fraction(69) <= 24 * 3 + Fraction(925, 69) * Fraction(69, 100),
          'K=25: 69 <= 24t + (25 - 800/69) ln L at t=3, ln L >= 69/100 '
          '(exact)')
    check(160 * 17 + 1663 * 25 == 44295 and 44295 <= 10 ** 5,
          '160*17 + 1663*25 = 44295 <= 10^5, so C0 = 10^13 also suffices for '
          'Corollary 5.4 (exact)')
    check(160 * 17 + 1663 * 16 == 29328 and 29328 <= 3 * 10 ** 4,
          "the audited note's old displayed check 29328 <= 3*10^4 is true "
          'but charges only log2(2M) (superseded) (exact)')


# --------------------------------------------------- E. coverage constants
def block_G():
    check(4 * 10 ** 5 // 1 <= 4 * 10 ** 13 and 4 * 10 ** 13 <= 3 * 10 ** 14,
          '4 G_=/c_= = 4e13 <= C_BL = 3e14 (exact)')
    check(125 * 24 * 10 ** 11 == 3 * 10 ** 14 and
          125 * 2 * 10 ** 12 == 25 * 10 ** 13 and
          125 * 2 * 10 ** 12 <= 3 * 10 ** 14,
          'C_BL = 3e14: 125*2.4e12 = 3e14 and 125*2e12 = 2.5e14 are <= C_BL '
          '(exact)')
    check(Fraction(350) / Fraction(1, 10 ** 8) == Fraction(35) * 10 ** 9,
          'near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)')
    check(125 * 2 ** 4140 <= 2 ** 4148 and 2 ** 4149 == 2 * 2 ** 4148 and
          2 ** 4148 + 1 <= 2 ** 4149,
          'SHORT tag and the +1 ceiling: 125*2^4140 <= 2^4148 and '
          '2^4148+1 <= 2^4149 (exact integers)')
    check(2 ** 4096 >= 10 ** 1000,
          'C_0 = 2^4096 is absolute (exact integer comparison)')
    # at B = L every truth has h = L < K4, so R0-R3 = all truths
    ok = True
    for L in (2, 10, 399):
        V = Fraction(3307, 3136)
        K = math.isqrt((L * L * (V ** L).numerator) // (V ** L).denominator)
        while K * K < L * L * V ** L:
            K += 1
        D = 4 ** L
        K4 = max(64 * K, math.isqrt(math.isqrt(D * K * L)) + 1)
        ok &= K4 > L
    check(ok, 'at B = L, L < K4, so the SHORT row covers R0-R3 = every truth '
              'at L < 400 (exact sample L = 2, 10, 399)')


def main():
    block_A_B()
    block_C()
    block_D()
    block_F()
    block_E()
    block_G()
    if FAILURES:
        print('FAILED: %d checks failed' % len(FAILURES))
        return 1
    print('OK: all B=L repairs2 audit checks passed')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
