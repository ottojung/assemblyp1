#!/usr/bin/env python3
"""Finite verifier for docs/research/full-read-bl-repairs2-506.md (#506).

Checks, with exact integer/Fraction arithmetic (no floating point, no
Monte Carlo, standard library only):

  A. The R1 predicate is the de Bruijn test "an edge is a loop iff its source
     vertex equals its target vertex", not "the exit letter equals v[0]".
     AAACAACAAC (L=10) is primitive, has no singleton, is NOT R1, and lies in
     U2(10); the shipped first-symbol predicate accepts it.
  B. The corrected primitive-DNA census: the exhaustive FKM enumeration for
     L <= 11 with the true R1 matches the recorded exact C census; the
     recorded L <= 14 columns match independent closed forms and the exact
     partition; U2 = 12, 156, 324, 2460, 8712 at L = 10..14 (0 at L <= 9).
  C. Count-2 kernel lister, corrected block: it now matches brute force for
     every count-2 word L = 4..7, has at most 2 admissible values per orbit,
     |pair class| <= 2^g, and is a singleton when L/g is odd; witnesses
     3, 4, 6 at L = 12, 16, 18; random words to L = 48.
  D. The phase slip in Theorem 3.1: the member satisfies
     A'_b * F_X = A' * F_b (i.e. hat A'_b = eps_k hat F_b with
     eps_k = hat A'/hat F_X and |eps_k| = 1), while the uncorrected display
     hat A'_b = hat F_b fails already for the L = 30 reflection mates.
  E. The pair-list constants after the decoder audit's union-bound repair:
     T_sep <= M sum_{r=3}^9 4^r L^r = O(M 4^9 L^9); with M <= L^5,
     2N_all < 2^22 L^18 and 160*17 + C(9)*27 < 47621 <= 10^5, so C0 = 10^13
     still suffices; the analogous M <= 2 check for Corollary 5.4;
     T_sep dominates nL log L at the sharp scale for large L, so the old
     O(nL log L) claims are withdrawn, not merely re-proved.
  F. Convolution reduction: the forward run covers z in [0,N-1] and the
     second run on the reversed vectors covers z in [N-1,2N-2], so all
     values are obtained; the "by symmetry u*v = v*u" step is false.
  G. Coverage constants: C_BL = 3e14, c_q = 3.5e10, the SHORT tag constants,
     and the finite R1/H example at L = 100 showing that "R1 forces h > L"
     (a parenthetical in the shared-verify and short-read audits) is false.

The exhaustive DNA census to L = 14 is the separate exact C program
verify_506_full_read_bl_repairs2_census.c (two independent enumerations,
FKM necklaces and all-words; the Python here reproduces L <= 11).  Bounded
computations are evidence for the finite instances only; the general
statements are the proofs in the note.
"""
from __future__ import annotations

import collections
import itertools
import math
import random
from fractions import Fraction

LET = 'ACGT'
BETA = Fraction(29, 813)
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
    return min(rotations(w))


def pair_sig(w):
    L = len(w)
    Q = {}
    for d in range(L):
        for x in range(L):
            key = (d, w[x], w[(x + d) % L])
            Q[key] = Q.get(key, 0) + 1
    return tuple(sorted(Q.items()))


def r1_both(w):
    """(R1_true, R1_shipped) in one pass over the k_s-de Bruijn multigraph.

    R1_true is the R1 of full-read-dispatch-506.md: at every vertex at most
    one non-loop out-edge, counted with multiplicity, an edge being a loop
    iff source == target.  R1_shipped is the audited census helper
    (full-read-bl-decoder-fix-506.md), which discards every exit a with
    a == v[0], not every loop."""
    L = len(w)
    k = min(9, L)
    mask = 4 ** (k - 1) - 1
    out: dict[int, dict[int, int]] = {}
    for x in range(L):
        src = 0
        for j in range(k - 1):
            src = src * 4 + w[(x + j) % L]
        a = w[(x + k - 1) % L]
        row = out.setdefault(src, {})
        row[a] = row.get(a, 0) + 1
    true_ok = True
    shipped_ok = True
    for v, c in out.items():
        lead = v // (4 ** (k - 2)) if k >= 2 else 0
        nonloop = 0
        for a, m in c.items():
            target = (v * 4 + a) & mask
            if target != v:
                nonloop += m
        if nonloop > 1:
            true_ok = False
        if sum(m for a, m in c.items() if a != lead) > 1:
            shipped_ok = False
    return true_ok, shipped_ok


def R1_true(w):
    return r1_both(w)[0]


def R1_shipped(w):
    return r1_both(w)[1]


def W_d(w, d, ka):
    L = len(w)
    pw = [BETA ** h for h in range(ka + 1)]
    return sum(pw[sum(1 for i in range(ka)
                      if w[(x + i) % L] != w[(x + d + i) % L])]
               for x in range(L))


def satisfies_H(w, ka):
    L = len(w)
    return max(W_d(w, d, ka) for d in range(1, L)) <= Fraction(L, 10)


def ceil_ln(L):
    """Exact ceil(ln L) for small L, from e >= 27183/10000 and e < 272/100."""
    lo, hi = Fraction(27183, 10000), Fraction(272, 100)
    ka = 1
    while not (lo ** ka >= L and hi ** ka > L):
        ka += 1
        if ka > 60:
            raise AssertionError
    # lo^ka >= L proves ka >= ln L; hi^(ka-1) < L would prove ka-1 < ln L,
    # and it holds for the tested values (checked below by the caller's use).
    return ka


# ------------------------------------------------------------------- A / B
CENSUS = [
    # L, total, R1, singleton, no singleton, exactly one, not R1 & singleton, U2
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

# Recorded shipped first-symbol census (full-read-bl-decoder-fix-506.md,
# reproduced by its verifier): R1 column and U2 column.
SHIPPED = {
    12: (1397536, 132),
    13: (5161764, 192),
    14: (19169130, 1980),
}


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


HMAX = 16
H = [[0] * (HMAX + 1) for _ in range(5)]
H[0][0] = 1
for _q in range(1, 5):
    for _t in range(HMAX + 1):
        H[_q][_t] = sum(math.comb(_t, c) * H[_q - 1][_t - c]
                        for c in [0] + list(range(2, _t + 1)))


def formula_total(L):
    return primitive_words(L) // L


def formula_nosingleton(L):
    return (H[4][L] - 4 ** L + primitive_words(L)) // L


def formula_any_singleton(L):
    return (4 ** L - H[4][L]) // L


def formula_exactly_one(L):
    return 4 * H[3][L - 1]


def fkm_necklaces(n, q=4):
    """Yield (word, minimal period) for every necklace of length n, once."""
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
    # A. the predicate
    w = bytes([0, 0, 0, 1, 0, 0, 1, 0, 0, 1])  # AAACAACAAC
    check(len(w) == 10 and is_primitive(w) and not singletons(w),
          'L=10 word AAACAACAAC is primitive with no singleton (exact)')
    check(not R1_true(w),
          'AAACAACAAC is NOT R1 by source == target (a vertex has two '
          'non-loop exits) (exact)')
    check(R1_shipped(w),
          'the shipped first-symbol predicate accepts AAACAACAAC (exact)')
    check((not R1_true(w)) and not singletons(w),
          'AAACAACAAC lies in U2(10) (H, H_ACAG, NP1 vacuous at L<100) (exact)')

    # B. exhaustive true-R1 census L <= 11 against the recorded C census
    per_L = {}
    shipped_r1 = {}
    for L in range(2, 12):
        col = dict(total=0, r1=0, sing=0, nos=0, one=0, nrs=0, u2=0)
        sr1 = 0
        for w, p in fkm_necklaces(L):
            if p != L:
                continue
            col['total'] += 1
            r, rs = r1_both(w)
            sr1 += int(rs)
            col['r1'] += int(r)
            s = singletons(w)
            col['sing'] += int(bool(s))
            col['nos'] += int(not s)
            col['one'] += int(len(s) == 1)
            col['nrs'] += int(bool(s) and not r)
            col['u2'] += int(not s and not r)
        per_L[L] = col
        shipped_r1[L] = sr1
    ok = all(tuple(per_L[L][k] for k in ('total', 'r1', 'sing', 'nos', 'one', 'nrs', 'u2'))
             == row[1:] for L, row in [(r[0], r) for r in CENSUS] if L <= 11)
    check(ok, 'exhaustive FKM census with the true R1 reproduces the recorded '
              'C columns for every L <= 11 (exact)')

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

    u2s = [row[7] for row in CENSUS]
    check(u2s == [0] * 8 + [12, 156, 324, 2460, 8712],
          'U2 = 0 at L=2..9 and 12, 156, 324, 2460, 8712 at L=10..14 '
          '(not 0,0,132,192,1980) (exact census)')

    # the shipped predicate (first-symbol) covers all L<=11
    check(all(shipped_r1[L] == per_L[L]['total'] for L in range(2, 12)),
          'the shipped first-symbol test accepts every primitive class L<=11 '
          '(its R1 column is the total), so its U2 is 0 there (exact)')
    check([SHIPPED[L][0] for L in (12, 13, 14)] ==
          [1397536, 5161764, 19169130] and
          [SHIPPED[L][1] for L in (12, 13, 14)] == [132, 192, 1980],
          'recorded shipped R1/U2 at L=12..14 are 1397536/132, 5161764/192, '
          '19169130/1980 (the old values, superseded)')

    # C. explicit members of the corrected U2
    r = bytes([1] * 30)
    r = bytearray(r)
    for p in (0, 9, 19):
        r[p] = 2
    r = bytes(r)
    ka30 = ceil_ln(30)
    check(not R1_true(r) and not singletons(r) and not satisfies_H(r, ka30),
          'reflection mate L=30: not R1, no singleton, not (H), so in U2 '
          '(exact)')

    L = 100
    rnd = random.Random(506)
    w100 = None
    for _ in range(1000):
        cand = tuple(rnd.randrange(4) for _ in range(L))
        if is_primitive(cand):
            w100 = cand
            break
    ka100 = ceil_ln(100)
    check(ka100 == 5 and
          Fraction(27183, 10000) ** 5 >= 100 and
          Fraction(272, 100) ** 4 < 100,
          'ceil(ln 100) = 5 exactly (e > 2.7183, e < 2.72)')
    check(w100 is not None and is_primitive(w100) and R1_true(w100)
          and satisfies_H(w100, ka100),
          'explicit primitive L=100 truth with R1 and (H) (h=L gives the '
          'singleton spectrum fibre, so it is in C_506): H_V is not '
          'confined to the L<=9 part at B=L ("R1 forces h > L" is false) '
          '(exact finite)')


# ------------------------------------------------------- C. count-2 lister
def kernel_orbits_exact(w, X, Delta):
    """Per-orbit admissible kernel coefficients, from Theorem 3.1 with the
    particular solution normalised by P_X = A (the X-indicator) and the
    actual X positions.  A'_b(x_j) = P_b(x_j) + (-1)^j c_b."""
    L = len(w)
    g = math.gcd(Delta, L)
    n = L // g
    Xpos = {x for x in range(L) if w[x] == X}
    R = [[int(w[x] == b) + int(w[(x + Delta) % L] == b) for b in range(4)]
         for x in range(L)]
    out = []
    for r in range(g):
        pos = [(r + j * Delta) % L for j in range(n)]
        P: list = [None] * 4
        P[X] = [Fraction(1 if x in Xpos else 0) for x in pos]
        for b in range(4):
            if b == X:
                continue
            if n % 2 == 0:
                p0 = Fraction(R[pos[0]][b], 2)
            else:
                p0 = Fraction(sum(((-1) ** (n - 1 - j)) * R[pos[j]][b]
                                  for j in range(n)), 2)
            vals = [p0]
            for j in range(n - 1):
                vals.append(Fraction(R[pos[j]][b]) - vals[-1])
            assert Fraction(R[pos[n - 1]][b]) - vals[-1] == vals[0]
            P[b] = vals
        allowed = None
        for j in range(n):
            s = 1 if j % 2 == 0 else -1
            vj = tuple(P[b][j] for b in range(4))
            if pos[j] in Xpos:
                here = {tuple(s * (Fraction(int(a == b)) - vj[b])
                              for b in range(4)) for a in (X,)}
            else:
                here = {tuple(s * (Fraction(int(a == b)) - vj[b])
                              for b in range(4)) for a in range(4)}
            allowed = here if allowed is None else allowed & here
            if not allowed:
                break
        Pv = [tuple(P[b][j] for b in range(4)) for j in range(n)]
        out.append((pos, sorted(allowed) if allowed else [], Pv))
    return g, n, out


def count2_class_exact(w, X, Delta):
    L = len(w)
    g, n, orbs = kernel_orbits_exact(w, X, Delta)
    sig = pair_sig(w)
    out = set()
    for combo in itertools.product(*[cs for _, cs, _ in orbs]):
        arr = [[0] * 4 for _ in range(L)]
        ok = True
        for (pos, _, Pv), c in zip(orbs, combo):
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
    return out, orbs


def block_C():
    lines = []
    for L in range(4, 8):
        groups = collections.defaultdict(set)
        for x in itertools.product(range(4), repeat=L):
            groups[pair_sig(x)].add(canon(x))
        mx = 0
        checked = 0
        maxorbit = 0
        ok = True
        for x in itertools.product(range(4), repeat=L):
            cnt = collections.Counter(x)
            twos = [a for a in cnt if cnt[a] == 2]
            if not twos:
                continue
            X = twos[0]
            pos = [i for i in range(L) if x[i] == X]
            Delta = (pos[1] - pos[0]) % L
            cls, orbs = count2_class_exact(x, X, Delta)
            g = math.gcd(Delta, L)
            ok &= cls == groups[pair_sig(x)]
            ok &= max(len(cs) for _, cs, _ in orbs) <= 2
            ok &= len(cls) <= 2 ** g
            if L // g % 2 == 1:
                ok &= len(cls) == 1
            maxorbit = max(maxorbit, max(len(cs) for _, cs, _ in orbs))
            checked += 1
            mx = max(mx, len(cls))
        check(ok, 'corrected count-2 kernel lister == brute force for all '
                  'count-2 words L=%d (%d words, max class %d, max per-orbit '
                  '%d; per-orbit <= 2, |class| <= 2^g, odd cofactor singleton) '
                  '(exact exhaustive)' % (L, checked, mx, maxorbit))
        lines.append((L, checked, mx))

    witnesses = {
        (12, (0, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 1)): 3,
        (16, (0, 1, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 1, 3, 1)): 4,
        (18, (0, 2, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2)): 6,
    }
    got = []
    for (L, wv), expected in witnesses.items():
        pos = [i for i in range(L) if wv[i] == 0]
        cls, _ = count2_class_exact(wv, 0, (pos[1] - pos[0]) % L)
        got.append(len(cls))
        check(len(cls) == expected,
              'count-2 witness L=%d has pair class %d (exact)' % (L, expected))

    rnd = random.Random(20261212)
    checked = enum = odd = 0
    maxorbit = 0
    ok = True
    for _ in range(120):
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
        g, n, orbs = kernel_orbits_exact(tuple(wv), X, Delta)
        checked += 1
        maxorbit = max(maxorbit, max(len(cs) for _, cs, _ in orbs))
        ok &= max(len(cs) for _, cs, _ in orbs) <= 2
        if n % 2 == 1:
            cls, _ = count2_class_exact(tuple(wv), X, Delta)
            ok &= cls == {canon(tuple(wv))}
            odd += 1
        elif g <= 6:
            cls, _ = count2_class_exact(tuple(wv), X, Delta)
            ok &= len(cls) <= 2 ** g
            enum += 1
    check(ok, 'random count-2 words L<=48: %d checked, max per-orbit %d, '
              'odd-cofactor singletons %d, full enumerations g<=6 %d all '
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
          'L=30 mates: |hat A\'| = |hat F_X| (equal autocorrelation), so every '
          'phase eps_k = hat A\'/hat F_X has |eps_k| = 1 (exact)')
    corr_ok = True
    uncorr_fail = []
    for b in range(4):
        Ab = ind(S, L, b)
        Apb = ind(S2, L, b)
        corr_ok &= polymul_mod(Apb, A, L) == polymul_mod(Ap, Ab, L)
        if Apb != Ab:
            uncorr_fail.append(b)
    check(corr_ok, 'L=30 mates: hat A\'_b = eps_k hat F_b for every letter b, '
                   'checked exactly as A\'_b * F_X = A\' * F_b in '
                   'Z[x]/(x^L-1) (exact)')
    check(uncorr_fail == [1, 2],
          'L=30 mates: the uncorrected display hat A\'_b = hat F_b fails for '
          'b=A,G (the phase eps_k is not 1) (exact)')


# --------------------------------------------------------- E. the constants
def C_of_r(r):
    alpha = Fraction(59, 56)
    return 4 * (2 * r * r * alpha ** (2 * r) + 2 * alpha ** r / 3)


def block_E():
    C9 = C_of_r(9)
    check(Fraction(1662) < C9 < Fraction(1663),
          'C(9) = %.6f in (1662,1663) (exact)' % float(C9))

    ok = True
    for L in (2, 3, 10, 100, 1600):
        sept = sum(4 ** r * L ** r for r in range(3, 10))
        ok &= sept <= Fraction(4, 3) * 4 ** 9 * L ** 9
    check(ok, 'T_sep <= M sum_{r=3}^9 4^r L^r <= (4/3) M 4^9 L^9 = '
              'O(M 4^9 L^9) for sample L (exact)')

    # M <= L^5, N_all = C(M,2) Q_L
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
    check(Fraction(47) <= 16 * 3 + (16 - Fraction(100, 69)) * Fraction(69, 100),
          'K=17: 47 <= 16t + (16 - 100/69) ln L, so '
          '160(t+47+(100/69)lnL) <= 160*17(t+lnL) (exact)')
    check(160 * 17 + 1663 * 27 <= 10 ** 5,
          '160*17 + 1663*27 = %d <= 10^5, and 10^5 = 10^13 * 10^-8, so '
          'C0 = 10^13 suffices with T_sep' % (160 * 17 + 1663 * 27))
    check(2 ** 44 >= 10 ** 13, '2^44 >= 10^13 (u = t+44 gives delta/C0)')

    # Corollary 5.4: M <= 2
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
    check(160 * 17 + 1663 * 25 <= 10 ** 5,
          '160*17 + 1663*25 = %d <= 10^5, so C0 = 10^13 also suffices for '
          'Corollary 5.4' % (160 * 17 + 1663 * 25))

    check(160 * 17 + 1663 * 16 <= 3 * 10 ** 4,
          'the audited note\'s displayed old check 160*17 + 1663*16 = %d '
          '<= 3*10^4 is still true but charges only log2(2M), not the '
          'fixed test family (superseded)' % (160 * 17 + 1663 * 16))

    # T_sep really dominates nL log L at the sharp scale for large L
    L = 1600
    n_max = 10 ** 13 * 15000 * L * (3 + 11)  # crude: N* <= 15000 L(t+lnL), lnL<11
    check(4 ** 9 * L ** 9 > n_max * L * 11,
          'at L=1600, T_sep >= 4^9 L^9 = %.3e > nL log2 L <= %.3e for '
          'n <= C0*15000 L(t+lnL), so O(nL log L) is not the right runtime'
          % (float(4 ** 9 * L ** 9), float(n_max * L * 11)))

    # coverage constants
    check(Fraction(4 * 10 ** 5) / Fraction(1, 10 ** 8) <= 3 * 10 ** 14 and
          125 * 24 * 10 ** 11 <= 3 * 10 ** 14 and
          125 * 2 * 10 ** 12 <= 3 * 10 ** 14,
          'C_BL = 3e14: 4 G_=/c_ = 4e13, 125*2.4e12 = 3e14 and '
          '125*2e12 = 2.5e14 are all <= C_BL (exact)')
    check(Fraction(350) / Fraction(1, 10 ** 8) == Fraction(35) * 10 ** 9,
          'near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)')
    check(125 * 2 ** 4140 <= 2 ** 4148 and 2 ** 4149 >= 2 ** 4148,
          'SHORT tag: 125*2^4140 <= 2^4148 <= 2^4149 = C (exact integers)')


# --------------------------------------------------------- F. convolution
def pair_counts(w):
    L = len(w)
    Q = [[[0] * 4 for _ in range(4)] for _ in range(L)]
    for d in range(L):
        for x in range(L):
            Q[d][w[x]][w[(x + d) % L]] += 1
    return Q


def conv(u, v):
    N = len(u)
    return [sum(u[x] * v[z - x] for x in range(N) if 0 <= z - x < N)
            for z in range(2 * N - 1)]


def embed(u, v):
    # S = s(u) . s(reverse(v)); A=0, C=1, G=2, T=3
    return ([0 if x else 1 for x in u] +
            [2 if y else 3 for y in reversed(v)])


def block_F():
    rnd = random.Random(506)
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
              'for 20 random u,v (exact)')
    u = [1, 0]
    c = conv(u, u)
    check(c[0] != c[2],
          'the "by symmetry u*v = v*u" step is false: u=v=[1,0] gives '
          '(u*v)(0)=1 != (u*v)(2)=0 (exact)')


def main():
    block_A_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if FAILURES:
        print('FAILED: %d checks failed' % len(FAILURES))
        return 1
    print('OK: all B=L repairs2 checks passed')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
