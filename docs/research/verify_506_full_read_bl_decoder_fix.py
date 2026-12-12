#!/usr/bin/env python3
"""Finite verifier for docs/research/full-read-bl-decoder-fix-506.md (#506).

Checks the four repairs of the repair note exactly, where finite:

  A. Theorem U step (2): the written "exactly one singleton" rule fails on
     AC (L=2) and on a balanced excursion (L=27); the repaired "at least
     one, choose any" rule reads both off.  Exhaustive DNA census L<=9:
     singleton counts match the closed forms and the audit's L<=8 table.
  B. The exact remainder U2: the recorded L<=14 census (separate exact C
     run; the exhaustive part L<=9 is reproduced here) is checked against
     independent closed-form counts and the exact partition
     total = R1 + (not R1, singleton) + U2.  U2 is empty for L<=11 and
     132/192/1980 at L=12/13/14.  Explicit U2 members and the L=27
     excursion are checked.
  C. Theorem C repair: N_all = C(M,2) Q_L, the log bound
     log2(2N_all) < 23 + (2k+8) log2 L for M <= L^k, and the restated
     constant C0(k,R) = 10^8 max(320, C(R)(1+(2k+8)100/69)).
  D. Coverage-map constants: near-periodic c_q = 3.5e10, shared-verifier
     C_BL = 3e14, and H_V subset R1 in fact at L<=9.

Standard library only.  Exact integer/Fraction arithmetic throughout.
Bounded computations are evidence for the finite instances only; the
general statements are proofs in the note.  The exhaustive DNA census to
L=14 quoted in the note was run with a separate exact C program (Duval
necklace enumeration, minimal-period filter, de Bruijn R1 check, singleton
check); this script reproduces it exhaustively only to L=9 (speed) and
cross-checks the recorded census against closed forms for every L<=14.
"""
import math
import sys
from fractions import Fraction
from itertools import product

LET = 'ACGT'
ALPHA = Fraction(59, 56)
BETA = Fraction(29, 813)
FAILURES = []


def check(cond, msg):
    if cond:
        print('[ok] ' + msg)
    else:
        FAILURES.append(msg)
        print('[FAIL] ' + msg)


# ---------------------------------------------------------------- helpers
def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def is_primitive(w):
    return len(set(rotations(w))) == len(w)


def singletons(w):
    c = [0] * 4
    for x in w:
        c[x] += 1
    return [a for a in range(4) if c[a] == 1]


def R1(w):
    """Every vertex of the k_s-de Bruijn multigraph has <= 1 non-loop exit."""
    L = len(w)
    k = min(9, L)
    out = {}
    for x in range(L):
        e = bytes(w[(x + i) % L] for i in range(k))
        out.setdefault(e[:k - 1], {})
        out[e[:k - 1]][e[-1]] = out[e[:k - 1]].get(e[-1], 0) + 1
    return all(sum(m for a, m in c.items() if a != v[0]) <= 1
               for v, c in out.items())


def W_d(w, d, ka):
    L = len(w)
    pw = [BETA ** h for h in range(ka + 1)]
    total = Fraction(0)
    for x in range(L):
        h = sum(1 for i in range(ka) if w[(x + i) % L] != w[(x + d + i) % L])
        total += pw[h]
    return total


def satisfies_H(w):
    L = len(w)
    ka = max(1, math.ceil(math.log(L)))
    return max(W_d(w, d, ka) for d in range(1, L)) <= Fraction(L, 10)


def read_off(w, X):
    """Step (3): W_d = the a with Q_d(X,a)=1 and the other three 0."""
    L = len(w)
    rec = bytearray()
    for d in range(L):
        hit = []
        for a in range(4):
            q = sum(1 for x in range(L) if w[x] == X and w[(x + d) % L] == a)
            other = all(sum(1 for x in range(L)
                            if w[x] == X and w[(x + d) % L] == b) == 0
                        for b in range(4) if b != a)
            if q == 1 and other:
                hit.append(a)
        if len(hit) != 1:
            return None
        rec.append(hit[0])
    return bytes(rec)


def written_abstains(w):
    return len(singletons(w)) != 1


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


# h[q][t]: words of length t over q letters with no letter exactly once
HMAX = 14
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


def primitive_classes(L):
    """Canonical rotation representatives of primitive DNA words, L <= 9."""
    for tup in product(range(4), repeat=L):
        w = bytes(tup)
        if min(rotations(w)) != w:
            continue
        if not is_primitive(w):
            continue
        yield w


# ------------------------------------------------- A: Theorem U step (2)
def block_A():
    w = bytes([0, 1])          # AC
    check(is_primitive(w) and len(singletons(w)) == 2,
          'L=2, S=AC is primitive with two letters of multiplicity 1 (exact)')
    check(written_abstains(w),
          'written step (2) ("exactly one") abstains on AC')
    check(read_off(w, singletons(w)[0]) in rotations(w),
          'repaired step (2) (pick any singleton) reads AC off correctly')

    L = 27
    e = bytearray(L)
    e[0], e[9], e[18] = 1, 2, 3
    e = bytes(e)
    sng = singletons(e)
    check(is_primitive(e) and len(sng) == 3,
          'balanced excursion L=27 has three singleton markers (exact)')
    check(written_abstains(e),
          'written step (2) abstains on the balanced excursion L=27')
    check(read_off(e, sng[0]) in rotations(e),
          'repaired step (2) reads the L=27 excursion off correctly')

    per_L = []
    all_repaired_ok = True
    all_written_exactly_one = True
    for L in range(2, 10):
        total = anyc = onec = 0
        for w in primitive_classes(L):
            total += 1
            s = singletons(w)
            if s:
                anyc += 1
                if read_off(w, s[0]) not in rotations(w):
                    all_repaired_ok = False
            if len(s) == 1:
                onec += 1
            elif len(s) > 1 and not written_abstains(w):
                all_written_exactly_one = False
        per_L.append((L, total, anyc, onec))
        check(total == formula_total(L)
              and anyc == formula_any_singleton(L)
              and onec == formula_exactly_one(L),
              'DNA L=%d: primitive %d, singleton %d, exactly one %d '
              'matches the closed forms (exact exhaustive)'
              % (L, total, anyc, onec))
    check(all_repaired_ok,
          'repaired rule reads off every singleton DNA class L<=9 (exact exhaustive)')
    check(all_written_exactly_one,
          'written rule abstains on every multi-singleton DNA class L<=9 '
          '(so it covers at most the exactly-one column)')
    check(all(o < a for _, _, a, o in per_L),
          'DNA L=2..9: singleton classes outnumber exactly-one classes '
          '(%s)' % ', '.join('L=%d:%d/%d' % (L, a, o) for L, _, a, o in per_L))
    check([(a, o) for L, _, a, o in per_L[:7]] ==
          [(6, 0), (20, 12), (54, 12), (180, 84), (572, 252), (1884, 972),
           (6228, 3876)],
          'L=2..8 singleton/exactly-one counts equal the audit census '
          '(6/0, 20/12, 54/12, 180/84, 572/252, 1884/972, 6228/3876)')


# ------------------------------------------------- B: the exact remainder U2
# Recorded output of the separate exact C census (2026-12-12):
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
    (10, 104754, 104754, 65196, 39558, 51948, 0, 0),
    (11, 381300, 381300, 205836, 175464, 175836, 0, 0),
    (12, 1397740, 1397536, 641444, 756296, 574740, 72, 132),
    (13, 5162220, 5161764, 1978836, 3183384, 1832436, 264, 192),
    (14, 19172790, 19169130, 6058428, 13114362, 5740188, 1680, 1980),
]


def block_B():
    ok_formula = True
    ok_partition = True
    ok_no_sing_plus = True
    for (L, tot, r1, sing, nos, one, nrs, u2) in CENSUS:
        if not (tot == formula_total(L)
                and nos == formula_nosingleton(L)
                and one == formula_exactly_one(L)
                and sing == formula_any_singleton(L)):
            ok_formula = False
        if not (sing + nos == tot and nrs + u2 == tot - r1):
            ok_partition = False
        if not (u2 == tot - r1 - nrs):
            ok_no_sing_plus = False
        if L <= 9:
            py = {'total': 0, 'r1': 0, 'sing': 0, 'nos': 0, 'one': 0,
                  'nrs': 0, 'u2': 0}
            for w in primitive_classes(L):
                py['total'] += 1
                r = R1(w)
                py['r1'] += r
                s = singletons(w)
                if s:
                    py['sing'] += 1
                else:
                    py['nos'] += 1
                if len(s) == 1:
                    py['one'] += 1
                if not r and s:
                    py['nrs'] += 1
                if not r and not s:
                    py['u2'] += 1
            if (py['total'], py['r1'], py['sing'], py['nos'], py['one'],
                    py['nrs'], py['u2']) != (tot, r1, sing, nos, one, nrs, u2):
                ok_partition = False
    check(ok_formula,
          'L<=14 census: totals, no-singleton, singleton and exactly-one '
          'columns equal the closed forms (recorded exact C run)')
    check(ok_partition and ok_no_sing_plus,
          'L<=14 census: exact partition total = R1 + (not R1, singleton) + U2, '
          'and U2 = total - R1 - (not R1, singleton); exhaustive Python agrees at L<=9')
    check([u for (L, _, _, _, _, _, _, u) in CENSUS if L <= 11] == [0] * 10
          and [(L, u) for (L, _, _, _, _, _, _, u) in CENSUS if L >= 12] ==
          [(12, 132), (13, 192), (14, 1980)],
          'U2 is empty for L<=11 and equals 132, 192, 1980 at L=12,13,14 '
          '(exact census)')

    # explicit instances
    L = 27
    e = bytearray(L)
    e[0], e[9], e[18] = 1, 2, 3
    e = bytes(e)
    in_u2 = (not R1(e)) and (L < 100 or not satisfies_H(e)) and not singletons(e)
    check((not R1(e)) and (not satisfies_H(e)) and bool(singletons(e))
          and not in_u2,
          'L=27 excursion: not R1, not (H), has a singleton, so it is NOT in '
          'U2 under the repaired theorem (exact)')

    L = 30
    r = bytearray(L)
    for p in (0, 9, 19):
        r[p] = 1
    r = bytes(r)
    check((not R1(r)) and (not satisfies_H(r)) and not singletons(r),
          'reflection mate L=30: not R1, not (H), no singleton (exact)')
    check(not R1(r) and (L < 100) and not singletons(r),
          'reflection mate L=30 lies in U2 (other classes vacuous at L<100) '
          '(exact)')

    L = 1600
    d = bytearray(L)
    pos = L // 8 + 4
    for mk in (1, 2, 3):
        d[pos], d[pos + 1] = mk, mk
        pos += L // 8 + 6
    d = bytes(d)
    ka = max(1, math.ceil(math.log(L)))
    check((not R1(d)) and not singletons(d) and W_d(d, 1, ka) > Fraction(L, 10),
          'doubled excursion L=1600: not R1, no singleton, W_1 > L/10 so '
          'not (H) (exact Fraction)')


# --------------------------------------- C: Theorem C constants and bound
def C_of_r(r):
    return 4 * (2 * r * r * ALPHA ** (2 * r) + 2 * ALPHA ** r / 3)


def block_C():
    check(Fraction(42) < C_of_r(2) < Fraction(43) and C_of_r(2) < 160,
          'C(2)=%.4f in (42,43) and < 160 (exact)' % float(C_of_r(2)))
    check(Fraction(101) < C_of_r(3) < Fraction(102),
          'C(3)=%.4f in (101,102) (exact)' % float(C_of_r(3)))
    check(Fraction(197) < C_of_r(4) < Fraction(198),
          'C(4)=%.4f in (197,198) (exact)' % float(C_of_r(4)))
    check(Fraction(1662) < C_of_r(9) < Fraction(1663) and C_of_r(9) < 100000,
          'C(9)=%.4f in (1662,1663) and < 1e5 (exact)' % float(C_of_r(9)))
    check(all(C_of_r(r) < C_of_r(r + 1) for r in range(2, 9)),
          'C(r) increasing for 2 <= r <= 9 (exact)')

    # ln 2 >= 0.69: ln 2 = 2 atanh(1/3) = 2 sum_{j>=0} (1/3)^{2j+1}/(2j+1),
    # and the j=0..3 partial sum is a lower bound (positive terms).
    ln2_lb = 2 * sum(Fraction(1, 3) ** (2 * j + 1) / (2 * j + 1)
                    for j in range(4))
    check(ln2_lb > Fraction(69, 100),
          'ln 2 >= %.6f > 0.69 via the atanh(1/3) series (exact rationals)'
          % float(ln2_lb))

    for L in (2, 3, 5, 17, 100, 1600):
        Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
        check(Q <= 9 * 4 ** 9 * L ** 8,
              'Q_L <= 9*4^9*L^8 at L=%d (exact)' % L)

    check(2 ** 44 >= 10 ** 13, '2^44 >= 1e13 (exact)')
    check(160 * 46 <= 2720 * 3 and Fraction(160 * 100, 69) <= 2720,
          '160(t+45+log2(2L)) <= 2720(t+lnL) for t>=3: 160*46 <= 2720*3 and '
          '160*100/69 <= 2720 (exact rationals)')
    check(2720 * 10 ** 8 <= 10 ** 13,
          '2720/1e-8 = 2.72e11 <= 1e13 = C0 (exact integers)')

    ok_log = True
    for k in (0, 1, 2, 3):
        for L in (2, 3, 17, 100):
            M = L ** k
            Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
            N_all = (M * (M - 1) // 2) * Q
            # 2 N_all <= 9*4^9 L^{2k+8} < 2^23 L^{2k+8}
            if not (2 * N_all <= 9 * 4 ** 9 * L ** (2 * k + 8)
                    and 9 * 4 ** 9 < 2 ** 23):
                ok_log = False
    check(ok_log,
          '2 N_all <= 9*4^9 L^{2k+8} < 2^23 L^{2k+8} for k=0..3 at sample L '
          '(hence log2(2N_all) < 23+(2k+8)log2 L) (exact integers)')

    ok_u = all(25 * 69 <= (2 * k + 8) * 100 * 3 for k in (0, 1, 2, 3))
    check(ok_u,
          'u+25 <= D(k)u at u=3: 25 <= (2k+8)(100/69)*3 for k=0..3 '
          '(exact rationals)')

    recorded = {1: Fraction(2574964773526), 2: Fraction(3056716835926),
                3: Fraction(3538468898325)}
    for k in (1, 2, 3):
        D = 1 + Fraction((2 * k + 8) * 100, 69)
        c0 = 10 ** 8 * max(Fraction(320), C_of_r(9) * D)
        check(c0 * Fraction(1, 10 ** 8) >= 320
              and c0 * Fraction(1, 10 ** 8) >= C_of_r(9) * D,
              'C0(k=%d,R=9) = %.6e dominates both repaired Theorem C '
              'thresholds (exact)' % (k, float(c0)))
        check(abs(c0 - recorded[k]) / recorded[k] < Fraction(1, 100),
              'C0(k=%d,R=9) = %.6e matches the note (1%% bracket, exact)'
              % (k, float(c0)))


# ------------------------------------------- D: coverage-map constants
def block_D():
    tiny = Fraction(1, 10 ** 8)
    check(Fraction(350) / tiny == Fraction(35, 1) * 10 ** 9,
          'near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)')
    check(Fraction(4 * 10 ** 5) / tiny <= Fraction(3 * 10 ** 14)
          and 125 * 24 * 10 ** 11 <= 3 * 10 ** 14,
          'shared verifier B=L: 4 G_=/c_ = 4e13 and 125*2.4e12 = 3e14 '
          'are <= C_BL = 3e14 (exact)')

    all_r1 = True
    for L in range(2, 10):
        for w in primitive_classes(L):
            if not R1(w):
                all_r1 = False
    check(all_r1,
          'every primitive DNA class L<=9 is R1 (exact exhaustive), so '
          'H_V subset R1 holds in fact although the displayed H_V has a '
          '{L<=9} term')


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    if FAILURES:
        print('FAILED: %d checks failed' % len(FAILURES))
        return 1
    print('OK: all B=L decoder repair checks passed')
    return 0


if __name__ == '__main__':
    sys.exit(main())
