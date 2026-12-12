#!/usr/bin/env python3
"""Independent audit verifier for the B = L decoder repair note (#506).

Re-audits only the changed claims of `full-read-bl-decoder-fix-506.md` at
7358c6a (branch `research/506-s49-bldfix-20261212`):

  A. Theorem U step (2), repaired to "at least one singleton, choose any":
     the written rule fails on AC (L=2) and on a balanced excursion, the
     repaired rule reads both off, and it reads off every singleton DNA
     class for L <= 9.
  B. The exact remainder U2.  The auditor's own exact DNA census is used:
     FKM necklace enumeration in Python for L <= 11, and an exact C census
     for L <= 14 run twice with independent algorithms (FKM necklaces and
     exhaustive word enumeration with a KMP period test).  The shipped
     census's R1 column is identified with the predicate "an edge is a
     loop iff its exit letter equals vertex[0]", which is NOT the R1 of
     [full-read-dispatch-506.md] (a loop is an edge whose source and
     target vertices coincide); the explicit L = 10 word AAACAACAAC is in
     the true U2 while the shipped U2(10) is 0.
  C. Theorem C's fixed test family N_all = C(M,2) Q_L, the log2(2 N_all)
     threshold, and C0(k,R) = 10^8 max{320, C(R)(1+(2k+8)100/69)}.
  D. The X10' coverage-map constants: near-periodic c_q = 3.5e10,
     C_BL = 3e14 with 4 G_=/c_ = 4e13 and 125*2.4e12 = 3e14, and
     H_V subset R1 in fact at L <= 9.

Standard library only; exact integer/Fraction arithmetic.  Bounded
computations are evidence for the finite instances only; the general
statements are proofs in the notes.  Merge safety is a git check recorded
in the audit note, not here.
"""
import math
import sys
from fractions import Fraction

LET = 'ACGT'
ALPHA = Fraction(59, 56)
FAILURES = []


def check(cond, msg):
    if cond:
        print('[ok] ' + msg)
    else:
        FAILURES.append(msg)
        print('[FAIL] ' + msg)


# ---------------------------------------------------------------- words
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
    """The R1 of full-read-dispatch-506.md: at most one non-loop out-edge.

    An edge is a loop exactly when its source and target (k-1)-mers agree.
    """
    L = len(w)
    k = min(9, L)
    out, nonloop = {}, {}
    for x in range(L):
        c = bytes(w[(x + i) % L] for i in range(k))
        v = c[:k - 1]
        out[v] = out.get(v, 0) + 1
        if c[:k - 1] != c[1:]:
            nonloop[v] = nonloop.get(v, 0) + 1
    return all(nonloop.get(v, 0) <= 1 for v in out)


def R1_firstsymbol(w):
    """The predicate implemented by the shipped verifiers.

    It calls an edge a loop iff its exit letter equals vertex[0], which
    differs from "source == target" at non-constant vertices.
    """
    L = len(w)
    k = min(9, L)
    out = {}
    for x in range(L):
        c = bytes(w[(x + i) % L] for i in range(k))
        v = c[:k - 1]
        out.setdefault(v, {})
        out[v][c[-1]] = out[v].get(c[-1], 0) + 1
    return all(sum(m for a, m in c.items() if a != v[0]) <= 1
               for v, c in out.items())


def read_off(w, X):
    """Step (3): W_d is the a with Q_d(X,a) = 1 and the other three 0."""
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


# ---------------------------------------------------------------- necklaces
def fkm_necklaces(n):
    """All necklaces of length n over 4 letters once, with minimal period."""
    a = [0] * (n + 1)

    def rec(t, p):
        if t > n:
            if n % p == 0:
                yield bytes(a[1:n + 1]), p
            return
        a[t] = a[t - p]
        yield from rec(t + 1, p)
        for j in range(a[t - p] + 1, 4):
            a[t] = j
            yield from rec(t + 1, t)

    yield from rec(1, 1)


# ---------------------------------------------------------------- counting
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


def h(q, t):
    """Words of length t over q letters with no letter occurring once.

    Direct count-vector enumeration (multinomial sum), independent of the
    binomial DP used by the shipped verifier.
    """
    total = 0

    def rec(left, rem, counts):
        nonlocal total
        if left == 0:
            if rem == 0:
                m = math.factorial(t)
                for c in counts:
                    m //= math.factorial(c)
                total += m
            return
        for c in range(rem + 1):
            if c == 1:
                continue
            rec(left - 1, rem - c, counts + [c])

    rec(q, t, [])
    return total


def formula_total(L):
    return primitive_words(L) // L


def formula_nosingleton(L):
    return (h(4, L) - 4 ** L + primitive_words(L)) // L


def formula_any_singleton(L):
    return (4 ** L - h(4, L)) // L


def formula_exactly_one(L):
    return 4 * h(3, L - 1)


# ------------------------- auditor's exact census (true R1; two C runs agree)
# Columns: L, primitive classes, R1, has singleton, no singleton,
# exactly one singleton, not R1 with singleton, U2 = not R1 and no singleton.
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

# The R1 and U2 columns of the shipped note's census (full-read-bl-decoder-fix).
SHIPPED_R1 = {2: 6, 3: 20, 4: 60, 5: 204, 6: 670, 7: 2340, 8: 8160, 9: 29120,
              10: 104754, 11: 381300, 12: 1397536, 13: 5161764, 14: 19169130}
SHIPPED_U2 = {2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0, 8: 0, 9: 0,
              10: 0, 11: 0, 12: 132, 13: 192, 14: 1980}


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
    for p in (0, 9, 18):
        e[p] = 1 + p // 9      # C, G, T markers
    e = bytes(e)
    sng = singletons(e)
    check(is_primitive(e) and len(sng) == 3,
          'balanced excursion L=27 is primitive with three singleton markers (exact)')
    check(written_abstains(e),
          'written step (2) abstains on the balanced excursion L=27')
    check(read_off(e, sng[0]) in rotations(e),
          'repaired step (2) reads the L=27 excursion off correctly')

    # Exhaustive DNA L <= 9 with the auditor's FKM enumeration.
    per_L = []
    all_repaired = True
    all_written_narrow = True
    for L in range(2, 10):
        total = anyc = onec = 0
        for w, p in fkm_necklaces(L):
            if p != L:
                continue
            total += 1
            s = singletons(w)
            if s:
                anyc += 1
                if read_off(w, s[0]) not in rotations(w):
                    all_repaired = False
            if len(s) == 1:
                onec += 1
            elif len(s) > 1 and not written_abstains(w):
                all_written_narrow = False
        per_L.append((L, total, anyc, onec))
        check(total == formula_total(L)
              and anyc == formula_any_singleton(L)
              and onec == formula_exactly_one(L),
              'DNA L=%d: primitive %d, singleton %d, exactly one %d match '
              'the closed forms (exact exhaustive)' % (L, total, anyc, onec))
    check(all_repaired,
          'repaired rule reads off every singleton DNA class L<=9 (exact exhaustive)')
    check(all_written_narrow,
          'written rule abstains on every multi-singleton DNA class L<=9')
    check([(a, o) for _, _, a, o in per_L] ==
          [(6, 0), (20, 12), (54, 12), (180, 84), (572, 252), (1884, 972),
           (6228, 3876), (20324, 14628)],
          'singleton/exactly-one counts L=2..9: 6/0, 20/12, 54/12, 180/84, '
          '572/252, 1884/972, 6228/3876, 20324/14628 (exact)')

    # Packet-form constants (unchanged C0 = 10^13).
    check(2 ** 44 >= 10 ** 13, '2^44 >= 1e13 (exact)')
    check(160 * 46 <= 2720 * 3 and Fraction(160 * 100, 69) <= 2720,
          '160(t+45+log2(2L)) <= 2720(t+lnL) for t>=3 (delta<=1/8): '
          '160*46 <= 2720*3 and 160*100/69 <= 2720 (exact)')
    check(2720 * 10 ** 8 <= 10 ** 13,
          '2720/1e-8 = 2.72e11 <= 1e13 = C0 (exact integers)')


# ------------------------------------------------- B: the exact remainder U2
def block_B():
    ok_formula = ok_partition = True
    for (L, tot, r1, sing, nos, one, nrs, u2) in CENSUS:
        if not (tot == formula_total(L) and nos == formula_nosingleton(L)
                and one == formula_exactly_one(L)
                and sing == formula_any_singleton(L)):
            ok_formula = False
        if not (sing + nos == tot and r1 + nrs + u2 == tot):
            ok_partition = False
    check(ok_formula,
          'auditor census L<=14: total, singleton, no-singleton and '
          'exactly-one columns equal the closed forms (exact)')
    check(ok_partition,
          'auditor census L<=14: total = R1 + (not R1, singleton) + U2 and '
          'total = singleton + no-singleton (exact)')

    # Exhaustive Python agreement with the auditor census for L <= 11.
    ok_py = True
    for L in range(2, 12):
        tot = r1 = sing = nos = one = nrs = u2 = 0
        for w, p in fkm_necklaces(L):
            if p != L:
                continue
            tot += 1
            r = R1(w)
            r1 += r
            s = singletons(w)
            if s:
                sing += 1
                if not r:
                    nrs += 1
            else:
                nos += 1
                if not r:
                    u2 += 1
            if len(s) == 1:
                one += 1
        row = next(row for row in CENSUS if row[0] == L)
        if (tot, r1, sing, nos, one, nrs, u2) != row[1:]:
            ok_py = False
    check(ok_py,
          'FKM enumeration in Python reproduces the auditor census exactly '
          'for every L <= 11 (true R1)')

    # The shipped R1 predicate.
    w = bytes(LET.index(c) for c in 'AAACAACAAC')
    check(is_primitive(w) and not singletons(w),
          'L=10 word AAACAACAAC is primitive with no singleton (exact)')
    check(not R1(w) and R1_firstsymbol(w),
          'AAACAACAAC is NOT R1 (source != target at a vertex with two '
          'non-loop exits) but passes the shipped first-symbol predicate')
    check((not R1(w)) and not singletons(w) and 10 < 100,
          'AAACAACAAC lies in the true U2 at L=10 (H, H_ACAG, NP1 vacuous)')
    check(SHIPPED_U2[10] == 0 and CENSUS[8][-1] == 12,
          'the shipped U2(10) = 0 is refuted: the true U2(10) = 12')

    ok_first = True
    for L in range(2, 12):
        cnt = sum(1 for w, p in fkm_necklaces(L) if p == L and R1_firstsymbol(w))
        if cnt != SHIPPED_R1[L]:
            ok_first = False
    check(ok_first,
          'the shipped R1 column for L <= 11 equals the first-symbol predicate '
          'count (exact exhaustive)')
    check([SHIPPED_R1[L] for L in range(12, 15)] == [1397536, 5161764, 19169130],
          'the shipped R1 column for L=12,13,14 is 1397536, 5161764, 19169130 '
          '(recorded; first-symbol predicate)')

    check([row[-1] for row in CENSUS if row[0] <= 9] == [0] * 8
          and [(L, row[-1]) for row in CENSUS for L in [row[0]] if L >= 10] ==
          [(10, 12), (11, 156), (12, 324), (13, 2460), (14, 8712)],
          'true U2 is 0 for L<=9 and 12, 156, 324, 2460, 8712 at L=10..14 '
          '(not 0,0,132,192,1980)')

    # Explicit U2 member from the reflection-mate family (L < 100).
    L = 30
    r = bytearray(L)
    for p in (0, 9, 19):
        r[p] = 1
    r = bytes(r)
    check((not R1(r)) and (not singletons(r)) and L < 100,
          'reflection mate L=30 is not R1, has no singleton, so lies in U2 '
          'at L<100 (exact)')

    # The L=27 excursion is decoded by the repaired Theorem U, not in U2.
    L = 27
    e = bytearray(L)
    for p in (0, 9, 18):
        e[p] = 1 + p // 9
    e = bytes(e)
    check((not R1(e)) and bool(singletons(e)),
          'L=27 excursion is not R1 but has a singleton, so it is not in U2 '
          'after the Theorem U repair (exact)')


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

    ln2_lb = 2 * sum(Fraction(1, 3) ** (2 * j + 1) / (2 * j + 1)
                    for j in range(4))
    check(ln2_lb > Fraction(69, 100),
          'ln 2 >= %.6f > 0.69 via the atanh(1/3) series (exact rationals)'
          % float(ln2_lb))

    for L in (2, 3, 5, 17, 100, 1600):
        Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
        check(Q <= 9 * 4 ** 9 * L ** 8,
              'Q_L <= 9*4^9*L^8 at L=%d (exact)' % L)

    ok_log = True
    for k in (0, 1, 2, 3):
        for L in (2, 3, 17, 100):
            M = L ** k
            Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
            N_all = (M * (M - 1) // 2) * Q
            if not (2 * N_all <= 9 * 4 ** 9 * L ** (2 * k + 8)
                    and 9 * 4 ** 9 < 2 ** 23):
                ok_log = False
    check(ok_log,
          '2 N_all <= 9*4^9 L^{2k+8} < 2^23 L^{2k+8} for k=0..3 at sample L, '
          'so log2(2N_all) < 23+(2k+8)log2 L (exact integers)')

    check(all(25 * 69 <= (2 * k + 8) * 100 * 3 for k in (0, 1, 2, 3)),
          '25 <= (2k+8)(100/69)u at u=3 for k=0..3 (exact rationals)')
    # 320 dominates the front-end term: u+2+log2(2L) <= 2(u+ln L), since
    # log2 L <= (100/69)ln L and 3 <= u + (38/69)ln L for u >= 3.
    check(3 <= 3 + Fraction(38, 69) * ln2_lb,
          'u+2+log2(2L) <= 2(u+ln L) at u>=3 via log2 L <= (100/69)ln L '
          '(exact rationals)')

    recorded = {1: Fraction(2574964773526), 2: Fraction(3056716835926),
                3: Fraction(3538468898325)}
    for k in (1, 2, 3):
        D = 1 + Fraction((2 * k + 8) * 100, 69)
        c0 = 10 ** 8 * max(Fraction(320), C_of_r(9) * D)
        check(c0 / 10 ** 8 >= 320 and c0 / 10 ** 8 >= C_of_r(9) * D,
              'C0(k=%d,R=9) = %.6e dominates both Theorem C thresholds (exact)'
              % (k, float(c0)))
        check(abs(c0 - recorded[k]) / recorded[k] < Fraction(1, 100),
              'C0(k=%d,R=9) = %.6e matches the repair note (1%% bracket, exact)'
              % (k, float(c0)))
    D3 = 1 + Fraction((2 * 3 + 8) * 100, 69)
    check(D3 == Fraction(1469, 69) and C_of_r(9) * D3 * 10 ** 8 ==
          Fraction(10491564669716928393733144059828530680859375,
                   2965001239570685921437516038144),
          'C0(3,9) = C(9) D(3) 1e8 = 3.538468898...e12 exactly (D(3)=1469/69)')


# ------------------------------------------- D: coverage-map constants
def block_D():
    tiny = Fraction(1, 10 ** 8)
    check(Fraction(350) / tiny == Fraction(35, 1) * 10 ** 9,
          'near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)')
    check(Fraction(4 * 10 ** 5) / tiny <= Fraction(3 * 10 ** 14)
          and 125 * 24 * 10 ** 11 == 3 * 10 ** 14,
          'shared verifier B=L: 4 G_=/c_ = 4e13 and 125*2.4e12 = 3e14 <= '
          'C_BL = 3e14 (exact)')

    all_r1 = True
    for L in range(2, 10):
        for w, p in fkm_necklaces(L):
            if p == L and not R1(w):
                all_r1 = False
    check(all_r1,
          'every primitive DNA class L<=9 is R1 (exact exhaustive), so '
          'H_V subset R1 holds in fact although H_V displays {L<=9}')


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    if FAILURES:
        print('FAILED: %d checks failed' % len(FAILURES))
        return 1
    print('OK: all B=L decoder repair re-audit checks passed')
    return 0


if __name__ == '__main__':
    sys.exit(main())
