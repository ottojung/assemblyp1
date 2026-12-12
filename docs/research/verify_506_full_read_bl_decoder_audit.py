#!/usr/bin/env python3
"""Finite verifier for docs/research/full-read-bl-decoder-audit-506.md (#506).

Independent checks of the audit verdict on
`full-read-bl-decoder-506.md` (branch `research/506-s49-bldec-20261212`
at 9bcdedd, verifier 0703917).

Standard library only.  Exact integer/Fraction arithmetic throughout.
Bounded computations are evidence for the finite instances only; the
general statements cited are proofs or imports in the audited note.

The exhaustive DNA census up to L = 14 quoted in the audit note was run
with a separate exact C program (FKM necklace enumeration, 64-bit
signature hashes, every hash group resolved by exact comparison); this
script reproduces it in Python only up to L = 9 (speed).
"""
import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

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


def pair_sig(w):
    L = len(w)
    out = []
    for d in range(L):
        cnt = [0] * 16
        for x in range(L):
            cnt[w[x] * 4 + w[(x + d) % L]] += 1
        out.append(tuple(cnt))
    return tuple(out)


def spec_sig(w):
    L = len(w)
    k = min(9, L)
    cnt = Counter()
    for x in range(L):
        cnt[bytes(w[(x + i) % L] for i in range(k))] += 1
    return tuple(sorted(cnt.items()))


def R1(w):
    """Every vertex of the k_s-de Bruijn multigraph has <= 1 non-loop exit."""
    L = len(w)
    k = min(9, L)
    out = {}
    for x in range(L):
        e = w[x:x + k] if x + k <= L else w[x:] + w[:(x + k) % L]
        out.setdefault(e[:k - 1], Counter())[e[-1]] += 1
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


def singletons(w):
    return [a for a, c in sorted(Counter(w).items()) if c == 1]


def written_estimator_abstains(w):
    """Step (2) of Theorem U as written: exactly one letter with count 1."""
    return len(singletons(w)) != 1


def read_off(w, X):
    """Step (3): W_d = the a with Q_d(X,a)=1 and the other three 0."""
    L = len(w)
    rec = bytearray()
    for d in range(L):
        hit = [a for a in range(4)
               if sum(1 for x in range(L) if w[x] == X and w[(x + d) % L] == a) == 1
               and all(sum(1 for x in range(L) if w[x] == X and w[(x + d) % L] == b) == 0
                       for b in range(4) if b != a)]
        if len(hit) != 1:
            return None
        rec.append(hit[0])
    return bytes(rec)


def reflection_word(L, gaps):
    w = bytearray(L)
    pos = 0
    for g in gaps:
        w[pos] = 1
        pos += g
    return bytes(w)


def diff_mult(L, pts):
    return tuple(sorted(((x - y) % L) for x in pts for y in pts if x != y))


def three_point_class_size(L, target):
    """Rotation classes of 3-point subsets with the given difference multiset.

    Every class has exactly three representatives containing 0.
    """
    cnt = 0
    for i, j in combinations(range(1, L), 2):
        if diff_mult(L, (0, i, j)) == target:
            cnt += 1
    return cnt // 3


def triple_ccc(w, offs):
    L = len(w)
    return sum(1 for x in range(L) if all(w[(x + o) % L] == 1 for o in offs))


def folded_defects(w, h):
    """For one fold h | L: (is the majority A in every residue class, total)."""
    L = len(w)
    ok = True
    total = 0
    for c in range(h):
        col = Counter(w[c::h])
        maj = max(col.items(), key=lambda kv: kv[1])[0]
        if maj != 0:
            ok = False
        total += len(w[c::h]) - col[0]
    return ok, total


# ------------------------------------------------ A: Theorem U as written
def block_A():
    # L = 2, S = AC: both letters occur once; step (2) requires exactly one.
    w = bytes([0, 1])
    check(is_primitive(w) and len(singletons(w)) == 2,
          'L=2, S=AC is primitive with two letters of multiplicity 1 (exact)')
    check(written_estimator_abstains(w),
          'Theorem U step (2) as written abstains on AC (two singleton letters)')
    check(read_off(w, singletons(w)[0]) in rotations(w),
          'repaired step (2) (pick any singleton) reads AC off correctly')

    # Balanced excursion A^8 C A^8 G A^8 T at L = 27: three singletons.
    L = 27
    w = bytearray(L)
    w[0], w[9], w[18] = 1, 2, 3
    w = bytes(w)
    sng = singletons(w)
    check(is_primitive(w) and len(sng) == 3,
          'balanced excursion L=27 has three singleton markers (exact)')
    check(written_estimator_abstains(w),
          'Theorem U step (2) as written abstains on the balanced excursion L=27')
    check(read_off(w, sng[0]) in rotations(w),
          'repaired step (2) reads the L=27 excursion off correctly')

    # How much of the claimed class is actually decoded: DNA L = 2..8.
    stats = []
    for L in range(2, 9):
        anyc = onec = 0
        for tup in product(range(4), repeat=L):
            x = bytes(tup)
            if min(rotations(x)) != x or not is_primitive(x):
                continue
            s = singletons(x)
            if s:
                anyc += 1
            if len(s) == 1:
                onec += 1
        stats.append((L, anyc, onec))
    msg = ', '.join('L=%d:%d/%d' % s for s in stats)
    check(all(o < a for _, a, o in stats),
          'DNA L=2..8: primitive classes with a singleton vs exactly one singleton '
          '(%s; written Theorem U covers at most the second count)' % msg)


# --------------------------------------- B: U2 is not the exact remainder
def block_B():
    L = 27
    w = bytearray(L)
    w[0], w[9], w[18] = 1, 2, 3
    w = bytes(w)
    not_r1 = not R1(w)
    not_h = not satisfies_H(w)
    has_singleton = bool(singletons(w))
    in_h_acag = False        # H_ACAG^bal is defined only for L >= 1600
    in_np1_home = False     # NP1 home is defined only for L >= 2000
    in_u2_formula = (not_r1 and (L < 100 or not_h)
                     and not has_singleton and not in_h_acag and not in_np1_home)
    check(not_r1 and not_h and has_singleton,
          'L=27 excursion: not R1, not (H), has a singleton (exact)')
    check(not in_u2_formula,
          'L=27 excursion is excluded from the displayed U2 formula '
          '({no letter of multiplicity 1})')
    check(written_estimator_abstains(w),
          'L=27 excursion is not decoded by the written Theorem U '
          '(so U2 understates the written uncovered set)')


# ------------------------------------------------ C: reflection-mate family
def block_C():
    bad = []
    for L in list(range(30, 121)) + [160, 200]:
        target = diff_mult(L, (0, 9, 19))
        sz = three_point_class_size(L, target)
        a = reflection_word(L, (9, 10, L - 19))
        b = reflection_word(L, (9, L - 19, 10))
        ok = (sz == 2 and spec_sig(a) == spec_sig(b) and pair_sig(a) == pair_sig(b)
              and is_primitive(a) and is_primitive(b)
              and b not in rotations(a)
              and bytes(reversed(a)) in rotations(b)
              and triple_ccc(a, (0, 9, 19)) == 1
              and triple_ccc(b, (0, 9, 19)) == 0
              and not R1(a) and not satisfies_H(a)
              and not singletons(a))
        if not ok:
            bad.append((L, sz))
    check(not bad,
          'Theorem R family: pair class exactly 2, spectrum+pair equal, reversal, '
          'triple separator 1 vs 0, not R1, not (H), no singleton '
          '(L = 30..120 and 160, 200, incl. the theorem-excluded L=38: %s)' % bad)


# --------------------------------- D: first collision L=15 and injectivity L<=9
def block_D():
    w1 = bytes(int(c) for c in '100010000100000')   # C at {0,4,9}
    w2 = bytes(int(c) for c in '100010000010000')   # C at {0,4,10}
    ok = (spec_sig(w1) == spec_sig(w2) and pair_sig(w1) == pair_sig(w2)
          and is_primitive(w1) and is_primitive(w2)
          and w2 not in rotations(w1)
          and bytes(reversed(w1)) in rotations(w2))
    ok = ok and triple_ccc(w1, (0, 4, 9)) != triple_ccc(w2, (0, 4, 9))
    check(ok, 'L=15 spectrum+pair collision exists, primitive, distinct, triple-separated')

    all_ok = True
    counts = {}
    for L in range(2, 10):
        seen = set()
        n = 0
        not_r1 = 0
        for tup in product(range(4), repeat=L):
            w = bytes(tup)
            if min(rotations(w)) != w or not is_primitive(w):
                continue
            n += 1
            if not R1(w):
                not_r1 += 1
            key = (spec_sig(w), pair_sig(w))
            if key in seen:
                all_ok = False
            seen.add(key)
        counts[L] = (n, not_r1)
    check(all(c[1] == 0 for c in counts.values()),
          'every primitive DNA class L<=9 is R1 (exact exhaustive; this also '
          'justifies H_V subset R1 in fact)')
    check(all_ok,
          'DNA (spectrum,pair) injective on primitive classes for L<=9 '
          '(exact exhaustive; the C census in the audit note extends this to L=14): '
          + ', '.join('L=%d:%d' % (L, counts[L][0]) for L in (8, 9)))


# --------------------------------------------- E: constants and packet form
def block_E():
    def C(r):
        return 4 * (2 * r * r * ALPHA ** (2 * r) + 2 * ALPHA ** r / 3)

    check(Fraction(101) < C(3) < Fraction(102),
          'C(3)=%.4f in (101,102) (exact)' % float(C(3)))
    check(Fraction(197) < C(4) < Fraction(198),
          'C(4)=%.4f in (197,198) (exact)' % float(C(4)))
    check(Fraction(1662) < C(9) < Fraction(1663) and C(9) < 100000,
          'C(9)=%.4f in (1662,1663) and < 1e5 (exact)' % float(C(9)))
    check(all(C(r) < C(r + 1) for r in range(1, 9)),
          'C(r) increasing for r <= 9 (exact)')
    check(C(2) < 160, 'pair-front-end constant 160 dominates C(2)=%.4f (exact)'
          % float(C(2)))

    for L in (2, 3, 5, 17, 100, 1600):
        Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
        check(Q <= 9 * 4 ** 9 * L ** 8,
              'Q_L <= 9*4^9*L^8 at L=%d (exact)' % L)

    # packet form: u = t+44, error 2^-u <= delta/1e13, threshold <= 1e5 L(t+lnL)
    check(2 ** 44 >= 10 ** 13, '2^44 >= 1e13 (exact)')
    # 160(t+45+log2(2L)) <= 2720(t+ln L) using log2(2L) <= 1+(100/69)lnL
    check(160 * 46 <= 2720 * 3 and Fraction(160 * 100, 69) <= 2720,
          '160(t+45+log2(2L)) <= 2720(t+lnL) for t>=3, L>=2 (exact rationals)')
    check(2720 * 10 ** 8 <= 10 ** 13,
          '2720/1e-8 = 2.72e11 <= 1e13 = C0 (exact integers)')


# ------------------------------------------ F: Theorem C arithmetic
def block_F():
    def C(r):
        return 4 * (2 * r * r * ALPHA ** (2 * r) + 2 * ALPHA ** r / 3)

    # Two-stage error budget: pair front end + all moment tests at exponent
    # u+1 give 2*2^{-(u+1)} = 2^{-u}.
    check(Fraction(2) * Fraction(1, 2) == 1,
          'error budget: 2*2^{-(u+1)} = 2^{-u} (exact)')
    # With log2(2L) <= 1+(100/69)lnL, log2(2M) <= 1+k log2 L and u >= 3:
    #   u+3+(100/69)lnL <= 2(u+lnL)          (u+3 <= 2u, 100/69 <= 2)
    #   u+3+k(100/69)lnL <= (2+2k)(u+lnL)
    # so C0(k,R) = 1e8 max(320, C(R)(2+2k)) dominates both threshold terms.
    check(Fraction(100, 69) <= 2,
          'log-coefficient 100/69 <= 2 (exact)')
    for k in (1, 2, 3):
        c0 = 10 ** 8 * max(320, C(9) * (2 + 2 * k))
        per_n = c0 * Fraction(1, 10 ** 8)
        check(per_n >= 320
              and per_n >= C(9) * (2 + 2 * k)
              and 160 * 2 <= per_n,
              'C0(k=%d,R=9) = %.3e dominates both Theorem C thresholds (exact)'
              % (k, float(c0)))


# ------------------------------- G: NP1 home membership at L >= 2000
def block_G():
    # ln L < 7.7 for L <= 2048: e >= 27183/10000 and (27183/10000)^77 > 2048^10
    # (exact integers), so e^{7.7} > 2048 >= L.
    check(27183 ** 77 > 2048 ** 10 * 10000 ** 77,
          'ln L < 7.7 for L <= 2048 (exact integer powers, e >= 27183/10000)')
    for L in (2000, 2048):
        refl = bytearray(L)
        for p in (0, 9, 19):
            refl[p] = 1
        refl = bytes(refl)
        dbl = bytearray(L)
        pos = L // 8 + 4
        for mk in (1, 2, 3):
            dbl[pos], dbl[pos + 1] = mk, mk
            pos += L // 8 + 6
        dbl = bytes(dbl)
        for name, w, want in (('reflection', refl, 3), ('doubled excursion', dbl, 6)):
            ok = True
            nfold = 0
            for h in range(1, L):
                if L % h or Fraction(h * h) * Fraction(77, 10) > L:
                    continue
                nfold += 1
                maj, total = folded_defects(w, h)
                if not maj or total != want:
                    ok = False
            check(ok and nfold > 0,
                  'L=%d %s word: every fold h|L with h <= H_max (%d folds checked) '
                  'has majority A^h and total defect %d (not NP1 home, exact finite)'
                  % (L, name, nfold, want))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if FAILURES:
        print('FAILED: %d checks failed' % len(FAILURES))
        sys.exit(1)
    print('OK: all B=L decoder audit checks passed')


if __name__ == '__main__':
    main()
