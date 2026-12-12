#!/usr/bin/env python3
"""Finite verifier for docs/research/full-read-bl-decoder-506.md (#506).

Standard library only. Exact integer/Fraction arithmetic everywhere except
the single block labelled MC (fixed-seed Monte Carlo corroboration only).
"""
import math
import random
import sys
from collections import Counter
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


def rotations(w):
    L = len(w)
    return [w[i:] + w[:i] for i in range(L)]


def is_primitive(w):
    return len(set(rotations(w))) == len(w)


def pair_sig(w):
    """Labelled pair counts Q_d(a,b) as a flat tuple."""
    L = len(w)
    out = []
    for d in range(L):
        cnt = [0] * 16
        for x in range(L):
            cnt[w[x] * 4 + w[(x + d) % L]] += 1
        out.extend(cnt)
    return tuple(out)


def spec_sig(w):
    L = len(w)
    k = min(9, L)
    cnt = {}
    for x in range(L):
        c = bytes(w[(x + i) % L] for i in range(k))
        cnt[c] = cnt.get(c, 0) + 1
    return tuple(sorted(cnt.items()))


def triple_counts(w):
    L = len(w)
    d = {}
    for a in range(L):
        for b in range(L):
            for x in range(L):
                key = (a, b, w[x], w[(x + a) % L], w[(x + b) % L])
                d[key] = d.get(key, 0) + 1
    return d


def word_from_gaps(gaps, marker=1):
    L = sum(gaps)
    w = bytearray(L)
    pos = 0
    for g in gaps:
        w[pos] = marker
        pos += g
    return bytes(w)


def W_d(w, d, ka):
    """Exact W_d(S) = sum_x beta^{H_ka(x,d)} as a Fraction."""
    L = len(w)
    pw = [BETA ** h for h in range(ka + 1)]
    total = Fraction(0)
    for x in range(L):
        h = 0
        for i in range(ka):
            if w[(x + i) % L] != w[(x + d + i) % L]:
                h += 1
        total += pw[h]
    return total


def nonloop_exits_A8(w):
    """Multiplicity of non-loop out-edges at vertex A^8 (k=9 de Bruijn)."""
    L = len(w)
    cnt = 0
    for x in range(L):
        win = bytes(w[(x + i) % L] for i in range(9))
        if win[:8] == b'\x00' * 8 and win != b'\x00' * 9:
            cnt += 1
    return cnt


# ---------------------------------------------------------------- A: constants
def block_A():
    def C(r):
        return 4 * (2 * r * r * ALPHA ** (2 * r) + 2 * ALPHA ** r / 3)
    c2, c3, c4, c9 = C(2), C(3), C(4), C(9)
    check(c2 < 160, 'pair Bernstein coefficient C(2)=%.4f < 160 (exact Fraction)' % float(c2))
    check(Fraction(101) < c3 < Fraction(102), 'C(3) in (101,102): %.4f (exact)' % float(c3))
    check(Fraction(197) < c4 < Fraction(198), 'C(4) in (197,198): %.4f (exact)' % float(c4))
    check(c9 < 100000, 'C(9)=%.2f < 100000 (exact)' % float(c9))
    CB = 8 * 81 * ALPHA ** 18 + Fraction(8, 3) * ALPHA ** 9
    check(8 * CB <= 14000, 'yardstick 8*C_B=%.4f <= 14000 (exact)' % float(8 * CB))
    # ln 2 >= 69/100 given e <= 27183/10000 (imported series bound):
    check(27183 ** 69 <= 2 ** 100 * 10000 ** 69,
          'ln2 >= 0.69 via (27183/10000)^69 <= 2^100 (exact integers)')
    # sample-form comparison: t+1+log2(2L) <= 2 (t+ln L) for t>=3, L>=2,
    # using log2(2L) = 1 + lnL/ln2 <= 1 + (100/69) lnL and 2 <= (2/3) t.
    check(Fraction(5, 3) < 2 and Fraction(100, 69) < 2,
          'coefficients 5/3<2 and 100/69<2: 160(t+1+log2(2L)) <= 320(t+lnL) (exact rationals)')
    check(160 * 2 * 10 ** 8 <= 10 ** 11,
          'C0_U: 320/1e-8 = 3.2e10 <= 1e11 (exact integers)')
    # exponent-shifted form (error <= delta/C0 at n >= C0 N*): pair front end at
    # u = t+44 needs 160(u+1+log2(2L)) <= 2720 (t+lnL) <= 1e5 (t+lnL) = C0*1e-8*(...)
    check(2 ** 44 >= 10 ** 13, '2^44 >= 1e13: error 2^{-(t+44)} <= delta/1e13 (exact)')
    check(160 * 17 * 10 ** 8 <= 10 ** 13,
          '160*17/1e-8 = 2.72e11 <= 1e13: shifted threshold dominated (exact integers)')
    # query-count bound Q(L) = sum_{r<=9} 4^r L^{r-1} <= 9*4^9*L^8
    ok = True
    for L in (2, 3, 5, 17, 100, 1600):
        Q = sum(4 ** r * L ** (r - 1) for r in range(1, 10))
        if Q > 9 * 4 ** 9 * L ** 8:
            ok = False
    check(ok, 'order<=9 query count Q(L) <= 9*4^9*L^8 at sample L (exact integers)')


# --------------------------------------------- B: unique-letter pair rigidity
def block_B():
    # Exhaustive DNA L=2..8: words with a unique letter are pair-rigid, and
    # the read-off (Q_d(X,.) for the unique letter X) reconstructs the class.
    all_ok = True
    nwords = 0
    for L in range(2, 9):
        groups = {}
        for tup in product(range(4), repeat=L):
            w = bytes(tup)
            if min(rotations(w)) != w or not is_primitive(w):
                continue
            counts = Counter(w)
            uniq = [a for a in range(4) if counts.get(a, 0) == 1]
            if not uniq:
                continue
            nwords += 1
            sig = pair_sig(w)
            if sig in groups and groups[sig] != w:
                all_ok = False
            groups[sig] = w
            # read-off reconstruction
            X = uniq[0]
            rec = bytearray()
            for d in range(L):
                a_hit = None
                for a in range(4):
                    if sum(1 for x in range(L)
                           if w[x] == X and w[(x + d) % L] == a) == 1:
                        a_hit = a
                rec.append(a_hit)
            if bytes(rec) not in rotations(w):
                all_ok = False
    check(all_ok, 'unique-letter words DNA L=2..8 (%d classes): pair signature determines '
                  'class and read-off reconstructs (exact exhaustive)' % nwords)


# ------------------------------------------------- C: pair-only census (DNA)
def block_C():
    res = {}
    for L in (6, 7, 8):
        groups = {}
        nclass = 0
        for tup in product(range(4), repeat=L):
            w = bytes(tup)
            if min(rotations(w)) != w or not is_primitive(w):
                continue
            nclass += 1
            sig = pair_sig(w)
            groups[sig] = groups.get(sig, 0) + 1
        res[L] = (nclass, len(groups), max(groups.values()))
    msgs = ', '.join('L=%d: %d classes, %d pair-classes, max size %d' % (L, *res[L])
                     for L in (6, 7, 8))
    check(all(res[L][2] <= 2 for L in (6, 7, 8)),
          'DNA pair-only census L=6,7,8 max class size <= 2 (' + msgs + ', exact exhaustive)')


# ------------------------------------------- D: spectrum+pair injectivity
def block_D():
    # Exhaustive DNA L=2..11: (min(9,L)-mer spectrum, pair data) injective.
    all_ok = True
    per = {}
    for L in range(2, 12):
        seen = {}
        n = 0
        for tup in product(range(4), repeat=L):
            w = bytes(tup)
            if min(rotations(w)) != w or not is_primitive(w):
                continue
            n += 1
            key = (spec_sig(w), pair_sig(w))
            if key in seen:
                all_ok = False
            seen[key] = w
        per[L] = n
    check(all_ok, 'DNA (spectrum,pair) injective for all primitive classes L<=11: '
                  + ', '.join('L=%d:%d' % (L, per[L]) for L in (10, 11))
                  + ' (exact exhaustive; L=12..14 separate C run quoted in note)')


# ------------------------------------------- E: reflection-mate counterexamples
def block_E():
    w1 = bytes(int(c) for c in '100010000100000')   # C at {0,4,9}
    w2 = bytes(int(c) for c in '100010000010000')   # C at {0,4,10}
    ok = (spec_sig(w1) == spec_sig(w2) and pair_sig(w1) == pair_sig(w2)
          and is_primitive(w1) and is_primitive(w2)
          and w2 not in rotations(w1) and bytes(reversed(w1)) in rotations(w2))
    t1, t2 = triple_counts(w1), triple_counts(w2)
    sep = (4, 9, 1, 1, 1)  # offsets (0,4,9), pattern CCC
    ok = ok and t1.get(sep, 0) != t2.get(sep, 0)
    check(ok, 'L=15 reflection mates (C@{0,4,9} vs {0,4,10}): identical 9-mer spectrum and '
              'pair data, primitive, distinct classes, triple-separated (exact)')

    ok = True
    for L in range(16, 30):
        a = word_from_gaps([4, 5, L - 9])
        b = word_from_gaps([4, L - 9, 5])
        if not (spec_sig(a) == spec_sig(b) and pair_sig(a) == pair_sig(b)
                and is_primitive(a) and b not in rotations(a)):
            ok = False
    check(ok, 'gaps (4,5,L-9) orientations L=16..29: identical spectrum+pair (exact finite)')

    ok = True
    for L in (30, 31, 100, 1600):
        g1 = [9, 10, L - 19]
        a = word_from_gaps(g1)
        b = word_from_gaps([9, L - 19, 10])
        if not (spec_sig(a) == spec_sig(b) and pair_sig(a) == pair_sig(b)
                and is_primitive(a) and b not in rotations(a)):
            ok = False
    check(ok, 'gaps (9,10,L-19) orientations L=30,31,100,1600: identical spectrum+pair '
              '(exact finite; L=1600 membership in block F)')


# ------------------------------------------- F: membership of the L=1600 family
def block_F():
    L = 1600
    ka = math.ceil(math.log(L))  # = 8; only used to choose exact power range
    assert ka == 8
    a = word_from_gaps([9, 10, 1581])
    b = word_from_gaps([9, 1581, 10])
    counts = Counter(a)
    check(counts.get(1, 0) == 3 and all(counts.get(x, 0) != 1 for x in range(4)),
          'L=1600 three-marker word: C-count 3, no unique letter (exact)')
    check(nonloop_exits_A8(a) == 3,
          'L=1600 word is not R1: vertex A^8 has 3 non-loop exits A^8C (exact)')
    w1 = W_d(a, 1, ka)
    check(w1 > Fraction(L, 10),
          'L=1600 word fails (H): W_1=%.2f > L/10=%d (exact Fraction)' % (float(w1), L // 10))
    # triple separator (0,9,19) pattern CCC
    def trip_ccc(w, offsets):
        return sum(1 for x in range(L)
                   if all(w[(x + o) % L] == 1 for o in offsets))
    check(trip_ccc(a, (0, 9, 19)) == 1 and trip_ccc(b, (0, 9, 19)) == 0,
          'L=1600 orientations triple-separated at (0,9,19)/CCC: 1 vs 0 (exact)')


    # L=30 instance of the gaps>=9 family: not R1, not (H), no unique letter
    w30 = word_from_gaps([9, 10, 11])
    c30 = Counter(w30)
    check(nonloop_exits_A8(w30) == 3 and c30.get(1, 0) == 3
          and all(c30.get(a, 0) != 1 for a in range(4))
          and W_d(w30, 1, 4) > Fraction(3),
          'L=30 gaps-(9,10,11) word: not R1 (3 exits A^8C), no unique letter, '
          'W_1=%.3f > 3 (exact Fraction)' % float(W_d(w30, 1, 4)))


# ------------------------------------------- G: excursions and doubled excursions
def excursions(L, reps):
    a0 = math.ceil(L / 8)
    out = []
    m = 3
    for x in range(a0, L):
        for y in range(a0, L):
            z = L - m - x - y
            if z < a0:
                continue
            w = bytearray(L)
            w[x] = 1
            w[x + 1 + y] = 2
            w[x + 1 + y + 1 + z] = 3
            out.append(bytes(w))
            # reversed marker order: C,T,G around the circle
            w2 = bytearray(L)
            w2[x] = 1
            w2[x + 1 + y] = 3
            w2[x + 1 + y + 1 + z] = 2
            out.append(bytes(w2))
            if reps is not None and len(out) >= reps:
                return out
    return out


def block_G():
    L = 48
    fam = excursions(L, None)
    # canonical rotation classes of the family
    classes = {}
    for w in fam:
        classes.setdefault(min(rotations(w)), w)
    sigs = {}
    distinct = True
    for w in classes.values():
        s = pair_sig(w)
        if s in sigs:
            distinct = False
        sigs[s] = w
    check(distinct, 'excursions L=48: %d balanced classes have distinct pair signatures '
                    '(exact finite; unique-letter rigidity also in block B)' % len(classes))
    # not R1: A^8 has three distinct non-loop exits (explicit word, runs >= 9)
    w = (b'\x00' * 9 + b'\x01' + b'\x00' * 10 + b'\x02'
         + b'\x00' * 26 + b'\x03')
    assert len(w) == 48
    exits = set()
    for x in range(L):
        win = bytes(w[(x + i) % L] for i in range(9))
        if win[:8] == b'\x00' * 8 and win != b'\x00' * 9:
            exits.add(win[8])
    check(len(exits) == 3, 'excursion L=48: A^8 exits to three letters (not R1, exact)')

    # L=1600 excursion: not (H) via W_1, unique letters present
    L2 = 1600
    a0 = math.ceil(L2 / 8)
    w = bytearray(L2)
    w[a0] = 1
    w[a0 + 1 + a0] = 2
    w[a0 + 1 + a0 + 1 + (L2 - 3 - 2 * a0)] = 3
    w = bytes(w)
    cnt = Counter(w)
    w1 = W_d(w, 1, 8)
    check(cnt[1] == cnt[2] == cnt[3] == 1 and w1 > Fraction(L2, 10),
          'excursion L=1600: unique markers C,G,T and W_1=%.2f > 160 (not (H), exact)'
          % float(w1))
    # doubled excursions: markers twice -> no unique letter; not (H); total defects 6
    w = bytearray(L2)
    a0 = math.ceil(L2 / 8)
    p = a0
    for mk in (1, 2, 3):
        w[p] = mk
        w[p + 1] = mk
        p += 1 + a0 + 1
    w = bytes(w[:L2])
    # fix total length: rebuild cleanly
    gaps = [a0, a0, L2 - 6 - 2 * a0]
    w = bytearray(L2)
    pos = gaps[0]
    marks = []
    for gi, mk in [(gaps[0], 1), (gaps[1], 2)]:
        marks += [pos, pos + 1]
        w[pos] = mk
        w[pos + 1] = mk
        pos += gi + 2
    w[pos] = 3
    w[pos + 1] = 3
    w = bytes(w)
    cnt = Counter(w)
    w1 = W_d(w, 1, 8)
    check(cnt[1] == cnt[2] == cnt[3] == 2 and all(cnt.get(a, 0) != 1 for a in range(4))
          and w1 > Fraction(L2, 10),
          'doubled excursion L=1600: marker counts 2, no unique letter, W_1=%.2f > 160 '
          '(not (H), exact)' % float(w1))
    # not NP1: for every divisor h of 1600 with h<=14, folded majority is A^h and
    # the total defect count is 6 != 1.
    ok = True
    for h in range(1, 15):
        if L2 % h:
            continue
        total_def = 0
        for c in range(h):
            col = Counter(w[c::h])
            maj = max(col.items(), key=lambda kv: kv[1])[0]
            if maj != 0:
                ok = False
            total_def += L2 // h - col[0]
        if total_def != 6:
            ok = False
    check(ok, 'doubled excursion L=1600: every fold h|1600, h<=14 has majority A^h and '
              'total defects 6 (not NP1, exact finite)')


# ------------------------------------------- H: binary L=12 triple collision (imported pair)
def block_H():
    s = bytes([0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1])
    sp = bytes([0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1])
    ok = pair_sig(s) == pair_sig(sp)
    t1, t2 = triple_counts(s), triple_counts(sp)
    ok = ok and t1 == t2
    def trip(w, offs, pat):
        L = len(w)
        return sum(1 for x in range(L)
                   if all(w[(x + o) % L] == p for o, p in zip(offs, pat)))
    ok = ok and trip(s, (0, 1, 2, 4), (0, 0, 0, 0)) == 1 and trip(sp, (0, 1, 2, 4), (0, 0, 0, 0)) == 0
    ok = ok and is_primitive(s) and is_primitive(sp) and sp not in rotations(s)
    check(ok, 'binary L=12 pair (imported): identical pair+triple counts, separated at '
              'order 4 offsets (1,2,4)/0000 (exact re-verification)')


# ------------------------------------------- I: MC unique-letter decoder (corroboration)
def block_I():
    rng = random.Random(20261211)
    L = 16
    S = bytes([0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0])  # A^4 C A^4 G A^3 T A^2
    assert len(S) == L and is_primitive(S)
    X = 1  # unique letter C
    t = 3
    n = 160 * L * (t + 1 + 5)  # t+1+log2(2L) = 3+1+5 = 9
    Mt = [[59 if a == b else -1 for b in range(4)] for a in range(4)]
    acc = [[0] * 4 for _ in range(L)]  # acc[d][a]
    for _ in range(n):
        R = rng.randrange(L)
        Y = []
        for x in range(L):
            u = S[(x + R) % L]
            r = rng.randrange(60)
            if r < 57:
                Y.append(u)
            else:
                Y.append((u + 1 + (r - 57) % 3) % 4)
        VX = [Mt[X][y] for y in Y]
        Va = [[Mt[a][y] for y in Y] for a in range(4)]
        for d in range(L):
            for a in range(4):
                va = Va[a]
                s = 0
                for x in range(L):
                    s += VX[x] * va[(x + d) % L]
                acc[d][a] += s
    rec = bytearray()
    exact = True
    for d in range(L):
        vals = [Fraction(acc[d][a], 3136 * n) for a in range(4)]
        q = [round(v) for v in vals]
        # exact integer Q_d(X,a)
        trueq = [sum(1 for x in range(L) if S[x] == X and S[(x + d) % L] == a)
                 for a in range(4)]
        if q != trueq:
            exact = False
        rec.append(q.index(1) if 1 in q else 0)
    ok = exact and bytes(rec) in rotations(S)
    check(ok, 'MC (fixed seed, corroboration only): unique-letter read-off at L=16, '
              'n=%d rounds exactly and recovers the class' % n)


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
    if FAILURES:
        print('FAILED: %d checks failed' % len(FAILURES))
        sys.exit(1)
    print('OK: all full-read B=L decoder checks passed')


if __name__ == '__main__':
    main()
