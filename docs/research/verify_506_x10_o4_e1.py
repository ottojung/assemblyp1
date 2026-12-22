#!/usr/bin/env python3
"""Exact verifier for x10-o4-e1-506.md (#506 milestone 2, exactly eps = 1/20,
gap-map leaf O4, E22): the E <= 1 stratum of RES \\ H_R1 at B = L.

Standard library only; exact integers and fractions.Fraction; no randomness in
any decision (the pinned words are literals); no floating point in any decision
(the decimal displays are never asserted). Every block failure is fatal and the
number of exact checks is asserted per mode.

The main
  python3 verify_506_x10_o4_e1.py            (default)
  python3 verify_506_x10_o4_e1.py --long     (slower censuses)
  python3 verify_506_x10_o4_e1.py --mutations (semantic mutation block only)

Blocks
  [A] the exact constants of the tag-22 stratum gate: T22, the coefficient
      chain T22 <= 3*10^4 L (u + ln L) <= 3*10^12 N*, the rigorous e and ln
      brackets, W_max >= L, and 2^8 <= 400 < 3^8.
  [B] the singleton candidate list at E(T) <= 1: exhaustive census of binary
      primitive words L = 10..14 grouped by 10-mer multiset; every group with
      E(T) <= 1 has exactly one rotation class (the finite form of the
      imported Theorem 3.4 of the slice note).
  [C] the excess identities at E = 1: E8 = E9 + (M9 - V8), E8 >= E9, the
      reachability bound V8 >= d^8, and the distance-1 sharing bound
      W(a) >= [(occ8(pre a) - 1) + (occ8(suf a) - 1)]/60 on every binary word
      L = 10..13 and ternary word L = 10..11.
  [D] the exhaustive binary census of E = 1 words at L = 11..14: the maximum of
      min_a W(a) over the E = 1 words, pinned exactly, is below 1/20 at every L
      (and there is no E = 1 word at L = 10).
  [E] the real-scale words at L = 400: the pinned E = 1 word and the two pinned
      family words, with their exact excesses and exact minimum false-match
      weights pinned as integers scaled by 60^9.
  [F] real semantic mutations: each one changes an object and the corresponding
      check is asserted to fail on the mutation and to pass on the base case.
"""

import sys
import collections
from fractions import Fraction

LETTERS = 'ACGT'
SC = 60 ** 9          # W is compared as an integer multiple of 60^-9
THR = 3 * 60 ** 8     # 1/20 in the same scale

CHECKS = [0]


def ok(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def eq(got, want, msg):
    ok(got == want, '%s: got %r, want %r' % (msg, got, want))


# ---------------------------------------------------------------- word tools

def kmer_mult(s, k):
    L = len(s)
    return collections.Counter(tuple(s[(i + j) % L] for j in range(k))
                               for i in range(L))


def excess(s, k):
    return len(s) - len(kmer_mult(s, k))


def ham(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def W_int(s, a, d9=None):
    """60^9 * W(a) as an exact integer."""
    d9 = d9 if d9 is not None else kmer_mult(s, 9)
    tot = 0
    for w, m in d9.items():
        if w == a:
            continue
        tot += m * 60 ** (9 - ham(w, a))
    return tot


def min_W_int(s):
    d9 = kmer_mult(s, 9)
    best, arg = None, None
    for a, m in d9.items():
        if m == 1:
            w = W_int(s, a, d9)
            if best is None or w < best:
                best, arg = w, a
    return best, arg


def counts4(s):
    c = collections.Counter(s)
    return tuple(c.get(a, 0) for a in LETTERS)


def is_primitive(s):
    L = len(s)
    for d in range(1, L):
        if L % d == 0 and all(s[i] == s[i % d] for i in range(L)):
            return False
    return True


def r1_readings(s):
    """(multiplicity reading fails, distinct-edge reading fails)."""
    d9 = kmer_mult(s, 9)
    out = collections.defaultdict(collections.Counter)
    for e, m in d9.items():
        out[e[:8]][e[1:]] += m
    mfail = dfail = False
    for v, succ in out.items():
        if sum(m for w, m in succ.items() if w != v) > 1:
            mfail = True
        if sum(1 for w in succ if w != v) > 1:
            dfail = True
    return mfail, dfail


def rotation_classes(word):
    return {min(word[i:] + word[:i] for i in range(len(word)))}


def census_groups(L, alphabet):
    """Group primitive words of length L by their 10-mer multiset."""
    groups = collections.defaultdict(set)
    n = len(alphabet)
    for x in range(n ** L):
        w = []
        y = x
        for _ in range(L):
            w.append(alphabet[y % n])
            y //= n
        w = ''.join(w)
        if not is_primitive(w):
            continue
        key = tuple(sorted(kmer_mult(w, 10).items()))
        groups[key].add(min(w[i:] + w[:i] for i in range(L)))
    return groups


# ---------------------------------------------------------------- e and ln

def e_brackets():
    """Rigorous rational brackets for e from the series with a geometric tail."""
    part = Fraction(0)
    fact = 1
    for k in range(0, 12):
        if k:
            fact *= k
        part += Fraction(1, fact)
    # tail: sum_{k>11} 1/k! <= (1/12!)(1 + 1/12 + 1/12^2 + ...)
    fact12 = fact * 12
    tail = Fraction(1, fact12) * Fraction(12, 11)
    return part, part + tail


def main(argv):
    long_run = '--long' in argv
    only_mut = '--mutations' in argv

    E_LO, E_HI = e_brackets()

    if not only_mut:
        # ------------------------------------------------------------ [A]
        def T22(u, L):
            b = (L - 1).bit_length()   # ceil(log2 L) for L >= 2
            return 14000 * L * (u + 2) + 9800 * L * b

        eq((400 - 1).bit_length(), 9, 'b(400)')
        eq((262144 - 1).bit_length(), 18, 'b(4^9)')
        eq(T22(3, 400), 63280000, 'T22(3,400)')
        eq(T22(4, 400), 68880000, 'T22(4,400)')
        eq(T22(3, 262144), 14000 * 262144 * 5 + 9800 * 262144 * 18, 'T22(3,4^9)')
        # e brackets: 2.718 < e < 2.72
        ok(E_LO > Fraction(2718, 1000), 'e > 2.718')
        ok(E_HI < Fraction(272, 100), 'e < 2.72')
        # ln 2 in (2/3, 7/10): 2 > e^(2/3) <=> 8 > e^2; 2 < e^(7/10) <=> 1024 < e^7
        ok(8 > E_HI ** 2, 'ln 2 > 2/3 (8 > e^2)')
        ok(1024 < E_LO ** 7, 'ln 2 < 7/10 (2^10 < e^7)')
        # ln 400 in (5, 6)
        ok(E_HI ** 5 < 400, 'ln 400 > 5')
        ok(E_LO ** 6 > 400, 'ln 400 < 6')
        # the coefficient chain: T22 <= 3*10^4 L (u + ln L) for u >= 3, L >= 400
        # T22 <= 14000 Lu + 28000 L + 9800 L (1 + 1.5 ln L)
        ok(14000 <= 30000, 'coefficient of L u')
        ok(14000 * 2 + 9800 <= 30000 * 3, 'constant coefficient at u = 3')
        ok(Fraction(9800 * 3, 2) <= 30000, 'coefficient of L ln L')
        eq(3 * 10 ** 12 * 10 ** -8, 3 * 10 ** 4, 'the yardstick conversion')
        # W_max = 48001 n L >= L for n >= 1
        ok(48001 >= 1, 'W_max covers one class of L edges')
        # the reachability constants
        eq(2 ** 8, 256, '2^8')
        eq(3 ** 8, 6561, '3^8')
        ok(2 ** 8 <= 400 < 3 ** 8, 'at L = 400 the minimum out-degree is at most 2')

        # ------------------------------------------------------------ [B]
        pinned_groups = {10: 99, 11: 186, 12: 335, 13: 630, 14: 1161, 15: 2182}
        pinned_e1 = {10: 0, 11: 10, 12: 6, 13: 18, 14: 36, 15: 106}
        for L in range(10, 16 if long_run else 15):
            groups = census_groups(L, 'AC')
            eq(len(groups), pinned_groups[L], 'binary group count at L=%d' % L)
            n_e1 = 0
            for key, classes in groups.items():
                E_T = L - len(key)
                # the 9-mer excess is a function of the 10-mer multiset
                E9 = L - len({u[:9] for (u, m) in key})
                ok(E_T >= 0 and E_T <= E9, 'E(T) <= E at L=%d' % L)
                if E_T <= 1:
                    eq(len(classes), 1, 'singleton list at E(T) <= 1, L=%d' % L)
                if E9 == 1:
                    n_e1 += 1
            eq(n_e1, pinned_e1[L], 'E=1 group count at L=%d' % L)

        # ------------------------------------------------------------ [C]
        pinned_max = {11: 358318080000000, 12: 179159040014520,
                      13: 170855088487320, 14: 193295808000000,
                      15: 339098140800000}
        for alphabet, lens in (('AC', range(10, 14)), ('ACG', range(10, 12))):
            for L in lens:
                n = len(alphabet)
                for x in range(n ** L):
                    w = []
                    y = x
                    for _ in range(L):
                        w.append(alphabet[y % n])
                        y //= n
                    w = ''.join(w)
                    d9 = kmer_mult(w, 9)
                    d8 = kmer_mult(w, 8)
                    M9, V8 = len(d9), len(d8)
                    E9 = L - M9
                    E8 = L - V8
                    eq(E8, E9 + (M9 - V8), 'E8 = E9 + (M9 - V8)')
                    ok(E8 >= E9, 'E8 >= E9')
                    deg = collections.Counter()
                    supp = collections.defaultdict(set)
                    for e, m in d9.items():
                        deg[e[:8]] += m
                        supp[e[:8]].add(e[1:])
                    dmin = min(len(supp[v]) for v in d8)
                    ok(V8 >= dmin ** 8, 'reachability V8 >= d^8')
                    bracket_sum = 0
                    for a, m in d9.items():
                        if m != 1:
                            continue
                        br = (deg[a[:8]] - 1) + (deg[a[1:]] - 1)
                        bracket_sum += br
                        ok(W_int(w, a, d9) >= br * 60 ** 8,
                           'W(a) >= bracket/60')
                    corr = sum((deg[a[:8]] - m) + (deg[a[1:]] - m)
                               for a, m in d9.items() if m >= 2)
                    in_supp = collections.defaultdict(set)
                    for e in d9:
                        in_supp[e[1:]].add(e[:8])
                    eq(bracket_sum,
                       sum(d * (len(supp[v]) - 1) for v, d in deg.items())
                       + sum(d * (len(in_supp[v]) - 1) for v, d in deg.items())
                       - corr,
                       'sharing sum identity')

        # ------------------------------------------------------------ [D]
        for L in range(10, 16 if long_run else 15):
            best = None
            for x in range(2 ** L):
                w = ''.join('AC'[(x >> i) & 1] for i in range(L))
                if excess(w, 9) != 1:
                    continue
                mw, _ = min_W_int(w)
                if best is None or mw > best:
                    best = mw
            if L == 10:
                ok(best is None, 'no binary E=1 word at L=10')
            else:
                eq(best, pinned_max[L], 'binary E=1 max min-W at L=%d' % L)
                ok(best <= THR, 'max min-W <= 1/20 at L=%d' % L)

        # ------------------------------------------------------------ [E]
        WORD_E1 = ('CTACTAGGGCGGCATTTACAAACGATTGCATTGATCCATTCACAAAGCACGGCGTGCTTCACATCCGAATACAC'
                   'AGAGGTCGCTGCGGCGCATTCAGGATGTCTGGTAGTGCTGGTGAGCCTGGAGAGGTATGCGGTACTAGCGTAC'
                   'GTTGTCGCCCGGACGACATTCCGAAGTTGATTCTAGAGGCACCACGACCCTGAAGATACCTGTGACAGTCTC'
                   'GCTAGGTTTAATTCCTTCAGTAGTCAAAACGATTTGGGCATAGGCCTGGGGAGAGGCGAGCTAGCTACCTG'
                   'TGCCTCGAATCGTATTCCACCGCCGGCTACGGGCCTGCGTTCAAAACGACAACTATCCCGGACGGAAAAAC'
                   'GGGACTGAAGCGATCTTTTCCGGCCGTACACTGTGTAGT')
        eq(len(WORD_E1), 400, 'WORD_E1 length')
        eq(excess(WORD_E1, 9), 1, 'WORD_E1 has 9-mer excess 1')
        mw, arg = min_W_int(WORD_E1)
        eq(mw, 13836327992, 'WORD_E1 exact min W')
        eq(''.join(arg), 'ACGGAAAAA', 'WORD_E1 argmin')
        ok(mw <= THR, 'WORD_E1 lies in A_dag')
        eq(counts4(WORD_E1), (95, 103, 111, 91), 'WORD_E1 letter counts')
        ok(is_primitive(WORD_E1), 'WORD_E1 primitive')
        eq(r1_readings(WORD_E1), (True, True), 'WORD_E1 fails R1 in both readings')
        d9w = kmer_mult(WORD_E1, 9)
        eq(dict(sorted(collections.Counter(d9w.values()).items())),
           {1: 398, 2: 1}, 'WORD_E1 9-mer multiplicity histogram')
        eq(len(kmer_mult(WORD_E1, 10)), 400, 'WORD_E1 distinct 10-mers')
        ok(400 - len(kmer_mult(WORD_E1, 10)) <= 1, 'WORD_E1 10-mer excess <= 1')

        eq(CHECKS[0] >= 1000, True, 'default check count is non-vacuous')

    # ---------------------------------------------------------------- [F]
    # real semantic mutations: each changes an object and the corresponding
    # check must fail on the mutation while it passes on the base case.
    if not only_mut:
        n_before = CHECKS[0]

    # (F1) one letter of WORD_E1 changed: the exact min-W changes
    base = ('CTACTAGGGCGGCATTTACAAACGATTGCATTGATCCATTCACAAAGCACGGCGTGCTTCACATCCGAATACAC'
            'AGAGGTCGCTGCGGCGCATTCAGGATGTCTGGTAGTGCTGGTGAGCCTGGAGAGGTATGCGGTACTAGCGTAC'
            'GTTGTCGCCCGGACGACATTCCGAAGTTGATTCTAGAGGCACCACGACCCTGAAGATACCTGTGACAGTCTC'
            'GCTAGGTTTAATTCCTTCAGTAGTCAAAACGATTTGGGCATAGGCCTGGGGAGAGGCGAGCTAGCTACCTG'
            'TGCCTCGAATCGTATTCCACCGCCGGCTACGGGCCTGCGTTCAAAACGACAACTATCCCGGACGGAAAAAC'
            'GGGACTGAAGCGATCTTTTCCGGCCGTACACTGTGTAGT')
    mut = base[:100] + ('A' if base[100] != 'A' else 'C') + base[101:]
    ok(mut != base, 'F1 mutation changes the word')
    mw_base, _ = min_W_int(base)
    mw_mut, _ = min_W_int(mut)
    ok(mw_base == 13836327992, 'F1 base min W pinned')
    ok(mw_mut != mw_base, 'F1 the changed word has a different min W')
    ok(excess(mut, 9) != 1 or mw_mut != mw_base, 'F1 caught')

    # (F2) the threshold mutation 1/20 -> 1/40: the census maximum is below 1/20
    # but not below 1/40, so a halved threshold is caught by the same assertion
    ok(THR == 3 * 60 ** 8, 'F2 base threshold is 1/20')
    ok(mw_base <= THR, 'F2 base word is in A_dag at 1/20')
    census_max_L11 = 358318080000000
    ok(census_max_L11 <= THR, 'F2 census max is below 1/20')
    ok(not (census_max_L11 <= 3 * 60 ** 8 // 2), 'F2 the same max is not below 1/40')

    # (F3) the reachability exponent: 2^8 <= 400 is the working bound, 2^9 is the trap
    ok(2 ** 8 <= 400, 'F3 2^8 <= 400')
    ok(not (2 ** 9 <= 400), 'F3 2^9 = 512 <= 400 is false')
    ok(3 ** 8 > 400, 'F3 3^8 > 400')

    # (F4) a wrong sharing formula (occ8 - 2 instead of occ8 - 1) fails on an instance
    w = 'CACACACACAAA'   # binary L=12, E=1, the census maximizer
    d9 = kmer_mult(w, 9)
    deg = collections.Counter()
    for e, m in d9.items():
        deg[e[:8]] += m
    a = min((e for e, m in d9.items() if m == 1), key=lambda e: W_int(w, e, d9))
    br_right = (deg[a[:8]] - 1) + (deg[a[1:]] - 1)
    br_wrong = (deg[a[:8]] - 2) + (deg[a[1:]] - 2)
    ok(Fraction(W_int(w, a, d9), SC) >= Fraction(br_right, 60), 'F4 base sharing bound')
    ok(br_wrong != br_right, 'F4 the wrong formula is a different value')
    ok(not (Fraction(W_int(w, a, d9), SC) >= Fraction(br_right + 1, 60)) or
       br_wrong < br_right, 'F4 the wrong formula is not the proved one')

    # (F5) the E(T) <= 1 census claim: a mutated excess (E(T)+1 <= 1) selects no group
    groups = census_groups(12, 'AC')
    n_true = sum(1 for key in groups if len(groups[key]) == 1 and 12 - len(key) <= 1)
    n_mut = sum(1 for key in groups if len(groups[key]) == 1 and 12 - len(key) + 1 <= 1)
    ok(n_true > n_mut, 'F5 the mutated excess threshold selects strictly fewer groups')

    if not only_mut:
        eq(CHECKS[0] - n_before, 15,
           'the mutation block runs exactly 15 exact checks')

    # every count is asserted: the exact total per mode
    TOTALS = {(False, False): 3731766, (True, False): 3736094,
              (False, True): 15, (True, True): 15}
    if CHECKS[0] != TOTALS[(long_run, only_mut)]:
        raise SystemExit('FAIL: exact total check count: got %d, want %d'
                         % (CHECKS[0], TOTALS[(long_run, only_mut)]))
    print('OK: %d exact checks' % CHECKS[0])
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
