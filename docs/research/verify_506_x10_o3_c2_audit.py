#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o3-c2-506.md (#506 M2).

Written from scratch for the independent audit; it shares no code with the
packet verifier docs/research/verify_506_x10_o3_c2.py.  Binary words are
nonnegative integers with bit ``i`` the letter at position ``i`` (lengths are
passed explicitly, so leading zeros are harmless).  Standard library only,
exact arithmetic, no randomness, no floating point in any decision.

Blocks (lettered differently from the packet verifier on purpose):

  F  C2-FORM: for every (m, d, u, z) of the two-arc shape,
     S = X A, T = X X, A ~ X, v = rot_r(u), S = p[0:m+d] + z, T = p[0:m]^2.
  D  C2-DEFECT: for every binary X and every anagram A (not only arc-shaped
     pairs), every m <= 10 and every lag 0 <= s < m, the exact quadratic
     identity; plus the binary pair-count equivalence it uses.
  A  ANAGRAM-FAIL: the exact m = 7, L = 6 witness with full pair counters,
     primitivity, exclusion from the arc family for every d in [1, m], and
     minimality over every X (no rotation quotient) for m <= 6.
  R  Regime G >= L: C2-ROT for every u (not only canonical u) at m <= 18,
     the exact m = 19 instance (3 of C(17,9) = 24310, all rotations), the
     m = 13 fibre example (11 spectrum-mates, 10 bad), and that the pure /
     one-slip sufficient conditions are not necessary at m = 19.
  P  Regime G < L: K = 0 for m <= 14, the displayed K >= 1 bad prefix
     instance (m, L, d, u) = (4, 4, 3, 001), and C2-PREF (high lags alone force
     z = P) for every u at m <= 12.
  L  Regime G >= L: the slip decomposition of Sec. 3.1 -- the p-part
     difference is M_h - M_d, the pure identity is equivalent to the
     z-window identity, and the one-slip condition implies the spectrum.
  T  c = 3 setup: C3-PER (including a wrap-around overlap), C3-BAL on the
     displayed configuration, and C3-TILE.
"""

import itertools
import sys
from collections import Counter

CHECKS = 0
FAILS = 0


def check(cond, label):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        print("FAIL:", label)


# ---------------------------------------------------------------------------
# Bit-word helpers (independent implementation)
# ---------------------------------------------------------------------------

def parse(text):
    """Bit i is text[i], so this is the natural word order."""
    value = 0
    for i, ch in enumerate(text):
        if ch == "1":
            value |= 1 << i
    return value


def show(value, length):
    return "".join("1" if (value >> i) & 1 else "0" for i in range(length))


def bit(value, i, length):
    return (value >> (i % length)) & 1


def rot(value, length, shift):
    shift %= length
    if shift == 0:
        return value
    mask = (1 << length) - 1
    return ((value >> shift) | (value << (length - shift))) & mask


def canonical(value, length):
    return min(rot(value, length, i) for i in range(length))


def arc_word(u, d, m):
    """p[0:m] for p = u^infty, as a bit word of length m."""
    value = 0
    for i in range(m):
        if (u >> (i % d)) & 1:
            value |= 1 << i
    return value


def eleven(value, length, s):
    return (value & rot(value, length, s)).bit_count()


def pair_counts(value, length, s):
    return Counter((bit(value, i, length), bit(value, i + s, length))
                   for i in range(length))


def window_counts(value, length, L):
    return Counter(sum(bit(value, i + j, length) << j for j in range(L))
                   for i in range(length))


def anagrams(value, length):
    ones = value.bit_count()
    for positions in itertools.combinations(range(length), ones):
        out = 0
        for p in positions:
            out |= 1 << p
        yield out


def rotations(value, length):
    return {rot(value, length, i) for i in range(length)}


def divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def primitive(value, length):
    return not any(rot(value, length, d) == value for d in divisors(length))


def two_arc_data(m, d, u):
    """(w, P, v, r, G) for the two-arc shape; w has linear period d."""
    G = m - d
    w = arc_word(u, d, m)
    P = w & ((1 << G) - 1)
    v = (w >> G) & ((1 << d) - 1)
    return w, P, v, m % d, G


def double(value, length):
    return value | (value << length)


# ---------------------------------------------------------------------------
# Block F: C2-FORM
# ---------------------------------------------------------------------------

def block_F():
    for m in range(2, 13):
        for d in range(1, m):
            G = m - d
            for u in range(1 << d):
                w, P, v, r, _ = two_arc_data(m, d, u)
                check(v == rot(u, d, r), "F: v = rot_r(u) m=%d d=%d u=%d" % (m, d, u))
                check(v.bit_count() == u.bit_count(),
                      "F: multiset(v) = multiset(u) m=%d d=%d" % (m, d))
                pword = arc_word(u, d, m + d)
                T = double(w, m)
                for s in range(m):
                    check(pair_counts(T, 2 * m, s) ==
                          Counter({k: 2 * c for k, c in pair_counts(w, m, s).items()}),
                          "F: T has twice the circular pairs of w m=%d d=%d s=%d" % (m, d, s))
                for L in range(2, m + 1):
                    check(window_counts(T, 2 * m, L) ==
                          Counter({k: 2 * c for k, c in window_counts(w, m, L).items()}),
                          "F: T has twice the circular windows of w m=%d d=%d L=%d" % (m, d, L))
                for z in anagrams(P, G):
                    A = v | (z << d)
                    X = w
                    S = w | (v << m) | (z << (m + d))
                    check(S == X | (A << m), "F: S = X A m=%d d=%d z=%d" % (m, d, z))
                    check(T == X | (X << m), "F: T = X X m=%d d=%d" % (m, d))
                    check(A.bit_count() == X.bit_count(),
                          "F: A ~ X m=%d d=%d z=%d" % (m, d, z))
                    check(S == pword | (z << (m + d)),
                          "F: S = p[0:m+d] + z m=%d d=%d z=%d" % (m, d, z))
                    check(z.bit_count() == P.bit_count(),
                          "F: z ~ P m=%d d=%d z=%d" % (m, d, z))


# ---------------------------------------------------------------------------
# Block D: C2-DEFECT (general binary X, A anagram, all lags including 0)
# ---------------------------------------------------------------------------

def block_D():
    for m in range(2, 11):
        for X in range(1 << m):
            for A in anagrams(X, m):
                b = [bit(A, j, m) - bit(X, j, m) for j in range(m)]
                check(sum(b) == 0, "D: sum b = 0 m=%d X=%d A=%d" % (m, X, A))
                S = X | (A << m)
                T = double(X, m)
                check(S.bit_count() == T.bit_count(),
                      "D: equal 1-counts m=%d X=%d A=%d" % (m, X, A))
                for s in range(m):
                    lhs = eleven(S, 2 * m, s) - eleven(T, 2 * m, s)
                    lin = sum(b[j] * (bit(X, j - s, m) + bit(X, j + s, m))
                              for j in range(m))
                    quad = sum(b[j] * b[j + s] for j in range(m - s))
                    check(lhs == lin + quad,
                          "D: defect identity m=%d X=%d A=%d s=%d" % (m, X, A, s))
    # The binary pair-count equivalence used throughout: with the number of
    # ones fixed, the 11-count at a lag determines all four pair counts.
    for n in range(2, 9):
        for w in range(1 << n):
            ones = w.bit_count()
            for s in range(n):
                n11 = eleven(w, n, s)
                expected = Counter({(1, 1): n11, (1, 0): ones - n11,
                                    (0, 1): ones - n11,
                                    (0, 0): n - 2 * ones + n11})
                check(pair_counts(w, n, s) == +expected,
                      "D: (ones, n11) determine pairs n=%d w=%d s=%d" % (n, w, s))


# ---------------------------------------------------------------------------
# Block A: ANAGRAM-FAIL
# ---------------------------------------------------------------------------

def block_A():
    X = parse("0001011")
    A = parse("0001101")
    m, L = 7, 6
    S, T = X | (A << m), double(X, m)
    check(5 * m < 6 * L, "A: 5m < 6L")
    check(A.bit_count() == X.bit_count(), "A: A ~ X")
    check(primitive(X, m), "A: X primitive")
    for s in range(L):
        check(pair_counts(S, 2 * m, s) == pair_counts(T, 2 * m, s),
              "A: full lag pairs agree s=%d" % s)
    check(window_counts(S, 2 * m, L) != window_counts(T, 2 * m, L),
          "A: length-L spectra differ")
    check(S != T, "A: S != T")
    in_family = False
    for d in range(1, m + 1):
        G = m - d
        w, P, v, r, _ = two_arc_data(m, d, X)
        if X != w:
            continue
        if (A & ((1 << d) - 1)) == v and (A >> d).bit_count() == P.bit_count():
            in_family = True
    check(not in_family, "A: not in the arc family for any d in [1, m]")
    # Minimality over every X (no rotation quotient), every anagram and every
    # allowed L for m <= 6.
    tested = 0
    for mm in range(2, 7):
        for Xc in range(1 << mm):
            for Ac in anagrams(Xc, mm):
                Sc, Tc = Xc | (Ac << mm), double(Xc, mm)
                for Ll in range((5 * mm) // 6 + 1, mm + 1):
                    tested += 1
                    if all(pair_counts(Sc, 2 * mm, s) == pair_counts(Tc, 2 * mm, s)
                           for s in range(Ll)):
                        check(window_counts(Sc, 2 * mm, Ll) == window_counts(Tc, 2 * mm, Ll),
                              "A: minimality m=%d X=%d A=%d L=%d" % (mm, Xc, Ac, Ll))
    check(tested > 0, "A: minimality range nonempty")
    # m = 1 cannot admit a pair because the packet scope has 2 <= L <= m.
    check(1 < 2, "A: m = 1 is out of scope (L >= 2)")


# ---------------------------------------------------------------------------
# Block R: regime G >= L
# ---------------------------------------------------------------------------

def block_R():
    canonical_instances = 0
    all_instances = 0
    valid_seen = 0
    for m in range(2, 19):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in range(1 << d):
                    w, P, v, r, _ = two_arc_data(m, d, u)
                    T = double(w, m)
                    target = [eleven(T, 2 * m, s) for s in range(L)]
                    RR = rotations(P, G)
                    valid = []
                    for z in anagrams(P, G):
                        S = w | (v << m) | (z << (m + d))
                        if all(eleven(S, 2 * m, s) == target[s] for s in range(L)):
                            valid.append(z)
                            check(z in RR,
                                  "R: lag-valid z not a rotation of P m=%d L=%d d=%d u=%d"
                                  % (m, L, d, u))
                            check(all(pair_counts(S, 2 * m, s) == pair_counts(T, 2 * m, s)
                                      for s in range(L)),
                                  "R: n11-valid z is not full-lag valid m=%d L=%d d=%d" % (m, L, d))
                    valid_seen += len(valid)
                    check(valid == [P],
                          "R: exactly the prefix is lag-valid m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    all_instances += 1
                    if u == canonical(u, d):
                        canonical_instances += 1
    check(canonical_instances == 54, "R: 54 canonical-u instances, got %d" % canonical_instances)
    check(all_instances > canonical_instances, "R: all-u enumeration is larger")
    print("  R: G>=L instances: canonical u %d, all u %d, lag-valid z %d"
          % (canonical_instances, all_instances, valid_seen))

    # The two-arc enumeration's non-prefix certificates at m = 19, 21, 23 are
    # all rotations of P (d = 2, both u, G = L+1).
    for m in (19, 21, 23):
        L, d = m - 3, 2
        for u in (parse("01"), parse("10")):
            w, P, v, r, G = two_arc_data(m, d, u)
            check(G == L + 1, "R: non-prefix range G = L+1")
            T = double(w, m)
            target = [eleven(T, 2 * m, s) for s in range(L)]
            valid = [z for z in anagrams(P, G)
                     if all(eleven(w | (v << m) | (z << (m + d)), 2 * m, s) == target[s]
                            for s in range(L))]
            check(len(valid) == 3, "R: non-prefix m=%d u=%d three valid z" % (m, u))
            check(all(z in rotations(P, G) for z in valid),
                  "R: non-prefix m=%d u=%d valid z are rotations" % (m, u))
            check(sum(1 for z in valid if z != P) == 2,
                  "R: non-prefix m=%d u=%d two non-prefix z" % (m, u))

    # Exact m = 19, L = 16, d = 2 instance for both period words.
    m, L, d = 19, 16, 2
    for u in (parse("10"), parse("01")):
        w, P, v, r, G = two_arc_data(m, d, u)
        check(G == 17 and u.bit_count() == 1, "R: m=19 data")
        T = double(w, m)
        target = [eleven(T, 2 * m, s) for s in range(L)]
        valid = [z for z in anagrams(P, G)
                 if all(eleven(w | (v << m) | (z << (m + d)), 2 * m, s) == target[s]
                        for s in range(L))]
        check(len(valid) == 3, "R: m=19 three lag-valid z u=%d" % u)
        check(all(z in rotations(P, G) for z in valid), "R: m=19 valid z are rotations")
        for z in valid:
            S = w | (v << m) | (z << (m + d))
            check(window_counts(S, 2 * m, L) == Counter({k: 2 * c for k, c in
                                                        window_counts(w, m, L).items()}),
                  "R: m=19 proportional spectrum u=%d z=%d" % (u, z))
        if u == parse("10"):
            expected = {P, rot(P, G, 2), rot(P, G, G - 2)}
            check(set(valid) == expected, "R: m=19 valid set is P, rot_2(P), rot_{-2}(P)")
            # The pure and one-slip sufficient conditions of Sec. 3.1 are not
            # necessary: both fail for z = rot_2(P) while the spectrum holds.
            z = rot(P, G, 2)
            h = m - L
            phases = Counter()
            for a in range(d):
                phases[a] = sum(1 for i in range(h + 1) if i % d == a)
            pure_target = Counter()
            for a, cnt in phases.items():
                pure_target[sum(bit(w, a + j, m) << j for j in range(L))] += cnt - 1
            pure_z = Counter(sum(bit(z, t + j, G) << j for j in range(L))
                             for t in range(G - L + 1))
            check(pure_target != pure_z, "R: m=19 pure-window condition fails for rot_2(P)")
            one_T = Counter()
            one_S = Counter()
            for t in range(1, L):
                tail = sum(bit(w, m - t + j, m) << j for j in range(t))
                head = sum(bit(w, j, m) << (t + j) for j in range(L - t))
                one_T[tail | head] += 2
                one_S[tail | sum(bit(z, j, G) << (t + j) for j in range(L - t))] += 1
                one_S[sum(bit(z, G - t + j, G) << j for j in range(t)) | head] += 1
            check(one_T != one_S, "R: m=19 one-slip condition fails for rot_2(P)")

    # m = 13, L = 11, d = 2, u = 01: the circular-spectrum fibre of P is not
    # sufficient (10 of its 11 members have a bad spectrum).
    m, L, d = 13, 11, 2
    u = parse("01")
    w, P, v, r, G = two_arc_data(m, d, u)
    check(G == L, "R: m=13 has G = L")
    T = double(w, m)
    target = [eleven(T, 2 * m, s) for s in range(L)]
    fibre = [z for z in anagrams(P, G)
             if window_counts(z, G, L) == window_counts(P, G, L)]
    check(len(fibre) == 11, "R: m=13 eleven spectrum-mates, got %d" % len(fibre))
    bad = 0
    for z in fibre:
        S = w | (v << m) | (z << (m + d))
        if window_counts(S, 2 * m, L) != Counter({k: 2 * c for k, c in
                                                  window_counts(w, m, L).items()}):
            bad += 1
    check(bad == 10, "R: m=13 ten bad spectrum-mates, got %d" % bad)
    check(P not in [z for z in fibre if window_counts(w | (v << m) | (z << (m + d)), 2 * m, L)
                    != Counter({k: 2 * c for k, c in window_counts(w, m, L).items()})],
          "R: m=13 the prefix P is good")
    for z in fibre:
        if z == P:
            continue
        S = w | (v << m) | (z << (m + d))
        check(not all(eleven(S, 2 * m, s) == target[s] for s in range(L)),
              "R: m=13 a non-prefix fibre member is lag-valid")


# ---------------------------------------------------------------------------
# Block P: regime G < L
# ---------------------------------------------------------------------------

def block_P():
    # K = 0 (G = L-1): prefix case is spectrum proportional with no lags.
    k0 = 0
    for m in range(2, 15):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G != L - 1:
                    continue
                for u in range(1 << d):
                    w, P, v, r, _ = two_arc_data(m, d, u)
                    S = w | (v << m) | (P << (m + d))
                    T = double(w, m)
                    check(window_counts(S, 2 * m, L) == Counter(
                        {k: 2 * c for k, c in window_counts(w, m, L).items()}),
                        "P: K=0 prefix m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    k0 += 1
    check(k0 > 0, "P: K=0 range nonempty")
    print("  P: K=0 prefix instances (all u) %d" % k0)

    # The displayed K >= 1 bad prefix instance.
    m, L, d, u = 4, 4, 3, parse("001")
    w, P, v, r, G = two_arc_data(m, d, u)
    check((w, P, v, G) == (parse("0010"), parse("0"), parse("010"), 1),
          "P: displayed instance data (m,L,d,u)=(4,4,3,001)")
    check(G < L and d - (m - L) - 1 == 2, "P: displayed instance has K = 2")
    S = w | (v << m) | (P << (m + d))
    T = double(w, m)
    check(window_counts(S, 2 * m, L) != window_counts(T, 2 * m, L),
          "P: displayed prefix instance is spectrum-bad")

    # C2-PREF: only the high lags s = G+1..L-1, every u.
    canonical_instances = 0
    canonical_with_sol = 0
    all_instances = 0
    all_with_sol = 0
    for m in range(2, 13):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L:
                    continue
                K = d - (m - L) - 1
                if K < 1:
                    continue
                for u in range(1 << d):
                    w, P, v, r, _ = two_arc_data(m, d, u)
                    T = double(w, m)
                    high = range(G + 1, L)
                    target = {s: eleven(T, 2 * m, s) for s in high}
                    sols = [z for z in anagrams(P, G)
                            if all(eleven(w | (v << m) | (z << (m + d)), 2 * m, s)
                                   == target[s] for s in high)]
                    check(all(z == P for z in sols),
                          "P: high lags allow z != P m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    for z in sols:
                        S = w | (v << m) | (z << (m + d))
                        check(all(pair_counts(S, 2 * m, s) == pair_counts(T, 2 * m, s)
                                  for s in high),
                              "P: high-lag solution fails full pairs m=%d L=%d" % (m, L))
                    all_instances += 1
                    if sols:
                        all_with_sol += 1
                    if u == canonical(u, d):
                        canonical_instances += 1
                        if sols:
                            canonical_with_sol += 1
    check(canonical_instances == 2102,
          "P: 2102 canonical-u instances, got %d" % canonical_instances)
    check(canonical_with_sol == 307,
          "P: 307 canonical-u instances with a solution, got %d" % canonical_with_sol)
    print("  P: G<L high-lag instances: canonical u %d (%d with solution), all u %d (%d with solution)"
          % (canonical_instances, canonical_with_sol, all_instances, all_with_sol))


# ---------------------------------------------------------------------------
# Block L: the G >= L slip decomposition (Sec. 3.1)
# ---------------------------------------------------------------------------

def p_window(u, d, i, L):
    return sum(bit(u, i + j, d) << j for j in range(L))


def z_window(z, G, t, L):
    return sum(bit(z, t + j, G) << j for j in range(L))


def block_L():
    instances = 0
    pure_holds = 0
    one_slip_holds = 0
    for m in range(2, 19):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                h = m - L
                for u in range(1 << d):
                    w, P, v, r, _ = two_arc_data(m, d, u)
                    z = P
                    S = w | (v << m) | (z << (m + d))
                    T = double(w, m)
                    Tpure = Counter()
                    for i in range(h + 1):
                        Tpure[p_window(u, d, i, L)] += 2
                    Sp = Counter()
                    for i in range(h + d + 1):
                        Sp[p_window(u, d, i, L)] += 1
                    zwin = Counter(z_window(z, G, t, L) for t in range(h - d + 1))
                    MhMd = Counter()
                    ch = Counter(i % d for i in range(h + 1))
                    for a in range(d):
                        for _ in range(ch[a] - 1):
                            MhMd[p_window(u, d, a, L)] += 1
                    check(Tpure - Sp == MhMd,
                          "L: p-part difference m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    check((Sp + zwin == Tpure) == (zwin == MhMd),
                          "L: pure identity equivalence m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    if zwin == MhMd:
                        pure_holds += 1
                    target = Counter()
                    for t in range(1, L):
                        target[p_window(u, d, m - t, L)] += 2
                    oneS = Counter()
                    for t in range(1, L):
                        tail = sum(bit(u, m - t + j, d) << j for j in range(t))
                        head = p_window(u, d, 0, L - t) << t
                        oneS[tail | (z_window(z, G, 0, L - t) << t)] += 1
                        oneS[sum(bit(z, G - t + j, G) << j for j in range(t)) | head] += 1
                    if oneS == target:
                        one_slip_holds += 1
                        check(window_counts(S, 2 * m, L) == window_counts(T, 2 * m, L),
                              "L: one-slip condition implies spectrum m=%d L=%d d=%d" % (m, L, d))
                    if zwin == MhMd and oneS == target:
                        check(window_counts(S, 2 * m, L) == window_counts(T, 2 * m, L),
                              "L: both conditions imply spectrum m=%d L=%d d=%d" % (m, L, d))
                    instances += 1
    check(instances == 60, "L: 60 all-u slip instances, got %d" % instances)
    print("  L: slip instances (all u) %d, pure condition holds %d, one-slip condition holds %d"
          % (instances, pure_holds, one_slip_holds))


# ---------------------------------------------------------------------------
# Block T: c = 3 setup
# ---------------------------------------------------------------------------

def block_T():
    # The displayed configuration: m = 6, w = 001001, starts 0, 3, 12 on Z_18.
    m, n = 6, 18
    w = parse("001001")
    starts = (0, 3, 12)
    S = 0
    for y in range(n):
        S |= bit(w, y, m) << y
    cover = [0] * n
    for s in starts:
        for x in range(m):
            y = (s + x) % n
            check(bit(S, y, n) == bit(w, x, m), "T: arc at %d spells w" % s)
            cover[y] += 1
    gaps = [y for y in range(n) if cover[y] == 0]
    extras = []
    for y in range(n):
        extras.extend([bit(S, y, n)] * max(0, cover[y] - 1))
    check(sorted(bit(S, y, n) for y in gaps) == sorted(extras),
          "T: gap/overlap balance")
    check(len(gaps) == 3, "T: the displayed example has a gap of length 3")
    rels = 0
    for i, j in itertools.combinations(range(3), 2):
        delta = (starts[j] - starts[i]) % n
        delta = min(delta, n - delta)
        if 0 < delta < m:
            for x in range(delta, m):
                check(bit(w, x, m) == bit(w, x - delta, m),
                      "T: displayed period relation delta=%d" % delta)
            rels += 1
    check(rels == 1, "T: exactly one overlapping pair in the displayed example")

    # C3-PER brute force for two arcs on Z_{3m}, both orientations of the
    # circular distance, every consistent pair and every m <= 6.
    for m in range(2, 7):
        n = 3 * m
        for s1 in range(n):
            for s2 in range(n):
                if s1 == s2:
                    continue
                delta = min((s2 - s1) % n, (s1 - s2) % n)
                if not 0 < delta < m:
                    continue
                offsets = {}
                for y in range(n):
                    o1 = (y - s1) % n
                    o2 = (y - s2) % n
                    if o1 < m and o2 < m:
                        offsets[y] = (o1, o2)
                for w in range(1 << m):
                    if not all(bit(w, a, m) == bit(w, b, m) for a, b in offsets.values()):
                        continue
                    for x in range(delta, m):
                        check(bit(w, x, m) == bit(w, x - delta, m),
                              "T: C3-PER m=%d s1=%d s2=%d delta=%d x=%d"
                              % (m, s1, s2, delta, x))

    # C3-TILE: starts 0, m, 2m tile the circle and S = w^3 is non-primitive.
    for m in range(2, 7):
        n = 3 * m
        for w in range(1 << m):
            S = 0
            for y in range(n):
                S |= bit(w, y, m) << y
            check(S == w | (w << m) | (w << (2 * m)), "T: tiling S = w^3")
            check(not primitive(S, n), "T: tiling S is non-primitive")
            check(all((starts_next - starts_prev) == m
                      for starts_prev, starts_next in ((0, m), (m, 2 * m))),
                  "T: tiling gaps are m")


# ---------------------------------------------------------------------------

def main():
    block_F()
    block_D()
    block_A()
    block_R()
    block_P()
    block_L()
    block_T()
    if FAILS:
        print("FAILED: %d of %d audit checks failed" % (FAILS, CHECKS))
        return 1
    print("OK: %d independent audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
