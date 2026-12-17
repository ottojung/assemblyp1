#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o3-rotcls1-506.md (#506 m2).

Written from scratch for the independent audit; no code is shared with the
packet verifier ``verify_506_x10_o3_rotcls1.py`` (different word
representation, different enumeration order, different helper functions).
Standard library only, exact Python integers, no randomness, no floating
point in any decision.

Blocks
  A  Lemma D-D (the lag-``d`` defect identity in boundary form), every small
     instance, every ``u``, every ``k`` including ``0``.
  B  Theorem ROT-CLS-ZERO: for ``q | m``, ``D_d <= 0`` with equality exactly
     when the gap equals ``P`` (which forces ``q | k``).
  C  The explicit ``q``-not-dividing-``m`` examples (``D_d`` zero and
     positive outside the ``q``-orbit).
  D  The exact rotation scan to ``m = 72`` (one representative ``u`` per
     rotation class, as in the packet): instance/rotation counts, both
     ``q``-orbit forms, spectrum proportionality.  ``--all-u-m`` additionally
     scans *every* ``u`` (not only representatives) and compares the
     lag-valid ``k`` set with the representative's.
  E  The junction census setup: the exact window decompositions of ``T`` and
     ``S``, the ``p``-window property of the ``w``-``v`` junction, the two
     obstructions (``J_1 = J_14`` with offsets differing mod ``q``; a
     junction word that is a ``p``-window) and the pairwise non-determination
     witness ``00011011`` / ``00100111``.
  F  The capped bad-spectrum search for ``33 <= m <= 36`` (every ``u``, not
     only representatives, anagram spaces ``<= 20000``): no lag-valid
     bad-spectrum word.
  G  Regressions: the ``m = 31`` full-lag non-rotation and the ``m = 13``
     fibre example.
"""

import argparse
import collections
import itertools
import math
import sys
import time

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + label)


# ------------------------------------------------------------------ helpers

def min_period(word):
    """Minimal period of word^inf (word of length n)."""
    n = len(word)
    for q in range(1, n + 1):
        if n % q == 0 and all(word[i] == word[i % q] for i in range(n)):
            return q
    return n


def periodic_prefix(u, n):
    d = len(u)
    return tuple(u[i % d] for i in range(n))


def circular(word, start, length):
    n = len(word)
    return tuple(word[(start + i) % n] for i in range(length))


def pair11(word, s):
    n = len(word)
    return sum(1 for i in range(n) if word[i] == 1 and word[(i + s) % n] == 1)


def windows(word, length):
    """Multiset of circular windows of the given length."""
    n = len(word)
    return collections.Counter(circular(word, i, length) for i in range(n))


def scale(counter, factor):
    out = collections.Counter()
    for key, value in counter.items():
        out[key] = value * factor
    return out


def normal_form(m, d, u):
    p = periodic_prefix(u, m + d + 2)
    w = p[:m]
    G = m - d
    P = w[:G]
    v = w[G:m]
    return p, w, G, P, v


def defect_vector(S, T, L):
    return [pair11(S, s) - pair11(T, s) for s in range(1, L)]


# ------------------------------------------------------- bitmask machinery

def bits(word):
    out = 0
    for i, x in enumerate(word):
        if x:
            out |= 1 << i
    return out


def rotate_down(mask, shift, width):
    """Bit i of the result is bit (i + shift) mod width of the input."""
    shift %= width
    if shift == 0:
        return mask
    return ((mask >> shift) | (mask << (width - shift))) & ((1 << width) - 1)


def count11(mask, s, width):
    return (mask & rotate_down(mask, s, width)).bit_count()


def window_masks(mask, length, width):
    low = (1 << length) - 1
    return collections.Counter(rotate_down(mask, i, width) & low
                               for i in range(width))


def canonical_words(d):
    """One word per rotation class of {0,1}^d (numeric minimum)."""
    seen = set()
    out = []
    for x in range(1 << d):
        word = tuple((x >> i) & 1 for i in range(d))
        if word in seen:
            continue
        for t in range(d):
            seen.add(tuple(word[(i + t) % d] for i in range(d)))
        out.append(word)
    return out


def all_words(d):
    return list(itertools.product((0, 1), repeat=d))


# ------------------------------------------------------------------ blocks

def block_a(limit_m):
    """Lemma D-D on every small instance (strings, direct sums)."""
    for m in range(4, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                for u in all_words(d):
                    p, w, G, P, v = normal_form(m, d, u)
                    T = w + w
                    base = w + v
                    r = m % d
                    Delta = [p[r + j] - p[j] for j in range(d)]
                    for k in range(G):
                        z = tuple(P[(t + k) % G] for t in range(G))
                        S = base + z
                        lhs = pair11(S, d) - pair11(T, d)
                        e = [z[t] - P[t] for t in range(G)]
                        rhs = (-sum(x * x for x in e)
                               + sum(e[t] * e[t + d] for t in range(G - d))
                               + sum(Delta[j] * e[j] for j in range(d))
                               + sum(e[t] * (p[(t - r) % d] - p[t % d])
                                     for t in range(G - d, G)))
                        check(lhs == rhs, "D-D m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))


def block_b(limit_m):
    """Theorem ROT-CLS-ZERO on every q | m instance in range."""
    instances = 0
    non_orbit = 0
    for m in range(3, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                for u in all_words(d):
                    q = min_period(u)
                    if m % q:
                        continue
                    instances += 1
                    _, w, G, P, v = normal_form(m, d, u)
                    T = w + w
                    Pset = set(P)
                    for k in range(G):
                        z = tuple(P[(t + k) % G] for t in range(G))
                        S = w + v + z
                        Dd = pair11(S, d) - pair11(T, d)
                        check(Dd <= 0, "q|m: D_d<=0 m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))
                        check((Dd == 0) == (z == P),
                              "q|m: D_d=0 iff z=P m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))
                        if k % q:
                            non_orbit += 1
                            check(Dd < 0, "q|m, q not | k: D_d<0 m=%d L=%d d=%d u=%s k=%d"
                                  % (m, L, d, u, k))
                        if z == P:
                            check(k % q == 0, "z=P forces q|k m=%d L=%d d=%d u=%s k=%d"
                                  % (m, L, d, u, k))
    check(instances > 0 and non_orbit > 0, "block B non-vacuous")


def block_c():
    """The explicit q-not-dividing-m examples."""
    examples = [
        (37, 31, 6, (0, 1, 0, 0, 1, 0), 2, 6, 0),   # D_6 = 0 outside the q-orbit
        (25, 21, 4, (1, 0, 0, 0), 2, 20, 0),        # D_{L-1} = 0 outside
        (20, 17, 3, (1, 0, 0), 16, 3, 1),           # D_3 = 1 > 0 outside
    ]
    for m, L, d, u, k, lag, expected in examples:
        p, w, G, P, v = normal_form(m, d, u)
        q = min_period(u)
        T = w + w
        z = tuple(P[(t + k) % G] for t in range(G))
        S = w + v + z
        D = defect_vector(S, T, L)
        check(5 * m < 6 * L and G >= L, "example in regime m=%d" % m)
        check(k % q != 0 and (G - k) % q != 0, "example outside q-orbit m=%d" % m)
        check(D[lag - 1] == expected,
              "example D_%d = %d m=%d" % (lag, expected, m))
    # the first example is not lag-valid: D_2 = 1
    m, L, d, u, k = 37, 31, 6, (0, 1, 0, 0, 1, 0), 2
    _, w, G, P, v = normal_form(m, d, u)
    T = w + w
    z = tuple(P[(t + k) % G] for t in range(G))
    check(defect_vector(w + v + z, T, L)[1] == 1, "m=37 example D_2 = 1")


def scan(max_m, spectrum_m, all_u_m, verbose):
    """The exact rotation scan; returns cumulative counts."""
    instances = 0
    valid = 0
    spectrum_checked = 0
    at = {}
    for m in range(3, max_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                for u in canonical_words(d):
                    q = min_period(u)
                    _, w, G, P, v = normal_form(m, d, u)
                    wm, Pm, vm = bits(w), bits(P), bits(v)
                    T = wm | (wm << m)
                    for k in range(G):
                        S = wm | (vm << m) | (rotate_down(Pm, k, G) << (m + d))
                        if any(count11(S, s, 2 * m) != count11(T, s, 2 * m)
                               for s in range(1, L)):
                            continue
                        valid += 1
                        check(k % q == 0 or (G - k) % q == 0,
                              "q-orbit (both forms) m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))
                        check(min(k, G - k) % q == 0,
                              "q-orbit (strong form) m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))
                        if m <= spectrum_m:
                            spectrum_checked += 1
                            check(window_masks(S, L, 2 * m)
                                  == window_masks(T, L, 2 * m),
                                  "spectrum proportional m=%d L=%d d=%d u=%s k=%d"
                                  % (m, L, d, u, k))
                    instances += 1
        at[m] = (instances, valid, spectrum_checked)
        if verbose:
            print("  m=%d instances=%d lag-valid=%d spectrum=%d"
                  % (m, instances, valid, spectrum_checked), file=sys.stderr)
    check(instances > 0 and valid > 0 and spectrum_checked > 0,
          "block D non-vacuous")
    return instances, valid, spectrum_checked, at


def block_all_u(limit_m, spectrum_m):
    """Every u (not only representatives).

    For every ``(m, L, d, u)`` and every lag-valid ``k``: the two ``q``-orbit
    forms are checked; for ``m <= spectrum_m`` the spectrum is checked too.
    The lag-valid ``k`` set is compared with the canonical representative's
    and the number of differing ``u`` is *reported* (rotation invariance is
    false in general, e.g. ``m = 25``, ``L = 21``, ``d = 3``).
    """
    compared = 0
    differing = 0
    valid_total = 0
    for m in range(4, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                canon = {}
                for u in all_words(d):
                    q = min_period(u)
                    _, w, G, P, v = normal_form(m, d, u)
                    wm, Pm, vm = bits(w), bits(P), bits(v)
                    T = wm | (wm << m)
                    Tc = window_masks(T, L, 2 * m) if m <= spectrum_m else None
                    valid = []
                    for k in range(G):
                        S = wm | (vm << m) | (rotate_down(Pm, k, G) << (m + d))
                        if any(count11(S, s, 2 * m) != count11(T, s, 2 * m)
                               for s in range(1, L)):
                            continue
                        valid.append(k)
                        valid_total += 1
                        check(k % q == 0 or (G - k) % q == 0,
                              "all-u q-orbit m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))
                        check(min(k, G - k) % q == 0,
                              "all-u q-orbit strong m=%d L=%d d=%d u=%s k=%d"
                              % (m, L, d, u, k))
                        if m <= spectrum_m:
                            check(window_masks(S, L, 2 * m) == Tc,
                                  "all-u spectrum m=%d L=%d d=%d u=%s k=%d"
                                  % (m, L, d, u, k))
                    key = min(tuple(u[(i + t) % d] for i in range(d))
                              for t in range(d))
                    if key in canon:
                        compared += 1
                        if valid != canon[key]:
                            differing += 1
                    else:
                        canon[key] = valid
    check(compared > 0 and valid_total > 0, "block all-u non-vacuous")
    return compared, differing, valid_total


def block_e(limit_m):
    """The junction census setup and its obstructions."""
    # (1) exact window decomposition on small instances
    for m in range(4, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            ell = L - 1
            for d in range(1, m - L + 1):
                G = m - d
                for u in canonical_words(d):
                    p, w, G, P, v = normal_form(m, d, u)
                    r = m % d
                    # T decomposition: 2 * p-windows of w + 2 * J_o
                    J = [tuple(p[(r - o + i) % d] for i in range(o))
                         + tuple(p[i % d] for i in range(ell - o))
                         for o in range(1, ell)]
                    check(windows(w + w, ell)
                          == scale(collections.Counter(
                              tuple(p[i:i + ell]) for i in range(m - ell + 1)), 2)
                          + scale(collections.Counter(J), 2),
                          "T window decomposition m=%d L=%d d=%d u=%s"
                          % (m, L, d, u))
                    for z in (P, tuple(reversed(P))):
                        S = w + v + z
                        good = collections.Counter()
                        K = collections.Counter()
                        Kp = collections.Counter()
                        zint = collections.Counter()
                        for i in range(2 * m):
                            win = circular(S, i, ell)
                            if i <= m - ell:
                                check(win == tuple(p[i:i + ell]),
                                      "w-internal is a p-window")
                                good[win] += 1
                            elif i < m:
                                o = m - i
                                if o >= ell - d:
                                    check(win == tuple(p[i:i + ell]),
                                          "crossing-m p-window")
                                    good[win] += 1
                                else:
                                    check(win == tuple(p[(r - o - d + j) % d]
                                                       for j in range(o + d))
                                          + tuple(z[j] for j in range(ell - o - d)),
                                          "crossing-m K word")
                                    K[tuple(p[(r - (o + d) + j) % d] for j in range(o + d))
                                      + tuple(z[j] for j in range(ell - o - d))] += 1
                            elif i < m + d:
                                o = m + d - i
                                if i + ell <= m + d:
                                    check(win == tuple(p[i:i + ell]),
                                          "v-internal is a p-window")
                                    good[win] += 1
                                else:
                                    check(win == tuple(p[(r - o + j) % d]
                                                       for j in range(o))
                                          + tuple(z[j] for j in range(ell - o)),
                                          "v-to-z K word")
                                    K[tuple(p[(r - o + j) % d] for j in range(o))
                                      + tuple(z[j] for j in range(ell - o))] += 1
                            elif i <= m + d + G - ell:
                                zint[win] += 1
                            else:
                                o = 2 * m - i
                                check(win == tuple(z[G - o + j] for j in range(o))
                                      + tuple(p[j] for j in range(ell - o)),
                                      "z-to-w K' word")
                                Kp[tuple(z[G - o + j] for j in range(o))
                                   + tuple(p[j] for j in range(ell - o))] += 1
                        check(windows(S, ell) == good + K + Kp + zint,
                              "S window decomposition m=%d L=%d d=%d u=%s"
                              % (m, L, d, u))
                        check(sum(K.values()) == ell - 1
                              and sum(Kp.values()) == ell - 1,
                              "K and K' each have ell-1 windows m=%d L=%d d=%d u=%s"
                              % (m, L, d, u))

    # (2) the two obstructions
    q, u, r, ell = 5, (0, 0, 1, 0, 1), 3, 15
    p = periodic_prefix(u, 4 * q + ell + 10)

    def J_of(o):
        return tuple(p[(r - o + i) % q] for i in range(o)) \
            + tuple(p[i % q] for i in range(ell - o))

    check(J_of(1) == J_of(14), "junction collision J_1 = J_14")
    check((14 - 1) % q != 0, "collision offsets differ mod q")

    q, u, r, ell = 3, (0, 0, 1), 1, 5
    p = periodic_prefix(u, 4 * q + ell + 10)

    def J2(o):
        return tuple(p[(r - o + i) % q] for i in range(o)) \
            + tuple(p[i % q] for i in range(ell - o))

    word = J2(4)
    check(word == (0, 0, 1, 0, 0), "J_4 is the word 00100 (not 00)")
    check(any(word == tuple(p[(t + i) % q] for i in range(ell))
              for t in range(q)), "junction word is a p-window")

    # (3) pairwise lags do not determine the 3-mer multiset
    W1 = tuple(int(c) for c in "00011011")
    W2 = tuple(int(c) for c in "00100111")
    check(sum(W1) == sum(W2), "pairwise witness: equal letter count")
    check(all(pair11(W1, s) == pair11(W2, s) for s in range(8)),
          "pairwise witness: equal n_11 at every lag")
    check(windows(W1, 3) != windows(W2, 3),
          "pairwise witness: different 3-mer multisets")


def block_f(limit_m, cap):
    """Capped bad-spectrum search, every u."""
    tested = 0
    lagvalid = 0
    for m in range(33, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                for u in all_words(d):
                    _, w, G, P, v = normal_form(m, d, u)
                    ones = sum(P)
                    if math.comb(G, ones) > cap:
                        continue
                    wm, vm = bits(w), bits(v)
                    T = wm | (wm << m)
                    Tc = window_masks(T, L, 2 * m)
                    for z in anagram_masks(G, ones):
                        tested += 1
                        S = wm | (vm << m) | (z << (m + d))
                        if any(count11(S, s, 2 * m) != count11(T, s, 2 * m)
                               for s in range(1, L)):
                            continue
                        lagvalid += 1
                        check(window_masks(S, L, 2 * m) == Tc,
                              "bad-spectrum word m=%d L=%d d=%d u=%s z=%d"
                              % (m, L, d, u, z))
    check(tested > 0 and lagvalid > 0, "block F non-vacuous")
    return tested, lagvalid


def anagram_masks(G, ones):
    """Every G-bit mask with the given number of ones (Gosper's hack)."""
    if ones == 0:
        yield 0
        return
    if ones > G:
        return
    x = (1 << ones) - 1
    limit = 1 << G
    while x < limit:
        yield x
        low = x & -x
        ripple = x + low
        x = (((ripple ^ x) >> 2) // low) | ripple


def block_g():
    """The m = 31 witness and the m = 13 fibre example."""
    m, L, d, u = 31, 26, 2, (1, 0)
    p, w, G, P, v = normal_form(m, d, u)
    zw = "01101010101010101010101010110"
    z = tuple(int(c) for c in zw)
    S = w + v + z
    T = w + w
    check(5 * m < 6 * L and G >= L, "m=31 in regime")
    check(sorted(z) == sorted(P), "m=31: z is an anagram of P")
    check(all(x == 0 for x in defect_vector(S, T, L)),
          "m=31: all lags s < 26 vanish")
    check(pair11(S, 26) - pair11(T, 26) == 1, "m=31: first failure s=26 is 1")
    check(all(z != tuple(P[(t + k) % G] for t in range(G)) for k in range(G)),
          "m=31: z is not a rotation of P")
    check(windows(S, L) == windows(T, L), "m=31: spectrum proportional")
    check(min_period(S) == 2 * m, "m=31: S primitive")
    check(min_period(T) == m, "m=31: w^2 non-primitive")
    check(all(circular(T, t, 2 * m) != S for t in range(2 * m)),
          "m=31: no rotation of T equals S")

    m, L, d, u = 13, 11, 2, (0, 1)
    p, w, G, P, v = normal_form(m, d, u)
    T = w + w
    Tc = windows(T, L)
    valid = []
    good = 0
    for k in range(G):
        z = tuple(P[(t + k) % G] for t in range(G))
        S = w + v + z
        if windows(S, L) == Tc:
            good += 1
        if not any(defect_vector(S, T, L)):
            valid.append(k)
    check(valid == [0], "m=13: only P is lag-valid")
    check(good == 1, "m=13: only P's spectrum is proportional")


# -------------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-m", type=int, default=72,
                    help="rotation scan bound (default 72)")
    ap.add_argument("--spectrum-m", type=int, default=72,
                    help="spectrum checks for m <= this (default 72)")
    ap.add_argument("--small-m", type=int, default=20,
                    help="string-level blocks A, B, E bound (default 20)")
    ap.add_argument("--all-u-m", type=int, default=24,
                    help="every-u scan bound (default 24; 0 disables)")
    ap.add_argument("--all-u-spectrum-m", type=int, default=None,
                    help="every-u spectrum bound (default: --all-u-m)")
    ap.add_argument("--bad-m", type=int, default=36,
                    help="capped bad-spectrum search bound (default 36)")
    ap.add_argument("--cap", type=int, default=20000,
                    help="anagram-space cap (default 20000)")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    if args.quick:
        args.max_m = 30
        args.spectrum_m = 24
        args.small_m = 14
        args.all_u_m = 18
        args.bad_m = 34
    t0 = time.time()
    block_a(args.small_m)
    block_b(args.small_m + 6)
    block_c()
    instances, valid, spectrum, at = scan(args.max_m, args.spectrum_m,
                                          args.all_u_m, args.verbose)
    print("scan m <= %d: %d instances, %d lag-valid rotations, %d spectrum checks"
          % (args.max_m, instances, valid, spectrum))
    for bound in (40, 48, 56):
        if bound in at:
            print("  at m <= %d: %d instances, %d lag-valid"
                  % (bound, at[bound][0], at[bound][1]))
    if args.all_u_m:
        spectrum_u = (args.all_u_m if args.all_u_spectrum_m is None
                      else args.all_u_spectrum_m)
        compared, differing, valid_total = block_all_u(args.all_u_m, spectrum_u)
        print("all-u m <= %d (spectrum m <= %d): %d rotation comparisons, "
              "%d differing lag-valid sets, %d lag-valid rotations"
              % (args.all_u_m, spectrum_u, compared, differing, valid_total))
    block_e(min(args.small_m, 12))
    tested, lagvalid = block_f(args.bad_m, args.cap)
    print("bad-spectrum search 33 <= m <= %d (cap %d): %d anagrams tested, "
          "%d lag-valid" % (args.bad_m, args.cap, tested, lagvalid))
    block_g()
    print("%d checks" % CHECKS)
    print("OK (%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
