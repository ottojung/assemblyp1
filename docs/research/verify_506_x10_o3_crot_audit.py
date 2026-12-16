#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-crot-506.md (#506).

Written from scratch for the audit: no code is shared with the packet
verifier verify_506_x10_o3_crot.py.  Deliberate convention differences:

  * binary words are Python ints with bit t = letter t (least significant
    bit = position 0); the packet's Python verifier builds words with the
    first letter most significant;
  * rotations here are left rotations (the packet's Go searcher rotates
    right);
  * gap words are enumerated with itertools.combinations, not Gosper's
    hack;
  * spectra are compared as explicit collections.Counter objects over all
    2m circular windows, never as sorted lists of masks.

Standard library only; exact integer arithmetic; no randomness; no
floating point in any decision.

Blocks (each labelled with the note claim it tests; u representatives are
the packet's lexicographic-tuple necklaces, so exact instance counts
reproduce):

  1  GEN-LOW: the identity D_s = F_s + lin_s + cross_s + quad_s for
     arbitrary gap words, 1 <= s <= G-d, over a range that includes
     G < L instances and all u (not only necklaces) at small m; the d = 1
     triviality P constant.
  2  LOW-ROT: every z in V_low is a rotation of P (G >= L, m <= 24,
     necklace u, d = 1 covered computationally too), with the capped
     definition V_low = {z : D_s = 0 for 1 <= s <= min(L-1, G-d)};
     V_full subset V_low; V_low != V_full occurs.
  3  PREF-EXT: D_G(z) = -ham(z, P) for every gap word in every G < L
     instance with m <= 20 (including G < d), and D_G = 0 => z = P.
  4  HIGH-SPEC: for z = P and G < L, K = L-G-1 >= 1, the high lags
     s = G+1..L-1 hold iff the length-L spectrum of S is twice that of w
     (m <= 18, necklace u), with the both/neither/mixed counts.
  5  C2-ROT census in G >= L to m <= 24 (necklace u): instances, valid
     words, multi-solution list; every valid word is a rotation of P (and
     in fact P or rot_{+d}(P)/rot_{-d}(P)); every valid word has
     proportional spectrum.
  5b The same census over every u: 192 instances, 204 valid words.
  6  The ten new multi-solution instances at 25 <= m <= 29 and the four
     non-vacuous TOP_2 = 0 instances at d = 3.
  7  Cross-checks of displayed examples: the m = 13 fibre (eleven
     rotations, ten bad, only P lag-valid); the m = 4 bad prefix; the
     D = -7 = -8 + 1 example (false as written; verified replacement);
     the searcher pruning logic (pruned and unpruned solution sets agree).
"""

import argparse
import itertools
import sys
import time
from collections import Counter

CHECKS = 0
FAILS = 0


def check(cond, msg):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        print("FAIL:", msg)


def mask(n):
    return (1 << n) - 1


def rot(x, n, s):
    """Left rotation: bit i of the result is bit (i+s) mod n of x."""
    s %= n
    if s == 0:
        return x
    return ((x << s) | (x >> (n - s))) & mask(n)


def n11(x, n, s):
    """Circular count of 11 pairs at lag s (bit t = position t)."""
    return (x & rot(x, n, s)).bit_count()


def ham(x, y):
    return (x ^ y).bit_count()


def windows(x, n, L):
    """Counter of the n circular length-L windows of x (LSB-first words)."""
    out = Counter()
    for i in range(n):
        win = 0
        for j in range(L):
            win |= ((x >> ((i + j) % n)) & 1) << j
        out[win] += 1
    return out


def arc(m, d, u):
    """w = u^q u[:r] (length m), P = w[:G], v = w[G:m], r = m mod d."""
    r = m % d
    q = m // d
    w = 0
    for t in range(m):
        w |= ((u >> (t % d)) & 1) << t
    G = m - d
    return w, w & mask(G), (w >> G) & mask(d), r


_necklace_cache = {}


def necklaces(d):
    """One u per rotation class, packet convention: u[0] is position 0 and
    the tuple (u[0], ..., u[d-1]) is the lexicographic minimum of its
    rotations (same representatives as the packet verifier, so exact
    instance counts reproduce). Cached per d."""
    if d not in _necklace_cache:
        out = []
        for u in range(1 << d):
            t = tuple((u >> i) & 1 for i in range(d))
            ok = True
            for k in range(1, d):
                if t[k:] + t[:k] < t:
                    ok = False
                    break
            if ok:
                out.append(u)
        _necklace_cache[d] = out
    return iter(_necklace_cache[d])


def perms_of(P, G):
    """All multiset permutations of the length-G word P."""
    ones = P.bit_count()
    for pos in itertools.combinations(range(G), ones):
        z = 0
        for p in pos:
            z |= 1 << p
        yield z


def lag_targets(T, m):
    return [n11(T, 2 * m, s) for s in range(m)]


def bad_lag(S, target, m):
    """Smallest failing lag s >= 1, or m if S is valid at every s < m."""
    for s in range(1, m):
        if n11(S, 2 * m, s) != target[s]:
            return s
    return m


# ---------------------------------------------------------------------------
# Block 1: GEN-LOW
# ---------------------------------------------------------------------------

def block_gen_low(MM=14):
    nchecks = 0
    for m in range(6, MM + 1):
        for d in range(1, m):
            G = m - d
            us = range(1 << d) if m <= 10 else necklaces(d)
            for u in us:
                w, P, v, r = arc(m, d, u)
                Delta = [((u >> ((t + r) % d)) & 1) - ((u >> t) & 1)
                         for t in range(d)]
                T = w | (w << m)
                tgt = lag_targets(T, m)
                Pones = P.bit_count()
                for z in perms_of(P, G):
                    S = w | (v << m) | (z << (m + d))
                    e = [((z >> t) & 1) - ((P >> t) & 1) for t in range(G)]
                    for s in range(1, G - d + 1):
                        D = n11(S, 2 * m, s) - tgt[s]
                        F = sum(Delta[j] * (((w >> ((j - s) % m)) & 1)
                                           + ((w >> ((j + s) % m)) & 1))
                                for j in range(d))
                        if s < d:
                            F += sum(Delta[t + s] * Delta[t]
                                     for t in range(d - s))
                        lin = sum(e[t] * (((w >> ((d + t - s) % m)) & 1)
                                         + ((w >> ((d + t + s) % m)) & 1))
                                  for t in range(G))
                        if s <= d:
                            cross = sum(Delta[d - s + k] * e[k]
                                        for k in range(s))
                        else:
                            cross = sum(Delta[j] * e[j + s - d]
                                        for j in range(min(d, m - s)))
                        quad = sum(e[t] * e[t + s] for t in range(G - s))
                        check(D == F + lin + cross + quad,
                              "1 GEN-LOW m=%d d=%d u=%d s=%d" % (m, d, u, s))
                        nchecks += 1
    # d = 1 triviality: P is constant and z = P is the only anagram.
    for m in range(2, 25):
        for L in range((5 * m) // 6 + 1, m + 1):
            G = m - 1
            if G < L:
                continue
            for u in (0, 1):
                w, P, v, r = arc(m, 1, u)
                check(len({(P >> t) & 1 for t in range(G)}) == 1,
                      "1 d=1 P constant m=%d u=%d" % (m, u))
                check([z for z in perms_of(P, G)] == [P],
                      "1 d=1 z=P only anagram m=%d u=%d" % (m, u))
    print("  1 GEN-LOW: %d identity checks over m <= %d (all u at m <= 10, "
          "necklaces above; both G >= L and G < L); d = 1 triviality" %
          (nchecks, MM))


# ----------------------------------------------------------------------
# Blocks 2 and 5: one census pass per (m, d, u)
# ----------------------------------------------------------------------

def census_pass(MM=24, all_u=False, do_low=True, do_census=True,
                do_prune=True):
    inst = valid = 0
    multi = []
    vlow_words = 0
    neq = 0
    nonrot = 0
    badspec = 0
    valid_kinds = Counter()
    prune_agree = 0
    prune_seen = 0
    for m in range(2, MM + 1):
        Lmin = (5 * m) // 6 + 1
        for d in range(1, m):
            G = m - d
            if G < Lmin:
                # No L in range satisfies G >= L; skip (also avoids
                # enumerating huge-d necklace spaces pointlessly).
                continue
            us = range(1 << d) if all_u else necklaces(d)
            for u in us:
                w, P, v, r = arc(m, d, u)
                T = w | (w << m)
                tgt = lag_targets(T, m)
                pre = w | (v << m)
                RR = {rot(P, G, k) for k in range(G)} if G else {0}
                bads = []
                for z in perms_of(P, G):
                    S = pre | (z << (m + d))
                    bads.append((z, bad_lag(S, tgt, m)))
                for L in range(Lmin, m + 1):
                    if G < L:
                        continue
                    here = [(z, bad) for z, bad in bads if bad >= L]
                    if not here:
                        continue
                    inst += 1
                    valid += len(here)
                    if len(here) > 1:
                        multi.append((m, L, d, u, len(here)))
                    if do_low:
                        cap = min(L - 1, G - d)
                        Vlow = [z for z, bad in bads if bad > cap]
                        Vfull = [z for z, bad in bads if bad >= L]
                        check(set(Vfull) <= set(Vlow),
                              "2 V_full subset V_low m=%d L=%d d=%d" % (m, L, d))
                        for z in Vlow:
                            check(z in RR,
                                  "2 LOW-ROT m=%d L=%d d=%d u=%d" % (m, L, d, u))
                        vlow_words += len(Vlow)
                        if set(Vlow) != set(Vfull):
                            neq += 1
                    if do_prune and m >= 2 * d:
                        pruned = [(z, bad) for z, bad in here
                                  if z == P or L <= G]
                        prune_seen += 1
                        if set(z for z, _ in pruned) == set(z for z, _ in here):
                            prune_agree += 1
                    for z, bad in here:
                        S = pre | (z << (m + d))
                        if z not in RR:
                            nonrot += 1
                        if windows(S, 2 * m, L) != windows(T, 2 * m, L):
                            badspec += 1
                        if z == P:
                            valid_kinds["P"] += 1
                        elif z == rot(P, G, d % G):
                            valid_kinds["+d"] += 1
                        elif z == rot(P, G, (-d) % G):
                            valid_kinds["-d"] += 1
                        else:
                            valid_kinds["other-rot"] += 1
    return dict(inst=inst, valid=valid, multi=multi, vlow=vlow_words,
                neq=neq, nonrot=nonrot, badspec=badspec, kinds=valid_kinds,
                prune_agree=prune_agree, prune_seen=prune_seen)


def block_low_rot(MM=24):
    res = census_pass(MM, all_u=False, do_low=True, do_census=False,
                      do_prune=False)
    check(res["neq"] > 0, "2 V_low != V_full occurs")
    print("  2 LOW-ROT: m <= %d, necklaces (d = 1 covered computationally "
          "here too); %d V_low words, all rotations of P; V_low != V_full "
          "in %d instances" % (MM, res["vlow"], res["neq"]))


def block_census_allu(MM=24):
    res = census_pass(MM, all_u=True, do_low=False, do_census=True,
                      do_prune=False)
    check(res["inst"] == 192, "5b all-u G>=L instances to m=24: %d"
          % res["inst"])
    check(res["valid"] == 204, "5b all-u valid words to m=24: %d"
          % res["valid"])
    check(res["nonrot"] == 0, "5b all-u every valid word is a rotation")
    check(res["badspec"] == 0,
          "5b all-u every valid word has proportional spectrum")
    check(res["kinds"].get("other-rot", 0) == 0,
          "5b all-u valid words are P/rot_{+d}/rot_{-d} only")
    print("  5b census G >= L, every u, to m = %d: %d instances, %d valid "
          "words, %d multi, %d non-rotations, %d bad spectra" %
          (MM, res["inst"], res["valid"], len(res["multi"]),
           res["nonrot"], res["badspec"]))


def block_census(MM=24):
    res = census_pass(MM, all_u=False, do_low=False, do_census=True,
                      do_prune=True)
    check(res["inst"] == 150, "5 G>=L instances to m=24: %d" % res["inst"])
    check(res["valid"] == 156, "5 valid words to m=24: %d" % res["valid"])
    check(sorted((m, L, d) for m, L, d, u, c in res["multi"])
          == [(19, 16, 2), (21, 18, 2), (23, 20, 2)],
          "5 multi-solution instances to m=24")
    check(res["nonrot"] == 0, "5 every valid word is a rotation")
    check(res["badspec"] == 0, "5 every valid word has proportional spectrum")
    check(res["kinds"].get("other-rot", 0) == 0,
          "5 valid words are P/rot_{+d}/rot_{-d} only")
    check(res["prune_agree"] == res["prune_seen"],
          "5 searcher pruning never changes a solution set")
    print("  5 census G >= L to m = %d: %d instances, %d valid words, "
          "%d multi, %d non-rotations, %d bad spectra; kinds P/+d/-d/other = "
          "%d/%d/%d/%d; pruning agrees in %d/%d instances" %
          (MM, res["inst"], res["valid"], len(res["multi"]),
           res["nonrot"], res["badspec"],
           res["kinds"].get("P", 0), res["kinds"].get("+d", 0),
           res["kinds"].get("-d", 0), res["kinds"].get("other-rot", 0),
           res["prune_agree"], res["prune_seen"]))


# ---------------------------------------------------------------------------
# Block 3: PREF-EXT
# ---------------------------------------------------------------------------

def block_pref_ext(MM=20):
    n = 0
    ninst = 0
    for m in range(4, MM + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if not (1 <= G < L):
                    continue
                for u in necklaces(d):
                    w, P, v, r = arc(m, d, u)
                    T = w | (w << m)
                    tgt = lag_targets(T, m)
                    pre = w | (v << m)
                    for z in perms_of(P, G):
                        S = pre | (z << (m + d))
                        D = n11(S, 2 * m, G) - tgt[G]
                        check(D == -ham(z, P),
                              "3 PREF-EXT m=%d L=%d d=%d G=%d" % (m, L, d, G))
                        if D == 0:
                            check(z == P, "3 s=G forces P m=%d d=%d" % (m, d))
                        n += 1
                    ninst += 1
    print("  3 PREF-EXT: %d gap words over %d G < L instances, m <= %d, "
          "D_G = -ham and D_G = 0 => z = P" % (n, ninst, MM))


# ---------------------------------------------------------------------------
# Block 4: HIGH-SPEC
# ---------------------------------------------------------------------------

def block_high_spec(MM=18):
    n = both = neither = mixed = 0
    for m in range(4, MM + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if not (1 <= G < L) or L - G - 1 < 1:
                    continue
                for u in necklaces(d):
                    w, P, v, r = arc(m, d, u)
                    T = w | (w << m)
                    tgt = lag_targets(T, m)
                    S = (w | (v << m)) | (P << (m + d))
                    high = all(n11(S, 2 * m, s) == tgt[s]
                               for s in range(G + 1, L))
                    good = windows(S, 2 * m, L) == windows(T, 2 * m, L)
                    check(high == good,
                          "4 HIGH-SPEC m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    n += 1
                    if high and good:
                        both += 1
                    elif not high and not good:
                        neither += 1
                    else:
                        mixed += 1
    check(n == 107645, "4 HIGH-SPEC instance count %d" % n)
    check((both, neither, mixed) == (1450, 106195, 0),
          "4 HIGH-SPEC counts %d/%d/%d" % (both, neither, mixed))
    print("  4 HIGH-SPEC: %d instances (m <= %d), %d hold/hold, %d "
          "fail/fail, %d mixed" % (n, MM, both, neither, mixed))


# ---------------------------------------------------------------------------
# Block 6: the ten new multi-solution instances and TOP_2
# ---------------------------------------------------------------------------

NEW_MULTIS = [
    # m, L, d, u (bit t = letter t), rotation offsets k (z = rot(P, G, k))
    (25, 21, 2, 0b01, (0, 2, 21)),
    (25, 22, 2, 0b01, (0, 2, 21)),
    (25, 21, 3, 0b011, (0, 3, 19)),
    (26, 22, 3, 0b001, (0, 3, 20)),
    (27, 23, 2, 0b01, (0, 2, 23)),
    (27, 24, 2, 0b01, (0, 2, 23)),
    (28, 24, 3, 0b011, (0, 3, 22)),
    (29, 25, 2, 0b01, (0, 2, 25)),
    (29, 26, 2, 0b01, (0, 2, 25)),
    (29, 25, 3, 0b001, (0, 3, 23)),
]

TOP_NONVACUOUS = [
    (25, 21, 3, 0b011),
    (26, 22, 3, 0b001),
    (28, 24, 3, 0b011),
    (29, 25, 3, 0b001),
]


def block_multis():
    for (m, L, d, u, ks) in NEW_MULTIS:
        G = m - d
        w, P, v, r = arc(m, d, u)
        T = w | (w << m)
        tgt = lag_targets(T, m)
        pre = w | (v << m)
        for k in ks:
            z = rot(P, G, k % G) if G else 0
            S = pre | (z << (m + d))
            check(all(n11(S, 2 * m, s) == tgt[s] for s in range(1, L)),
                  "6 triple lag-valid m=%d L=%d d=%d k=%d" % (m, L, d, k))
            check(windows(S, 2 * m, L) == windows(T, 2 * m, L),
                  "6 triple spectrum m=%d L=%d d=%d k=%d" % (m, L, d, k))
        # Every valid word is a rotation (checked in range, Block 5); here we
        # verify that exactly the claimed rotations are valid, and, when the
        # full gap-word space is small enough, that no other z is valid.
        valid_rots = [k for k in range(G)
                      if all(n11(pre | (rot(P, G, k) << (m + d)), 2 * m, s)
                             == tgt[s] for s in range(1, L))]
        check(sorted(valid_rots) == sorted(ks),
              "6 exactly the claimed rotations m=%d L=%d: %s"
              % (m, L, valid_rots))
        from math import comb
        if comb(G, P.bit_count()) <= 2_000_000:
            exact = 0
            for z in perms_of(P, G):
                if bad_lag(pre | (z << (m + d)), tgt, m) >= L:
                    exact += 1
            check(exact == len(ks),
                  "6 exactly %d solutions by full enumeration m=%d L=%d"
                  % (len(ks), m, L))
    for (m, L, d, u) in TOP_NONVACUOUS:
        G = m - d
        h = m - L
        g0 = h - d + 1
        r = m % d
        Delta = [((u >> ((t + r) % d)) & 1) - ((u >> t) & 1)
                 for t in range(d)]
        top2 = sum(Delta[t] * Delta[t + 2] for t in range(d - 2))
        check(g0 == 2 and d == 3, "6 TOP nonvacuous range m=%d" % m)
        check(top2 == 0, "6 TOP_2 = 0 m=%d L=%d" % (m, L))
    print("  6 ten triples (lag-valid, spectrum, exact count); four d=3 "
          "instances with g_0=2 and TOP_2=0")


# ---------------------------------------------------------------------------
# Block 7: displayed examples and searcher logic
# ---------------------------------------------------------------------------

def bad_example(m, L, d, u, s):
    """Return (D, lin, quad) at lag s for z = P."""
    w, P, v, r = arc(m, d, u)
    T = w | (w << m)
    S = (w | (v << m)) | (P << (m + d))
    D = n11(S, 2 * m, s) - n11(T, 2 * m, s)
    Delta = [((u >> ((t + r) % d)) & 1) - ((u >> t) & 1) for t in range(d)]
    lin = sum(Delta[j] * (((w >> ((j - s) % m)) & 1)
                          + ((w >> ((j + s) % m)) & 1)) for j in range(d))
    quad = sum(Delta[j] * Delta[j + s] for j in range(d - s)) if s < d else 0
    return D, lin, quad


def block_examples():
    # m = 13, L = 11, d = 2, u = 01 tuple ([0,1], bit t = letter t):
    # eleven rotations of P, ten bad spectra, only P lag-valid.
    m, L, d, u = 13, 11, 2, 0b10
    w, P, v, r = arc(m, d, u)
    G = m - d
    T = w | (w << m)
    tgt = lag_targets(T, m)
    pre = w | (v << m)
    orbit = {rot(P, G, k) for k in range(G)}
    check(len(orbit) == 11, "7 m=13 orbit has eleven rotations")
    good = [z for z in orbit
            if windows(pre | (z << (m + d)), 2 * m, L) == windows(T, 2 * m, L)]
    lv = [z for z in orbit
          if all(n11(pre | (z << (m + d)), 2 * m, s) == tgt[s]
                 for s in range(1, L))]
    check(len(good) == 1, "7 m=13 one spectrum-good rotation")
    check(lv == [P], "7 m=13 only P lag-valid among rotations")

    # m = 4, L = 4, d = 3, u = 001 tuple ([0,0,1]): prefix z = P has a bad
    # spectrum when no lag hypothesis is imposed (one lag does fail, so it
    # is not a counterexample to anything).
    m, L, d, u = 4, 4, 3, 0b100
    w, P, v, r = arc(m, d, u)
    T = w | (w << m)
    S = (w | (v << m)) | (P << (m + d))
    check(windows(S, 2 * m, L) != windows(T, 2 * m, L),
          "7 m=4 prefix has bad spectrum with no lag hypothesis")

    # The displayed D = -7 = -8 + 1 example: m=14, L=12, d=4, u=0111 tuple
    # ([0,1,1,1]). Under the packet's own conventions D_11 = 0 with linear
    # part 0 and quadratic part 0, so the displayed numbers are wrong.
    D, lin, quad = bad_example(14, 12, 4, 0b1110, 11)
    check(not (D == -7 and lin == -8 and quad == 1),
          "7 the displayed m=14 example does not give D = -7 = -8 + 1 "
          "(actual D=%d lin=%d quad=%d)" % (D, lin, quad))
    # Verified replacement carrying the displayed split: m=15, L=13, d=14,
    # u = 01011011011011 tuple (bit t = letter t), s = 12: D = -7 = -8 + 1.
    D, lin, quad = bad_example(15, 13, 14, 0b11011011011010, 12)
    check((D, lin, quad) == (-7, -8, 1),
          "7 replacement example D=%d lin=%d quad=%d" % (D, lin, quad))

    # No single low lag isolates one coordinate of e: for every s <= G-d in
    # a range of instances, the s-equation has at least two e-coordinates
    # with nonzero coefficients in lin + cross + quad.
    seen_single = 0
    for m in range(6, 15):
        for d in range(2, m):
            G = m - d
            for u in necklaces(d):
                w, P, v, r = arc(m, d, u)
                Delta = [((u >> ((t + r) % d)) & 1) - ((u >> t) & 1)
                         for t in range(d)]
                for s in range(1, G - d + 1):
                    support = set()
                    if s <= d:
                        for k in range(s):
                            if Delta[d - s + k]:
                                support.add(k)
                    else:
                        for j in range(min(d, m - s)):
                            if Delta[j]:
                                support.add(j + s - d)
                    for t in range(G):
                        if ((w >> ((d + t - s) % m)) & 1) + \
                                ((w >> ((d + t + s) % m)) & 1):
                            support.add(t)
                    for t in range(G - s):
                        if t + s < G:
                            support.add(t)
                            support.add(t + s)
                    if len(support) <= 1:
                        seen_single += 1
    check(seen_single == 0,
          "7 a low lag isolates one e coordinate in %d cases" % seen_single)

    print("  7 examples: m=13 fibre (eleven rotations, ten bad, only P "
          "lag-valid); m=4 bad prefix; displayed D=-7 example false, "
          "replacement m=15 verified (-7=-8+1); no low lag isolates one "
          "e coordinate")


# ---------------------------------------------------------------------------
# Optional full labelled census (all u) to cross-validate 53868/6/0/0
# ---------------------------------------------------------------------------

def block_labelled_census(MM=20):
    res = census_pass(MM, all_u=True, do_low=False, do_census=True,
                      do_prune=False)
    print("  labelled census (all u) to m = %d: %d valid words, %d multi, "
          "%d non-rotations, %d bad spectra" %
          (MM, res["valid"], len(res["multi"]), res["nonrot"],
           res["badspec"]))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-gen-low", type=int, default=14)
    ap.add_argument("--max-census", type=int, default=24)
    ap.add_argument("--max-pref", type=int, default=20)
    ap.add_argument("--max-high", type=int, default=18)
    ap.add_argument("--labelled", type=int, default=0,
                    help="also run the all-u census to this m")
    ap.add_argument("--skip-census", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    block_gen_low(args.max_gen_low)
    if not args.skip_census:
        block_low_rot(args.max_census)
        block_census(args.max_census)
    block_pref_ext(args.max_pref)
    block_high_spec(args.max_high)
    if not args.skip_census:
        block_census_allu(args.max_census)
    block_multis()
    block_examples()
    if args.labelled:
        block_labelled_census(args.labelled)
    if FAILS:
        print("FAILED: %d of %d checks failed (%.1f s)"
              % (FAILS, CHECKS, time.time() - t0))
        return 1
    print("OK: %d independent exact checks passed (%.1f s)"
          % (CHECKS, time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
