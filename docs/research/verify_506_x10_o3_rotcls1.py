#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-rotcls1-506.md (#506 milestone 2).

Standard library only, exact Python integers, no randomness, no floating point in
any decision.  It checks:

  A. the general lag-``d`` defect identity (boundary form) of the note;
  B. the ``q | m`` subcase of ROT-CLS-(1) on every instance in range: for
     ``q = minperiod(u)`` dividing ``m``, every rotation ``rot_k(P)`` with
     ``q`` not dividing ``k`` has ``D_d < 0``, and ``D_d = 0`` exactly when the
     gap equals ``P`` (then ``q | k``);
  C. the exact rotation scan: every lag-valid rotation is in the corrected
     ``q``-orbit (both forms) and has a proportional ``L``-spectrum;
  D. the ``q | m`` full pair-lag census: every gap anagram satisfying every
     lag-pair count is ``q``-periodic (together with the note's proof this is
     the spectrum subcase);
  E. the two junction-word obstructions for the general ``q``-not-dividing-
     ``m`` census (a collision ``J_o = J_o'`` with ``o' - o`` not a multiple
     of ``q``, and a junction word that is a ``p``-window);
  F. the ``m = 31`` full-lag non-rotation and the ``m = 13`` fibre example;
  G. the bad-spectrum anagram search (bounded, exact): no lag-valid gap word
     with a non-proportional spectrum is found in the searched range.

Every block asserts what it checks; the script prints the number of checks and
``OK`` only if all of them pass.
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


# ---------------------------------------------------------------- basic words

def minperiod(u):
    """Minimal period of the infinite repetition u^infty (q divides len(u))."""
    n = len(u)
    for q in range(1, n + 1):
        if n % q == 0 and all(u[i] == u[i % q] for i in range(n)):
            return q
    return n


def minperiod_int(u, d):
    """Minimal period of the d-bit word u (bits are letters)."""
    for q in range(1, d + 1):
        if d % q:
            continue
        mask = (1 << q) - 1
        pattern = u & mask
        if all(((u >> start) & mask) == pattern for start in range(0, d, q)):
            return q
    return d


def rot(W, s, N):
    """Cyclic rotation of the N-bit word W by s positions."""
    s %= N
    if s == 0:
        return W
    return ((W >> s) | ((W & ((1 << s) - 1)) << (N - s))) & ((1 << N) - 1)


def n11(W, s, N):
    return (W & rot(W, s, N)).bit_count()


def pair_counts(W, s, N):
    c = collections.Counter()
    for j in range(N):
        c[((W >> j) & 1, (W >> ((j + s) % N)) & 1)] += 1
    return c


def window_counts(W, L, N):
    """Multiset of length-L circular windows of the N-bit word W (rolling)."""
    c = collections.Counter()
    window = 0
    for i in range(L):
        window |= ((W >> i) & 1) << i
    for i in range(N):
        c[window] += 1
        nxt = (window >> 1) | (((W >> ((i + L) % N)) & 1) << (L - 1))
        window = nxt
    return c


# ------------------------------------------------------------ the normal form

def normal_form(m, d, u):
    """Two-arc normal form: w = u^q u[:r] of length m, P = w[:G], v = w[G:m]."""
    p = [u[i % d] for i in range(m + d + 2)]
    w = [p[i] for i in range(m)]
    G = m - d
    P = w[:G]
    v = w[G:m]
    return p, w, P, v, G, m % d


def masks(m, d, u):
    p, w, P, v, G, r = normal_form(m, d, u)
    wm = 0
    for j in range(m):
        if w[j]:
            wm |= 1 << j
    Pm = 0
    for j in range(G):
        if P[j]:
            Pm |= 1 << j
    vm = 0
    for j in range(d):
        if v[j]:
            vm |= 1 << j
    return wm, Pm, vm, G, r


def defect_vector(m, L, d, u, k):
    wm, Pm, vm, G, r = masks(m, d, u)
    z = rot(Pm, k, G)
    S = wm | (vm << m) | (z << (m + d))
    T = wm | (wm << m)
    N = 2 * m
    return [n11(S, s, N) - n11(T, s, N) for s in range(1, L)], S, T, z


def anagrams(G, ones):
    for comb in itertools.combinations(range(G), ones):
        z = 0
        for i in comb:
            z |= 1 << i
        yield z


def u_representatives(d):
    for u in range(1 << d):
        if u == min(rot(u, t, d) for t in range(d)):
            yield tuple((u >> i) & 1 for i in range(d))


# ------------------------------------------------------------------- blocks

def block_a(limit_m):
    """The general D_d identity of the note."""
    for m in range(4, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                for u in itertools.product((0, 1), repeat=d):
                    p, w, P, v, G, r = normal_form(m, d, u)
                    T = w + w
                    S_base = w + v
                    for k in range(1, m - d):
                        z = [P[(t + k) % G] for t in range(G)]
                        S = S_base + z
                        lhs = sum(1 for j in range(2 * m) if S[j] == 1 and S[(j + d) % (2 * m)] == 1) \
                            - sum(1 for j in range(2 * m) if T[j] == 1 and T[(j + d) % (2 * m)] == 1)
                        e = [z[t] - P[t] for t in range(G)]
                        Delta = [p[r + j] - p[j] for j in range(d)]
                        rhs = (-sum(x * x for x in e)
                               + sum(e[t] * e[t + d] for t in range(G - d))
                               + sum(Delta[j] * e[j] for j in range(d))
                               + sum(e[t] * (p[(t - r) % d] - p[t % d]) for t in range(G - d, G)))
                        check(lhs == rhs, "D_d identity m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))


def block_b(limit_m):
    """ROT-CLS-(1) in the q | m subcase."""
    instances = 0
    non_orbit = 0
    for m in range(3, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                for u in itertools.product((0, 1), repeat=d):
                    q = minperiod(u)
                    if m % q:
                        continue
                    instances += 1
                    wm, Pm, vm, G, r = masks(m, d, u)
                    T = wm | (wm << m)
                    for k in range(G):
                        z = rot(Pm, k, G)
                        S = wm | (vm << m) | (z << (m + d))
                        Dd = n11(S, d, 2 * m) - n11(T, d, 2 * m)
                        e_zero = (z == Pm)
                        if k % q:
                            non_orbit += 1
                            check(Dd < 0, "q|m, q not | k: D_d<0 m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))
                        check((Dd == 0) == e_zero, "q|m: D_d=0 iff z=P m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))
                        if e_zero:
                            check(q and k % q == 0, "q|m: z=P implies q|k")
    check(instances > 0 and non_orbit > 0, "block B non-vacuous")


def block_c(limit_m, max_spectrum_m, verbose=False):
    """Exact rotation scan: lag-valid rotations are q-orbit and spectrum-good."""
    instances = 0
    valid = 0
    N = 0
    for m in range(3, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                N = 2 * m
                for u in u_representatives(d):
                    q = minperiod(u)
                    wm, Pm, vm, G, r = masks(m, d, u)
                    T = wm | (wm << m)
                    for k in range(G):
                        z = rot(Pm, k, G)
                        S = wm | (vm << m) | (z << (m + d))
                        if any(n11(S, s, N) - n11(T, s, N) for s in range(1, L)):
                            continue
                        valid += 1
                        check(k % q == 0 or (G - k) % q == 0,
                              "q-orbit (corrected) m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))
                        check(min(k, G - k) % q == 0,
                              "q-orbit (strong) m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))
                        if m <= max_spectrum_m:
                            check(window_counts(S, L, N) == window_counts(T, L, N),
                                  "spectrum proportional m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))
                    instances += 1
        if verbose:
            print("  m=%d instances=%d lag-valid rotations=%d" % (m, instances, valid), file=sys.stderr)
    check(instances > 0 and valid > 0, "block C non-vacuous")


def block_d(limit_m, cap):
    """q | m full pair-lag census: every solution is q-periodic."""
    solutions = 0
    for m in range(4, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                for u in u_representatives(d):
                    q = minperiod(u)
                    if q < 2 or m % q:
                        continue
                    wm, Pm, vm, G, r = masks(m, d, u)
                    ones = Pm.bit_count()
                    if math.comb(G, ones) > cap:
                        continue
                    T = wm | (wm << m)
                    Tc = [pair_counts(T, s, 2 * m) for s in range(L)]
                    for z in anagrams(G, ones):
                        S = wm | (vm << m) | (z << (m + d))
                        if not all(pair_counts(S, s, 2 * m) == Tc[s] for s in range(L)):
                            continue
                        solutions += 1
                        check(all(((S >> j) & 1) == ((S >> ((j + q) % (2 * m))) & 1)
                                  for j in range(2 * m)),
                              "q|m full-lag solution is q-periodic m=%d L=%d d=%d u=%s z=%d" % (m, L, d, u, z))
    check(solutions > 0, "block D non-vacuous")


def block_e():
    """Junction-word obstructions and the pairwise/3-mer non-determination."""
    # collision J_1 = J_14 at q=5, u=00101, r=3, ell=15
    q, u, r, ell = 5, (0, 0, 1, 0, 1), 3, 15
    p = [u[i % q] for i in range(4 * q + ell + 10)]

    def J(o):
        return tuple(p[(r - o + i) % q] for i in range(o)) + tuple(p[i % q] for i in range(ell - o))

    check(J(1) == J(14), "junction collision J_1 = J_14")
    check((14 - 1) % q != 0, "collision offsets differ mod q")
    # p-window junction word: q=3, u=001, r=1, ell=5, o=4
    q, u, r, ell = 3, (0, 0, 1), 1, 5
    p = [u[i % q] for i in range(4 * q + ell + 10)]

    def J2(o):
        return tuple(p[(r - o + i) % q] for i in range(o)) + tuple(p[i % q] for i in range(ell - o))

    word = J2(4)
    check(any(word == tuple(p[(t + i) % q] for i in range(ell)) for t in range(q)),
          "junction word is a p-window")

    # pairwise lag counts (equivalently n_11 and the letter count) do not
    # determine the 3-mer multiset: W1 = 00011011, W2 = 00100111 at N = 8.
    W1, W2, N = 0b11011000, 0b11100100, 8
    check(W1.bit_count() == W2.bit_count(), "pairwise example: equal letter count")
    check(all(n11(W1, s, N) == n11(W2, s, N) for s in range(N)),
          "pairwise example: equal n_11 at every lag")
    check(window_counts(W1, 3, N) != window_counts(W2, 3, N),
          "pairwise example: different 3-mer multisets")


def block_f():
    """m = 31 witness and m = 13 fibre example."""
    m, L, d, u = 31, 26, 2, (1, 0)
    wm, Pm, vm, G, r = masks(m, d, u)
    T = wm | (wm << m)
    zw = "01101010101010101010101010110"
    z = 0
    for i, ch in enumerate(zw):
        if ch == "1":
            z |= 1 << i
    S = wm | (vm << m) | (z << (m + d))
    check((z.bit_count() == Pm.bit_count()), "m=31: z is an anagram of P")
    D = [n11(S, s, 2 * m) - n11(T, s, 2 * m) for s in range(1, L)]
    check(all(x == 0 for x in D), "m=31: all lags s < 26 vanish")
    check((n11(S, 26, 2 * m) - n11(T, 26, 2 * m)) == 1, "m=31: first failure s=26 with D=1")
    check(all(z != rot(Pm, kk, G) for kk in range(G)), "m=31: z is not a rotation of P")
    check(window_counts(S, L, 2 * m) == window_counts(T, L, 2 * m), "m=31: spectrum proportional")
    check(minperiod_int(S, 2 * m) == 2 * m, "m=31: S primitive (period 62)")
    check(minperiod_int(T, 2 * m) == m, "m=31: T = w^2 non-primitive")
    check(all(rot(T, t, 2 * m) != S for t in range(2 * m)), "m=31: no rotation of T equals S")

    m, L, d, u = 13, 11, 2, (0, 1)
    wm, Pm, vm, G, r = masks(m, d, u)
    T = wm | (wm << m)
    T_spec = window_counts(T, L, 2 * m)
    valid = []
    good = 0
    for k in range(G):
        z = rot(Pm, k, G)
        S = wm | (vm << m) | (z << (m + d))
        if window_counts(S, L, 2 * m) == T_spec:
            good += 1
        if not any(n11(S, s, 2 * m) - n11(T, s, 2 * m) for s in range(1, L)):
            valid.append(k)
    check(valid == [0], "m=13: only P is lag-valid")
    check(good == 1, "m=13: only P's S-spectrum is proportional (ten rotations are bad)")


def block_g(limit_m, cap):
    """Bounded bad-spectrum search: no lag-valid bad-spectrum gap word found."""
    tested = 0
    lagvalid = 0
    for m in range(33, limit_m + 1):
        for L in range(2, m):
            if 5 * m >= 6 * L:
                continue
            for d in range(1, m - L + 1):
                G = m - d
                for u in u_representatives(d):
                    wm, Pm, vm, G, r = masks(m, d, u)
                    ones = Pm.bit_count()
                    if math.comb(G, ones) > cap:
                        continue
                    T = wm | (wm << m)
                    for z in anagrams(G, ones):
                        tested += 1
                        S = wm | (vm << m) | (z << (m + d))
                        if any(n11(S, s, 2 * m) - n11(T, s, 2 * m) for s in range(1, L)):
                            continue
                        lagvalid += 1
                        check(window_counts(S, L, 2 * m) == window_counts(T, L, 2 * m),
                              "lag-valid bad-spectrum word m=%d L=%d d=%d u=%s z=%d" % (m, L, d, u, z))
    check(tested > 0 and lagvalid > 0, "block G non-vacuous")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-m", type=int, default=56, help="rotation scan bound (default 56; 72 takes about a minute)")
    ap.add_argument("--spectrum-m", type=int, default=48, help="spectrum checks are done for m <= this (default 48)")
    ap.add_argument("--quick", action="store_true", help="small bounds")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    limit = args.max_m
    if args.quick:
        limit = 30
    block_a(26 if not args.quick else 18)
    block_b(40 if not args.quick else 26)
    block_c(limit, args.spectrum_m if not args.quick else 30, args.verbose)
    block_d(18 if not args.quick else 14, 2000)
    block_e()
    block_f()
    block_g(36 if not args.quick else 34, 20000)
    print("%d checks" % CHECKS)
    print("OK (%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
