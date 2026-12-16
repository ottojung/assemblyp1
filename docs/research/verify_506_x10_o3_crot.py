#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-crot-506.md (#506 milestone 2).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.  Words are Python ints used as bit masks (bit i from
the right = position i); lag checks are popcounts of masked rotations, so
every lag comparison is exact.  Blocks:

  A. GEN-LOW: for G >= L and 1 <= s <= G-d, the general-gap defect identity
     D_s = F_s + lin_s + cross_s + quad_s (Lemma GEN-LOW of the note).
  B. LOW-ROT: every z satisfying the low lags s <= G-d is a rotation of P
     (m <= 22, d >= 2; the d = 1 case is trivial since G = m-1, P constant
     or alternating-free); low != full examples recorded.
  C. PREF-EXT: D_G(z) = -ham(z, P) for every gap word, every G < L instance
     (m <= 20, including the G < d range left open by R-O3ROT-1).
  D. HIGH-SPEC: for z = P and G < L, high lags (s = G+1..L-1) hold iff the
     length-L spectrum is proportional (m <= 18).
  E. C2-ROT census to m <= 24 (necklace convention, as in x10-o3-rot Block E):
     150 instances, 156 valid words, all rotations, all spectra good;
     multi-solution instances exactly m = 19, 21, 23 (d = 2).
  F. The ten new multi-solution instances at 25 <= m <= 29 (four with d = 3,
     the first non-vacuous-TOP multis): each claimed triple is lag-valid
     with proportional spectrum; TOP analysis (vacuous d = 2, TOP_2 = 0 d = 3).

Exactness of the solution sets ("exactly these three") for m >= 25 is proved
by the committed Go searcher verify_506_x10_o3_crot_census.go (rerunnable;
its m <= 24 output reproduces Block E exactly); Block F checks the claimed
solutions themselves.  The verifier checks the displayed instances and the
finite statements at the stated ranges; the universal proofs are in the note.
"""

import itertools
import sys
from collections import Counter

CHECKS = 0
FAILS = 0


def check(cond, msg):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        print("FAIL:", msg)


def wi(tup):
    x = 0
    for c in tup:
        x = (x << 1) | c
    return x


def rotm(x, n, s):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | ((x & ((1 << s) - 1)) << (n - s))) & ((1 << n) - 1)


def specint(x, n, L):
    ws = []
    for i in range(n):
        wv = 0
        for j in range(L):
            wv = (wv << 1) | ((x >> (n - 1 - ((i + j) % n))) & 1)
        ws.append(wv)
    return Counter(ws)


def arc_data(m, d, u):
    r = m % d
    q = m // d
    w = tuple((u * (q + 2))[:m])
    G = m - d
    return w, w[:G], w[G:m], r


def rotations_of(P):
    G = len(P)
    return {tuple(P[(i + j) % G] for j in range(G)) for i in range(G)}


# ---------------------------------------------------------------------------
# Block A: GEN-LOW general-gap defect identity
# ---------------------------------------------------------------------------

def block_A(M=14):
    ninst = 0
    for m in range(6, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(2, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    W, Pp = wi(w), wi(P)
                    Delta = [v[j] - w[j] for j in range(d)]
                    n = 2 * m
                    T = (W << m) | W
                    tdist = [bin(T & rotm(T, n, s)).count("1") for s in range(L)]
                    ones = bin(Pp).count("1")
                    for pos in itertools.combinations(range(G), ones):
                        z = [0] * G
                        for i in pos:
                            z[i] = 1
                        zt = tuple(z)
                        S = (((W << d) | wi(v)) << G) | wi(zt)
                        e = [zt[t] - P[t] for t in range(G)]
                        for s in range(1, min(L, G - d + 1)):
                            D = bin(S & rotm(S, n, s)).count("1") - tdist[s]
                            Fs = (sum(Delta[j] * (((W >> (m - 1 - ((j - s) % m))) & 1)
                                      + ((W >> (m - 1 - ((j + s) % m))) & 1))
                                      for j in range(d)))
                            Fs += (sum(Delta[j] * Delta[j + s] for j in range(d - s))
                                   if s < d else 0)
                            lin = sum(e[t] * (w[(d + t - s) % m] + w[(d + t + s) % m])
                                      for t in range(G))
                            if s <= d:
                                cross = sum(Delta[d - s + k] * e[k] for k in range(s))
                            else:
                                cross = sum(Delta[j] * e[j + s - d]
                                            for j in range(min(d, m - s)))
                            quad = sum(e[t] * e[t + s] for t in range(G - s))
                            check(D == Fs + lin + cross + quad,
                                  "A: GEN-LOW m=%d L=%d d=%d s=%d" % (m, L, d, s))
                    ninst += 1
    check(ninst > 0, "A: nonempty range")


# ---------------------------------------------------------------------------
# Block B: low lags force rotation
# ---------------------------------------------------------------------------

def block_B(M=24):
    # d = 1 is analytic (P constant, so z = P is the only anagram); enumerate d >= 2.
    ninst = neq = 0
    for m in range(6, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(2, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    W = wi(w)
                    n = 2 * m
                    T = (W << m) | W
                    tdist = [bin(T ^ rotm(T, n, s)).count("1") for s in range(L)]
                    RR = rotations_of(P)
                    ones = sum(P)
                    Vlow = set()
                    Vfull = set()
                    for pos in itertools.combinations(range(G), ones):
                        z = [0] * G
                        for i in pos:
                            z[i] = 1
                        zt = tuple(z)
                        S = (((W << d) | wi(v)) << G) | wi(zt)
                        badlow = badfull = False
                        for s in range(1, L):
                            if bin(S ^ rotm(S, n, s)).count("1") != tdist[s]:
                                badfull = True
                                if s <= G - d:
                                    badlow = True
                                    break
                        if not badfull:
                            Vfull.add(zt)
                        if not badlow:
                            # low-valid means: no failing lag among s <= G-d
                            ok = True
                            for s in range(1, min(L, G - d + 1)):
                                if bin(S ^ rotm(S, n, s)).count("1") != tdist[s]:
                                    ok = False
                                    break
                            if ok:
                                Vlow.add(zt)
                    for zt in Vlow:
                        check(zt in RR, "B: low-valid z is a rotation m=%d L=%d d=%d u=%s"
                              % (m, L, d, u))
                    if Vlow != Vfull:
                        neq += 1
                    ninst += 1
    check(ninst > 0, "B: nonempty range")
    check(neq > 0, "B: low != full occurs (top lags do work)")


# ---------------------------------------------------------------------------
# Block C: D_G = -ham for every G < L instance (includes G < d)
# ---------------------------------------------------------------------------

def block_C(M=20):
    ninst = 0
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L or G < 1:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    W = wi(w)
                    n = 2 * m
                    T = (W << m) | W
                    nT = bin(T & rotm(T, n, G)).count("1")
                    ones = sum(P)
                    for pos in itertools.combinations(range(G), ones):
                        z = [0] * G
                        for i in pos:
                            z[i] = 1
                        zt = tuple(z)
                        S = (((W << d) | wi(v)) << G) | wi(zt)
                        D = bin(S & rotm(S, n, G)).count("1") - nT
                        ham = sum(1 for t in range(G) if zt[t] != P[t])
                        check(D == -ham, "C: D_G=-ham m=%d L=%d d=%d G<d=%s"
                              % (m, L, d, G < d))
                        if D == 0:
                            check(zt == P, "C: s=G forces z=P m=%d d=%d" % (m, d))
                    ninst += 1
    check(ninst > 0, "C: nonempty range")


# ---------------------------------------------------------------------------
# Block D: high lags <=> spectrum for z = P, G < L
# ---------------------------------------------------------------------------

def block_D(M=18):
    nTT = nTF = 0
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L or G < 1:
                    continue
                if L - G - 1 < 1:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    W = wi(w)
                    n = 2 * m
                    S = (((W << d) | wi(v)) << G) | wi(P)
                    T = (W << m) | W
                    tdist = [bin(T ^ rotm(T, n, s)).count("1") for s in range(L)]
                    high = all(bin(S ^ rotm(S, n, s)).count("1") == tdist[s]
                               for s in range(G + 1, L))
                    good = specint(S, n, L) == specint(T, n, L)
                    check(high == good, "D: high<=>spec m=%d L=%d d=%d u=%s"
                          % (m, L, d, u))
                    nTT += 1
    check(nTT > 0, "D: nonempty range")


# ---------------------------------------------------------------------------
# Block E: C2-ROT census to m <= 24 (necklace convention)
# ---------------------------------------------------------------------------

def block_E(M=24):
    ninst = nvalid = 0
    multi = []
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    W = wi(w)
                    Pp = wi(P)
                    n = 2 * m
                    T = (W << m) | W
                    tdist = [bin(T ^ rotm(T, n, s)).count("1") for s in range(L)]
                    pre = (W << d) | wi(v)
                    RR = rotations_of(P)
                    specT = specint(T, n, L)
                    ones = bin(Pp).count("1")
                    sols = []
                    z = (1 << ones) - 1
                    limit = 1 << G
                    if ones == 0:
                        seq = [0]
                    else:
                        seq = None
                    if seq is None:
                        while z < limit:
                            S = (pre << G) | z
                            ok = True
                            for s in range(1, L):
                                if bin(S ^ rotm(S, n, s)).count("1") != tdist[s]:
                                    ok = False
                                    break
                            if ok:
                                sols.append(z)
                            c = z & (-z)
                            if c == 0:
                                break
                            rr = z + c
                            z = (((rr ^ z) >> 2) // c) | rr
                    else:
                        for z in seq:
                            S = (pre << G) | z
                            if all(bin(S ^ rotm(S, n, s)).count("1") == tdist[s]
                                   for s in range(1, L)):
                                sols.append(z)
                    for z in sols:
                        zt = tuple((z >> (G - 1 - t)) & 1 for t in range(G))
                        check(zt in RR, "E: lag-valid z is a rotation m=%d L=%d d=%d"
                              % (m, L, d))
                        S = (pre << G) | z
                        check(specint(S, n, L) == specT,
                              "E: lag-valid z spectrum-good m=%d L=%d d=%d" % (m, L, d))
                    ninst += 1
                    nvalid += len(sols)
                    if len(sols) > 1:
                        multi.append((m, L, d, u, len(sols)))
    check(ninst == 150, "E: covers 150 G>=L instances to m=24")
    check(nvalid == 156, "E: 156 lag-valid gap words to m=24")
    check(sorted(multi) == sorted([(19, 16, 2, (0, 1), 3), (21, 18, 2, (0, 1), 3),
                                   (23, 20, 2, (0, 1), 3)]),
          "E: multi-solution instances are exactly m=19,21,23 (d=2)")


# ---------------------------------------------------------------------------
# Block F: the ten new multi-solution instances at 25 <= m <= 29
# ---------------------------------------------------------------------------

NEW_MULTIS = [
    # (m, L, d, u_bitint, [rotation offsets k with z = rotr_bits(P, G, k)]),
    # bit convention identical to verify_506_x10_o3_crot_census.go:
    # bit t (from the right) = letter at position t.
    (25, 21, 2, 0b01, [0, 2, 21]),
    (25, 22, 2, 0b01, [0, 2, 21]),
    (25, 21, 3, 0b011, [0, 3, 19]),
    (26, 22, 3, 0b001, [0, 3, 20]),
    (27, 23, 2, 0b01, [0, 2, 23]),
    (27, 24, 2, 0b01, [0, 2, 23]),
    (28, 24, 3, 0b011, [0, 3, 22]),
    (29, 25, 2, 0b01, [0, 2, 25]),
    (29, 26, 2, 0b01, [0, 2, 25]),
    (29, 25, 3, 0b001, [0, 3, 23]),
]

TOP_NONVACUOUS = [
    # (m, L, d, u_bitint): TOP system is the single equation TOP_2 = 0 with value 0
    (25, 21, 3, 0b011),
    (26, 22, 3, 0b001),
    (28, 24, 3, 0b011),
    (29, 25, 3, 0b001),
]


def bits_rotm(x, n, s):
    # Go-identical rotation: bit t = position t; right rotation by s.
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def specbits(x, n, L):
    # forward windows under the bit-position convention (bit t = position t)
    ws = []
    for i in range(n):
        wv = 0
        for j in range(L):
            wv = (wv << 1) | ((x >> ((i + j) % n)) & 1)
        ws.append(wv)
    return Counter(ws)


def block_F():
    for (m, L, d, ub, ks) in NEW_MULTIS:
        G = m - d
        w = 0
        for t in range(m):
            w |= ((ub >> (t % d)) & 1) << t
        P = w & ((1 << G) - 1)
        v = (w >> G) & ((1 << d) - 1)
        n = 2 * m
        T = (w << m) | w
        tdist = [bin(T ^ bits_rotm(T, n, s)).count("1") for s in range(L)]
        pre = w | (v << m)
        specT = specbits(T, n, L)
        for k in ks:
            z = bits_rotm(P, G, k)
            S = pre | (z << (m + d))
            check(all(bin(S ^ bits_rotm(S, n, s)).count("1") == tdist[s]
                      for s in range(1, L)),
                  "F: claimed z lag-valid m=%d L=%d d=%d k=%d" % (m, L, d, k))
            check(specbits(S, n, L) == specT,
                  "F: claimed z spectrum-good m=%d L=%d d=%d k=%d" % (m, L, d, k))
    for (m, L, d, ub) in TOP_NONVACUOUS:
        w = 0
        for t in range(m):
            w |= ((ub >> (t % d)) & 1) << t
        r = m % d
        h = m - L
        g0 = h - d + 1
        check(g0 == 2 and d == 3, "F: single-equation TOP range m=%d" % m)
        Delta = [((ub >> ((t + r) % d)) & 1) - ((ub >> t) & 1) for t in range(d)]
        top2 = sum(Delta[t] * Delta[t + 2] for t in range(d - 2))
        check(top2 == 0, "F: TOP_2=0 holds m=%d L=%d d=%d" % (m, L, d))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if FAILS:
        print("FAILED: %d of %d checks failed" % (FAILS, CHECKS))
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
