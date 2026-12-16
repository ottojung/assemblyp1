#!/usr/bin/env python3
"""Independent exact audit of docs/research/x10-o3-rot-506.md (#506 M2).

Written from scratch for the audit; it shares no code with the packet
verifier verify_506_x10_o3_rot.py.  Standard library only, exact integer
arithmetic, no floating point in any decision, no randomness (the few
"sampled" families below are fixed deterministic patterns).

Conventions used here (deliberately different from the packet verifier):
words are tuples of 0/1 read left to right; in the heavy block a word of
length n is also stored as an int with bit i = letter i (least significant
bit first).  A circular pair count is written pair11(W, s) and computed by
index arithmetic (or popcount in the heavy block).

Blocks
  1  ROT-BQ / LIN / END-LAG: b-structure, residue sums, truncated
     autocorrelations, both linear parts, the master lag formula, and
     lag-valid <=> TOP, for EVERY period word u at m <= 26 (the packet
     verifier only runs u up to rotation).
  2  ROT-SHIFT: S_{-d} is the right rotation of S_{+d}, with equal lag
     vectors and spectra, for every u at m <= 26.
  3  SLOT: the disjunction for every x in {-1,0,1}^d (d <= 6) and, wider
     than the packet, every x in {-2,...,2}^d (d <= 5) satisfying TOP.
  4  MATCH: the four window equalities both ways, for every u,
     m <= 40, d <= 8.
  5  Census: U/V/Zp word forms, the p-identity, and END-SPEC
     (TOP => proportional spectrum for both end swaps), every u at
     m <= 26.
  6  C2-PREF-STRONG: D_G(z) = -ham(z,P) for every u and every gap word at
     m <= 16 (including the m < 2d range the packet verifier skips), plus
     fixed families at m = 17..20.
  7  C2-ROT finite extension: the labelled necklace census (150 instances,
     156 valid words, multi-solutions exactly at m = 19, 21, 23) and the
     full `every u` extension at m <= 24 (all valid words are P, rot_{+d}
     or rot_{-d}, all spectra proportional), with the m = 19 facts.
"""

import itertools
import sys
from collections import Counter

OK_CHECKS = 0
BAD_CHECKS = 0


def expect(condition, label):
    global OK_CHECKS, BAD_CHECKS
    if condition:
        OK_CHECKS += 1
    else:
        BAD_CHECKS += 1
        print("FAIL: " + label)


# ---------------------------------------------------------------------------
# elementary word tools
# ---------------------------------------------------------------------------

def circular_pair11(word, shift):
    """Number of i with word[i] = word[(i+shift) % n] = 1."""
    n = len(word)
    return sum(1 for i in range(n) if word[i] == 1 and word[(i + shift) % n] == 1)


def window_multiset(word, length):
    n = len(word)
    bag = Counter()
    for start in range(n):
        bag[tuple(word[(start + j) % n] for j in range(length))] += 1
    return bag


def doubled(bag):
    out = Counter()
    for key, value in bag.items():
        out[key] = 2 * value
    return out


def period_word(m, d, u):
    """w = u^q u[:r] with q, r the quotient and remainder of m by d."""
    q, r = divmod(m, d)
    return tuple((u * (q + 2))[:m])


def arc_pieces(m, d, u):
    w = period_word(m, d, u)
    gap = m - d
    P = w[:gap]
    v = w[gap:m]
    return w, P, v, m % d, gap


def gap_words(P):
    """All distinct multiset permutations of P, in lexicographic order."""
    G = len(P)
    for ones in itertools.combinations(range(G), sum(P)):
        z = [0] * G
        for i in ones:
            z[i] = 1
        yield tuple(z)


def rotations_of(word):
    n = len(word)
    return {tuple(word[(k + i) % n] for i in range(n)) for k in range(n)}


def rotate(word, k):
    n = len(word)
    return tuple(word[(i + k) % n] for i in range(n))


def necklaces(d):
    for u in itertools.product((0, 1), repeat=d):
        if u == min(rotate(u, k) for k in range(d)):
            yield u


def l_min(m):
    """Smallest L with 5m < 6L."""
    return 5 * m // 6 + 1


# ---------------------------------------------------------------------------
# Block 1: rotation defect, linear parts, end-swap lag formula
# ---------------------------------------------------------------------------

def block_rotation_defect(M=26):
    instances = 0
    nonzero_top = 0
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                r = m % d
                for u in itertools.product((0, 1), repeat=d):
                    w = period_word(m, d, u)
                    P = w[:G]
                    v = w[G:m]
                    delta = [u[(t + r) % d] - u[t] for t in range(d)]
                    z_plus = tuple(P[(t + d) % G] for t in range(G))
                    z_minus = tuple(P[(t - d) % G] for t in range(G))
                    defect = [v[j] - w[j] for j in range(d)] + \
                             [z_plus[t] - w[d + t] for t in range(G)]
                    expect(defect == delta + [0] * (G - d) + [-x for x in delta],
                           "1: b-structure m=%d L=%d d=%d u=%s" % (m, L, d, u))
                    for rho in range(d):
                        residue = sum(defect[j] for j in range(rho, m, d))
                        expect(residue == delta[rho] - delta[(rho - r) % d],
                               "1: B_rho m=%d d=%d rho=%d" % (m, d, rho))
                    top = lambda g: sum(delta[t + g] * delta[t] for t in range(d - g))
                    trunc = lambda s: sum(delta[t + s] * delta[t]
                                          for t in range(d - s)) if s < d else 0
                    S = w + v + z_plus
                    T = w + w
                    for s in range(1, L):
                        quad = sum(defect[j] * defect[j + s] for j in range(m - s))
                        quad_formula = (2 * trunc(s) if s < d else 0) - \
                            (top(G - s) if s > G - d else 0)
                        expect(quad == quad_formula,
                               "1: Q_s m=%d L=%d d=%d s=%d" % (m, L, d, s))
                        lin_plus = sum(defect[j] * w[(j + s) % m] for j in range(m))
                        lin_minus = sum(defect[j] * w[(j - s) % m] for j in range(m))
                        expect(lin_plus == -trunc(s),
                               "1: L+ m=%d d=%d s=%d" % (m, d, s))
                        expect(lin_minus == (-trunc(s) if s < d else 0),
                               "1: L- m=%d d=%d s=%d" % (m, d, s))
                        lag = circular_pair11(S, s) - circular_pair11(T, s)
                        expect(lag == lin_plus + lin_minus + quad,
                               "1: master m=%d L=%d d=%d s=%d" % (m, L, d, s))
                        if s <= G - d:
                            expect(lag == 0, "1: small/mid m=%d d=%d s=%d" % (m, d, s))
                        else:
                            nonzero_top += (top(G - s) != 0)
                            expect(lag == -top(G - s),
                                   "1: TOP m=%d L=%d d=%d s=%d" % (m, L, d, s))
                    instances += 1
    expect(instances > 0, "1: nonempty")
    expect(nonzero_top > 0, "1: TOP equations have nonzero content")
    return instances, nonzero_top


# ---------------------------------------------------------------------------
# Block 2: the mirror end-swap is a rotation
# ---------------------------------------------------------------------------

def block_mirror(M=26):
    instances = 0
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            for d in range(1, m):
                G = m - d
                if G < L or m < 2 * d:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    w = period_word(m, d, u)
                    P = w[:G]
                    v = w[G:m]
                    plus = w + v + tuple(P[(t + d) % G] for t in range(G))
                    minus = w + v + tuple(P[(t - d) % G] for t in range(G))
                    n = 2 * m
                    expect(minus == tuple(plus[(i - d) % n] for i in range(n)),
                           "2: ROT-SHIFT m=%d d=%d" % (m, d))
                    for s in range(1, L):
                        expect(circular_pair11(minus, s) == circular_pair11(plus, s),
                               "2: lag vector m=%d d=%d s=%d" % (m, d, s))
                    expect(window_multiset(minus, L) == window_multiset(plus, L),
                           "2: mirror spectra m=%d d=%d" % (m, d))
                    instances += 1
    expect(instances > 0, "2: nonempty")
    return instances


# ---------------------------------------------------------------------------
# Block 3: slot disjunction
# ---------------------------------------------------------------------------

def block_slot():
    tested = 0
    nonzero = 0
    for d in range(1, 7):
        for g0 in range(1, d):
            g1 = d - g0
            for x in itertools.product((-1, 0, 1), repeat=d):
                if any(sum(x[t] * x[t + g] for t in range(d - g)) != 0
                       for g in range(g0, d)):
                    continue
                tested += 1
                nonzero += any(x)
                for t in range(1, g1 + 1):
                    head_clear = all(x[i] == 0 for i in range(d - t, d))
                    tail_clear = all(x[i] == 0 for i in range(g1 + 1 - t))
                    expect(head_clear or tail_clear, "3: slot d=%d g0=%d x=%s t=%d"
                           % (d, g0, x, t))
    wide = 0
    for d in range(1, 6):
        for g0 in range(1, d):
            g1 = d - g0
            for x in itertools.product(range(-2, 3), repeat=d):
                if any(sum(x[t] * x[t + g] for t in range(d - g)) != 0
                       for g in range(g0, d)):
                    continue
                wide += 1
                for t in range(1, g1 + 1):
                    expect(all(x[i] == 0 for i in range(d - t, d)) or
                           all(x[i] == 0 for i in range(g1 + 1 - t)),
                           "3: wide slot d=%d g0=%d x=%s t=%d" % (d, g0, x, t))
    expect(tested > 0 and nonzero > 0 and wide > 0, "3: nonempty, nonzero")
    return tested, nonzero, wide


# ---------------------------------------------------------------------------
# Block 4: four window equalities both ways
# ---------------------------------------------------------------------------

def block_match(M=40, DMAX=8):
    tested = 0
    neither = 0
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            h = m - L
            for d in range(2, min(m, DMAX + 1)):
                G = m - d
                if G < L:
                    continue
                g0 = h - d + 1
                g1 = 2 * d - h - 1
                if g1 < 1:
                    continue
                ell2 = G - d
                r = m % d
                for u in itertools.product((0, 1), repeat=d):
                    def pw(a, length):
                        return tuple(u[(a + j) % d] for j in range(length))

                    def suf(t):
                        return pw(r - t, t)

                    def Tt(t):
                        return suf(t) + pw(0, L - t)

                    def pure(a):
                        return pw(a, L)

                    def w12(t):
                        return suf(t) + pw(0, ell2) + pw(0, L - t - ell2)

                    delta = [u[(t + r) % d] - u[t] for t in range(d)]
                    for t in range(1, g1 + 1):
                        head_clear = all(delta[i] == 0 for i in range(d - t, d))
                        tail_clear = all(delta[i] == 0 for i in range(g1 + 1 - t))
                        both = (w12(t) == Tt(t + ell2) and pure(d - t) == Tt(t))
                        crossed = (w12(t) == Tt(t) and pure(d - t) == Tt(t + ell2))
                        expect(head_clear == both, "4: head=both m=%d L=%d d=%d t=%d"
                               % (m, L, d, t))
                        expect(tail_clear == crossed, "4: tail=crossed m=%d L=%d d=%d t=%d"
                               % (m, L, d, t))
                        tested += 1
                        neither += (not head_clear and not tail_clear)
    expect(tested > 0 and neither > 0, "4: nonempty, non-vacuous")
    return tested, neither


# ---------------------------------------------------------------------------
# Block 5: census identities, p-identity, END-SPEC
# ---------------------------------------------------------------------------

def block_census(M=26):
    top_instances = 0
    empty_top = 0
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            h = m - L
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                g0 = h - d + 1
                g1 = 2 * d - h - 1
                ell2 = G - d
                r = m % d
                for u in itertools.product((0, 1), repeat=d):
                    def pw(a, length):
                        return tuple(u[(a + j) % d] for j in range(length))

                    def suf(t):
                        return pw(r - t, t)

                    def Tt(t):
                        return suf(t) + pw(0, L - t)

                    def pure(a):
                        return pw(a, L)

                    w = period_word(m, d, u)
                    P = w[:G]
                    v = w[G:m]
                    z_plus = tuple(P[(t + d) % G] for t in range(G))
                    z_minus = tuple(P[(t - d) % G] for t in range(G))
                    S = w + v + z_plus
                    n = 2 * m
                    win = lambda start: tuple(S[(start + j) % n] for j in range(L))
                    for t in range(1, L):
                        expect(win(m + d - t) == (Tt(t) if t >= g1 + 1 else
                                                 suf(t) + pw(0, ell2) + pw(0, L - t - ell2)),
                               "5: U_t m=%d L=%d d=%d t=%d" % (m, L, d, t))
                    for t in range(1, L):
                        expect(win(n - t) == (pure((d - t) % d) if t <= d
                                             else Tt(t - d)),
                               "5: V_t m=%d L=%d d=%d t=%d" % (m, L, d, t))
                    zp_phases = []
                    for t in range(h - d + 1):
                        Z = win(m + d + t)
                        if t <= h - 2 * d:
                            expect(Z == pure(t), "5: Zp pure m=%d d=%d t=%d" % (m, d, t))
                            zp_phases.append(t % d)
                        else:
                            s = ell2 - t
                            expect(1 <= s <= L - 1 and Z == Tt(s),
                                   "5: Zp=T m=%d d=%d t=%d" % (m, d, t))
                    D1 = g0 - 1 if g1 >= 0 else d - 1
                    left = Counter()
                    for a in range(d):
                        if a <= D1:
                            left[a] += 1
                    for a in zp_phases:
                        left[a] += 1
                    right = Counter()
                    for a in range(d):
                        excess = sum(1 for i in range(h + 1) if i % d == a) - 1
                        if excess > 0:
                            right[a] = excess
                    expect(left == right, "5: p-identity m=%d L=%d d=%d u=%s"
                           % (m, L, d, u))
                    delta = [u[(t + r) % d] - u[t] for t in range(d)]
                    holds = all(sum(delta[t] * delta[t + g] for t in range(d - g)) == 0
                                for g in range(g0, d))
                    if g0 >= d:
                        empty_top += 1
                    if holds:
                        top_instances += 1
                        target = window_multiset(w + w, L)
                        expect(window_multiset(S, L) == target,
                               "5: END-SPEC +d m=%d L=%d d=%d" % (m, L, d))
                        expect(window_multiset(w + v + z_minus, L) == target,
                               "5: END-SPEC -d m=%d L=%d d=%d" % (m, L, d))
    expect(top_instances > 0 and empty_top > 0, "5: nonempty")
    return top_instances, empty_top


# ---------------------------------------------------------------------------
# Block 6: C2-PREF-STRONG
# ---------------------------------------------------------------------------

def check_prefix(m, L, d, u):
    w, P, v, r, G = arc_pieces(m, d, u)
    target = circular_pair11(w + w, G)
    for z in gap_words(P):
        lag = circular_pair11(w + v + z, G) - target
        ham = sum(1 for t in range(G) if z[t] != P[t])
        expect(lag == -ham, "6: D_G=-ham m=%d L=%d d=%d u=%s z=%s"
               % (m, L, d, u, z))
        if lag == 0:
            expect(z == P, "6: lag G forces P m=%d L=%d d=%d" % (m, L, d))


def block_prefix(M=16):
    instances = 0
    below_2d = 0
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L or G < 1:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    check_prefix(m, L, d, u)
                    instances += 1
                    if m < 2 * d:
                        below_2d += 1
    # fixed deterministic families beyond the exhaustive range, including
    # the m < 2d range that the packet verifier skips
    for m in range(17, 21):
        for L in range(l_min(m), m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L or G < 1:
                    continue
                family = []
                if d <= 10:
                    family = list(itertools.product((0, 1), repeat=d))
                else:
                    for k in range(6):
                        family.append(tuple(1 if (i * (k + 1) + i * i) % (k + 3) == 0
                                            else 0 for i in range(d)))
                        family.append(tuple(1 if (i // (k + 1)) % 2 == 0 else 0
                                            for i in range(d)))
                        family.append(tuple((i + k) % 5 < 2 for i in range(d)))
                for u in family:
                    check_prefix(m, L, d, tuple(int(c) for c in u))
                    instances += 1
                    if m < 2 * d:
                        below_2d += 1
    expect(instances > 0 and below_2d > 0, "6: nonempty, covers m<2d")
    return instances, below_2d


# ---------------------------------------------------------------------------
# Block 7: C2-ROT finite extension
# ---------------------------------------------------------------------------

def to_mask(word):
    x = 0
    for i, c in enumerate(word):
        if c:
            x |= 1 << i
    return x


def spin(x, n, s):
    if s == 0 or s == n:
        return x
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def valid_gap_words(m, L, d, u):
    """All z with every lag-pair count equal to T = w+w, as tuples."""
    w, P, v, r, G = arc_pieces(m, d, u)
    n = 2 * m
    tmask = to_mask(w + w)
    target = [ (tmask & spin(tmask, n, s)).bit_count() for s in range(L) ]
    base = to_mask(w + v)
    out = []
    for z in gap_words(P):
        smask = base | (to_mask(z) << (m + d))
        good = True
        for s in range(1, L):
            if (smask & spin(smask, n, s)).bit_count() != target[s]:
                good = False
                break
        if good:
            out.append(z)
    return out, w, P, v, G


def block_c2rot(M=24):
    instances = 0
    valid = 0
    multi = []
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in necklaces(d):
                    sols, w, P, v, G = valid_gap_words(m, L, d, u)
                    instances += 1
                    valid += len(sols)
                    if len(sols) > 1:
                        multi.append((m, L, d, u, len(sols)))
    expect(instances == 150, "7: 150 labelled necklace instances")
    expect(valid == 156, "7: 156 valid gap words")
    expect(sorted(multi) == [(19, 16, 2, (0, 1), 3), (21, 18, 2, (0, 1), 3),
                             (23, 20, 2, (0, 1), 3)],
           "7: multi-solutions exactly m=19,21,23")

    # every u: no non-rotation and no bad spectrum
    all_instances = 0
    all_valid = 0
    kinds = Counter()
    for m in range(4, M + 1):
        for L in range(l_min(m), m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    sols, w, P, v, G = valid_gap_words(m, L, d, u)
                    all_instances += 1
                    all_valid += len(sols)
                    rots = rotations_of(P)
                    plus = rotate(P, d % G)
                    minus = rotate(P, (-d) % G)
                    target = window_multiset(w + w, L)
                    for z in sols:
                        expect(z in rots, "7: rotation m=%d L=%d d=%d" % (m, L, d))
                        expect(window_multiset(w + v + z, L) == target,
                               "7: spectrum m=%d L=%d d=%d" % (m, L, d))
                        if z == P:
                            kinds["P"] += 1
                        elif z == plus:
                            kinds["+d"] += 1
                        elif z == minus:
                            kinds["-d"] += 1
                        else:
                            kinds["other"] += 1
    expect(all_instances == 192, "7: 192 instances over every u")
    expect(all_valid == 204, "7: 204 valid gap words over every u")
    expect(kinds["other"] == 0, "7: only P, rot_{+d}, rot_{-d}")

    # the m = 19 boundary facts
    m, L, d = 19, 16, 2
    for u in [(1, 0), (0, 1)]:
        w, P, v, r, G = arc_pieces(m, d, u)
        h = m - L
        expect(h == 2 * d - 1 and h - d + 1 == d, "7: m=19 vacuous TOP u=%s" % (u,))
        sols, w, P, v, G = valid_gap_words(m, L, d, u)
        expect(sorted(sols) == sorted([P, rotate(P, d), rotate(P, -d)]),
               "7: m=19 exactly P, rot+d, rot-d u=%s" % (u,))
        expect(len(set(sols)) == 3, "7: m=19 three words u=%s" % (u,))
    return instances, valid, all_instances, all_valid


# ---------------------------------------------------------------------------

def main():
    inst1, top1 = block_rotation_defect()
    inst2 = block_mirror()
    tested3, nonzero3, wide3 = block_slot()
    tested4, neither4 = block_match()
    top5, empty5 = block_census()
    inst6, below6 = block_prefix()
    inst7, valid7, allinst7, allvalid7 = block_c2rot()
    if BAD_CHECKS:
        print("FAILED: %d of %d checks failed" % (BAD_CHECKS, OK_CHECKS + BAD_CHECKS))
        return 1
    print("OK: %d exact checks passed" % OK_CHECKS)
    print("block 1: %d instances, %d nonzero TOP values" % (inst1, top1))
    print("block 2: %d mirror instances" % inst2)
    print("block 3: %d defect vectors (%d nonzero), %d wide-domain vectors"
          % (tested3, nonzero3, wide3))
    print("block 4: %d slot cases, %d with neither side clear" % (tested4, neither4))
    print("block 5: %d TOP instances (%d vacuous)" % (top5, empty5))
    print("block 6: %d prefix instances, %d with m < 2d" % (inst6, below6))
    print("block 7: %d necklace instances / %d valid; %d all-u instances / %d valid"
          % (inst7, valid7, allinst7, allvalid7))
    return 0


if __name__ == "__main__":
    sys.exit(main())
