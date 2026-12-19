#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-s0-506.md (#506, O3-s0).

Written from scratch for the audit; no code is shared with the packet verifier
verify_506_x10_o3_s0.py.  The engine here is deliberately different: words are
plain bit masks over the 2m-circle and the defect is the Hamming-distance
formula 2 D_s = cut_T(s) - cut_S(s) (an exact consequence of
n_11(X,s) = |X| - cut_X(s)/2 for binary X), with the definitional ordered
11-pair count kept as a cross-check.  Standard library only, exact integers,
no randomness, no floating point in any decision.

Blocks
  A  the shift-distance defect against the definitional ordered 11-pair count;
  B  S0 is (q,rho,k)-only: the limit forms agree at every (G,d) with
     G = rho (mod q) and G >= s+q+k, and the least S0 is stable;
  C  Theorem S0-BOUND: arithmetic, the TAIL-CUT identity L_{s0} = -cut_k at
     the theorem's own instance, S0 <= s0, and the exact S0 maxima;
  D  Proposition REMAINDER-UNREACHABLE and the exact remainder sets;
  E  the packet's finite conjectures reproduced with this engine: Z-G-LOCUS
     at L = G, Z-UNION, the k <-> G-k symmetry, the locus inclusion and the
     zero / primitive-zero census;
  F  Theorem LOCUS-ZERO: z = P, b = 0, D_s = 0 at the double-gcd locus, and
     the converse {b = 0} = locus;
  G  the reversal witness and the boundary-shift bookkeeping r = m mod d;
  H  Corollary E-FORCE-TAIL: S0 <= S_TAIL, a non-vacuous instance with
     k > d-q scanned directly for E-FORCE and ROT-CLS-(1), and the remainder;
  I  the scope statements of the note (exact text checks).

--deep extends the scans to q = 6 (the packet's deep range).  Every reported
count is pinned; every block failure is fatal.
"""

import math
import sys
from pathlib import Path

# --------------------------------------------------------------------------
# pinned counts (this verifier's own enumeration; the E block deliberately
# reproduces the packet's family so its four pins are comparable)
PINS = {
    ("A", 0): 5056,      # packet A range, engine cross-check
    ("A", 1): 6200,      # wider cross-check, different family
    ("B", 0): 60,        # (q,rho,k) S0-FREE cases, default q <= 4
    ("B", 1): 120,       # --deep q <= 5
    ("C", 0): 10620,     # arithmetic checks q <= 60, k <= 6q
    ("C", 1): 120,       # TAIL-CUT at s0, q <= 5
    ("D", 0): 168,       # remainder (q,rho,t) cases
    ("E", 0): 592,       # q <= 5, L = G cases
    ("E", 1): 592,
    ("E", 2): 1324,      # q <= 5, all L
    ("E", 3): 1324,
    ("E", 4): 1324,      # k <-> G-k pairs
    ("E", 5): 1324,
    ("E", 6): 1324,      # locus inclusion
    ("E", 7): 1324,
    ("E", 8): 2748,      # zeros
    ("E", 9): 0,         # primitive zeros
    ("E", 10): 30,       # self-paired k = G-k
    ("E", 11): 10,       # Z_L a proper subset of locus(g12)
    ("E", 12): 1080,     # --deep L = G
    ("E", 13): 1080,
    ("E", 14): 2699,     # --deep all L
    ("E", 15): 2699,
    ("E", 16): 2699,
    ("E", 17): 2699,
    ("E", 18): 2699,
    ("E", 19): 2699,
    ("E", 20): 6414,     # --deep zeros
    ("E", 21): 0,        # --deep primitive zeros
    ("E", 22): 45,       # --deep self-paired
    ("E", 23): 62,       # --deep proper
    ("F", 0): 1224,      # (case, locus word) checks, q <= 5
    ("F", 1): 592,       # {b = 0} = locus cases, q <= 5
    ("F", 2): 2476,      # --deep q <= 6
    ("G", 0): 4080,      # shift d-r works
    ("G", 1): 0,         # shift d-r fails
    ("G", 2): 128,       # shift d-r+1 works (degenerate cases only)
    ("G", 3): 2208,      # reversal identity at r = 0
    ("H", 0): 15,        # direct in-range instances
}


def check(cond, name, detail=""):
    if not cond:
        raise AssertionError("%s failed %s" % (name, detail))


def pin(key, value):
    want = PINS[key]
    check(value == want, "pin %r" % (key,), "%r != %r" % (value, want))


# --------------------------------------------------------------------------
# words
def bits(p, q):
    return tuple((p >> i) & 1 for i in range(q))


def least_period(word):
    n = len(word)
    for per in range(1, n + 1):
        if all(word[i] == word[i % per] for i in range(n)):
            return per
    return n


def minperiod(p, q):
    return least_period(bits(p, q))


def locus(q, g):
    return frozenset(p for p in range(1 << q) if g % minperiod(p, q) == 0)


def mask(word):
    v = 0
    for i, x in enumerate(word):
        if x:
            v |= 1 << i
    return v


def rotate(v, s, M):
    s %= M
    if s == 0:
        return v
    return ((v >> s) | (v << (M - s))) & ((1 << M) - 1)


def mismatches(v, s, M):
    return (v ^ rotate(v, s, M)).bit_count()


def normal_form(q, d, G, k, p):
    """w, P, v, z of the c = 2 normal form for a q-periodic p."""
    m = G + d
    pb = bits(p, q)
    w = tuple(pb[j % q] for j in range(m))
    P = w[:G]
    v = w[G:m]
    z = tuple(P[(t + k) % G] for t in range(G))
    return w, P, v, z


def word_masks(q, d, G, k, p):
    w, P, v, z = normal_form(q, d, G, k, p)
    return mask(w + v + z), mask(w + w), 2 * (G + d)


def defect(vS, vT, M, s):
    """D_s = n_11(S,s) - n_11(T,s) = (cut_T(s) - cut_S(s)) / 2."""
    diff = mismatches(vT, s, M) - mismatches(vS, s, M)
    check(diff % 2 == 0, "engine:parity", (s, diff))
    return diff // 2


def defect_array(q, d, G, k, p, smax):
    vS, vT, M = word_masks(q, d, G, k, p)
    return [defect(vS, vT, M, s) for s in range(smax + 1)]


def E_array(q, d, G, k, p, S):
    """E_s = D_{s+q} - D_s for 1 <= s <= S (needs S+q <= G)."""
    D = defect_array(q, d, G, k, p, S + q)
    return [D[s + q] - D[s] for s in range(1, S + 1)]


def n11_pairs(word, s):
    M = len(word)
    pos = [i for i in range(M) if word[i]]
    return sum(1 for a in pos for c in pos if (c - a) % M == s)


def defect_definitional(q, d, G, k, p, s):
    w, P, v, z = normal_form(q, d, G, k, p)
    return n11_pairs(w + v + z, s) - n11_pairs(w + w, s)


def cut_form(q, p, t):
    b = bits(p, q)
    return sum((b[c] - b[(c + t) % q]) ** 2 for c in range(q))


def rev(p, q):
    return sum((((p >> i) & 1) << (q - 1 - i)) for i in range(q))


def instance_family(q, d, rho, base=6):
    """The packet's family: G the least value >= base*d + 2 in the class rho."""
    G = base * d + 2
    G += (rho - G) % q
    m = G + d
    lmin = (5 * m) // 6 + 1
    while 6 * lmin <= 5 * m:
        lmin += 1
    return G, lmin


def non_orbit_ks(q, G):
    return [k for k in range(1, G) if k % q and (G - k) % q]


# --------------------------------------------------------------------------
def block_A():
    n = 0
    for q in range(2, 5):
        for d in (q, 2 * q):
            for G in range(6 * d + 2, 6 * d + 2 + q, q):
                for k in range(1, G, 3):
                    for p in range(1 << q):
                        for s in range(1, min(G + d, 9)):
                            vS, vT, M = word_masks(q, d, G, k, p)
                            check(defect(vS, vT, M, s) ==
                                  defect_definitional(q, d, G, k, p, s),
                                  "A:defect", (q, d, G, k, p, s))
                            n += 1
    pin(("A", 0), n)
    # wider cross-check, different family: q <= 5, m <= 14, every s
    n2 = 0
    for q in range(2, 6):
        for d in (q, 3 * q):
            for G in range(2 * q + 1, 2 * q + 4):
                for k in range(1, G):
                    for p in range(1 << q):
                        m = G + d
                        if m > 14:
                            continue
                        for s in range(1, m):
                            vS, vT, M = word_masks(q, d, G, k, p)
                            check(defect(vS, vT, M, s) ==
                                  defect_definitional(q, d, G, k, p, s),
                                  "A:wide", (q, d, G, k, p, s))
                            n2 += 1
    pin(("A", 1), n2)
    return "A: %d + %d definitional defect checks" % (n, n2)


def S0_at(q, rho, k, d, G, smax):
    """Least S0 (<= smax) from the forms at this instance, or None."""
    check(G % q == rho and G >= smax + q + k, "B:range", (q, rho, k, d, G))
    best = 0
    for p in range(1 << q):
        if minperiod(p, q) != q:
            continue
        hit = None
        for s, e in enumerate(E_array(q, d, G, k, p, smax), 1):
            if e != 0:
                hit = s
                break
        if hit is None:
            return None
        best = max(best, hit)
    return best


def block_B(deep=False):
    n = 0
    for q in range(2, 6 if deep else 5):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                smax = 4 * k + 9 * q
                values = set()
                for d in (q, 2 * q, 3 * q):
                    for step in (30, 31, 32):
                        G = step * q + k
                        G += (rho - G) % q
                        s0 = S0_at(q, rho, k, d, G, smax)
                        check(s0 is not None, "B:S0 exists", (q, rho, k, d, G))
                        values.add(s0)
                check(len(values) == 1, "B:S0 stable", (q, rho, k, values))
                n += 1
    pin(("B", 1) if deep else ("B", 0), n)
    return "B: %d (q,rho,k) S0 values stable over d in {q,2q,3q} and three G" % n


def block_C(deep=False):
    n = 0
    for q in range(2, 61):
        for k in range(1, 6 * q + 1):
            if k % q == 0:
                continue
            d0 = q * ((q + k + q - 1) // q)
            check(d0 >= q + k, "C:d0>=q+k", (q, k, d0))
            check(d0 % q == 0 and d0 // q >= 2, "C:D0>=2", (q, k, d0))
            check(4 * d0 + q <= 4 * k + 9 * q, "C:bound", (q, k))
            for rho in range(q):
                s0 = 4 * d0 + 1
                s0 += (rho - s0) % q
                check(s0 >= 4 * d0 + 1 and s0 <= 4 * d0 + q,
                      "C:s0 range", (q, k, rho, s0))
            n += 1
    pin(("C", 0), n)
    m = 0
    for q in range(2, 6):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                d0 = q * ((q + k + q - 1) // q)
                s0 = 4 * d0 + 1
                s0 += (rho - s0) % q
                G0 = s0 + q + k
                G0 += (rho - G0) % q
                for p in range(1 << q):
                    e = E_array(q, d0, G0, k, p, s0)[s0 - 1]
                    check(e == -cut_form(q, p, k), "C:tailcut", (q, rho, k, p, e))
                m += 1
    pin(("C", 1), m)
    # exact S0 maxima (the packet's table)
    maxima = {}
    s0_table = {}
    for q in range(2, 6):
        best = 0
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                s = S0_at(q, rho, k, q, 30 * q + k + (rho - (30 * q + k)) % q, 8 * q)
                check(s is not None, "C:S0 exists", (q, rho, k))
                s0_table[(q, rho, k)] = s
                best = max(best, s)
        maxima[q] = best
    want = {2: 4, 3: 7, 4: 10}
    if deep:
        want[5] = 13
    check(all(maxima[q] == v for q, v in want.items()), "C:maxima", (maxima, want))
    check((s0_table[(3, 0, 8)], s0_table[(3, 1, 8)], s0_table[(3, 2, 8)]) == (1, 1, 7),
          "C:q3k8", s0_table[(3, 2, 8)])
    return "C: %d arithmetic checks, %d TAIL-CUT instances, S0 maxima %r" % (
        n, m, maxima)


def block_D():
    n = 0
    for q in range(2, 9):
        for rho in range(q):
            G = 7 * q + rho
            for t in range(1, q):
                k = G - t
                check(G - q - k == t - q and t - q <= -1, "D:negative", (q, G, k))
                check(not any(G >= S0 + q + k for S0 in range(1, 4 * q + 1)),
                      "D:no S0", (q, G, k))
                n += 1
    pin(("D", 0), n)
    # exact remainder sets: the non-orbit remainder is {k in [G-q+1,G-1] : q does not divide k}
    for q in range(2, 9):
        for rho in range(q):
            G = 7 * q + rho
            left = {k for k in range(1, G)
                    if k % q and (G - k) % q and 1 <= G - k <= q - 1}
            mid = {k for k in range(G - q + 1, G) if k % q}
            right = {G - t for t in range(1, q) if (G - t) % q}
            check(left == mid == right, "D:sets", (q, rho, left, mid, right))
            check(G - q not in left, "D:boundary orbit", (q, rho))
    # the note's unqualified description is false: an orbit sits in [G-q+1,G-1]
    check(21 % 3 == 0 and 22 - 21 in range(1, 3), "D:witness", ())
    return "D: %d remainder cases; the remainder set needs q does not divide k" % n


def scan_family(qmax):
    """The packet's Blocks B-E on the same family, with this engine."""
    counts = dict(B=[0, 0], C=[0, 0], D=[0, 0], E=[0, 0], zeros=0, prim=0,
                  selfpair=0, proper=0)
    for q in range(2, qmax + 1):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                for L in range(lmin, G + 1):
                    S = L - q - 1
                    first = {}
                    for k in non_orbit_ks(q, G):
                        hits = {}
                        for p in range(1 << q):
                            D = defect_array(q, d, G, k, p, G - 1)
                            hit = G
                            for s in range(1, G - q):
                                if D[s + q] != D[s]:
                                    hit = s
                                    break
                            hits[p] = hit
                        first[k] = hits
                    Zs = {k: frozenset(p for p in range(1 << q) if first[k][p] > S)
                          for k in first}
                    for k in Zs:
                        Z = Zs[k]
                        counts['zeros'] += len(Z)
                        counts['prim'] += sum(1 for p in Z if minperiod(p, q) == q)
                        g1, g2 = math.gcd(q, k), math.gcd(q, G - k)
                        g12 = math.gcd(g1, g2)
                        if L == G:
                            counts['B'][0] += 1
                            if Z == locus(q, g12):
                                counts['B'][1] += 1
                        counts['C'][0] += 1
                        if Z <= (locus(q, g1) | locus(q, g2)):
                            counts['C'][1] += 1
                        counts['E'][0] += 1
                        if locus(q, g12) <= Z:
                            counts['E'][1] += 1
                    for k in Zs:
                        counts['D'][0] += 1
                        if Zs[k] == Zs[G - k]:
                            counts['D'][1] += 1
                        if k == G - k:
                            counts['selfpair'] += 1
                        if Zs[k] != locus(q, math.gcd(math.gcd(q, k), G - k)):
                            counts['proper'] += 1
    return counts


def block_E(deep=False):
    c = scan_family(6 if deep else 5)
    check(c['prim'] == 0, "E:primitive zero", c['prim'])
    if deep:
        pin(("E", 12), c['B'][0])
        pin(("E", 13), c['B'][1])
        pin(("E", 14), c['C'][0])
        pin(("E", 15), c['C'][1])
        pin(("E", 16), c['D'][0])
        pin(("E", 17), c['D'][1])
        pin(("E", 18), c['E'][0])
        pin(("E", 19), c['E'][1])
        pin(("E", 20), c['zeros'])
        pin(("E", 21), c['prim'])
        pin(("E", 22), c['selfpair'])
        pin(("E", 23), c['proper'])
        return ("E (deep): %d zeros, %d primitive; B %d/%d, C %d/%d, D %d/%d, "
                "E %d/%d; %d self-pairs, %d proper" % (
                    c['zeros'], c['prim'], c['B'][1], c['B'][0], c['C'][1],
                    c['C'][0], c['D'][1], c['D'][0], c['E'][1], c['E'][0],
                    c['selfpair'], c['proper']))
    pin(("E", 0), c['B'][0])
    pin(("E", 1), c['B'][1])
    pin(("E", 2), c['C'][0])
    pin(("E", 3), c['C'][1])
    pin(("E", 4), c['D'][0])
    pin(("E", 5), c['D'][1])
    pin(("E", 6), c['E'][0])
    pin(("E", 7), c['E'][1])
    pin(("E", 8), c['zeros'])
    pin(("E", 9), c['prim'])
    pin(("E", 10), c['selfpair'])
    pin(("E", 11), c['proper'])
    return ("E: %d zeros, %d primitive; B %d/%d, C %d/%d, D %d/%d, E %d/%d; "
            "%d self-pairs, %d proper" % (
                c['zeros'], c['prim'], c['B'][1], c['B'][0], c['C'][1],
                c['C'][0], c['D'][1], c['D'][0], c['E'][1], c['E'][0],
                c['selfpair'], c['proper']))


def block_F(deep=False):
    n = 0
    for q in range(2, 7 if deep else 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, _ = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    g1, g2 = math.gcd(q, k), math.gcd(q, G - k)
                    g12 = math.gcd(g1, g2)
                    check(G % g12 == 0 and rho % g12 == 0, "F:divides", (q, G, k))
                    for p in locus(q, g12):
                        w, P, v, z = normal_form(q, d, G, k, p)
                        check(z == P, "F:z=P", (q, d, G, k, p))
                        A = v + z
                        b = tuple(A[j] - w[j] for j in range(G + d))
                        check(not any(b), "F:b=0", (q, d, G, k, p))
                        check(all(x == 0 for x in defect_array(q, d, G, k, p, G + d - 1)),
                              "F:D=0", (q, d, G, k, p))
                        n += 1
    pin(("F", 2) if deep else ("F", 0), n)
    # converse: {b = 0} = locus(g12) and the full D-system = locus, q <= 5
    m = 0
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, _ = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    g12 = math.gcd(math.gcd(q, k), G - k)
                    Bset = set()
                    for p in range(1 << q):
                        w, P, v, z = normal_form(q, d, G, k, p)
                        A = v + z
                        if not any(A[j] - w[j] for j in range(G + d)):
                            Bset.add(p)
                    check(Bset == locus(q, g12), "F:b-converse", (q, d, G, k))
                    Dset = {p for p in range(1 << q)
                            if all(x == 0 for x in defect_array(q, d, G, k, p, G - 1)[1:G])}
                    check(Dset == locus(q, g12), "F:D-system", (q, d, G, k))
                    m += 1
    pin(("F", 1), m)
    return "F: %d locus-word checks, %d converse cases" % (n, m)


def block_G():
    q, d, G, k, p, s = 3, 3, 22, 2, 1, 1
    pr = rev(p, q)
    lhs = E_array(q, d, G, k, p, s)[s - 1]
    rhs = E_array(q, d, G, G - k, pr, s)[s - 1]
    check((lhs, rhs) == (-2, -1), "G:witness", (lhs, rhs))
    check(pr == 4 and bits(pr, q) == (0, 0, 1), "G:rev", pr)
    check((G + d) % d == 1, "G:r", (G + d) % d)
    # the boundary shift: rev(w) is the length-m prefix of rev(u)^infty
    # shifted by c = -r (mod d), not by d-r+1
    okA = okB = 0
    for dd in range(1, 9):
        for mm in range(dd, dd + 8):
            r = mm % dd
            for u in range(1 << dd):
                ub = bits(u, dd)
                w = tuple(ub[j % dd] for j in range(mm))
                rw = tuple(reversed(w))
                ru = tuple(reversed(ub))
                cA = (dd - r) % dd
                if all(rw[j] == ru[(j + cA) % dd] for j in range(mm)):
                    okA += 1
                cB = (dd - r + 1) % dd
                if all(rw[j] == ru[(j + cB) % dd] for j in range(mm)):
                    okB += 1
    pin(("G", 0), okA)
    pin(("G", 1), 4080 - okA)
    pin(("G", 2), okB)
    # d | m implies rho = 0
    for qq in range(2, 8):
        for dd in range(qq, 8 * qq + 1, qq):
            for GG in range(1, 8 * qq + 1):
                if (GG + dd) % dd == 0:
                    check(GG % qq == 0, "G:d|m", (qq, dd, GG))
    # but rho = 0 does not imply d | m
    check(any(GG % qq == 0 and (GG + dd) % dd != 0
              for qq in range(2, 6) for dd in (qq, 2 * qq) for GG in range(1, 5 * qq)),
          "G:rho0-not-dm", ())
    # at r = 0 the reversal identity holds in the scanned range
    tot = 0
    for qq in (2, 3):
        for dd in range(qq, 4 * qq + 1, qq):
            for GG in range(1, 4 * qq + 1):
                if (GG + dd) % dd:
                    continue
                S = min(GG - qq - 1, 4)
                for kk in range(1, GG):
                    for pp in range(1 << qq):
                        for ss in range(1, S + 1):
                            check(E_array(qq, dd, GG, kk, pp, ss)[ss - 1] ==
                                  E_array(qq, dd, GG, GG - kk, rev(pp, qq), ss)[ss - 1],
                                  "G:r0", (qq, dd, GG, kk, pp, ss))
                            tot += 1
    pin(("G", 3), tot)
    return "G: witness %d != %d; shift -r works %d, d-r+1 %d" % (lhs, rhs, okA, okB)


def block_H():
    # S_TAIL dominates S0 for every q <= 5 case of Block C's table
    n = 0
    for q in range(2, 6):
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                s_tail = 4 * q * ((k + q + q - 1) // q) + q
                s = S0_at(q, rho, k, q, 30 * q + k + (rho - (30 * q + k)) % q, 8 * q)
                check(s <= s_tail, "H:S0<=S_TAIL", (q, rho, k, s, s_tail))
                n += 1
    # a non-vacuous instance of the corollary with k > d-q, scanned directly
    q, d, G, L, k = 2, 12, 74, 72, 11
    rho = G % q
    s_tail = 4 * q * ((k + q + q - 1) // q) + q
    check(rho == 0 and L >= s_tail + q + 1 and G >= s_tail + q + k, "H:range", ())
    check(5 * (G + d) < 6 * L and L <= G and k > d - q, "H:admissible", ())
    for p in range(1 << q):
        if minperiod(p, q) != q:
            continue
        check(any(e != 0 for e in E_array(q, d, G, k, p, L - q - 1)), "H:E-FORCE", p)
        w, P, v, z = normal_form(q, d, G, k, p)
        check(any(defect(*word_masks(q, d, G, k, p)[:3], s) != 0 for s in range(1, L)),
              "H:ROT-CLS", p)
    m = 0
    for q in (2, 3):
        for D0 in range(6, 9):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    if k <= d - q:
                        continue
                    s_tail = 4 * q * ((k + q + q - 1) // q) + q
                    L = max(lmin, s_tail + q + 1)
                    if L > G or G < s_tail + q + k:
                        continue
                    for p in range(1 << q):
                        if minperiod(p, q) != q:
                            continue
                        check(any(e != 0 for e in E_array(q, d, G, k, p, L - q - 1)),
                              "H:E-FORCE", (q, d, G, L, k, p))
                        check(any(defect(*word_masks(q, d, G, k, p)[:3], s) != 0
                                  for s in range(1, L)), "H:ROT-CLS", (q, d, G, L, k, p))
                    m += 1
    pin(("H", 0), m)
    # the remainder is not reached: t <= q-1 < S_TAIL+q
    for q in range(2, 6):
        for k in range(1, 3 * q + 1):
            if k % q == 0:
                continue
            s_tail = 4 * q * ((k + q + q - 1) // q) + q
            check(s_tail + q > q - 1, "H:remainder", (q, k))
    return "H: %d S0 <= S_TAIL cases, %d direct instances" % (n, m)


def block_I():
    note = (Path(__file__).resolve().parent / "x10-o3-s0-506.md").read_text()
    needed = [
        "exactly `eps = 1/20`",
        "**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**",
        "| 12 | `E-FORCE` at the remainder `G-k in [1,q-1]` | **OPEN**",
        "| 13 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d`, at every instance | **OPEN**",
        "| 14 | `c = 3` | **NOT STARTED**",
        "| 15 | O3 / leaves | **UNCHANGED, O3 OPEN**",
        "| 5 | At `L = G`, `Z_G = locus(gcd(q,k,G-k))` | **CONJECTURE**",
        "| 6 | At every `L`, `Z_L ⊆ locus(gcd(q,k)) ∪ locus(gcd(q,G-k))` | **CONJECTURE**",
        "| 8 | The `k <-> G-k` symmetry `Z(k) = Z(G-k)` | **COMPUTED exact**",
        "| 4 | `locus(gcd(q,k,G-k)) ⊆ Z_L`, and `D_s = 0` there for every `s` | **PROVED HERE**",
        "`c = 3` is **NOT STARTED**",
        "`ROT-CLS-(1)` for `q ∤ m`, `h >= 2d`",
    ]
    for text in needed:
        check(text in note, "I:text", text)
    # no other noise rate is claimed, no new axiom / sorry / admit
    for bad in ("axiom ", "sorry", "admit"):
        check(bad not in note, "I:forbidden", bad)
    check("eps = 1/10" not in note and "eps = 1/4" not in note, "I:rate", ())
    return "I: %d scope statements present" % len(needed)


# --------------------------------------------------------------------------
def main(argv):
    deep = "--deep" in argv
    print(block_A())
    print(block_B(deep))
    print(block_C(deep))
    print(block_D())
    print(block_E(deep))
    print(block_F(deep))
    print(block_G())
    print(block_H())
    print(block_I())
    print("OK")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except AssertionError as exc:
        print("FAIL: %s" % (exc,))
        raise SystemExit(1)
