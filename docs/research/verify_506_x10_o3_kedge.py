#!/usr/bin/env python3
"""Exact verifier for x10-o3-kedge-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only; exact integers; no randomness; no floating point in any
decision.  Every count is asserted against PINS, every block failure is fatal
(``check`` raises ``CheckError`` and ``main`` returns nonzero), and ``--mutate``
runs real semantic mutations, each of which must be detected.

The objects are the c = 2 normal-form data of the O3 chain at L = G:
q >= 2, d a multiple of q, G >= 1, m = G + d, p a binary q-periodic word,
w the length-m prefix of p, P = w[:G], v = w[G:m], z = rot_k(P),
S = w + v + z, T = w + w, b = (v z) - w = Delta ++ e with
Delta_a = p_{a+rho} - p_a, rho = G mod q, K = G - k, and
D_s = n_11(S, s) - n_11(T, s) on the 2m-circle (the definitional ordered-pair
count, computed with bitsets).  The audited C2-DEFECT formula is

    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}.

The statements checked (all of x10-o3-kedge-506.md):

  START-VANISH  for every s >= 1 with j+s < m for all j < d:
                  sum_{j<d} Delta_j (w_{j-s}+w_{j+s})
                  + sum_{j<d, j+s<d} Delta_j Delta_{j+s} = 0;
  TAIL-VANISH   on the stratum (minperiod(p) | q) and q | k, for 1 <= s <= K+q:
                  sum_{j in [m-k,m)} b_j (w_{j-s}+w_{j+s})
                  + sum_{j in [m-k,m), j+s<m} b_j b_{j+s} = 0;
  THEOREM K-EDGE (q | k):  D_s = 0 for every 1 <= s <= K,
                           D_{K+q} = -cut_rho;
  COROLLARY CLAIM-S-QK:  every E-zero p has cut_rho = 0 and b = 0.

The finite checks are complete over p for each listed instance (every binary
q-periodic word is enumerated), but only for the listed (q, d, G, k).
"""

import sys
from itertools import product
from math import gcd

QB = 7          # default q bound for the lemma and theorem scans

DEEP = {"QB": 8}

PINS = {
    "A": 492,
    "B": 200,
    "C": 159912,
    "D": 159912,
    "E": 812307,
    "F": 570,
    "G": 842,
    "total": 1134235,
}
DEEP_PINS = {
    "A": 492,
    "B": 200,
    "C": 366248,
    "D": 366248,
    "E": 1864810,
    "F": 792,
    "G": 842,
    "total": 2599632,
}


class CheckError(Exception):
    pass


def check(tag, got, want):
    if got != want:
        raise CheckError("%s: got %r, want %r" % (tag, got, want))
    return got


# --------------------------------------------------------------------------
# exact engines
# --------------------------------------------------------------------------

def cut(p, g):
    q = len(p)
    return sum((p[c] - p[(c + g) % q]) ** 2 for c in range(q))


def stratum(p, g):
    """minperiod(p) | g, decided exactly by cut_g(p) = 0."""
    return cut(p, g) == 0


def _bits(word):
    x = 0
    for i, c in enumerate(word):
        if c:
            x |= 1 << i
    return x


def _rotr(x, s, n):
    s %= n
    return (x >> s) | ((x & ((1 << s) - 1)) << (n - s))


def build(q, d, G, k, p):
    """m, w, b, Delta for the c = 2 normal form (Delta is d-periodic)."""
    m = G + d
    rho = G % q
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    R = v + z
    b = [R[j] - w[j] for j in range(m)]
    Delta = [p[(a + rho) % q] - p[a % q] for a in range(d)]
    return m, w, b, Delta


def D_definitional(q, d, G, k, p):
    """D_s for s in [0, m): the definitional 2m-circle ordered-pair count."""
    m = G + d
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    XS = _bits(S)
    XT = _bits(T)
    n = 2 * m
    return [(XS & _rotr(XS, s, n)).bit_count()
            - (XT & _rotr(XT, s, n)).bit_count() for s in range(m)]


def D_formula(m, w, b, s):
    """The audited C2-DEFECT formula (truncated quadratic part)."""
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    Q = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + Q


def D_cyclic_wrong(m, w, b, s):
    """A wrong circular quadratic part; used only as a mutation."""
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    Q = sum(b[j] * b[(j + s) % m] for j in range(m))
    return lin + Q


def pieces(q, d, G, k, p, s):
    """(Lin_SS, Q_SS, Lin_TT, Q_TT, Q_ST, Q_TS) at lag s, s in [1, m)."""
    m, w, b, Delta = build(q, d, G, k, p)
    S = range(d)
    T = range(m - k, m)
    Lin_SS = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in S)
    Q_SS = sum(b[j] * b[j + s] for j in S if j + s < d)
    Lin_TT = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in T)
    Q_TT = sum(b[j] * b[j + s] for j in T if j + s < m)
    Q_ST = sum(b[j] * b[j + s] for j in S if j + s < m and j + s >= m - k)
    Q_TS = sum(b[j] * b[j + s] for j in T if j + s < d)
    return Lin_SS, Q_SS, Lin_TT, Q_TT, Q_ST, Q_TS


# --------------------------------------------------------------------------
# blocks
# --------------------------------------------------------------------------

def block_A():
    """C2-DEFECT equals the definitional pair count."""
    count = 0
    for (q, d, G, k) in [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2), (3, 6, 23, 5)]:
        m = G + d
        for p in product([0, 1], repeat=q):
            m2, w, b, _ = build(q, d, G, k, p)
            check("A m", m2, m)
            Dq = D_definitional(q, d, G, k, p)
            for s in range(1, m):
                check("A formula", D_formula(m, w, b, s), Dq[s])
                count += 1
    return count


def block_B():
    """The stratum slip structure b = Delta ++ e, e supported on [K, G)."""
    count = 0
    for (q, d, G, k) in [(2, 2, 11, 3), (3, 3, 17, 4), (4, 4, 21, 5),
                         (2, 4, 14, 2), (3, 6, 23, 4)]:
        K = G - k
        rho = G % q
        for p in product([0, 1], repeat=q):
            if not stratum(p, gcd(q, k)):
                continue
            m, w, b, Delta = build(q, d, G, k, p)
            for j in range(d):
                check("B start", b[j], Delta[j])
            for x in range(G):
                if x < K:
                    check("B support", b[d + x], 0)
                else:
                    check("B slip", b[d + x], -Delta[(x - rho) % d])
            count += G
    return count


def _lemma_family(qmax):
    for q in range(2, qmax + 1):
        for d in (q, 2 * q):
            for G in (5 * d + 1, 5 * d + 2, 6 * d + 1):
                for k in range(q, G, q):
                    yield q, d, G, k


def _s_set(q, d, G, k):
    """Lags tested by the lemma blocks: [1, min(K+q, 2q)] plus the two edges."""
    K = G - k
    ss = set(range(1, min(K + q, 2 * q) + 1))
    ss.add(K)
    ss.add(K + q)
    return sorted(s for s in ss if 1 <= s <= K + q)


def block_C(qmax):
    """START-VANISH as an exact identity over every p (no stratum needed)."""
    count = 0
    for (q, d, G, k) in _lemma_family(qmax):
        for p in product([0, 1], repeat=q):
            for s in _s_set(q, d, G, k):
                LSS, QSS, _, _, _, _ = pieces(q, d, G, k, p, s)
                check("C start", LSS + QSS, 0)
                count += 1
    return count


def block_D(qmax):
    """TAIL-VANISH as an exact identity over every p in the stratum."""
    count = 0
    for (q, d, G, k) in _lemma_family(qmax):
        for p in product([0, 1], repeat=q):
            if not stratum(p, gcd(q, k)):
                continue
            for s in _s_set(q, d, G, k):
                _, _, LTT, QTT, _, _ = pieces(q, d, G, k, p, s)
                check("D tail", LTT + QTT, 0)
                count += 1
    return count


def _theorem_family(qmax):
    for q in range(2, qmax + 1):
        for d in (q, 2 * q, 3 * q):
            for G in (5 * d + 1, 5 * d + 2, 6 * d + 1):
                for k in range(2 * q, G, q):
                    yield q, d, G, k


def block_E(qmax):
    """The cross terms and Theorem K-EDGE, definitionally over every p."""
    count = 0
    for (q, d, G, k) in _theorem_family(qmax):
        K = G - k
        rho = G % q
        m = G + d
        s = K + q
        if rho != 0:
            check("E nontrivial",
                  max(cut(p, rho) for p in product([0, 1], repeat=q)) > 0, True)
            count += 1
        for p in product([0, 1], repeat=q):
            D = D_definitional(q, d, G, k, p)
            cr = cut(p, rho)
            for t in range(1, K + 1):
                check("E prefix", D[t], 0)
                count += 1
            check("E edge", D[s], -cr)
            count += 1
            _, _, b, _ = build(q, d, G, k, p)
            Q_ST = sum(b[j] * b[j + s]
                       for j in range(d) if j + s < m and j + s >= m - k)
            check("E cross", Q_ST, -cr)
            Q_TS = sum(b[j] * b[j + s] for j in range(m - k, m) if j + s < d)
            check("E qts", Q_TS, 0)
            count += 2
    return count


def block_F(qmax):
    """E-zero words have cut_rho = 0 and b = 0 (the corollary, scanned)."""
    ezero = 0
    for q in range(2, qmax + 1):
        for d in (q, 2 * q):
            for G in (5 * d + 1, 5 * d + 2, 6 * d + 1):
                for k in range(q, G, q):
                    rho = G % q
                    for p in product([0, 1], repeat=q):
                        D = D_definitional(q, d, G, k, p)
                        if all(D[s + q] - D[s] == 0 for s in range(1, G - q)):
                            ezero += 1
                            m, w, b, _ = build(q, d, G, k, p)
                            check("F cut", cut(p, rho), 0)
                            check("F b", b, [0] * m)
    return ezero


def block_G():
    """Pinned exact instances: edge cases and exact D arrays."""
    count = 0
    # rho = 0 is trivial: Delta = 0, b = 0, D = 0.
    for (q, d, G, k) in [(4, 4, 24, 8), (5, 10, 55, 20), (6, 6, 42, 12)]:
        if G % q != 0:
            continue
        for p in product([0, 1], repeat=q):
            D = D_definitional(q, d, G, k, p)
            check("G rho0", max(abs(x) for x in D), 0)
            count += 1
    # k = 2q exactly, k = G - q (K = q), and k = G - 1 (K = 1, when q | G-1).
    for (q, d, G, k) in [(3, 3, 16, 6), (3, 3, 16, 12), (3, 3, 16, 15),
                         (4, 8, 41, 8), (4, 8, 41, 40), (2, 4, 21, 20)]:
        K = G - k
        rho = G % q
        for p in product([0, 1], repeat=q):
            D = D_definitional(q, d, G, k, p)
            for s in range(1, K + 1):
                check("G prefix", D[s], 0)
            check("G edge", D[K + q], -cut(p, rho))
            count += K + 1
    # exactly pinned D prefixes (exact values, not a digest)
    pinned = [
        (4, 4, 21, 8, (1, 0, 1, 1),
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 2, -4, 2, 0, 3]),
        (3, 6, 22, 9, (1, 1, 0),
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 2, -4, 2, 3, -6, 3, 4, -8, 4, 5]),
    ]
    result = []
    for (q, d, G, k, p, want) in pinned:
        got = D_definitional(q, d, G, k, p)
        result.append(("G pinned %r" % (p,), got, want))
        count += 1
    return count, result


# --------------------------------------------------------------------------
# mutations
# --------------------------------------------------------------------------

def _expect_failure(tag, fn):
    try:
        fn()
    except CheckError:
        return 1
    raise CheckError("mutation not caught: %s" % tag)


def mutation_checks():
    n = 0

    def tail_start():
        # Q_TT summed from s instead of s+1: TAIL-VANISH must fail.
        q, d, G, k, s = 3, 3, 16, 6, 5
        for p in product([0, 1], repeat=q):
            m, w, b, Delta = build(q, d, G, k, p)
            T = range(m - k, m)
            LTT = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in T)
            QTT = sum(b[j] * b[j + s] for j in T if j + s < m)
            QTT_wrong = sum(b[j] * b[j + s] for j in T
                            if j + s < m and j > m - k)
            check("M tail_start", LTT + QTT_wrong, 0)

    n += _expect_failure("tail_start", tail_start)

    def wrap_dropped():
        # w_{j-s} without the wrap correction Delta_{j-s}: START must fail.
        q, d, G, k, s = 3, 6, 31, 6, 2
        for p in product([0, 1], repeat=q):
            m, w, b, Delta = build(q, d, G, k, p)
            bad = sum(b[j] * (p[(j - s) % q] if j < s else w[(j - s) % m])
                      + b[j] * w[(j + s) % m] for j in range(d))
            QSS = sum(b[j] * b[j + s] for j in range(d) if j + s < d)
            check("M wrap", bad + QSS, 0)

    n += _expect_failure("wrap_dropped", wrap_dropped)

    def slip_sign():
        # e_x = +Delta_{x-rho} instead of -Delta_{x-rho}.
        q, d, G, k = 4, 4, 21, 8
        K = G - k
        rho = G % q
        for p in product([0, 1], repeat=q):
            if not stratum(p, q):
                continue
            m, w, b, Delta = build(q, d, G, k, p)
            for x in range(K, G):
                check("M slip", b[d + x], Delta[(x - rho) % d])

    n += _expect_failure("slip_sign", slip_sign)

    def wrong_cut():
        q, G, k = 4, 21, 8
        K = G - k
        for p in product([0, 1], repeat=q):
            D = D_definitional(q, q, G, k, p)
            check("M cut", D[K + q], -cut(p, (G % q) + 1))

    n += _expect_failure("wrong_cut", wrong_cut)

    def edge_zero():
        q, G, k = 4, 21, 8
        K = G - k
        for p in product([0, 1], repeat=q):
            D = D_definitional(q, q, G, k, p)
            check("M edge0", D[K + q], 0)

    n += _expect_failure("edge_zero", edge_zero)

    def edge_lag_K():
        q, G, k = 3, 16, 6
        K = G - k
        for p in product([0, 1], repeat=q):
            D = D_definitional(q, q, G, k, p)
            check("M edgeK", D[K], -cut(p, G % q))

    n += _expect_failure("edge_lag_K", edge_lag_K)

    def half_period():
        # a sum over d-1 residues instead of a full period
        q, d, G, k, s = 4, 4, 21, 8, 3
        for p in product([0, 1], repeat=q):
            m, w, b, Delta = build(q, d, G, k, p)
            tot = sum(Delta[j] * (w[(j - s) % m] + w[(j + s) % m])
                      for j in range(d - 1))
            check("M half", tot, 0)

    n += _expect_failure("half_period", half_period)

    def circular_quad():
        q, d, G, k = 2, 4, 13, 2
        for p in product([0, 1], repeat=q):
            m, w, b, _ = build(q, d, G, k, p)
            D = D_definitional(q, d, G, k, p)
            for s in range(1, m):
                check("M circ", D_cyclic_wrong(m, w, b, s), D[s])

    n += _expect_failure("circular_quad", circular_quad)

    def no_stratum():
        # K-EDGE without the stratum hypothesis at non-multiple k must fail.
        q, d, G, k, p = 2, 2, 12, 3, (0, 1)
        K = G - k
        D = D_definitional(q, d, G, k, p)
        check("M nostratum", D[K], 0)

    n += _expect_failure("no_stratum", no_stratum)

    return n


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv):
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    qmax = DEEP["QB"] if deep else QB
    counts = {}
    counts["A"] = block_A()
    counts["B"] = block_B()
    counts["C"] = block_C(qmax)
    counts["D"] = block_D(qmax)
    counts["E"] = block_E(qmax)
    counts["F"] = block_F(qmax if deep else 6)
    gcount, gpins = block_G()
    for tag, got, want in gpins:
        check(tag, got, want)
    counts["G"] = gcount
    counts["total"] = sum(counts.values())
    pins = DEEP_PINS if deep else PINS
    for tag in ("A", "B", "C", "D", "E", "F", "G", "total"):
        check("pin " + tag, counts[tag], pins[tag])
    if mutate:
        n = mutation_checks()
        check("mutations", n, 9)
        print("mutations caught: %d/%d" % (n, 9))
    print("OK (%d checks%s)" % (counts["total"], ", deep" if deep else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
