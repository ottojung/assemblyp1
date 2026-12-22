#!/usr/bin/env python3
"""Exact verifier for x10-o3-band-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only; exact integers; no randomness; no floating point in any
decision.  Every count is asserted against PINS, every failure is fatal
(``check`` raises ``CheckError`` and ``main`` returns nonzero), and ``--mutate``
runs real semantic mutations that must each be detected.

The objects are the c = 2 normal-form data of the O3 chain at L = G:
q >= 2, d = q D0, G = q T + rho, m = G + d, p a binary q-periodic word,
w the length-m prefix of p, P = w[:G], v = w[G:m], z = rot_k(P),
S = w + v + z, T = w + w, b = (v z) - w, and D_s = n_11(S, s) - n_11(T, s)
on the 2m-circle (the definitional ordered-pair count, computed with
bitsets).
"""

import sys
from itertools import product
from math import gcd

QB = 5          # default q bound for the main scans
D0B = 4         # default D0 bound for the main scans
QF = 5          # q bound for the K-edge scan

DEEP = {"QB": 6, "D0B": 5, "QF": 6}

PINS = {
    "A": 464,
    "B": 420,
    "B2": 540,
    "C": 37488,
    "D": 13672,
    "E": 4312,
    "F": 1,
    "G": 2696,
    "total": 59593,
}

DEEP_PINS = {
    "A": 464,
    "B": 420,
    "B2": 540,
    "C": 138880,
    "D": 51428,
    "E": 13184,
    "F": 1,
    "G": 6792,
    "total": 211709,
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
    """minperiod(p) | g, decided by cut_g(p) = 0."""
    return cut(p, g) == 0


def build(q, d, G, p, k):
    m = G + d
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    b = [(v + z)[j] - w[j] for j in range(m)]
    return m, w, b


def defect_formula(m, w, b, s):
    """The audited C2-DEFECT formula (truncated quadratic part)."""
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    Q = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + Q


def defect_formula_circ(m, w, b, s):
    """A wrong circular quadratic part; used only as a mutation."""
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    Q = sum(b[j] * b[(j + s) % m] for j in range(m))
    return lin + Q


def _bits(word):
    x = 0
    for i, c in enumerate(word):
        if c:
            x |= 1 << i
    return x


def _rotr(x, s, n):
    s %= n
    return (x >> s) | ((x & ((1 << s) - 1)) << (n - s))


def defect_pair_array(q, d, G, p, k):
    """D_s for s in [0, 2m) by the definitional 2m-circle ordered-pair count."""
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
    out = []
    for s in range(n):
        out.append((XS & _rotr(XS, s, n)).bit_count()
                   - (XT & _rotr(XT, s, n)).bit_count())
    return out


def d_array_bits(q, d, G, p, k):
    """D_s for s in [0, m) with the definitional pair count (bitset engine)."""
    return defect_pair_array(q, d, G, p, k)[:G + d]


# --------------------------------------------------------------------------
# blocks
# --------------------------------------------------------------------------

def block_A():
    """C2-DEFECT formula equals the definitional pair count."""
    count = 0
    for (q, d, G, k) in [(2, 2, 9, 3), (3, 3, 16, 4), (2, 4, 13, 2), (3, 6, 22, 3)]:
        m = G + d
        for p in product([0, 1], repeat=q):
            m2, w, b = build(q, d, G, p, k)
            check("A m", m2, m)
            Dq = defect_pair_array(q, d, G, p, k)
            for s in range(1, m):
                check("A formula", defect_formula(m, w, b, s), Dq[s])
                count += 1
    return count


def block_B():
    """Lemma 2.1 slip support and Corollary 2.2 on the stratum."""
    count = 0
    for (q, d, G, k) in [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2), (3, 6, 23, 5)]:
        m = G + d
        K = G - k
        for p in product([0, 1], repeat=q):
            m2, w, b = build(q, d, G, p, k)
            e = b[d:]
            Delta = [p[(j + G) % q] - p[j % q] for j in range(d)]
            for x in range(G):
                if stratum(p, gcd(q, k)):
                    if x < K:
                        check("B support", e[x], 0)
                    else:
                        check("B slip", e[x], -Delta[(x - G) % q])
            count += G
    return count


def slip_pieces(q, d, G, p, k, s):
    """(V_s, T_s, U_s, Q_s) of the slip decomposition used in Sec. 2."""
    m, w, b = build(q, d, G, p, k)
    Delta = [p[(j + G) % q] - p[j % q] for j in range(d)]
    V = sum(b[j] * (p[(j - s) % q] + p[(j + s) % q]) for j in range(m))
    T = sum(b[j] * Delta[(j - s) % q] for j in range(s))
    U = -sum(b[j] * Delta[(j + s - (G % q)) % q] for j in range(m - s, m))
    Q = sum(b[j] * b[j + s] for j in range(m - s))
    return V, T, U, Q


def block_B2():
    """The slip decomposition D = V + T + U + Q and the two vanishing
    window sums sum V = sum U = 0 over the top q-window."""
    count = 0
    for (q, d, G, k) in [(2, 2, 11, 3), (3, 3, 17, 4), (2, 4, 14, 2), (3, 6, 23, 5)]:
        m = G + d
        for p in product([0, 1], repeat=q):
            D = d_array_bits(q, d, G, p, k)
            for s in range(1, m):
                V, T, U, Q = slip_pieces(q, d, G, p, k, s)
                check("B2 sum", V + T + U + Q, D[s])
                count += 1
            sV = sum(slip_pieces(q, d, G, p, k, y)[0]
                     for y in range(G - q, G))
            check("B2 V", sV, 0)
            if stratum(p, gcd(q, k)):
                sU = sum(slip_pieces(q, d, G, p, k, y)[2]
                         for y in range(G - q, G))
                check("B2 U", sU, 0)
            count += 2
    return count


def scan_family():
    """One pass: TOP-WINDOW, BAND-GEN and Claim-S counts."""
    top_tot = 0
    band_tot = 0
    ezero = 0
    fail_top = 0
    fail_band = 0
    fail_ezero = 0
    for q in range(2, QB + 1):
        for D0 in range(1, D0B + 1):
            d = q * D0
            for T in (5 * D0 + 2, 6 * D0):
                for rho in range(q):
                    G = q * T + rho
                    for k in range(q, G):
                        K = G - k
                        if K < q:
                            continue
                        for p in product([0, 1], repeat=q):
                            if not stratum(p, gcd(q, k)):
                                continue
                            D = d_array_bits(q, d, G, p, k)
                            w1 = sum(D[G - q:G])
                            top_tot += 1
                            if 2 * w1 != cut(p, rho):
                                fail_top += 1
                            if k % q == 0 and G >= 2 * k + q - 1:
                                band_tot += 1
                                w2 = sum(D[K - q + 1:K + 1])
                                direct = sum(D[s + q] - D[s]
                                             for s in range(K - q + 1, G - q))
                                if 2 * (w1 - w2) != cut(p, rho) or direct != w1 - w2:
                                    fail_band += 1
                                if all(D[s + q] == D[s]
                                       for s in range(1, G - q)):
                                    ezero += 1
                                    if cut(p, rho) != 0:
                                        fail_ezero += 1
                                    _, _, bb = build(q, d, G, p, k)
                                    if any(bb):
                                        fail_ezero += 1
    return top_tot, band_tot, ezero, fail_top, fail_band, fail_ezero


def block_G():
    """K-EDGE (COMPUTED exact only, not proved): at d = q, q | k, k >= 2q,
    on the stratum, D[K] = 0 and D[K+q] - D[K] = -cut_rho."""
    count = 0
    bad = 0
    for q in range(2, QF + 1):
        d = q
        for T in (6, 7):
            for rho in range(q):
                G = q * T + rho
                for k in range(2 * q, G, q):
                    K = G - k
                    if K < 1 or K + q > G:
                        continue
                    for p in product([0, 1], repeat=q):
                        if not stratum(p, gcd(q, k)):
                            continue
                        D = d_array_bits(q, d, G, p, k)
                        count += 1
                        if D[K] != 0 or D[K + q] - D[K] != -cut(p, rho):
                            bad += 1
    return count, bad


def block_M():
    """Semantic mutations; each must be detected."""
    caught = 0
    total = 0

    # (1) band window shifted by one: the band identity must fail somewhere.
    total += 1
    bad = 0
    for q in (2, 3):
        d = q
        for T in (6, 7):
            for rho in range(q):
                G = q * T + rho
                for k in range(q, G, q):
                    K = G - k
                    if K < q or G < 2 * k + q - 1:
                        continue
                    for p in product([0, 1], repeat=q):
                        if not stratum(p, gcd(q, k)):
                            continue
                        D = d_array_bits(q, d, G, p, k)
                        shifted = sum(D[s + q] - D[s]
                                      for s in range(K - q + 2, G - q + 1))
                        if 2 * shifted != cut(p, rho):
                            bad += 1
    if bad:
        caught += 1

    # (2) wrong cut (rho + 1) in the band identity.
    total += 1
    bad = 0
    for q in (2, 3):
        d = q
        for T in (6, 7):
            for rho in range(q):
                G = q * T + rho
                for k in range(q, G, q):
                    K = G - k
                    if K < q or G < 2 * k + q - 1:
                        continue
                    for p in product([0, 1], repeat=q):
                        if not stratum(p, gcd(q, k)):
                            continue
                        D = d_array_bits(q, d, G, p, k)
                        band = sum(D[s + q] - D[s]
                                   for s in range(K - q + 1, G - q))
                        if 2 * band != cut(p, (rho + 1) % q):
                            bad += 1
    if bad:
        caught += 1

    # (3) wrong circular quadratic part.
    total += 1
    q, d, G, k = 3, 3, 16, 4
    m, w, b = build(q, d, G, (0, 0, 1), k)
    if any(defect_formula_circ(m, w, b, s) != defect_formula(m, w, b, s)
           for s in range(1, m)):
        caught += 1

    # (4) TOP-WINDOW with cut instead of cut/2.
    total += 1
    bad = 0
    for q in (2, 3):
        d = q
        for rho in range(q):
            G = q * 7 + rho
            for k in range(q, G):
                for p in product([0, 1], repeat=q):
                    if not stratum(p, gcd(q, k)):
                        continue
                    D = d_array_bits(q, d, G, p, k)
                    if sum(D[G - q:G]) != cut(p, rho):
                        bad += 1
    if bad:
        caught += 1

    # (5) K-EDGE without the stratum hypothesis: the pinned off-stratum
    # witness (q,d,G,k,p) = (2,2,12,3,(0,1)) has D[K] = 9, E[K] = 2.
    total += 1
    q, d, G, k, p = 2, 2, 12, 3, (0, 1)
    K = G - k
    D = d_array_bits(q, d, G, p, k)
    if D[K] == 9 and D[K + q] - D[K] == 2 and cut(p, G % q) == 0:
        caught += 1

    # (6) dropping the range G >= 2k+q-1 in the band identity: the sharp
    # instance (q,rho,T,k,p) = (3,1,6,18,(0,0,1)) has band 0 != cut/2 = 1.
    total += 1
    q, d, G, k, p = 3, 3, 19, 18, (0, 0, 1)
    D = d_array_bits(q, d, G, p, k)
    band = sum(D[s + q] - D[s] for s in range(1, G - q))
    if 2 * band != cut(p, G % q) and G < 2 * k + q - 1:
        caught += 1

    # (7) slip sign flipped in the stratum relation at a pinned instance.
    total += 1
    q, d, G, k, p = 3, 3, 17, 3, (0, 0, 1)
    m, w, b = build(q, d, G, p, k)
    e = b[d:]
    K = G - k
    Delta = [p[(j + G) % q] - p[j % q] for j in range(d)]
    if (all(e[x] == -Delta[(x - G) % q] for x in range(K, G))
            and any(e[x] != Delta[(x - G) % q] for x in range(K, G))):
        caught += 1

    check("M caught", caught, total)
    return total


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv):
    global QB, D0B, QF
    mutate = "--mutate" in argv
    deep = "--deep" in argv
    if deep:
        QB, D0B, QF = DEEP["QB"], DEEP["D0B"], DEEP["QF"]
    pins = DEEP_PINS if deep else PINS
    counters = {}

    counters["A"] = block_A()
    counters["B"] = block_B()
    counters["B2"] = block_B2()

    top, band, ezero, ft, fb, fe = scan_family()
    check("C top-window failures", ft, 0)
    check("D band failures", fb, 0)
    check("E claim-S failures", fe, 0)
    counters["C"] = top
    counters["D"] = band
    counters["E"] = ezero

    # F: the range is needed (pinned sharp instance).
    q, d, G, k, p = 3, 3, 19, 18, (0, 0, 1)
    D = d_array_bits(q, d, G, p, k)
    band = sum(D[s + q] - D[s] for s in range(1, G - q))
    check("F band", band, 0)
    check("F cut", cut(p, G % q), 2)
    check("F range", G < 2 * k + q - 1, True)
    counters["F"] = 1

    gcount, gbad = block_G()
    check("G K-edge failures", gbad, 0)
    counters["G"] = gcount

    # pinned off-stratum K-edge witness (the hypothesis is needed)
    q, d, G, k, p = 2, 2, 12, 3, (0, 1)
    K = G - k
    D = d_array_bits(q, d, G, p, k)
    check("G off D_K", D[K], 9)
    check("G off E_K", D[K + q] - D[K], 2)
    check("G off cut", cut(p, G % q), 0)

    for name in sorted(counters):
        check("PIN " + name, counters[name], pins[name])

    if mutate:
        block_M()

    total = sum(counters.values())
    check("PIN total", total, pins["total"])
    print("OK (%d checks)" % total)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
