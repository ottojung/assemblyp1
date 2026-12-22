#!/usr/bin/env python3
"""Exact verifier for x10-o3-claim-506.md (#506 milestone 2, exactly eps=1/20).

Standard library only, exact integers, no randomness, no floating point in any
decision.  Every count is asserted against a literal pin in PINS.  Every block
failure is fatal: check() raises CheckError and main() propagates it.  --mutate
runs semantic mutations, each of which must be detected.
"""

import sys
import math

class CheckError(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise CheckError(msg)

# ---------------------------------------------------------------- engine ----

def bit(p, i, q):
    return (p >> (i % q)) & 1

def minperiod(p, q):
    for r in range(1, q + 1):
        if q % r == 0 and all(bit(p, i, q) == bit(p, i % r, r) for i in range(q)):
            return r
    return q

def cut(p, q, g):
    return sum(1 for c in range(q) if bit(p, c, q) != bit(p, c + g, q))

def Dlist(p, q, d, G, k, circular_Q=False):
    """D_s for 0 <= s < m from the audited C2-DEFECT formula."""
    m = G + d
    w = [bit(p, j, q) for j in range(m)]
    b = [0] * m
    for j in range(d):
        b[j] = w[G + j] - w[j]
    for x in range(G):
        b[d + x] = w[(x + k) % G] - w[x]
    Q = [0] * m
    for s in range(m):
        if circular_Q:
            Q[s] = sum(b[j] * b[(j + s) % m] for j in range(m))
        else:
            Q[s] = sum(b[j] * b[j + s] for j in range(m - s))
    D = [0] * m
    for s in range(m):
        lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
        D[s] = lin + Q[s]
    return D, b, w

def Ddefinitional(p, q, d, G, k):
    """D_s for 0 <= s < m from the definitional ordered 11-pair count."""
    m = G + d
    w = [bit(p, j, q) for j in range(m)]
    V = [w[G + j] for j in range(d)] + [w[(x + k) % G] for x in range(G)]
    S = w + V
    T = w + w
    def n11(X, s):
        return sum(X[i] * X[(i + s) % (2 * m)] for i in range(2 * m))
    return [n11(S, s) - n11(T, s) for s in range(m)]

def stratum_words(q, g):
    """All binary q-periodic words whose minimal period divides g."""
    seen = set()
    for mask in range(1 << g):
        p = 0
        for i in range(q):
            if (mask >> (i % g)) & 1:
                p |= 1 << i
        seen.add(p)
    return sorted(seen)

def full_words(q):
    return list(range(1 << q))

# ------------------------------------------------------------- blocks ------

def block_A(mut=None):
    """C2-DEFECT formula against the definitional 2m-circle pair count."""
    inst = [(2, 2, 5, 1), (3, 3, 8, 2), (4, 4, 11, 3), (4, 8, 13, 5)]
    n = 0
    for (q, d, G, k) in inst:
        m = G + d
        for p in full_words(q):
            Df, _, _ = Dlist(p, q, d, G, k, circular_Q=(mut == "engine_circular_Q"))
            Dd = Ddefinitional(p, q, d, G, k)
            check(Df == Dd, "A: defect formula mismatch at %r p=%d" % ((q, d, G, k), p))
            n += m
    check(n == PINS["A_checks"], "A: count %d != pin" % n)
    return n

def block_B(mut=None):
    """Lemma SLIDE: E_s = sum_{t<h} F_{s+t g}."""
    inst = [(6, 6, 35, 2), (6, 12, 37, 4), (8, 8, 43, 6), (10, 10, 61, 4)]
    total = 0
    for (q, d, G, k) in inst:
        g = math.gcd(q, k)
        check(g < q, "B: instance is not a proper stratum")
        h = q // g
        hm = h - 1 if mut == "slide_short" else h
        for p in stratum_words(q, g):
            D, _, _ = Dlist(p, q, d, G, k)
            F = [0] * (G - g)
            for r in range(1, G - g):
                F[r] = D[r + g] - D[r]
            for s in range(1, G - q):
                lhs = D[s + q] - D[s]
                rhs = sum(F[s + t * g] for t in range(hm))
                check(lhs == rhs, "B: slide identity fails at %r p=%d s=%d" % ((q, d, G, k), p, s))
                total += 1
    check(total == PINS["B_checks"], "B: count %d != pin" % total)
    return total

def block_C(mut=None):
    """Seed: at q'=g, K-EDGE gives D_s = 0 for 1 <= s <= K."""
    inst = [(6, 6, 35, 2), (6, 12, 37, 4), (8, 8, 43, 6), (10, 10, 61, 4)]
    total = 0
    for (q, d, G, k) in inst:
        g = math.gcd(q, k)
        K = G - k
        top = K + 1 if mut == "seed_off" else K
        for p in stratum_words(q, g):
            D, _, _ = Dlist(p, q, d, G, k)
            for s in range(1, top + 1):
                check(D[s] == 0, "C: seed D_s != 0 at %r p=%d s=%d" % ((q, d, G, k), p, s))
                total += 1
    check(total == PINS["C_checks"], "C: count %d != pin" % total)
    return total

def block_D(mut=None):
    """E^(q)-zero => F is q-periodic => E^(g)-zero (instances with non-constant E-zero words)."""
    inst = [(6, 6, 35, 2), (8, 8, 50, 2), (10, 10, 74, 2), (12, 12, 86, 2)]
    ezero_total = 0
    for (q, d, G, k) in inst:
        g = math.gcd(q, k)
        stop = G - q - 1 if mut == "erange_short" else G - q
        for p in stratum_words(q, g):
            D, _, _ = Dlist(p, q, d, G, k)
            Eq = all(D[s + q] == D[s] for s in range(1, stop))
            if not Eq:
                continue
            ezero_total += 1
            F = [0] * (G - g)
            for r in range(1, G - g):
                F[r] = D[r + g] - D[r]
            for s in range(1, G - q - g):
                check(F[s] == F[s + q], "D: F not q-periodic at %r p=%d s=%d" % ((q, d, G, k), p, s))
            check(all(F[r] == 0 for r in range(1, G - g)), "D: E^(g) not zero at %r p=%d" % ((q, d, G, k), p))
    check(ezero_total == PINS["D_ezero"], "D: E-zero count %d != pin" % ezero_total)
    return ezero_total

def block_E(mut=None):
    """Claim S on a scanned family: E-zero stratum word => b = 0 and cut = 0."""
    fam = [(3, 1), (4, 1), (5, 1), (5, 2), (6, 1)]
    Ts = [6, 7]
    rhosel = [1, -1]
    ezero = 0
    insts = 0
    for (q, D0) in fam:
        d = q * D0
        for T in Ts:
            for rr in rhosel:
                rho = rr % q
                G = q * T + rho
                if G <= 5 * d:
                    continue
                for k in range(1, G):
                    g = math.gcd(q, k)
                    insts += 1
                    for p in stratum_words(q, g):
                        D, b, _ = Dlist(p, q, d, G, k)
                        if not all(D[s + q] == D[s] for s in range(1, G - q)):
                            continue
                        ezero += 1
                        cv = cut(p, q, rho) + (1 if mut == "cut_off" else 0)
                        check(all(x == 0 for x in b) and cv == 0,
                              "E: Claim S fails at %r p=%d" % ((q, d, G, k), p))
    check(insts == PINS["E_instances"], "E: instance count %d != pin" % insts)
    check(ezero == PINS["E_ezero"], "E: E-zero count %d != pin" % ezero)
    return ezero

def block_F(mut=None):
    """K-EDGE-STRAT: for k >= q, D_s = 0 (s <= K) and D_{K+q} = -cut."""
    qs = [3, 4, 5]
    D0s = [1]
    Ts = [6]
    rhosel = [1, -1]
    insts = 0
    lags = 0
    nzcut = 0
    for q in qs:
        for D0 in D0s:
            d = q * D0
            for T in Ts:
                for rr in rhosel:
                    rho = rr % q
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(q, G):
                        g = math.gcd(q, k)
                        K = G - k
                        insts += 1
                        for p in stratum_words(q, g):
                            D, _, _ = Dlist(p, q, d, G, k)
                            cv = cut(p, q, rho)
                            if cv:
                                nzcut += 1
                            for s in range(1, K + 1):
                                check(D[s] == 0, "F: D_s != 0 at %r p=%d s=%d" % ((q, d, G, k), p, s))
                                lags += 1
                            val = D[K + q]
                            target = cv if mut == "edge_sign" else -cv
                            check(val == target, "F: edge identity fails at %r p=%d" % ((q, d, G, k), p))
    check(insts == PINS["F_instances"], "F: instance count %d != pin" % insts)
    check(lags == PINS["F_lags"], "F: lag count %d != pin" % lags)
    check(nzcut == PINS["F_nzcut"], "F: nonzero-cut count %d != pin" % nzcut)
    return lags

def block_G(mut=None):
    """Explicit linear certificates for the q | k case at L = G."""
    qs = [3, 4, 5]
    Ts = [6]
    rhosel = [1, -1]
    insts = 0
    nzcut = 0
    ezero_total = 0
    for q in qs:
        d = q
        for T in Ts:
            for rr in rhosel:
                rho = rr % q
                G = q * T + rho
                if G <= 5 * d:
                    continue
                for k in range(q, G, q):
                    K = G - k
                    insts += 1
                    for p in full_words(q):
                        D, b, _ = Dlist(p, q, d, G, k)
                        cv = cut(p, q, rho)
                        if cv:
                            nzcut += 1
                        Ezero = all(D[s + q] == D[s] for s in range(1, G - q))
                        if Ezero:
                            ezero_total += 1
                        bzero = all(x == 0 for x in b)
                        check(Ezero == (cv == 0) == bzero,
                              "G: zero-set equivalence fails at %r p=%d" % ((q, d, G, k), p))
                        if k >= 2 * q:
                            KK = K + 1 if mut == "K_off" else K
                            e = D[KK + q] - D[KK]
                            check(cv == -e, "G: single-form certificate fails at %r p=%d" % ((q, d, G, k), p))
                        else:
                            band = sum(D[s + q] - D[s] for s in range(K - q + 1, G - q))
                            check(cv == 2 * band, "G: band certificate fails at %r p=%d" % ((q, d, G, k), p))
    check(insts == PINS["G_instances"], "G: instance count %d != pin" % insts)
    check(nzcut == PINS["G_nzcut"], "G: nonzero-cut count %d != pin" % nzcut)
    check(ezero_total == PINS["G_ezero"], "G: E-zero count %d != pin" % ezero_total)
    return insts

def block_H(mut=None):
    """Exact witness: the all-L strengthening of the q | k case is false."""
    q, d, G, k, L, p = 2, 2, 17, 2, 16, 1
    if mut == "witness_L":
        L = 17
    m = G + d
    D, b, _ = Dlist(p, q, d, G, k)
    check(5 * m < 6 * L, "H: witness not admissible")
    check(L <= m, "H: witness L > m")
    S = L - q - 1
    for s in range(1, S + 1):
        check(D[s + q] == D[s], "H: witness has E_s != 0 at s=%d" % s)
    cv = cut(p, q, G % q)
    check(cv == (1 if mut == "witness_cut" else PINS["H_cut"]), "H: witness cut != pin")
    check(any(x != 0 for x in b), "H: witness b is zero")
    # Cross-check minimality: no bad word for q <= 4, D0 <= 2, G < 17.
    small = 0
    for qq in [2, 3, 4]:
        for D0 in [1, 2]:
            dd = qq * D0
            for GG in range(1, 17):
                if GG <= 5 * dd:
                    continue
                mm = GG + dd
                for rho in range(qq):
                    for kk in range(1, GG):
                        if kk % qq:
                            continue
                        for LL in range(max(2 * qq, (5 * mm) // 6 + 1), GG + 1):
                            if 5 * mm >= 6 * LL:
                                continue
                            for pp in full_words(qq):
                                DD, _, _ = Dlist(pp, qq, dd, GG, kk)
                                if all(DD[s + qq] == DD[s] for s in range(1, LL - qq)):
                                    check(cut(pp, qq, GG % qq) == 0, "H: bad word below the witness")
                                small += 1
    check(small == PINS["H_small"], "H: small-family count %d != pin" % small)
    return 1

# ----------------------------------------------------------- mutations -----

MUTATIONS = [
    ("A", block_A, "engine_circular_Q"),
    ("B", block_B, "slide_short"),
    ("C", block_C, "seed_off"),
    ("D", block_D, "erange_short"),
    ("E", block_E, "cut_off"),
    ("F", block_F, "edge_sign"),
    ("G", block_G, "K_off"),
    ("H", block_H, "witness_L"),
    ("H", block_H, "witness_cut"),
]

PINS = {
    "A_checks": 692,
    "B_checks": 568,
    "C_checks": 640,
    "D_ezero": 14,
    "E_instances": 488,
    "E_ezero": 976,
    "F_instances": 132,
    "F_lags": 11470,
    "F_nzcut": 622,
    "G_instances": 36,
    "G_nzcut": 600,
    "G_ezero": 72,
    "H_cut": 2,
    "H_small": 408,
}

def main(argv):
    if "--mutate" in argv:
        caught = 0
        for (name, fn, mut) in MUTATIONS:
            try:
                fn(mut)
            except CheckError:
                caught += 1
        if caught != len(MUTATIONS):
            print("MUTATIONS CAUGHT: %d/%d" % (caught, len(MUTATIONS)))
            return 1
        print("OK mutations %d/%d" % (caught, len(MUTATIONS)))
        return 0
    counts = [block_A(), block_B(), block_C(), block_D(), block_E(), block_F(), block_G(), block_H()]
    print("OK", counts)
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
