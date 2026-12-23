#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-slip-506.md (#506 milestone 2, O3).

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every count is asserted against a literal pin in PINS, every
block failure is fatal (check raises CheckError and main lets it propagate),
and --mutate runs semantic mutations that must each be detected.

Claims checked (labels as in the note):
  A  engine: W_s = cut_T(s) - cut_S(s) = 2 (n11(S,s) - n11(T,s)) on the 2m-circle
  B  Lemma SLIP-SHAPE: e_x = F_k(x) (x<K), e_x = F_K(x) (x>=K), b = Delta ++ e
  C  Lemma SLIP-NORM: q|k => start half zero and tail = (k/q)cut_K;
     q|K => tail half zero and start = (K/q)cut_k
  D  pinned edge-cut identities of the note Sec. 4.3
  E  exact scan at L = G: no primitive E-zero word outside locus(g12),
     none outside locus(g12), none outside locus(g1) u locus(g2)
     [q <= 7 default, q <= 10 --deep]
  F  off-stratum witness (2,2,12,3,(0,1)): D_K = 9, D_{K+q} = 11, E_K = 2,
     cut_rho = 0, not E-zero
  G  K-window scan: E_s = 0 for s in W_K implies D_K = 0 in the family
  M  --mutate: semantic mutations, each must be caught
"""

import sys
from fractions import Fraction
from itertools import product

DEEP = "--deep" in sys.argv
MUTATE = "--mutate" in sys.argv


class CheckError(Exception):
    pass


def check(cond, msg, ctx=None):
    if not cond:
        raise CheckError("%s %r" % (msg, ctx))


# ---------------------------------------------------------------------------
# exact engine


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def minperiod(p):
    q = len(p)
    for g in range(1, q + 1):
        if q % g == 0 and all(p[c] == p[(c + g) % q] for c in range(q)):
            return g
    return q


def cut(p, g):
    q = len(p)
    return sum(1 for c in range(q) if p[c] != p[(c + g) % q])


def instance(q, D0, G, k, p):
    d = q * D0
    m = G + d
    K = G - k
    rho = G % q
    w = [p[j % q] for j in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    b = [(v + z)[j] - w[j] for j in range(m)]
    e = [z[x] - P[x] for x in range(G)]
    Delta = [p[(a + rho) % q] - p[a] for a in range(q)]
    return d, m, K, rho, w, P, v, z, b, e, Delta


def as_int(bits):
    x = 0
    for j, t in enumerate(bits):
        if t:
            x |= 1 << j
    return x


def rot(x, s, M):
    s %= M
    return ((x << s) | (x >> (M - s))) & ((1 << M) - 1) if s else x


def cutbits(x, s, M):
    return (x ^ rot(x, s, M)).bit_count()


def Wvec(q, D0, G, k, p):
    d, m, K, rho, w, P, v, z, b, e, Delta = instance(q, D0, G, k, p)
    M = 2 * m
    S = as_int(w) | (as_int(v) << m) | (as_int(z) << (m + d))
    T = as_int(w) | (as_int(w) << m)
    return [cutbits(T, s, M) - cutbits(S, s, M) for s in range(2 * m)]


def Dvec(q, D0, G, k, p):
    return [x // 2 for x in Wvec(q, D0, G, k, p)]


def n11(x, s):
    M = len(x)
    return sum(1 for j in range(M) if x[j] == 1 and x[(j + s) % M] == 1)


def is_Ezero(D, G, q, erange=0):
    return all(D[s + q] == D[s] for s in range(1, G - q + erange))


# ---------------------------------------------------------------------------
# blocks

PIN_INSTANCES = [(2, 1, 12, 3), (3, 1, 19, 4), (4, 1, 25, 6), (5, 1, 31, 7)]


def block_A():
    n = 0
    for (q, D0, G, k) in PIN_INSTANCES:
        for p in product((0, 1), repeat=q):
            d, m, K, rho, w, P, v, z, b, e, Delta = instance(q, D0, G, k, p)
            S = w + v + z
            T = w + w
            W = Wvec(q, D0, G, k, p)
            for s in range(0, m):
                check(W[s] == 2 * (n11(S, s) - n11(T, s)), "A:engine", (q, D0, G, k, p, s))
                n += 1
    return n


def block_B(mut=None):
    n = 0
    for (q, D0, G, k) in PIN_INSTANCES:
        for p in product((0, 1), repeat=q):
            d, m, K, rho, w, P, v, z, b, e, Delta = instance(q, D0, G, k, p)
            for x in range(G):
                if x < K:
                    want = p[(x + k) % q] - p[x % q]
                elif mut == "shape_reflect":
                    want = p[(x + K) % q] - p[x % q]
                elif mut == "shape_split":
                    want = p[(x - K) % q] - p[x % q] if x > K else p[(x + k) % q] - p[x % q]
                else:
                    want = p[(x - K) % q] - p[x % q]
                check(e[x] == want, "B:slip", (q, D0, G, k, p, x, e[x], want))
                n += 1
            check(b[:d] == Delta, "B:delta", (q, D0, G, k, p))
            check(b[d:] == e, "B:e", (q, D0, G, k, p))
            n += 2
    return n


def block_C(mut=None):
    n = 0
    for (q, D0, G, k) in [(4, 1, 25, 4), (4, 1, 25, 8), (6, 1, 37, 6)]:
        K = G - k
        check(k % q == 0, "C:k multiple", (q, G, k))
        for p in product((0, 1), repeat=q):
            d, m, K, rho, w, P, v, z, b, e, Delta = instance(q, D0, G, k, p)
            check(sum(x * x for x in e[:K]) == 0, "C:start-zero", (q, G, k, p))
            mult = K // q if mut == "norm_tail_mult" else k // q
            check(sum(x * x for x in e[K:]) == mult * cut(p, K), "C:tail", (q, G, k, p))
            n += 2
    for (q, D0, G, k) in [(4, 1, 25, 5), (4, 1, 25, 9), (6, 1, 37, 7)]:
        K = G - k
        check(K % q == 0, "C:K multiple", (q, G, k))
        for p in product((0, 1), repeat=q):
            d, m, K, rho, w, P, v, z, b, e, Delta = instance(q, D0, G, k, p)
            check(sum(x * x for x in e[K:]) == 0, "C:tail-zero", (q, G, k, p))
            check(sum(x * x for x in e[:K]) == (K // q) * cut(p, k), "C:start", (q, G, k, p))
            n += 2
    return n


CUT_IDS = [
    (3, 1, 19, 5, Fraction(0), Fraction(0), Fraction(0)),
    (4, 1, 25, 6, Fraction(3, 2), Fraction(-1), Fraction(0)),
    (5, 1, 31, 7, Fraction(3, 2), Fraction(-3, 2), Fraction(0)),
    (6, 1, 37, 8, Fraction(1), Fraction(-1), Fraction(0)),
]


def block_D(mut=None):
    n = 0
    for idx, (q, D0, G, k, a, bcoef, c) in enumerate(CUT_IDS):
        K = G - k
        rho = G % q
        if mut == "cut_coeff":
            a = a + 1
        for p in product((0, 1), repeat=q):
            D = Dvec(q, D0, G, k, p)
            EK = Fraction(D[K + q] - D[K])
            want = a * cut(p, k) + bcoef * cut(p, K) + c * cut(p, rho)
            check(EK == want, "D:cutid", (idx, q, G, k, p, EK, want))
            n += 1
    return n


def scan_family(qmax, mut=None):
    prim = (lambda p: minperiod(p) == 1) if mut == "primitive_filter" else (lambda p: minperiod(p) == q)
    erange = -1 if mut == "erange_short" else 0
    totals = {"Ezero": 0, "primitive_nonzero_rho": 0, "not_locus": 0, "not_union": 0}
    per_q = {}
    for q in range(2, qmax + 1):
        pq = {"Ezero": 0, "primitive_nonzero_rho": 0, "not_locus": 0, "not_union": 0}
        for G in (6 * q + 1, 6 * q + 2, 6 * q + 3):
            rho = G % q
            for k in range(1, G):
                g1, g2 = gcd(q, k), gcd(q, G - k)
                g12 = gcd(g1, g2)
                for p in product((0, 1), repeat=q):
                    D = Dvec(q, 1, G, k, p)
                    if not is_Ezero(D, G, q, erange):
                        continue
                    mp = minperiod(p)
                    pq["Ezero"] += 1
                    if rho != 0 and prim(p):
                        pq["primitive_nonzero_rho"] += 1
                    if g12 % mp:
                        pq["not_locus"] += 1
                    if g1 % mp and g2 % mp:
                        pq["not_union"] += 1
        check(pq["primitive_nonzero_rho"] == 0, "E:primitive", (q, pq))
        check(pq["not_locus"] == 0, "E:locus", (q, pq))
        check(pq["not_union"] == 0, "E:union", (q, pq))
        per_q[q] = pq["Ezero"]
        for key in totals:
            totals[key] += pq[key]
    return per_q, totals


def block_E(mut=None):
    qmax = 10 if DEEP else 7
    per_q, totals = scan_family(qmax, mut)
    pin("E_deep" if DEEP else "E", per_q)
    return per_q, totals


def block_F(mut=None):
    q, D0, G, k, p = 2, 1, 12, 3, (0, 1)
    K = G - k
    D = Dvec(q, D0, G, k, p)
    check(D[K] == 9, "F:DK", D[K])
    check(D[K + q] == 11, "F:DKq", D[K + q])
    check(D[K + q] - D[K] == 2, "F:EK", D[K + q] - D[K])
    check(cut(p, G % q) == (1 if mut == "witness_cutrho" else 0), "F:cutrho", cut(p, G % q))
    check(not is_Ezero(D, G, q), "F:Ezero", D)
    return 1


def block_G():
    n = 0
    for q in (2, 3, 4, 5):
        for D0 in (1, 2):
            for G in range(5 * q * D0 + 2, 6 * q * D0 + 4):
                for k in range(1, G):
                    K = G - k
                    if min(k, K) < q:
                        continue
                    hi = min(K + q, G - q - 1)
                    if hi < 1:
                        continue
                    for p in product((0, 1), repeat=q):
                        D = Dvec(q, D0, G, k, p)
                        if all(D[s + q] == D[s] for s in range(1, hi + 1)):
                            n += 1
                            check(D[K] == 0, "G:KS", (q, D0, G, k, p, K, D[K]))
    return n


# ---------------------------------------------------------------------------
# mutations


def expect_failure(name, fn):
    try:
        fn()
    except CheckError:
        return True
    raise CheckError("M:not caught " + name)


def block_M():
    caught = 0
    expect_failure("shape_reflect", lambda: block_B(mut="shape_reflect")); caught += 1
    expect_failure("shape_split", lambda: block_B(mut="shape_split")); caught += 1
    expect_failure("norm_tail_mult", lambda: block_C(mut="norm_tail_mult")); caught += 1
    expect_failure("cut_coeff", lambda: block_D(mut="cut_coeff")); caught += 1
    expect_failure("erange_short", lambda: block_E(mut="erange_short")); caught += 1
    expect_failure("primitive_filter", lambda: block_E(mut="primitive_filter")); caught += 1
    expect_failure("witness_cutrho", lambda: block_F(mut="witness_cutrho")); caught += 1
    expect_failure("witness_DK", lambda: check(Dvec(2, 1, 12, 3, (0, 1))[9] == 8,
                                              "M:wDK", None)); caught += 1
    return caught


# ---------------------------------------------------------------------------
# pins

PINS = {
    "A": 1848,
    "B": 1712,
    "C": 384,
    "D": 120,
    "E": {2: 90, 3: 150, 4: 174, 5: 186, 6: 330, 7: 258},
    "E_deep": {2: 90, 3: 150, 4: 174, 5: 186, 6: 330, 7: 258, 8: 342, 9: 438, 10: 426},
    "F": 1,
    "G": 7614,
    "M": 8,
}


def pin(key, value):
    want = PINS[key]
    check(value == want, "pin %s" % key, (value, want))


def main():
    pin("A", block_A())
    pin("B", block_B())
    pin("C", block_C())
    pin("D", block_D())
    per_q, totals = block_E()
    pin("F", block_F())
    pin("G", block_G())
    if MUTATE:
        pin("M", block_M())
    print("OK", PINS)
    print("E totals:", totals)
    return 0


if __name__ == "__main__":
    sys.exit(main())
