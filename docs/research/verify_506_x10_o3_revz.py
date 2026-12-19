#!/usr/bin/env python3
"""Exact verifier for x10-o3-revz-506.md.

Reverse inclusion of LIMIT-Z: every word in the shift-gcd locus annihilates
every limit form L_s, proved by the two junction identities START-JUNCTION
and END-JUNCTION.

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every reported count is asserted against a pinned table, every
block failure is fatal, and --mutate runs the semantic mutation tests.
"""

from __future__ import annotations

import argparse
import itertools
import sys
from math import gcd

CHECKS = 0
MUTATIONS = 0


class Failure(AssertionError):
    pass


def check(cond, msg):
    global CHECKS
    if not cond:
        raise Failure(msg)
    CHECKS += 1


def expect(got, want, what):
    check(got == want, "%s: got %r, want %r" % (what, got, want))


# ------------------------------------------------------------------ engine
def words(q):
    return list(itertools.product((0, 1), repeat=q))


def rot(x, k):
    n = len(x)
    k %= n
    return x[k:] + x[:k]


def pair(W, s):
    """Ordered pairs of 1s at circular distance s in the circular word W."""
    n = len(W)
    return sum(1 for i in range(n) if W[i] and W[(i + s) % n])


def instance(p, q, rho, k, G):
    """The c = 2 normal form at d = q: b, w, m, S, T."""
    m = G + q
    w = [p[j % q] for j in range(m)]
    P = w[:G]
    v = w[G:m]
    z = rot(P, k)
    A = v + z
    S = w + v + z
    T = w + w
    b = [A[j] - w[j] for j in range(m)]
    return b, w, m, S, T


def D_def(p, q, rho, k, G, s):
    """Definitional 2m-circular defect n_11(S,s) - n_11(T,s)."""
    _, _, _, S, T = instance(p, q, rho, k, G)
    return pair(S, s) - pair(T, s)


def Bfun(p, q, rho):
    """B(a) = p_{a+rho} - p_a for a in [0,q)."""
    return [p[(a + rho) % q] - p[a % q] for a in range(q)]


def locus(p, q, k):
    g = gcd(q, k)
    return all(p[i] == p[(i + g) % q] for i in range(q))


def L1(p, q, rho, s):
    """The junction at 0 (Lemma START-JUNCTION)."""
    B = Bfun(p, q, rho)
    t = sum(B[j] * (p[(j - s) % q] + p[(j + s) % q]) for j in range(q))
    t += sum(B[j] * B[(j - s) % q] for j in range(min(s, q)))
    if s < q:
        t += sum(B[j] * B[(j + s) % q] for j in range(q - s))
    return t


def L2(p, q, rho, k, s, combine=True):
    """The junction at m (Lemma END-JUNCTION); valid at the locus.

    b_{m-r} = -B(-r) at the locus, so the linear term is -sum_r B(-r) (...).
    """
    B = Bfun(p, q, rho)
    t = -sum(B[(-r) % q] * (p[(rho - r - s) % q] + p[(rho - r + s) % q])
             for r in range(1, k + 1))
    if combine:
        t += sum(B[(-r) % q] * B[(s - r) % q] for r in range(1, k + 1))
    else:
        t += sum(B[(-r) % q] * B[(s - r) % q] for r in range(1, min(s, k) + 1))
        if s < k:
            t += sum(B[j % q] * B[(j + s) % q] for j in range(k - s))
    return t


def bracket(p, g, rho, s):
    """The g-periodic bracket of Lemma END-JUNCTION."""
    B = Bfun(p, g, rho)
    return (sum(B[a] * (p[(a - s) % g] + p[(a + s) % g]) for a in range(g))
            + sum(B[a] * B[(a + s) % g] for a in range(g)))


# ------------------------------------------------------------------ blocks
def block_A(pins):
    """START-JUNCTION: L1 = 0 for every p, rho, s."""
    n = 0
    for q in range(2, 9):
        for rho in range(q):
            for s in range(1, 3 * q + 1):
                for p in words(q):
                    n += 1
                    check(L1(p, q, rho, s) == 0,
                          "START-JUNCTION fails at q=%d rho=%d s=%d p=%s"
                          % (q, rho, s, p))
    expect(n, pins["A"], "block A evaluations")
    return n


def block_B(pins):
    """END-JUNCTION: L2 = 0 at every locus word."""
    n = 0
    for q in range(2, 9):
        for k in range(1, 4 * q + 1):
            g = gcd(q, k)
            for rho in range(q):
                for s in range(1, 3 * q + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        n += 1
                        check(L2(p, q, rho, k, s) == 0,
                              "END-JUNCTION fails at q=%d k=%d rho=%d s=%d p=%s"
                              % (q, k, rho, s, p))
    expect(n, pins["B"], "block B evaluations")
    return n


def block_C(pins):
    """The g-periodic bracket is identically zero."""
    n = 0
    for g in range(1, 9):
        for rho in range(g):
            for s in range(1, 2 * g + 1):
                for p in words(g):
                    n += 1
                    check(bracket(p, g, rho, s) == 0,
                          "bracket fails at g=%d rho=%d s=%d p=%s"
                          % (g, rho, s, p))
    expect(n, pins["C"], "block C evaluations")
    return n


def block_D(pins):
    """DEFECT-LOCUS: D_s = L1 + L2 = 0 for 1 <= s <= G-k at the locus."""
    n = 0
    for q in range(2, 8):
        for k in range(1, 4 * q + 1):
            for rho in range(q):
                G = rho + 6 * q
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    for s in range(1, G - k + 1):
                        n += 1
                        d = D_def(p, q, rho, k, G, s)
                        check(d == 0,
                              "D_s != 0 at q=%d k=%d rho=%d G=%d s=%d p=%s: %d"
                              % (q, k, rho, G, s, p, d))
                        check(L1(p, q, rho, s) + L2(p, q, rho, k, s) == d,
                              "decomposition fails at q=%d k=%d rho=%d s=%d p=%s"
                              % (q, k, rho, s, p))
    expect(n, pins["D"], "block D evaluations")
    return n


def least_G(q, rho, s, k):
    G = rho
    while G < s + q + k:
        G += q
    return G


def L_def(p, q, rho, k, s):
    G = least_G(q, rho, s, k)
    return D_def(p, q, rho, k, G, s + q) - D_def(p, q, rho, k, G, s)


def block_E(pins):
    """Reverse inclusion, definitional: L_s(p) = 0 at the locus."""
    n = 0
    for q in range(2, 7):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    for s in range(1, 6 * q + 1):
                        n += 1
                        v = L_def(p, q, rho, k, s)
                        check(v == 0,
                              "L_s != 0 at q=%d k=%d rho=%d s=%d p=%s: %d"
                              % (q, k, rho, s, p, v))
    expect(n, pins["E"], "block E evaluations")
    return n


def block_F(pins):
    """Prefix consistency: zero set of L_1..L_2q equals the locus."""
    n = 0
    for q in range(2, 8):
        for k in range(1, 2 * q + 1):
            if k % q == 0 or (q - k) % q == 0:
                continue
            for rho in range(q):
                forms = [None] * (2 * q + 1)
                for p in words(q):
                    zeros = all(L_def(p, q, rho, k, s) == 0
                                for s in range(1, 2 * q + 1))
                    n += 1
                    check(zeros == locus(p, q, k),
                          "prefix zero set differs at q=%d k=%d rho=%d p=%s"
                          % (q, k, rho, p))
    expect(n, pins["F"], "block F words")
    return n


def block_G(pins):
    """Direct E-FORCE / ROT-CLS scan on instances of the new corollary range."""
    instances = 0
    primitive = 0
    e_zeros = 0
    lag_valid = 0
    for q in range(2, 6):
        for D0 in (2, 3):
            d = q * D0
            for T in (16,):
                for rho in range(q):
                    G = rho + q * T
                    m = G + d
                    lmin = (5 * m) // 6 + 1
                    check(lmin <= G, "lmin <= G")
                    for L in sorted({lmin, G}):
                        for k in range(1, G):
                            if k % q == 0 or (G - k) % q == 0:
                                continue
                            if G < q + k + 1:
                                continue
                            check(5 * m < 6 * L, "admissibility")
                            check(L <= G, "L <= G")
                            check(1 <= L - q - 1, "E-system range")
                            instances += 1
                            for p in words(q):
                                if _minperiod(p) != q:
                                    continue
                                primitive += 1
                                if all(D_def(p, q, rho, k, G, s + q)
                                       - D_def(p, q, rho, k, G, s) == 0
                                       for s in range(1, L - q)):
                                    e_zeros += 1
                                if all(D_def(p, q, rho, k, G, s) == 0
                                       for s in range(1, L)):
                                    lag_valid += 1
    expect(instances, pins["G_instances"], "block G instances")
    expect(primitive, pins["G_primitive"], "block G primitive words")
    expect(e_zeros, 0, "block G E-system zeros (E-FORCE)")
    expect(lag_valid, 0, "block G lag-valid words (ROT-CLS-(1))")
    return instances


def _periods(p):
    return [t for t in range(1, len(p) + 1) if all(p[i] == p[(i + t) % len(p)] for i in range(len(p)))]


def _minperiod(p):
    return min(_periods(p))


# ------------------------------------------------------------------ mutations
def block_M(pins):
    """Semantic mutations: each wrong statement must be detected."""
    global MUTATIONS
    caught = 0

    # M1: START-JUNCTION with the R_t1 index sign flipped.
    hit = None
    for q in range(2, 7):
        for rho in range(q):
            for s in range(1, 2 * q + 1):
                for p in words(q):
                    B = Bfun(p, q, rho)
                    t = sum(B[j] * (p[(j - s) % q] + p[(j + s) % q]) for j in range(q))
                    t += sum(B[j] * B[(j + s) % q] for j in range(min(s, q)))
                    if s < q:
                        t += sum(B[j] * B[(j + s) % q] for j in range(q - s))
                    if t != 0:
                        hit = (q, rho, s, p, t)
                        break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (3, 1, 1, (0, 1, 0), -1), "M1 witness (R_t1 index sign)")
    caught += 1

    # M2: END-JUNCTION with B(r) instead of B(-r) in the linear term.
    hit = None
    for q in range(2, 9):
        for k in range(1, 4 * q + 1):
            for rho in range(q):
                for s in range(1, 2 * q + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        B = Bfun(p, q, rho)
                        t = -sum(B[r % q] * (p[(rho - r - s) % q] + p[(rho - r + s) % q])
                                 for r in range(1, k + 1))
                        t += sum(B[(-r) % q] * B[(s - r) % q] for r in range(1, k + 1))
                        if t != 0:
                            hit = (q, k, rho, s, p, t)
                            break
                    if hit: break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (3, 3, 1, 1, (0, 0, 1), -2), "M2 witness (B(r) instead of B(-r))")
    caught += 1

    # M3: the bracket with a one-sided p term.
    hit = None
    for g in range(2, 9):
        for rho in range(g):
            for s in range(1, 2 * g + 1):
                for p in words(g):
                    B = Bfun(p, g, rho)
                    t = sum(B[a] * (2 * p[(a - s) % g]) for a in range(g))
                    t += sum(B[a] * B[(a + s) % g] for a in range(g))
                    if t != 0:
                        hit = (g, rho, s, p, t)
                        break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (3, 1, 1, (0, 0, 1), -1), "M3 witness (one-sided bracket)")
    caught += 1

    # M4: END-JUNCTION with the B-B term dropped.
    hit = None
    for q in range(2, 9):
        for k in range(1, 4 * q + 1):
            for rho in range(q):
                for s in range(1, 2 * q + 1):
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        B = Bfun(p, q, rho)
                        t = -sum(B[(-r) % q] * (p[(rho - r - s) % q] + p[(rho - r + s) % q])
                                 for r in range(1, k + 1))
                        if t != 0:
                            hit = (q, k, rho, s, p, t)
                            break
                    if hit: break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (2, 2, 1, 1, (0, 1), 2), "M4 witness (B-B term dropped)")
    caught += 1

    # M5: the defect window one step too wide: D_{G-k+1} != 0 somewhere.
    hit = None
    for q in range(2, 9):
        for k in range(1, 4 * q + 1):
            for rho in range(q):
                G = rho + 6 * q
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    v = D_def(p, q, rho, k, G, G - k + 1)
                    if v != 0:
                        hit = (q, k, rho, G, p, v)
                        break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (2, 2, 1, 13, (0, 1), 1), "M5 witness (window one too wide)")
    caught += 1

    # M6: L_s at an instance one q-step below the side condition.
    hit = None
    for q in range(2, 7):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                for s in range(2, 3 * q + 1):
                    G = least_G(q, rho, s, k) - q  # too small: G < s+q+k
                    if G <= 0:
                        continue
                    for p in words(q):
                        if not locus(p, q, k):
                            continue
                        v = D_def(p, q, rho, k, G, s + q) - D_def(p, q, rho, k, G, s)
                        if v != 0:
                            hit = (q, k, rho, s, G, p, v)
                            break
                    if hit: break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (2, 2, 1, 2, 5, (0, 1), 1), "M6 witness (G one step too small)")
    caught += 1

    # M7: END-JUNCTION read at every p (not only the locus) is false.
    hit = None
    for q in range(2, 7):
        for k in range(1, 3 * q + 1):
            for rho in range(q):
                for s in range(1, 2 * q + 1):
                    for p in words(q):
                        if locus(p, q, k):
                            continue
                        if L2(p, q, rho, k, s) != 0:
                            hit = (q, k, rho, s, p)
                            break
                    if hit: break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (2, 1, 1, 1, (0, 1)), "M7 witness (end junction off locus)")
    caught += 1

    # M8: the reverse inclusion with L_s read at k+1 is false.
    hit = None
    for q in range(2, 7):
        for k in range(1, 2 * q + 1):
            for rho in range(q):
                for p in words(q):
                    if not locus(p, q, k):
                        continue
                    for s in range(1, 3 * q + 1):
                        if L_def(p, q, rho, k + 1, s) != 0:
                            hit = (q, k, rho, s, p)
                            break
                    if hit: break
                if hit: break
            if hit: break
        if hit: break
    expect(hit, (2, 2, 0, 1, (0, 1)), "M8 witness (k+1)")
    caught += 1

    expect(caught, pins["M"], "block M caught mutations")
    MUTATIONS = caught
    return caught


# ------------------------------------------------------------------ main
PINS = {
    "A": 78312,
    "B": 357984,
    "C": 52212,
    "D": 182104,
    "E": 54480,
    "F": 16368,
    "G_instances": 1553,
    "G_primitive": 32910,
    "M": 8,
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true",
                        help="run the semantic mutation tests")
    args = parser.parse_args()
    try:
        blocks = [("A", block_A), ("B", block_B), ("C", block_C),
                  ("D", block_D), ("E", block_E), ("F", block_F),
                  ("G", block_G)]
        if args.mutate:
            blocks.append(("M", block_M))
        for name, fn in blocks:
            fn(PINS)
            print("block %s: OK" % name)
    except Failure as error:
        print("FAIL: %s" % error)
        return 1
    print("OK (%d checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
