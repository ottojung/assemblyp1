#!/usr/bin/env python3
"""Exact checks for x10-o3-rotcls4-506.md (#506 milestone 2, eps = 1/20).

Standard library only; exact integers/Fractions; no randomness; no floating
point in any decision.  Every scan over the period pattern enumerates every
binary q-periodic word p in {0,1}^q (hence every u of minimal period q, since
the defect form depends only on q).

Blocks
  A  Theorem SLIP-ZERO (rho = 0): w = (T-D0) A_k, D <= 0, kernel = shift-invariant.
  B  the G-difference identity  D(G+q) - D(G) = -cut_A.
  C  the correction C = w - (T-D0) A_k is independent of T and D0.
  D  the exact certificate that D is not negative semidefinite.
  E  kernel facts (two counterexamples, one theorem instance).
  F  extended all-p scan beyond m = 64 (q = 11, 12; q = 13 with --extended).
  G  every-u separation regression (all 2^d values of u).
"""

import argparse
import sys
import time
from fractions import Fraction
from math import gcd

CHECKS = [0]


def ck(cond, msg=''):
    if not cond:
        raise AssertionError('check failed: ' + msg)
    CHECKS[0] += 1


def minperiod(u):
    d = len(u)
    for q in range(1, d + 1):
        if d % q == 0 and all(u[t] == u[t % q] for t in range(d)):
            return q
    return d


def minperiod_mask(mask, q):
    for p in range(1, q + 1):
        if q % p:
            continue
        if all(((mask >> t) & 1) == ((mask >> (t % p)) & 1) for t in range(q)):
            return p
    return q


def defect_D(m, d, u, k):
    """C2-DEFECT at lag s = G-d, for u the length-d period pattern."""
    G = m - d
    w = [u[t % d] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    b = [v[t] - w[t] for t in range(d)] + [z[t] - w[d + t] for t in range(G)]
    s = G - d
    tot = 0
    for j in range(m):
        tot += b[j] * (w[(j - s) % m] + w[(j + s) % m])
    for j in range(m - s):
        tot += b[j] * b[j + s]
    return tot


def form_matrix(m, d, q, k):
    """Symmetric M with D(p) = p^T M p on {0,1}^q (multilinear form).

    Uses q(q+1)/2 evaluations by polarization instead of 2^q.
    """
    def ev(vec):
        return defect_D(m, d, [vec[t % q] for t in range(d)], k)

    zero = ev([0] * q)
    diag = []
    for i in range(q):
        e = [0] * q
        e[i] = 1
        diag.append(ev(e))
    M = [[Fraction(0)] * q for _ in range(q)]
    for i in range(q):
        M[i][i] = Fraction(diag[i])
    for i in range(q):
        for j in range(i + 1, q):
            e = [0] * q
            e[i] = 1
            e[j] = 1
            M[i][j] = M[j][i] = Fraction(ev(e) - diag[i] - diag[j] + zero, 2)
    return M, zero


def edge_weights(M, q):
    """w_ij with D = -sum_{i<j} w_ij (p_i-p_j)^2, or None if not Laplacian-shaped."""
    w = {(i, j): M[i][j] for i in range(q) for j in range(i + 1, q)}
    for i in range(q):
        if M[i][i] != -sum(w[(min(i, j), max(i, j))] for j in range(q) if j != i):
            return None
    return w


def cycle_lap(q, k):
    a = {}
    for i in range(q):
        j = (i + k) % q
        if i == j:
            continue
        key = (min(i, j), max(i, j))
        a[key] = a.get(key, 0) + 1
    return a


def cutvals(q, k):
    out = []
    for mask in range(1 << q):
        p = [(mask >> c) & 1 for c in range(q)]
        out.append(sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q)))
    return out


def allvals(M, q):
    val = [Fraction(0)] * (1 << q)
    for mask in range(1, 1 << q):
        low = mask & -mask
        r = low.bit_length() - 1
        rest = mask ^ low
        s = M[r][r]
        rr = rest
        while rr:
            lo = rr & -rr
            i = lo.bit_length() - 1
            rr ^= lo
            s += 2 * M[r][i]
        val[mask] = val[rest] + s
    return val


def invariant_masks(q, k):
    g = gcd(q, k)
    return [mask for mask in range(1 << q)
            if all(((mask >> t) & 1) == ((mask >> ((t + g) % q)) & 1) for t in range(q))]


def in_orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


# ---------------------------------------------------------------- blocks

def block_A():
    n = 0
    for q in range(2, 8):
        for D0 in (1, 2):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                m = G + d
                a_all = None
                for k in range(G):
                    M, zero = form_matrix(m, d, q, k)
                    ck(zero == 0)
                    w = edge_weights(M, q)
                    ck(w is not None)
                    a = cycle_lap(q, k)
                    ck(all(w[e] == (T - D0) * a.get(e, 0) for e in set(w) | set(a)))
                    vals = allvals(M, q)
                    inv = set(invariant_masks(q, k))
                    for mask, val in enumerate(vals):
                        ck(val <= 0)
                        ck((val == 0) == (mask in inv))
                    n += 1
    return n


def block_B():
    n = 0
    for q in range(2, 7):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    if T == 5 * D0 and rho == 0:
                        continue          # base at rho = 0 is the boundary m = 6d
                    G = q * T + rho
                    m = G + d
                    for k in range(1, min(G, 3 * q)):
                        cv = cutvals(q, k)
                        M0, z0 = form_matrix(m, d, q, k)
                        M1, z1 = form_matrix(m + q, d, q, k)
                        ck(z0 == 0 and z1 == 0)
                        v0 = allvals(M0, q)
                        v1 = allvals(M1, q)
                        ck(all(v0[mask] - v1[mask] == cv[mask] for mask in range(1 << q)))
                        n += 1
    return n


def correction(m, d, q, k):
    M, zero = form_matrix(m, d, q, k)
    ck(zero == 0)
    w = edge_weights(M, q)
    ck(w is not None)
    a = cycle_lap(q, k)
    T = (m - d) // q
    D0 = d // q
    return {e: w[e] - Fraction(T - D0) * a.get(e, 0) for e in set(w) | set(a)}


def block_C():
    n = 0
    # C1: independence of T at fixed D0 and k (all k regimes)
    for q in range(3, 7):
        for rho in range(q):
            for D0 in (1, 2):
                for k in range(1, 3 * q):
                    cs = []
                    for T in (5 * D0, 5 * D0 + 1, 5 * D0 + 2, 5 * D0 + 3):
                        d = q * D0
                        G = q * T + rho
                        if G <= 5 * d:
                            continue
                        cs.append(correction(G + d, d, q, k))
                    ck(len(cs) == (3 if rho == 0 else 4))
                    ck(all(c == cs[0] for c in cs))
                    n += 1
    # C2: independence of D0 for k < q (so k < d for every D0)
    for q in range(3, 7):
        for rho in range(q):
            for k in range(1, q):
                cs = []
                for D0 in (1, 2, 3):
                    T = 5 * D0 + 5
                    d = q * D0
                    G = q * T + rho
                    cs.append(correction(G + d, d, q, k))
                ck(all(c == cs[0] for c in cs))
                n += 1
    return n


def block_D():
    m, d, q, k = 25, 4, 4, 2
    M, zero = form_matrix(m, d, q, k)
    ck(zero == 0)
    w = edge_weights(M, q)
    ck(w is not None)
    pinned = {(0, 1): 0, (0, 2): Fraction(17, 2), (0, 3): Fraction(1, 2),
              (1, 2): Fraction(-1, 2), (1, 3): Fraction(15, 2), (2, 3): 0}
    ck(w == pinned)
    v = [Fraction(119), Fraction(-9), Fraction(126), Fraction(0)]
    val = sum(v[i] * M[i][j] * v[j] for i in range(q) for j in range(q))
    ck(val == 1008)
    vals = allvals(M, q)
    ck(max(vals) == 0)
    ck([mask for mask in range(1 << q) if vals[mask] == 0] == [0, 5, 10, 15])
    return 1


def block_E():
    n = 0
    # kernel is not all words of period < q
    M, zero = form_matrix(37, 6, 6, 2)
    vals = allvals(M, 6)
    ck(zero == 0)
    ck([mask for mask in range(64) if vals[mask] == 0] == [0, 21, 42, 63])
    ck(vals[36] == -16)                       # p = 100100, minperiod 3
    ck(minperiod_mask(36, 6) == 3)
    n += 1
    # kernel is not the shift-k invariant words
    M, zero = form_matrix(25, 4, 4, 19)
    vals = allvals(M, 4)
    ck(zero == 0)
    ck([mask for mask in range(16) if vals[mask] == 0] == [0, 5, 10, 15])
    ck(gcd(4, 19) == 1)
    ck(invariant_masks(4, 19) == [0, 15])
    n += 1
    # rho = 0 theorem instance: q = 4, d = 4, G = 28, k = 2
    M, zero = form_matrix(32, 4, 4, 2)
    vals = allvals(M, 4)
    ck(zero == 0)
    ck([mask for mask in range(16) if vals[mask] == 0] == invariant_masks(4, 2))
    n += 1
    return n


def block_F(qmax):
    n = 0
    for q in range(11, qmax + 1):
        for rho in range(q):
            G = 5 * q + rho if rho else 6 * q   # keep m > 6d
            m = G + q
            for k in range(1, 2 * q + 1):
                if in_orbit(q, G, k):
                    continue
                M, zero = form_matrix(m, q, q, k)
                ck(zero == 0)
                vals = allvals(M, q)
                ck(max(vals) <= 0)
                for mask, val in enumerate(vals):
                    if val == 0:
                        ck(minperiod_mask(mask, q) < q)
                n += 1
    return n


def block_G():
    n = 0
    for q in range(2, 6):
        d = q
        for m in range(6 * d + 1, 6 * d + 5):
            G = m - d
            for u in product_binary(d):
                mp = minperiod(u)
                for k in range(G):
                    if in_orbit(q, G, k):
                        continue
                    val = defect_D(m, d, u, k)
                    ck(val <= 0)
                    if mp == q:
                        ck(val < 0)
                    n += 1
    return n


def product_binary(d):
    for mask in range(1 << d):
        yield [(mask >> t) & 1 for t in range(d)]


EXPECTED = {
    'A': 972, 'B': 890, 'C': 548, 'D': 1, 'E': 3, 'F': 442, 'G': 3212,
}
EXPECTED_EXTENDED_F = 730


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--extended', action='store_true', help='add q = 13 to Block F')
    ap.add_argument('--print-counts', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    counts = {}
    counts['A'] = block_A()
    counts['B'] = block_B()
    counts['C'] = block_C()
    counts['D'] = block_D()
    counts['E'] = block_E()
    counts['F'] = block_F(13 if args.extended else 12)
    counts['G'] = block_G()
    if args.print_counts:
        print('counts:', counts)
    for name in 'ABCDEFG':
        exp = EXPECTED[name]
        if args.extended and name == 'F':
            exp = EXPECTED_EXTENDED_F
        if exp is not None:
            ck(counts[name] == exp, f'Block {name} count {counts[name]} != {exp}')
    print('per-block:', ' '.join(f'{n}={counts[n]}' for n in 'ABCDEFG'))
    print(f'{CHECKS[0]} checks, OK ({time.time()-t0:.1f} s)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
