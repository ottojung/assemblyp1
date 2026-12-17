#!/usr/bin/env python3
"""Exact checks for x10-o3-rotcls5-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only; exact integers/Fractions; no randomness; no floating
point in any decision.  Every scan over "u" enumerates every binary
q-periodic word p in {0,1}^q (the defect form depends only on q, not on the
particular u of minimal period q), which covers every u.

What is checked (all exact, complete for the stated ranges):

  A  the slip remainder transcription:  D(G+q) - D(G) + cut_A equals the
     displayed remainder formula, every p, all k.
  B  Theorem G-DIFF:  D(G+q) - D(G) = -cut_A  for every p and every
     k <= G-d  (the proved range).
  C  necessity of k <= G-d: exact counterexamples at k > G-d (the pinned
     minimal one m = 19, and a scan per instance), all p.
  D  C = w - (T-D0)A_k is T-independent for k <= G-d, and fails at
     q = 2, D0 = 2, rho = 1, k = 19.  Also the D0-dependence regressions.
  E  the base family T = 5 D0: every p, every k, D <= 0, and for non-orbit
     k every zero has minperiod(p) < q  (d = q D0).
  F  regressions of the pinned facts imported from the c = 2 chain.
  G  SLIP-ZERO regression (rho = 0): D = -(T-D0) cut_A, kernel exact.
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


def minperiod_mask(mask, q):
    for per in range(1, q + 1):
        if q % per:
            continue
        if all(((mask >> t) & 1) == ((mask >> (t % per)) & 1) for t in range(q)):
            return per
    return q


def pmask(mask, q, t):
    return (mask >> (t % q)) & 1


# ------------------------------------------------------------------ defect

def defect_definitional(m, d, u, k):
    """n_11(S,s) - n_11(T,s) at s = G-d, counted on the two length-2m words."""
    G = m - d
    w = [u[t % d] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    s = G - d
    N = 2 * m
    tot = 0
    for t in range(N):
        tot += S[t] * S[(t + s) % N] - T[t] * T[(t + s) % N]
    return tot


def defect_c2(m, d, u, k):
    """Lemma C2-DEFECT at lag s = G-d (the formula used for the big scans)."""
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
    """Symmetric M with D(p) = p^T M p on {0,1}^q (exact, polarization)."""
    def ev(vec):
        return defect_c2(m, d, [vec[t % q] for t in range(d)], k)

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


def edge_weights(M, q):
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


def in_orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def cutA_mask(mask, q, k):
    return sum((pmask(mask, q, c) - pmask(mask, q, c + k)) ** 2 for c in range(q))


def Delta(mask, q, rho, j):
    return pmask(mask, q, j + rho) - pmask(mask, q, j)


def remainder_formula(mask, q, d, G, k):
    """The transcribed remainder Rem = D(G+q) - D(G) + cut_A of the note."""
    rho = G % q
    Rem = 0
    for t in range(d):
        if G - k <= t < G + q - k:
            X = pmask(mask, q, t) + pmask(mask, q, t + rho + k)
            if t >= d - k:
                X -= Delta(mask, q, rho, t + k - d)
            Rem += Delta(mask, q, rho, t + k - rho) * X
    for j in range(max(0, 2 * d + q - k), q):
        Rem -= 2 * Delta(mask, q, rho, j + k - 2 * d) * pmask(mask, q, rho + j)
    for t in range(max(d, G - k), min(G - 2 * d, G + q - k)):
        Rem += 2 * Delta(mask, q, rho, t + k - rho) * pmask(mask, q, t + d)
    return Rem


# ------------------------------------------------------------------ blocks

def block_A(qmax, d0max, tmax):
    """The remainder formula equals the actual defect difference plus cut_A."""
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0, 5 * D0 + tmax + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, G):
                        M0, z0 = form_matrix(G + d, d, q, k)
                        M1, z1 = form_matrix(G + q + d, d, q, k)
                        ck(z0 == 0 and z1 == 0)
                        v0 = allvals(M0, q)
                        v1 = allvals(M1, q)
                        for mask in range(1 << q):
                            cA = cutA_mask(mask, q, k)
                            ck(v1[mask] - v0[mask] + cA == remainder_formula(mask, q, d, G, k),
                               f'A q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}')
                        n += 1
    return n


def block_B(qmax, d0max, tmax):
    """Theorem G-DIFF in the proved range k <= G-d, every p."""
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0, 5 * D0 + tmax + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, G - d + 1):
                        M0, z0 = form_matrix(G + d, d, q, k)
                        M1, z1 = form_matrix(G + q + d, d, q, k)
                        ck(z0 == 0 and z1 == 0)
                        v0 = allvals(M0, q)
                        v1 = allvals(M1, q)
                        for mask in range(1 << q):
                            ck(v1[mask] - v0[mask] == -cutA_mask(mask, q, k),
                               f'B q={q} D0={D0} rho={rho} T={T} k={k} mask={mask}')
                        n += 1
    return n


def block_C(qmax, d0max):
    """Necessity: exact counterexamples at k > G-d."""
    n = 0
    # the pinned minimal counterexample
    m, d, k, p = 19, 3, 14, (0, 1, 0)
    q = 3
    G = m - d
    u = [p[t % q] for t in range(d)]
    D1 = defect_definitional(m, d, u, k)
    D2 = defect_definitional(m + q, d, u, k)
    cA = cutA_mask(sum(v << i for i, v in enumerate(p)), q, k)
    ck(D1 == -8 and D2 == -9 and cA == 2 and D2 - D1 == -1)
    ck((D2 - D1) != -cA)
    n += 1
    # per instance: some k > G-d fails (asserted for q >= 3)
    for q in range(3, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(1, q):
                for T in range(5 * D0, 5 * D0 + 2):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    found = False
                    for k in range(G - d + 1, G):
                        M0, z0 = form_matrix(G + d, d, q, k)
                        M1, z1 = form_matrix(G + q + d, d, q, k)
                        ck(z0 == 0 and z1 == 0)
                        v0 = allvals(M0, q)
                        v1 = allvals(M1, q)
                        if any(v1[mask] - v0[mask] != -cutA_mask(mask, q, k)
                               for mask in range(1 << q)):
                            found = True
                            break
                    ck(found, f'C no counterexample q={q} D0={D0} rho={rho} T={T}')
                    n += 1
    return n


def correction_at(G, d, q, k):
    m = G + d
    M, zero = form_matrix(m, d, q, k)
    ck(zero == 0)
    w = edge_weights(M, q)
    ck(w is not None)
    a = cycle_lap(q, k)
    T = G // q
    D0 = d // q
    return {e: w[e] - Fraction(T - D0) * a.get(e, 0) for e in set(w) | set(a)}


def block_D(qmax, d0max):
    """C is T-independent for k <= G-d; it fails at q=2,D0=2,rho=1,k=19."""
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0, 5 * D0 + 2):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, G - d + 1):
                        c1 = correction_at(G, d, q, k)
                        c2 = correction_at(G + q, d, q, k)
                        ck(c1 == c2, f'D q={q} D0={D0} rho={rho} T={T} k={k}')
                        n += 1
    # the exact failure beyond k <= G-d
    c1 = correction_at(21, 4, 2, 19)
    c2 = correction_at(27, 4, 2, 19)
    ck(c1 == {(0, 1): Fraction(-16)} and c2 == {(0, 1): Fraction(-18)})
    n += 1
    # D0-dependence: holds for k < q (pinned), fails at k >= q (R-O3R4-1)
    c_d1 = correction_at(31, 3, 3, 5)      # q=3, D0=1, rho=1, T=10
    c_d2 = correction_at(46, 6, 3, 5)      # q=3, D0=2, rho=1, T=15
    ck(c_d1 != c_d2)
    n += 1
    c_a = correction_at(21, 2, 2, 1)       # q=2, D0=1, rho=1, T=10, k=1 < q
    c_b = correction_at(31, 4, 2, 1)       # q=2, D0=2, rho=1, T=15, k=1 < q
    ck(c_a == c_b)
    n += 1
    return n


def block_E(qmax, d0max):
    """Base family T = 5 D0: D <= 0 on the cube, kernel containment off-orbit."""
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(1, q):
                G = q * 5 * D0 + rho
                m = G + d
                for k in range(1, G):
                    M, zero = form_matrix(m, d, q, k)
                    ck(zero == 0)
                    vals = allvals(M, q)
                    orb = in_orbit(q, G, k)
                    for mask in range(1 << q):
                        ck(vals[mask] <= 0, f'E sign q={q} D0={D0} rho={rho} k={k} mask={mask}')
                        if vals[mask] == 0 and not orb:
                            ck(minperiod_mask(mask, q) < q,
                               f'E kernel q={q} D0={D0} rho={rho} k={k} mask={mask}')
                    n += 1
    return n


def block_F():
    n = 0
    # m = 25, d = 4, q = 4, k = 2: exact weights and the 1008 certificate
    M, zero = form_matrix(25, 4, 4, 2)
    ck(zero == 0)
    w = edge_weights(M, 4)
    ck(w == {(0, 1): 0, (0, 2): Fraction(17, 2), (0, 3): Fraction(1, 2),
             (1, 2): Fraction(-1, 2), (1, 3): Fraction(15, 2), (2, 3): 0})
    v = [Fraction(119), Fraction(-9), Fraction(126), Fraction(0)]
    ck(sum(v[i] * M[i][j] * v[j] for i in range(4) for j in range(4)) == 1008)
    vals = allvals(M, 4)
    ck(max(vals) == 0 and [mask for mask in range(16) if vals[mask] == 0] == [0, 5, 10, 15])
    n += 1
    # kernel is not all period-<q words: q=6, m=37, d=6, k=2
    M, zero = form_matrix(37, 6, 6, 2)
    vals = allvals(M, 6)
    ck(zero == 0)
    ck([mask for mask in range(64) if vals[mask] == 0] == [0, 21, 42, 63])
    ck(vals[36] == -16 and minperiod_mask(36, 6) == 3)
    n += 1
    # kernel is not the shift-k invariants: q=4, m=25, d=4, k=19
    M, zero = form_matrix(25, 4, 4, 19)
    vals = allvals(M, 4)
    ck(zero == 0)
    ck([mask for mask in range(16) if vals[mask] == 0] == [0, 5, 10, 15])
    ck(gcd(4, 19) == 1)
    n += 1
    # definitional defect agrees with C2-DEFECT on small instances
    for (m, d, u, k) in [(19, 3, [0, 1, 0], 14), (19, 3, [0, 1, 0], 2),
                        (13, 4, [1, 0, 1, 0], 5), (17, 5, [0, 1, 1, 0, 1], 7)]:
        ck(defect_definitional(m, d, u, k) == defect_c2(m, d, u, k))
    n += 1
    return n


def block_G(qmax, d0max):
    """SLIP-ZERO regression: rho = 0 gives D = -(T-D0) cut_A with exact kernel."""
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                m = G + d
                for k in range(G):
                    M, zero = form_matrix(m, d, q, k)
                    ck(zero == 0)
                    w = edge_weights(M, q)
                    a = cycle_lap(q, k)
                    ck(w == {e: (T - D0) * a.get(e, 0) for e in set(w) | set(a)})
                    vals = allvals(M, q)
                    g = gcd(q, k)
                    for mask in range(1 << q):
                        inv = all(pmask(mask, q, t) == pmask(mask, q, t + g) for t in range(q))
                        ck((vals[mask] == 0) == inv)
                    n += 1
    return n


EXPECTED = {}
EXPECTED_EXTENDED = {}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--extended', action='store_true',
                    help='larger bounds (E to q = 12)')
    args = ap.parse_args()
    t0 = time.time()
    counts = {}
    counts['A'] = block_A(4, 2, 1)
    counts['B'] = block_B(5, 2, 2)
    counts['C'] = block_C(4, 2)
    counts['D'] = block_D(5, 2)
    counts['E'] = block_E(12 if args.extended else 10, 2)
    counts['F'] = block_F()
    counts['G'] = block_G(6, 2)
    print('per-block:', ' '.join(f'{n}={counts[n]}' for n in 'ABCDEFG'))
    print(f'{CHECKS[0]} checks, OK ({time.time()-t0:.1f} s)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
