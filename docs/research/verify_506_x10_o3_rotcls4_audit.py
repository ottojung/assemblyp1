#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-rotcls4-506.md (#506 milestone 2).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o3_rotcls4.py.  Different representations and
different enumeration strategies: circular words are Python integers with
bit t = letter t, the defect is the *definitional* n_11 difference (not the
C2-DEFECT formula), and quadratic coefficients are extracted by a subset
Mobius inversion over {0,1}^q (the packet uses polarization evaluations
and a recursive edge extraction).

Standard library only; exact integers/Fractions; no randomness; no
floating point in any decision.

Blocks
  A0  primitive cross-checks: n_11 definition vs the C2-DEFECT formula.
  A   Theorem SLIP-ZERO (rho = 0): D = -(T-D0) cut_A, sign, exact kernel.
  B   the leading coefficient (s-rho)/q = T-D0 and the correction C.
  C   the G-difference identity D(G+q)-D(G) = -cut_A and its telescoping.
  D   the exact certificate that D is not negative semidefinite.
  E   kernel facts on the binary cube (two counterexamples, one theorem).
  F   all-p scan beyond m = 64 (q = 11, 12; q = 13 with --extended).
  G   every-u separation regression (all 2^d values of u).
  H   residue counting of the SLIP-ZERO proof, term by term.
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


# ---------------------------------------------------------------- bitmasks
# A circular binary word of length n is an int x with bit t = letter t.

def rot(x, s, n):
    """Bit t of the result is x[(t+s) mod n]."""
    s %= n
    if s == 0:
        return x
    mask = (1 << n) - 1
    return ((x >> s) | (x << (n - s))) & mask


def n11(ones, s, n):
    """Number of j in [0,n) with letters 1 at j and j+s (circular)."""
    return (ones & rot(ones, s, n)).bit_count()


def rep(pm, q, n):
    """The q-periodic word pm extended to length n, as a bitmask."""
    full, rem = divmod(n, q)
    x = pm * (((1 << (q * full)) - 1) // ((1 << q) - 1))
    if rem:
        x |= (pm & ((1 << rem) - 1)) << (q * full)
    return x


def D_direct(q, d, G, k, pm):
    """n_11(S,s) - n_11(T,s) at s = G-d for S = w+v+z, T = w+w, z = rot_k(P)."""
    m = G + d
    w = rep(pm, q, m)
    P = w & ((1 << G) - 1)
    v = w >> G
    z = rot(P, k, G)
    S = w | ((v | (z << d)) << m)
    T = w | (w << m)
    s = G - d
    n = 2 * m
    return n11(S, s, n) - n11(T, s, n)


def D_formula(q, d, G, k, pm):
    """The C2-DEFECT formula, transcribed from its definition (cross-check)."""
    m = G + d
    p = [((pm >> (t % q)) & 1) for t in range(m)]
    w = p[:]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    b = [v[t] - w[t] for t in range(d)] + [z[t] - w[d + t] for t in range(G)]
    s = G - d
    tot = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    tot += sum(b[j] * b[j + s] for j in range(m - s))
    return tot


# ---------------------------------------------------------------- forms

def all_vals(q, f):
    return [f(pm) for pm in range(1 << q)]


def mobius_coeffs(vals, q):
    """Multilinear coefficients: c_S = sum_{A subset S} (-1)^{|S|-|A|} F(1_A)."""
    c = vals[:]
    for i in range(q):
        bit = 1 << i
        for mask in range(1 << q):
            if mask & bit:
                c[mask] -= c[mask ^ bit]
    return c


def matrix_of_form(coeffs, q):
    if coeffs[0] != 0:
        return None
    M = [[Fraction(0)] * q for _ in range(q)]
    for mask, c in enumerate(coeffs):
        if c == 0:
            continue
        idx = [i for i in range(q) if mask >> i & 1]
        if len(idx) == 1:
            M[idx[0]][idx[0]] = Fraction(c)
        elif len(idx) == 2:
            i, j = idx
            M[i][j] = M[j][i] = Fraction(c, 2)
        else:
            return None
    return M


def form_matrix(q, d, G, k):
    vals = all_vals(q, lambda pm: D_direct(q, d, G, k, pm))
    M = matrix_of_form(mobius_coeffs(vals, q), q)
    return M, vals


def weights_of(M, q):
    """w_ij of D = -sum_{i<j} w_ij (p_i-p_j)^2, or None if not Laplacian-shaped."""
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


def cutA(q, k, pm):
    return sum((((pm >> c) & 1) - ((pm >> ((c + k) % q)) & 1)) ** 2
               for c in range(q))


def minperiod_mask(pm, q):
    for p in range(1, q + 1):
        if q % p:
            continue
        if all(((pm >> t) & 1) == ((pm >> (t % p)) & 1) for t in range(q)):
            return p
    return q


def invariant_masks(q, k):
    return [pm for pm in range(1 << q)
            if all(((pm >> t) & 1) == ((pm >> ((t + k) % q)) & 1) for t in range(q))]


def in_orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def range_forms(q, D0, T_values, rho, kmax):
    """Yield (T, G, m, d, k) for the scanned families."""
    d = q * D0
    for T in T_values:
        G = q * T + rho
        if G <= 5 * d:
            continue
        m = G + d
        for k in range(1, kmax(G)):
            yield T, G, m, d, k


# ---------------------------------------------------------------- blocks

def block_A0():
    n = 0
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = q * (5 * D0 + 1) + rho
                for k in range(G):
                    for pm in range(1 << q):
                        a = D_direct(q, d, G, k, pm)
                        b = D_formula(q, d, G, k, pm)
                        ck(a == b, 'n11 vs C2-DEFECT')
                        n += 1
    return n


def block_A():
    """SLIP-ZERO: q | G, rho = 0."""
    n = 0
    for q in range(2, 9):
        for D0 in (1, 2):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                m = G + d
                for k in range(G):
                    for pm in range(1 << q):
                        val = D_direct(q, d, G, k, pm)
                        ca = cutA(q, k, pm)
                        ck(val == -(T - D0) * ca, 'SLIP-ZERO closed form')
                        ck(val <= 0, 'SLIP-ZERO sign')
                        inv = all(((pm >> c) & 1) == ((pm >> ((c + k) % q)) & 1)
                                  for c in range(q))
                        ck((val == 0) == inv, 'SLIP-ZERO kernel')
                        ck(inv == (gcd(q, k) % minperiod_mask(pm, q) == 0),
                           'kernel = period dividing gcd')
                    n += 1
    return n


def block_B():
    """The leading coefficient and the correction C."""
    n = 0
    # (i) rank of the (p_i-p_j)^2 on {0,1}^q, the uniqueness claim.
    for q in range(2, 9):
        rows = []
        for pm in range(1 << q):
            p = [(pm >> t) & 1 for t in range(q)]
            rows.append([(p[i] - p[j]) ** 2 for i in range(q) for j in range(i + 1, q)])
        rank = 0
        mat = [list(map(Fraction, row)) for row in rows]
        ncol = len(mat[0])
        r = 0
        for c in range(ncol):
            piv = next((i for i in range(r, len(mat)) if mat[i][c] != 0), None)
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            pv = mat[r][c]
            mat[r] = [x / pv for x in mat[r]]
            for i in range(len(mat)):
                if i != r and mat[i][c] != 0:
                    f = mat[i][c]
                    mat[i] = [x - f * y for x, y in zip(mat[i], mat[r])]
            r += 1
        ck(r == q * (q - 1) // 2, 'pair functions independent')
    # (ii) T-independence of C = w - (T-D0) A_k, and slope of w in T
    for q in range(2, 8):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for k in range(1, 3 * q):
                    a = cycle_lap(q, k)
                    cs = []
                    ws = []
                    Ts = []
                    for T in (5 * D0, 5 * D0 + 1, 5 * D0 + 2, 5 * D0 + 3):
                        G = q * T + rho
                        if G <= 5 * d:
                            continue
                        M, vals = form_matrix(q, d, G, k)
                        ck(M is not None, 'Laplacian shape')
                        w = weights_of(M, q)
                        ck(w is not None, 'weights')
                        ws.append(w)
                        Ts.append(T)
                        cs.append({e: w[e] - Fraction(T - D0) * a.get(e, 0)
                                   for e in set(w) | set(a)})
                    ck(len(cs) == (3 if rho == 0 else 4), 'T count')
                    ck(all(c == cs[0] for c in cs), 'C independent of T')
                    for t in range(len(cs) - 1):
                        ck(all(ws[t + 1][e] - ws[t][e] == a.get(e, 0)
                               for e in set(ws[t]) | set(ws[t + 1]) | set(a)),
                           'T-slope of w is A_k')
                    n += 1
    # (iii) D0-independence of C for k < q
    for q in range(2, 8):
        for rho in range(q):
            for k in range(1, q):
                cs = []
                for D0 in (1, 2, 3):
                    T = 5 * D0 + 5
                    d = q * D0
                    G = q * T + rho
                    M, vals = form_matrix(q, d, G, k)
                    w = weights_of(M, q)
                    a = cycle_lap(q, k)
                    cs.append({e: w[e] - Fraction(T - D0) * a.get(e, 0)
                               for e in set(w) | set(a)})
                ck(all(c == cs[0] for c in cs), 'C independent of D0 for k < q')
                n += 1
    # (iv) the T-split w - T A_k is *not* D0-independent: a witness at k = 2q
    seen = False
    for q in range(3, 7):
        for rho in range(q):
            k = 2 * q
            xs = []
            for D0 in (1, 2):
                T = 5 * D0 + 5
                d = q * D0
                G = q * T + rho
                M, vals = form_matrix(q, d, G, k)
                w = weights_of(M, q)
                a = cycle_lap(q, k)
                xs.append({e: w[e] - Fraction(T) * a.get(e, 0) for e in set(w) | set(a)})
            if xs[0] != xs[1]:
                seen = True
                n += 1
    ck(seen, 'the T-split genuinely differs from the (T-D0) split')
    return n


def block_C():
    """G-difference identity and its telescoping."""
    n = 0
    for q in range(2, 8):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    if T == 5 * D0 and rho == 0:
                        continue
                    G = q * T + rho
                    m = G + d
                    for k in range(1, min(G, 3 * q)):
                        cv = [cutA(q, k, pm) for pm in range(1 << q)]
                        v0 = all_vals(q, lambda pm: D_direct(q, d, G, k, pm))
                        v1 = all_vals(q, lambda pm: D_direct(q, d, G + q, k, pm))
                        ck(all(v1[i] - v0[i] == -cv[i] for i in range(1 << q)),
                           'G-difference identity')
                        n += 1
    # telescoping to the base family at further T
    for q in (3, 4):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for k in (1, q, 2 * q - 1):
                    if k >= 3 * q:
                        continue
                    G0 = 5 * d + (rho if rho else q)
                    T0 = G0 // q
                    base = all_vals(q, lambda pm: D_direct(q, d, G0, k, pm))
                    for T in (T0 + 1, T0 + 2, T0 + 3):
                        G = q * T + rho
                        cur = all_vals(q, lambda pm: D_direct(q, d, G, k, pm))
                        ck(all(cur[i] == base[i] - (T - T0) * cutA(q, k, i)
                               for i in range(1 << q)), 'base-family telescoping')
                        n += 1
    return n


def block_D():
    """The exact certificate of Sec. 3."""
    m, d, q, k = 25, 4, 4, 2
    G = m - d
    M, vals = form_matrix(q, d, G, k)
    ck(M is not None, 'form is quadratic')
    w = weights_of(M, q)
    pinned = {(0, 1): 0, (0, 2): Fraction(17, 2), (0, 3): Fraction(1, 2),
              (1, 2): Fraction(-1, 2), (1, 3): Fraction(15, 2), (2, 3): 0}
    ck(w == pinned, 'pinned weights')
    v = [Fraction(119), Fraction(-9), Fraction(126), Fraction(0)]
    quad = sum(v[i] * M[i][j] * v[j] for i in range(q) for j in range(q))
    ck(quad == 1008, 'v^T M v = 1008')
    ck(max(vals) == 0, 'binary maximum is 0')
    ck([pm for pm in range(1 << q) if vals[pm] == 0] == [0, 5, 10, 15],
       'zero set')
    ck(all(minperiod_mask(pm, q) < q for pm in (0, 5, 10, 15)), 'zeros have period < q')
    ck(any(x not in (0, 1) for x in v), 'v is not binary')
    return 1


def block_E():
    """Kernel facts of Sec. 4."""
    n = 0
    M, vals = form_matrix(6, 6, 31, 2)          # m = 37, q = 6, k = 2
    ck([pm for pm in range(64) if vals[pm] == 0] == [0, 21, 42, 63], 'kernel q=6')
    ck(vals[36] == -16, 'mask 36 has D = -16')
    ck(minperiod_mask(36, 6) == 3, 'mask 36 has period 3')
    ck(minperiod_mask(9, 6) == 3, 'mask 9 has period 3')
    n += 1
    M, vals = form_matrix(4, 4, 21, 19)         # m = 25, q = 4, k = 19
    ck([pm for pm in range(16) if vals[pm] == 0] == [0, 5, 10, 15], 'kernel q=4')
    ck(gcd(4, 19) == 1, 'gcd')
    ck(invariant_masks(4, 19) == [0, 15], 'shift-k invariants')
    n += 1
    M, vals = form_matrix(4, 4, 28, 2)          # rho = 0 theorem instance
    ck([pm for pm in range(16) if vals[pm] == 0] == invariant_masks(4, 2), 'K0')
    n += 1
    return n


def block_F(qmax):
    """All-p scan beyond m = 64."""
    n = 0
    for q in range(11, qmax + 1):
        for rho in range(q):
            G = 5 * q + rho if rho else 6 * q
            d = q
            m = G + d
            s = G - d
            nn = 2 * m
            for k in range(1, 2 * q + 1):
                if in_orbit(q, G, k):
                    continue
                best = None
                zeros = []
                for pm in range(1 << q):
                    w = rep(pm, q, m)
                    P = w & ((1 << G) - 1)
                    v = w >> G
                    z = rot(P, k, G)
                    S = w | ((v | (z << d)) << m)
                    T = w | (w << m)
                    val = n11(S, s, nn) - n11(T, s, nn)
                    if best is None or val > best:
                        best = val
                    if val == 0:
                        zeros.append(pm)
                ck(best <= 0, 'no positive value')
                for pm in zeros:
                    ck(minperiod_mask(pm, q) < q, 'zero has period < q')
                n += 1
    return n


def block_G():
    """Every-u separation regression."""
    n = 0
    for q in range(2, 6):
        d = q
        for m in range(6 * d + 1, 6 * d + 5):
            G = m - d
            for pm in range(1 << d):
                mp = minperiod_mask(pm, d)
                for k in range(G):
                    if in_orbit(q, G, k):
                        continue
                    val = D_direct(q, d, G, k, pm)
                    ck(val <= 0, 'separation sign')
                    if mp == q:
                        ck(val < 0, 'strict separation at minimal period q')
                    n += 1
    return n


def block_H():
    """The five residue counts of the SLIP-ZERO proof, term by term."""
    n = 0
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                m = G + d
                r = m % d
                for k in range(G):
                    for pm in range(1 << q):
                        p = [((pm >> (t % q)) & 1) for t in range(m)]
                        Delta = [p[(r + j) % q] - p[j % q] for j in range(d)]
                        P = p[:G]
                        z = [P[(t + k) % G] for t in range(G)]
                        e = [z[t] - P[t] for t in range(G)]
                        R1 = sum(Delta[j] * e[(G - 2 * d + j) % q] for j in range(d))
                        R2 = sum(e[t] * (p[t % q] + p[(t + r) % q]) for t in range(d))
                        R3 = sum(e[t] * e[(G - d + t) % q] for t in range(d))
                        R4 = 2 * sum(e[t] * p[(t + d) % q] for t in range(d, G - 2 * d))
                        R5 = sum(e[t] * (p[(t - r) % q] + p[t % q])
                                 for t in range(G - 2 * d, G))
                        S_k = sum(p[c] * p[(c + k) % q] for c in range(q))
                        ab = sum(p[c] for c in range(q))
                        ck(R1 == 0, 'R1')
                        ck(R2 == 2 * (d // q) * (S_k - ab), 'R2')
                        ck(R3 == (d // q) * (2 * ab - 2 * S_k), 'R3')
                        ck(R4 == 2 * ((G - 3 * d) // q) * (S_k - ab), 'R4')
                        ck(R5 == 4 * (d // q) * (S_k - ab), 'R5')
                        ck(R1 + R2 + R3 + R4 + R5 == D_direct(q, d, G, k, pm),
                           'zone identity total')
                    n += 1
    return n


EXPECTED = {}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--extended', action='store_true', help='add q = 13 to Block F')
    args = ap.parse_args()
    t0 = time.time()
    counts = {}
    counts['A0'] = block_A0()
    counts['A'] = block_A()
    counts['B'] = block_B()
    counts['C'] = block_C()
    counts['D'] = block_D()
    counts['E'] = block_E()
    counts['F'] = block_F(13 if args.extended else 12)
    counts['G'] = block_G()
    counts['H'] = block_H()
    ck(counts['A'] == 36 * sum(range(2, 9)), 'Block A form count')
    ck(counts['D'] == 1, 'Block D count')
    ck(counts['E'] == 3, 'Block E count')
    ck(counts['F'] == (730 if args.extended else 442), 'Block F form count')
    print('per-block:', ' '.join(f'{b}={counts[b]}' for b in counts))
    print(f'{CHECKS[0]} checks, OK ({time.time() - t0:.1f} s)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
