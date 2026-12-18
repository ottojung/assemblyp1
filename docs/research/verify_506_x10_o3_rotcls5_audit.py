#!/usr/bin/env python3
"""Independent exact checks for x10-o3-rotcls5-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for the audit; no code is shared with the packet verifier
verify_506_x10_o3_rotcls5.py.  Different representation throughout: a circular
word of length n is a Python int with bit t = letter t, the defect is the
*definitional* count n_11(S,s) - n_11(T,s) of the two length-2m circular words
via bit rotations and popcount, and the quadratic coefficients on {0,1}^q are
obtained by a subset Mobius inversion (the packet uses lists, a C2-DEFECT
formula and polarization evaluations).

Standard library only; exact integers (Fraction only for the weights);
no randomness; no floating point in any decision.

Blocks (all exact):

  1  the bit machinery against a letter-by-letter circular count;
  2  the zone identity R1+..+R5 = D of the rotcls3 note (imported basis);
  3  the slip transcription: the displayed remainder formula, with the
     note's X_t slip index and with the corrected one;
  4  Theorem G-DIFF-POS: D(G+q) - D(G) = -cut_A for every k <= G-d;
  5  the exactness of the range: the pinned m = 19 counterexample, the
     complete scan m < 19, per-instance failures, the first q = 2 failure;
  6  Corollary C-IND (T-independence for k <= G-d), its failure, D0 tests;
  7  Corollary RED (telescoping) and the kernel step
     cut_A = 0 <=> minperiod | gcd(q,k);
  8  the base family T = 5 D0: D <= 0, off-orbit zeros only at
     minperiod(p) < q   (q <= 10 default, q <= 12 with --extended);
  9  the rho = 0 regression D = -(T-D0) cut_A.
"""

import argparse
import sys
import time
from fractions import Fraction
from math import gcd

N = [0]


def ok(cond, what=''):
    if not cond:
        raise SystemExit('check failed: ' + what)
    N[0] += 1


# ---------------------------------------------------------------- bit words

def mask_of(bits):
    return sum(1 << t for t, bit in enumerate(bits) if bit)


def low(n):
    return (1 << n) - 1


def rotr(x, s, n):
    """Rotate the n-bit circular word x right by s: bit t <- bit t+s."""
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & low(n)


def repeat_pattern(pattern, q, n):
    """The n-letter word whose letter t is bit (t mod q) of pattern."""
    w = pattern
    length = q
    while length < n:
        w |= w << length
        length *= 2
    return w & low(n)


def n11(word, s, n):
    return bin(word & rotr(word, s, n)).count('1')


def form_words(m, d, q, pattern, k):
    """(S, T, s) of the c = 2 normal form as 2m-bit circular words."""
    G = m - d
    w = repeat_pattern(pattern, q, m)
    P = w & low(G)
    v = w >> G
    z = rotr(P, k, G)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    return S, T, G - d


def defect_bit(m, d, q, pattern, k):
    """The definitional defect n_11(S,s) - n_11(T,s) at s = G-d."""
    S, T, s = form_words(m, d, q, pattern, k)
    return n11(S, s, 2 * m) - n11(T, s, 2 * m)


def defect_slow(m, d, q, pattern, k):
    """Letter-by-letter reference count (independent of the bit rotation)."""
    G = m - d
    w = [((pattern >> (t % q)) & 1) for t in range(m)]
    P = w[:G]
    v = w[G:]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    s = G - d
    L2 = 2 * m
    return sum(S[t] * S[(t + s) % L2] - T[t] * T[(t + s) % L2] for t in range(L2))


# ------------------------------------------------------- quadratic structure

def coeffs(m, d, q, k):
    """(linear, pair) coefficients of D on {0,1}^q by subset Mobius inversion.

    D(x) = sum_i lin[i] x_i + sum_{i<j} pair[(i,j)] x_i x_j.  For a Laplacian
    form D = -sum w_ij (x_i-x_j)^2 one has pair[(i,j)] = 2 w_ij.
    """
    zero = defect_bit(m, d, q, 0, k)

    def f(sub):
        return defect_bit(m, d, q, sum(1 << i for i in sub), k)

    lin = [f({i}) - zero for i in range(q)]
    pair = {}
    for i in range(q):
        for j in range(i + 1, q):
            pair[(i, j)] = f({i, j}) - f({i}) - f({j}) + zero
    return lin, pair


def weights(m, d, q, k):
    """The Laplacian edge weights w, or None if D is not of Laplacian shape."""
    lin, pair = coeffs(m, d, q, k)
    w = {key: Fraction(pair[key], 2) for key in pair}
    for i in range(q):
        if lin[i] != -sum(w[(min(i, j), max(i, j))] for j in range(q) if j != i):
            return None
    return w


def cube(lin, pair, q):
    """All 2^q values of the extracted form."""
    val = [0] * (1 << q)
    for mask in range(1, 1 << q):
        b = mask & -mask
        i = b.bit_length() - 1
        rest = mask ^ b
        add = lin[i]
        rr = rest
        while rr:
            c = rr & -rr
            j = c.bit_length() - 1
            rr ^= c
            add += pair[(min(i, j), max(i, j))]
        val[mask] = val[rest] + add
    return val


def cube_of(m, d, q, k):
    lin, pair = coeffs(m, d, q, k)
    return cube(lin, pair, q)


def minperiod(pattern, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(((pattern >> t) & 1) == ((pattern >> (t % per)) & 1)
                               for t in range(q)):
            return per
    return q


def cut_a(pattern, q, k):
    return sum(((pattern >> c) & 1) ^ ((pattern >> ((c + k) % q)) & 1) for c in range(q))


# ------------------------------------------------------------------- blocks

def block1():
    n = 0
    for (m, d, q, pattern, k) in [(19, 3, 3, 2, 14), (22, 3, 3, 2, 14),
                                 (25, 4, 4, 9, 2), (37, 6, 6, 36, 2),
                                 (25, 4, 4, 9, 19), (31, 2, 2, 1, 1)]:
        ok(defect_bit(m, d, q, pattern, k) == defect_slow(m, d, q, pattern, k),
           f'bit machinery {m} {d} {q} {pattern} {k}')
        n += 1
    return n


def pm(pattern, q, t):
    return (pattern >> (t % q)) & 1


def zone_sums(m, d, q, pattern, k):
    """The five zone sums of the rotcls3 note, literally from the instance."""
    G = m - d
    r = m % d
    w = [pm(pattern, q, t) for t in range(m)]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    e = [z[t] - P[t] for t in range(G)]
    Delta = [w[(r + j) % m] - w[j] for j in range(m)]
    R1 = sum(Delta[j] * e[G - 2 * d + j] for j in range(d))
    R2 = sum(e[t] * (w[t] + w[t + r]) for t in range(d))
    R3 = sum(e[t] * e[G - d + t] for t in range(d))
    R4 = 2 * sum(e[t] * w[t + d] for t in range(d, G - 2 * d))
    R5 = sum(e[t] * (w[t - r] + w[t]) for t in range(G - 2 * d, G))
    return R1 + R2 + R3 + R4 + R5


def block2(qmax, d0max):
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    m = G + d
                    for k in range(1, G):
                        for pattern in range(1 << q):
                            ok(zone_sums(m, d, q, pattern, k) == defect_bit(m, d, q, pattern, k),
                               f'zone q={q} D0={D0} rho={rho} T={T} k={k} p={pattern}')
                            n += 1
    return n


def delta(pattern, q, rho, j):
    return pm(pattern, q, j + rho) - pm(pattern, q, j)


def rem_formula(pattern, q, d, G, k, xindex):
    """The note's remainder formula; xindex selects the X_t slip index."""
    rho = G % q
    total = 0
    for t in range(d):
        if G - k <= t < G + q - k:
            X = pm(pattern, q, t) + pm(pattern, q, t + rho + k)
            if t >= d - k:
                if xindex == 'note':
                    X -= delta(pattern, q, rho, t + k - rho)
                else:
                    X -= delta(pattern, q, rho, t + k - d)
            total += delta(pattern, q, rho, t + k - rho) * X
    for t in range(max(d, G + q - k), G + q - 2 * d):
        total -= 2 * delta(pattern, q, rho, t + k - rho) * pm(pattern, q, t + d)
    for t in range(max(d, G - k), G - 2 * d):
        total += 2 * delta(pattern, q, rho, t + k - rho) * pm(pattern, q, t + d)
    return total


def block3(qmax, d0max):
    n = 0
    note_wrong = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    m = G + d
                    for k in range(1, G):
                        v0 = cube_of(m, d, q, k)
                        v1 = cube_of(m + q, d, q, k)
                        for pattern in range(1 << q):
                            actual = v1[pattern] - v0[pattern] + cut_a(pattern, q, k)
                            ok(rem_formula(pattern, q, d, G, k, 'fixed') == actual,
                               f'rem q={q} D0={D0} rho={rho} T={T} k={k} p={pattern}')
                            note_wrong += rem_formula(pattern, q, d, G, k, 'note') != actual
                            n += 1
    ok(note_wrong > 0, 'the note-literal X_t is expected to fail somewhere')
    print(f'  block 3: note-literal X_t disagrees on {note_wrong} of {n} instances')
    return n


def block4(qmax, d0max, tmax):
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in range(5 * D0, 5 * D0 + tmax + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    m = G + d
                    for k in range(1, G - d + 1):
                        v0 = cube_of(m, d, q, k)
                        v1 = cube_of(m + q, d, q, k)
                        for pattern in range(1 << q):
                            ok(v1[pattern] - v0[pattern] == -cut_a(pattern, q, k),
                               f'Gdiff q={q} D0={D0} rho={rho} T={T} k={k} p={pattern}')
                            n += 1
    return n


def block5(qmax, d0max):
    n = 0
    # the pinned counterexample, definitionally, and the m label of the note
    m, d, q, k = 19, 3, 3, 14
    p = mask_of([0, 1, 0])
    D1 = defect_bit(m, d, q, p, k)
    D2 = defect_bit(m + q, d, q, p, k)
    ok(D1 == -8 and D2 == -9 and cut_a(p, q, k) == 2 and D2 - D1 != -cut_a(p, q, k))
    ok(defect_bit(25, d, q, p, k) == -11)
    n += 1
    # complete scan m < 19: every (q, D0, rho, T, k, p) with a legal instance
    forms = 0
    for d in range(1, 19):
        for q in range(2, d + 1):
            if d % q:
                continue
            for rho in range(q):
                for T in range(0, 19):
                    G = q * T + rho
                    mm = G + d
                    if not (mm < 19 and mm > 6 * d and G > 5 * d):
                        continue
                    for k in range(1, G):
                        v0 = cube_of(mm, d, q, k)
                        v1 = cube_of(mm + q, d, q, k)
                        for pattern in range(1 << q):
                            ok(v1[pattern] - v0[pattern] == -cut_a(pattern, q, k),
                               f'minimality m={mm} q={q} rho={rho} T={T} k={k} p={pattern}')
                        forms += 1
    n += forms
    # per instance: some k > G-d fails
    for q in range(3, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(1, q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    seen = False
                    for k in range(G - d + 1, G):
                        v0 = cube_of(G + d, d, q, k)
                        v1 = cube_of(G + q + d, d, q, k)
                        if any(v1[p] - v0[p] != -cut_a(p, q, k) for p in range(1 << q)):
                            seen = True
                            break
                    ok(seen, f'per-instance q={q} D0={D0} rho={rho} T={T}')
                    n += 1
    # the first q = 2 failure, which the note does not assert
    first = None
    for D0 in range(1, 4):
        d = 2 * D0
        for rho in range(2):
            for T in range(5 * D0, 5 * D0 + 4):
                G = 2 * T + rho
                if G <= 5 * d:
                    continue
                m = G + d
                for k in range(G - d + 1, G):
                    v0 = cube_of(m, d, 2, k)
                    v1 = cube_of(m + 2, d, 2, k)
                    for pattern in range(4):
                        if v1[pattern] - v0[pattern] != -cut_a(pattern, 2, k) and first is None:
                            first = (m, D0, rho, T, k, pattern)
    ok(first is not None and first[0] == 25, f'first q=2 failure {first}')
    n += 1
    return n


def correction_weights(G, d, q, k):
    w = weights(G + d, d, q, k)
    ok(w is not None, f'Laplacian shape G={G} d={d} q={q} k={k}')
    a = {}
    for i in range(q):
        j = (i + k) % q
        if i != j:
            key = (min(i, j), max(i, j))
            a[key] = a.get(key, 0) + 1
    T = G // q
    D0 = d // q
    return {e: w[e] - (T - D0) * a.get(e, 0) for e in set(w) | set(a)}


def block6(qmax, d0max):
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (5 * D0, 5 * D0 + 1):
                    G = q * T + rho
                    if G <= 5 * d:
                        continue
                    for k in range(1, G - d + 1):
                        v0 = cube_of(G + d, d, q, k)
                        v1 = cube_of(G + q + d, d, q, k)
                        for pattern in range(1 << q):
                            ok(v0[pattern] + (T - D0) * cut_a(pattern, q, k)
                               == v1[pattern] + (T + 1 - D0) * cut_a(pattern, q, k),
                               f'CIND q={q} D0={D0} rho={rho} T={T} k={k} p={pattern}')
                            n += 1
    # the failure beyond the range, in both conventions
    ok(correction_weights(21, 4, 2, 19) == {(0, 1): Fraction(-16)})
    ok(correction_weights(27, 4, 2, 19) == {(0, 1): Fraction(-18)})
    v21 = cube_of(25, 4, 2, 19)
    v27 = cube_of(31, 4, 2, 19)
    ok(v21[1] + (10 - 2) * cut_a(1, 2, 19) == 16)
    ok(v27[1] + (13 - 2) * cut_a(1, 2, 19) == 18)
    n += 1
    # D0 dependence: fails at k >= q, holds at k < q
    ok(correction_weights(31, 3, 3, 5)
       == {(0, 1): Fraction(1, 2), (0, 2): Fraction(1, 2), (1, 2): Fraction(-3, 2)})
    ok(correction_weights(46, 6, 3, 5)
       == {(0, 1): Fraction(-1, 2), (0, 2): Fraction(1, 2), (1, 2): Fraction(-3, 2)})
    ok(correction_weights(21, 2, 2, 1) == correction_weights(31, 4, 2, 1)
       == {(0, 1): Fraction(0)})
    n += 3
    return n


def block7(qmax, d0max):
    n = 0
    # telescoping D_G = D_G0 - (T-5D0) cut_A for k <= 4d+rho
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(1, q):
                G0 = 5 * d + rho
                for k in range(1, G0 - d + 1):
                    v0 = cube_of(G0 + d, d, q, k)
                    for T in (5 * D0 + 1, 5 * D0 + 2):
                        G = q * T + rho
                        v = cube_of(G + d, d, q, k)
                        for pattern in range(1 << q):
                            ok(v[pattern] == v0[pattern] - (T - 5 * D0) * cut_a(pattern, q, k),
                               f'RED q={q} D0={D0} rho={rho} T={T} k={k} p={pattern}')
                            n += 1
    # kernel step: cut_A = 0 <=> shift invariant <=> minperiod | gcd(q,k)
    for q in range(2, qmax + 3):
        for k in range(q):
            g = gcd(q, k)
            for pattern in range(1 << q):
                invariant = all(pm(pattern, q, t) == pm(pattern, q, t + k) for t in range(q))
                ok((cut_a(pattern, q, k) == 0) == invariant, f'kernel cutA q={q} k={k}')
                ok(invariant == (g % minperiod(pattern, q) == 0),
                   f'kernel gcd q={q} k={k} p={pattern}')
                n += 2
    return n


def block8(qmax, d0max):
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(1, q):
                G = q * 5 * D0 + rho
                m = G + d
                for k in range(1, G):
                    vals = cube_of(m, d, q, k)
                    orbit = (k % q == 0) or ((G - k) % q == 0)
                    for pattern in range(1 << q):
                        ok(vals[pattern] <= 0,
                           f'base sign q={q} D0={D0} rho={rho} k={k} p={pattern}')
                        if vals[pattern] == 0 and not orbit:
                            ok(minperiod(pattern, q) < q,
                               f'base kernel q={q} D0={D0} rho={rho} k={k} p={pattern}')
                    n += 1
    return n


def block9(qmax, d0max):
    n = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for T in (5 * D0 + 1, 5 * D0 + 2):
                G = q * T
                m = G + d
                for k in range(G):
                    vals = cube_of(m, d, q, k)
                    g = gcd(q, k)
                    for pattern in range(1 << q):
                        ok(vals[pattern] == -(T - D0) * cut_a(pattern, q, k),
                           f'SLIP-ZERO q={q} D0={D0} T={T} k={k} p={pattern}')
                        invariant = all(pm(pattern, q, t) == pm(pattern, q, t + g)
                                        for t in range(q))
                        ok((vals[pattern] == 0) == invariant,
                           f'SLIP-ZERO kernel q={q} D0={D0} T={T} k={k} p={pattern}')
                    n += 1
    return n


EXPECTED = {1: 6, 2: 9736, 3: 33640, 4: 394560, 5: 97, 6: 87588, 7: 26160, 8: 5190, 9: 720}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--extended', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    counts = {}
    counts[1] = block1()
    counts[2] = block2(4, 2)
    counts[3] = block3(5, 2)
    counts[4] = block4(6, 3, 3)
    counts[5] = block5(4, 2)
    counts[6] = block6(6, 2)
    counts[7] = block7(5, 2)
    counts[8] = block8(12 if args.extended else 10, 2)
    counts[9] = block9(6, 2)
    print('per-block:', ' '.join(f'{b}={counts[b]}' for b in sorted(counts)))
    if not args.extended and EXPECTED:
        for b in EXPECTED:
            ok(counts[b] == EXPECTED[b], f'block {b} count {counts[b]} != {EXPECTED[b]}')
    print(f'{N[0]} checks, OK ({time.time() - t0:.1f} s)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
