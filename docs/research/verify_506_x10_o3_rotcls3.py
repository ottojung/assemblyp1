#!/usr/bin/env python3
"""Exact verifier for x10-o3-rotcls3-506.md (#506 milestone 2, O3, c = 2).

Standard library only, exact integer arithmetic, no randomness, no floating
point in any decision.  Every scan over instances enumerates EVERY u (no
rotation quotient).

Blocks (default bounds):
  A  normal form vs the direct 2m-circular-word defect (regression, small m)
  B  the m = 25 counterexample to the nonnegative-Laplacian claim
  C  exhaustive scan m <= C_MM: -D_{G-d} is a nonnegative Laplacian,
     connected for every non-orbit k (every u, every k)
  D  single-lag separation and negative definiteness on minimal-period words,
     m <= D_MM (every u, every non-orbit k)
  E  the leading (G-linear) part of -D_{G-d} is the cycle Laplacian of <k>
  F  regressions of the pinned weights and of the imported examples

Options:
  --quick          small bounds (fast)
  --extended       larger bounds for block D (several minutes)
"""

import sys
from fractions import Fraction
from itertools import combinations

CHECKS = 0


def ck(cond, *msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit('CHECK FAILED: ' + ' '.join(map(str, msg)))


# ---------------------------------------------------------------------------
# words as integers (bit i = position i), p is q-periodic
# ---------------------------------------------------------------------------

def minperiod_word(x, d):
    for q in range(1, d + 1):
        if d % q:
            continue
        if all(((x >> i) & 1) == ((x >> (i % q)) & 1) for i in range(d)):
            return q
    return d


def minperiod_mask(mask, q):
    for t in range(1, q + 1):
        if q % t:
            continue
        if all(((mask >> i) & 1) == ((mask >> (i % t)) & 1) for i in range(q)):
            return t
    return q


def instances(mmax):
    """Every (m, L, d, u) with 5m < 6L, G = m-d >= L, 1 <= G-d < L, u != 0."""
    for m in range(2, mmax + 1):
        for L in range(2, m + 1):
            if 5 * m >= 6 * L:
                continue
            h = m - L
            for d in range(1, h + 1):
                G = m - d
                if G < L or not (1 <= G - d < L):
                    continue
                for u in range(1, 1 << d):
                    yield m, L, d, u


def pbit(mask, j, q):
    return (mask >> (j % q)) & 1


def wbit(mask, j, m, q):
    # w_j = p_j with w of length m indexed cyclically: w_{(j mod m)} = p_{(j mod m) mod q}
    return (mask >> ((j % m) % q)) & 1


def defect(mask, q, m, d, k, s):
    """D_s of Lemma C2-DEFECT for z = rot_k(P), p q-periodic (exact)."""
    G = m - d
    r = m % d
    P = [pbit(mask, t, q) for t in range(G)]
    z = [P[(t + k) % G] for t in range(G)]
    b = [0] * m
    for j in range(d):
        b[j] = pbit(mask, r + j, q) - pbit(mask, j, q)
    for t in range(G):
        b[d + t] = z[t] - P[t]
    tot = 0
    for j in range(m):
        tot += b[j] * (wbit(mask, j - s, m, q) + wbit(mask, j + s, m, q))
    for j in range(m - s):
        tot += b[j] * b[j + s]
    return tot


def direct_defect(mask, q, m, d, k, s):
    """n_11 difference on the 2m-circular words S = w v z, T = w w (slow)."""
    G = m - d
    w = [pbit(mask, j, q) for j in range(m)]
    v = [pbit(mask, G + i, q) for i in range(d)]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    N = 2 * m
    nS = sum(1 for j in range(N) if S[j] == 1 and S[(j + s) % N] == 1)
    nT = sum(1 for j in range(N) if T[j] == 1 and T[(j + s) % N] == 1)
    return nS - nT


# ---------------------------------------------------------------------------
# extraction of the Laplacian weights
# ---------------------------------------------------------------------------

def multilinear(vals, q):
    c = {}
    for size in range(q + 1):
        for T in combinations(range(q), size):
            Tm = sum(1 << i for i in T)
            tot = 0
            sub = Tm
            while True:
                tot += (-1) ** (size - bin(sub).count('1')) * vals[sub]
                if sub == 0:
                    break
                sub = (sub - 1) & Tm
            c[T] = tot
    return c


def weights(m, d, k, q):
    """Unique w with D_{G-d}(p) = sum_{i<j} w_ij (p_i-p_j)^2  (as functions on
    {0,1}^q), or None if the form is not of that shape.  Returns (w, const)."""
    s = (m - d) - d
    vals = {}
    for mask in range(1 << q):
        vals[mask] = defect(mask, q, m, d, k, s)
    c = multilinear(vals, q)
    if c.get((), 0) != 0:
        return None
    for T, v in c.items():
        if len(T) >= 3 and v != 0:
            return None
    w = {}
    for i in range(q):
        for j in range(i + 1, q):
            w[(i, j)] = Fraction(c.get((i, j), 0), 2)
    # the linear part must be the Laplacian one
    for i in range(q):
        if c.get((i,), 0) != -sum(w[(min(i, j), max(i, j))] for j in range(q) if j != i):
            return None
    return w


def components(w, q):
    parent = list(range(q))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for (i, j), v in w.items():
        if v != 0:
            parent[find(i)] = find(j)
    return len({find(i) for i in range(q)})


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------

def block_A(mmax=10):
    n = 0
    for m, L, d, u in instances(mmax):
        q = minperiod_word(u, d)
        G = m - d
        for k in range(G):
            for s in range(1, m):
                ck(defect(u % (1 << d), q, m, d, k, s) == direct_defect(u, q, m, d, k, s),
                   'C2-DEFECT', m, L, d, u, k, s)
                n += 1
    return n


def block_B():
    m, L, d, u, k = 25, 21, 4, 0b0001, 2
    q = minperiod_word(u, d)
    G = m - d
    s = G - d
    ck(q == 4 and G == 21 and s == 17, 'counterexample parameters', q, G, s)
    w = weights(m, d, k, q)
    ck(w is not None, 'counterexample form is a Laplacian shape')
    # exact weights: w01=0, w02=17/2, w03=1/2, w12=-1/2, w13=15/2, w23=0
    ck(w[(0, 1)] == 0 and w[(0, 2)] == Fraction(17, 2) and w[(0, 3)] == Fraction(1, 2),
       'counterexample w 1', w)
    ck(w[(1, 2)] == Fraction(-1, 2) and w[(1, 3)] == Fraction(15, 2) and w[(2, 3)] == 0,
       'counterexample w 2', w)
    ck(any(v < 0 for v in w.values()), 'counterexample has a negative weight')
    ck(components(w, q) == 1, 'counterexample positive graph is connected')
    # the actual word u^infty is still separated at this lag
    ck(defect(u, q, m, d, k, s) == -9, 'counterexample rotation is separated')
    # first disconnected positive graph: m = 28, L = 24, d = 4, u = 1000, k = 2
    m, L, d, u, k = 28, 24, 4, 0b0001, 2
    q = minperiod_word(u, d)
    ck(q == 4 and not orbit(q, m - d, k), 'm28 parameters')
    w = weights(m, d, k, q)
    ck(w[(0, 2)] == 10 and w[(1, 3)] == 10, 'm28 weights', w)
    ck(all(v == 0 for (i, j), v in w.items() if (i, j) not in ((0, 2), (1, 3))), 'm28 weights 2', w)
    ck(components(w, q) == 2, 'm28 positive graph disconnected')
    return 8


def block_C(mmax):
    n = 0
    for m, L, d, u in instances(mmax):
        q = minperiod_word(u, d)
        G = m - d
        for k in range(G):
            w = weights(m, d, k, q)
            ck(w is not None, 'LAP structure', m, L, d, u, k)
            ck(all(v >= 0 for v in w.values()), 'LAP nonnegative', m, L, d, u, k, w)
            if not orbit(q, G, k):
                ck(components(w, q) == 1, 'LAP connected', m, L, d, u, k)
            n += 1
    return n


def block_D(mmax):
    """Single-lag separation at s = G-d for every u, and the all-p statement
    (memoised in (q,d,k)): D <= 0 with equality only for words of period < q."""
    n = 0
    memo = {}
    for m, L, d, u in instances(mmax):
        q = minperiod_word(u, d)
        G = m - d
        s = G - d
        for k in range(G):
            if orbit(q, G, k):
                continue
            ck(defect(u, q, m, d, k, s) < 0, 'SINGLE-LAG G-d', m, L, d, u, k)
            key = (m, d, k, q)
            if key not in memo:
                vals = [defect(mask, q, m, d, k, s) for mask in range(1 << q)]
                ck(max(vals) <= 0, 'FORM nonpositive', m, d, k, q)
                for mask, v in enumerate(vals):
                    if v == 0:
                        ck(minperiod_mask(mask, q) < q, 'FORM zero only for smaller period',
                           m, d, k, q, mask)
                memo[key] = True
            n += 1
    return n


def cycle_laplacian(q, k):
    import math
    A = [[0] * q for _ in range(q)]
    g = math.gcd(q, k)
    for comp in range(g):
        elems = []
        x = comp
        while True:
            elems.append(x)
            x = (x + k) % q
            if x == comp:
                break
        for i in range(len(elems)):
            a, b = elems[i], elems[(i + 1) % len(elems)]
            A[a][a] -= 1
            A[b][b] -= 1
            A[a][b] += 1
            A[b][a] += 1
    return A


def block_E(qmax=7, tvals=(6, 7, 8)):
    n = 0
    for q in range(3, qmax + 1):
        for d in (q, 2 * q):
            for k in range(q):
                if k % q == 0:
                    continue
                cyc = cycle_laplacian(q, k)
                for m in range(6 * d + 1, 6 * d + 1 + 4 * q):
                    # w at m and m+1; the T part is the difference
                    w0 = weights(m, d, k, q)
                    w1 = weights(m + q, d, k, q)
                    if w0 is None or w1 is None:
                        ck(False, 'LAP structure in block E', q, d, k, m)
                    diff = {}
                    for (i, j) in w0:
                        diff[(i, j)] = w1[(i, j)] - w0[(i, j)]
                    # diff must be the cycle Laplacian: -L_ii on the diagonal is
                    # encoded in the linear part; off-diagonal weight = A_ij/2
                    for i in range(q):
                        for j in range(i + 1, q):
                            ck(diff[(i, j)] == cyc[i][j], 'T part = cycle Laplacian',
                               q, d, k, m, (i, j), diff[(i, j)], cyc[i][j])
                            n += 1
    return n


def block_F():
    n = 0
    # pinned weights of the previous packet: m = 19, d = 3, u = 100, k = 2
    w = weights(19, 3, 2, 3)
    ck(w[(0, 1)] == 4 and w[(0, 2)] == 5 and w[(1, 2)] == 3, 'pinned weights', w)
    n += 3
    # m = 37, L = 31, d = 6, u = 010010, k = 2: D_6 = 0 outside the orbit, D_2 = 1
    m, L, d, u, k = 37, 31, 6, 0b010010, 2
    q = minperiod_word(u, d)
    G = m - d
    ck(q == 3 and not orbit(q, G, k), 'm37 orbit', q, G, k)
    ck(defect(u, q, m, d, k, d) == 0, 'm37 D_d = 0')
    ck(defect(u, q, m, d, k, 2) == 1, 'm37 D_2 = 1')
    n += 3
    # m = 25, L = 21, d = 4, u = 1000, k = 2: D_{L-1} = 0
    m, L, d, u, k = 25, 21, 4, 0b0001, 2
    q = minperiod_word(u, d)
    G = m - d
    ck(not orbit(q, G, k), 'm25 orbit')
    ck(defect(u, q, m, d, k, L - 1) == 0, 'm25 D_L-1 = 0')
    n += 2
    # m = 25, d = 4, k = 19: p = 0101 has D_{G-d} = 0 although gcd(4,19) = 1
    ck(defect(0b1010, 4, 25, 4, 19, 21 - 4 - 4) == 0, 'm25 k19 zero')
    n += 1
    # m = 28, L = 24, d = 4, u = 1000, k = 18: D_{L-1} = 0
    m, L, d, u, k = 28, 24, 4, 0b0001, 18
    q = minperiod_word(u, d)
    G = m - d
    ck(not orbit(q, G, k), 'm28 orbit')
    ck(defect(u, q, m, d, k, L - 1) == 0, 'm28 D_L-1 = 0')
    n += 2
    return n


# ---------------------------------------------------------------------------

def main(argv):
    quick = '--quick' in argv
    extended = '--extended' in argv
    C_MM = 12 if quick else 24
    D_MM = 16 if quick else (64 if extended else 40)
    A_MM = 8 if quick else 10
    print(f'A {block_A(A_MM)}')
    print(f'B {block_B()}')
    print(f'C {block_C(C_MM)}')
    print(f'D {block_D(D_MM)}')
    print(f'E {block_E()}')
    print(f'F {block_F()}')
    print(f'{CHECKS} checks')
    print('OK')


if __name__ == '__main__':
    main(sys.argv[1:])
