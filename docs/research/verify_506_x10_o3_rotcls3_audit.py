#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-rotcls3-506.md (#506 milestone 2, O3, c = 2).

Written from scratch for the audit; it shares no code with the packet
verifier verify_506_x10_o3_rotcls3.py.  Standard library only, exact integer
arithmetic (Fractions only for the displayed counterexample weights and for
the cycle-Laplacian comparison), no randomness, no floating point in any
decision.

Conventions.  p is a q-periodic binary word, given by a bit mask (bit i is
p_i).  D_s is the defect of Lemma C2-DEFECT for z = rot_k(P).  The weights w
are the ones of the note:  -D_{G-d} = sum_{i<j} w_ij (p_i - p_j)^2.  This
verifier stores the DOUBLED weights  W_ij = 2 w_ij  (integers), so
  2 D = -sum W_ij (p_i-p_j)^2,  and the linear coefficient c_i of D is
  c_i = -sum_j W_ij / 2.

Blocks (default bounds):
  A  C2-DEFECT against a direct 2m-circular n_11 count, m <= 10
  B  the two counterexamples and the first-occurrence thresholds
  C  the surviving range m <= 24, every u and every k (1983 forms)
  D  the zone decomposition identity of Sec. 4.1, every u, k, p, m <= 40
  E  negative semidefiniteness and kernel containment, m <= 40
     (--extended: m <= 64)
  F  the G-slope of w is the cycle Laplacian of <k>, q <= 7
  G  the uniform part of the residue-counting formula (sketch check)
  H  regressions: no lag-valid non-orbit rotation, the kernel example, the
     pinned weights and the m = 37 example

Options:
  --extended   run block E to m = 64
  --quiet      only the final OK line
"""

import sys
from fractions import Fraction
from math import gcd

CHECKS = 0


def ck(cond, *msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit('CHECK FAILED: ' + ' '.join(map(str, msg)))


# ---------------------------------------------------------------------------
# words and instances
# ---------------------------------------------------------------------------

def bit(mask, i, q):
    return (mask >> (i % q)) & 1


def minperiod(mask, q):
    for t in range(1, q + 1):
        if q % t == 0 and all(bit(mask, i, t) == bit(mask, i, q) for i in range(q)):
            return t
    return q


def instances(m0, m1):
    """Every (m, L, d, u) with 5m < 6L, G = m-d >= L, 1 <= G-d < L, u != 0."""
    for m in range(m0, m1 + 1):
        for h in range(0, m - 1):          # h = m - L, L >= 2
            L = m - h
            if 5 * m >= 6 * L:
                continue
            for d in range(1, h + 1):
                G = m - d
                if G < L or not (1 <= G - d < L):
                    continue
                for u in range(1, 1 << d):
                    yield m, L, d, u


def wmask(mask, q, m):
    return sum(bit(mask, j, q) << j for j in range(m))


# ---------------------------------------------------------------------------
# the defect D_s, in two independent implementations
# ---------------------------------------------------------------------------

def defect(mask, q, m, d, k, s):
    """D_s from C2-DEFECT, computed with integer bit masks and popcounts."""
    G = m - d
    r = m % d
    P = [bit(mask, t, q) for t in range(G)]
    bp = bn = 0
    for j in range(d):
        v = bit(mask, r + j, q) - bit(mask, j, q)
        if v > 0:
            bp |= 1 << j
        elif v < 0:
            bn |= 1 << j
    for t in range(G):
        v = P[(t + k) % G] - P[t]
        if v > 0:
            bp |= 1 << (d + t)
        elif v < 0:
            bn |= 1 << (d + t)
    wm = wmask(mask, q, m)
    full = (1 << m) - 1
    left = ((wm << s) | (wm >> (m - s))) & full      # bit j = w_{j-s}
    right = ((wm << (m - s)) | (wm >> s)) & full     # bit j = w_{j+s}
    lin = (bin(bp & left).count('1') + bin(bp & right).count('1')
           - bin(bn & left).count('1') - bin(bn & right).count('1'))
    quad = (bin(bp & (bp >> s)).count('1') + bin(bn & (bn >> s)).count('1')
            - bin(bp & (bn >> s)).count('1') - bin(bn & (bp >> s)).count('1'))
    return lin + quad


def direct_defect(mask, q, m, d, k, s):
    """n_11(S,s) - n_11(T,s) on the length-2m circular words, by counting."""
    G = m - d
    w = [bit(mask, j, q) for j in range(m)]
    v = [bit(mask, G + i, q) for i in range(d)]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    N = 2 * m
    return (sum(1 for j in range(N) if S[j] and S[(j + s) % N])
            - sum(1 for j in range(N) if T[j] and T[(j + s) % N]))


# ---------------------------------------------------------------------------
# the Laplacian shape
# ---------------------------------------------------------------------------

def dvals(m, d, k, q):
    """D_{G-d}(p) for every p in {0,1}^q."""
    s = (m - d) - d
    return [defect(mask, q, m, d, k, s) for mask in range(1 << q)]


def weights(m, d, k, q):
    """Doubled weights W_ij if D is a Laplacian shape, else None.

    Extracts the multilinear coefficients by the fast Mobius transform (a
    different algorithm from the packet's recursive subset sum), requires no
    constant and no degree >= 3 part, and requires the linear part to be the
    Laplacian one.
    """
    vals = dvals(m, d, k, q)
    c = vals[:]
    for i in range(q):
        step = 1 << i
        for mask in range(1 << q):
            if mask & step:
                c[mask] -= c[mask ^ step]
    if c[0] != 0:
        return None
    for mask in range(1 << q):
        if bin(mask).count('1') >= 3 and c[mask] != 0:
            return None
    W = {}
    for i in range(q):
        for j in range(i + 1, q):
            W[(i, j)] = c[(1 << i) | (1 << j)]
    for i in range(q):
        if 2 * c[1 << i] != -sum(W[(min(i, j), max(i, j))]
                                for j in range(q) if j != i):
            return None
    return W


def components(W, q):
    parent = list(range(q))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for (i, j), v in W.items():
        if v:
            parent[find(i)] = find(j)
    return len({find(i) for i in range(q)})


def in_orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


# ---------------------------------------------------------------------------
# blocks
# ---------------------------------------------------------------------------

def block_A(mmax=10):
    n = 0
    for m, L, d, u in instances(2, mmax):
        q = minperiod(u, d)
        for k in range(m - d):
            for s in range(1, m):
                ck(defect(u, q, m, d, k, s) == direct_defect(u, q, m, d, k, s),
                   'A C2-DEFECT', m, L, d, u, k, s)
                n += 1
    return n


def block_B():
    n = 0
    # --- m = 25: first negative weight
    m, L, d, u, k = 25, 21, 4, 1, 2
    q = minperiod(u, d)
    G = m - d
    s = G - d
    ck((q, G, s, not in_orbit(q, G, k)) == (4, 21, 17, True), 'B m25 params')
    W = weights(m, d, k, q)
    ck(W is not None, 'B m25 Laplacian shape')
    ck(W == {(0, 1): 0, (0, 2): 17, (0, 3): 1, (1, 2): -1, (1, 3): 15, (2, 3): 0},
       'B m25 doubled weights', W)
    ck(any(v < 0 for v in W.values()), 'B m25 negative weight')
    ck(components(W, q) == 1, 'B m25 positive graph connected')
    ck(defect(u, q, m, d, k, s) == -9, 'B m25 D(G-d) = -9')
    ck(defect(u, q, m, d, k, L - 1) == 0, 'B m25 D(L-1) = 0')
    n += 7
    # --- m = 28: first disconnected positive graph for a non-orbit k
    m, L, d, u, k = 28, 24, 4, 1, 2
    q = minperiod(u, d)
    G = m - d
    s = G - d
    ck((q, G, s, not in_orbit(q, G, k)) == (4, 24, 20, True), 'B m28 params')
    W = weights(m, d, k, q)
    ck(W == {(0, 1): 0, (0, 2): 20, (0, 3): 0,
             (1, 2): 0, (1, 3): 20, (2, 3): 0}, 'B m28 doubled weights', W)
    ck(components(W, q) == 2, 'B m28 positive graph has two components')
    ck(defect(u, q, m, d, k, s) == -10, 'B m28 D(G-d) = -10')
    ck(defect(u, q, m, d, k, L - 1) == 0, 'B m28 D(L-1) = 0')
    n += 5
    # --- first occurrences over every u and every k, m <= 40
    first_neg = first_dis = first_dis_orb = None
    neg_at_28 = dis_at_29 = False
    memo = {}
    for m in range(2, 41):
        memo.clear()
        for _, L, d, u in instances(m, m):
            q = minperiod(u, d)
            G = m - d
            for k in range(G):
                key = (d, k, q)
                if key not in memo:
                    memo[key] = weights(m, d, k, q)
                W = memo[key]
                ck(W is not None, 'B shape in threshold scan', m, L, d, u, k)
                if any(v < 0 for v in W.values()):
                    if first_neg is None:
                        first_neg = (m, L, d, u, k)
                    if m == 28:
                        neg_at_28 = True
                if components(W, q) > 1:
                    if in_orbit(q, G, k):
                        if first_dis_orb is None:
                            first_dis_orb = (m, L, d, u, k)
                    else:
                        if first_dis is None:
                            first_dis = (m, L, d, u, k)
                        if m == 29:
                            dis_at_29 = True
    ck(first_neg == (25, 21, 4, 1, 2), 'B first negative weight', first_neg)
    ck(first_dis == (28, 24, 4, 1, 2), 'B first disconnected non-orbit', first_dis)
    ck(first_dis_orb is not None and first_dis_orb[0] == 13,
       'B first disconnected overall is an orbit k at m = 13', first_dis_orb)
    ck(not neg_at_28, 'B no negative weight at m = 28 (not monotone)')
    ck(not dis_at_29, 'B no disconnected non-orbit at m = 29 (not monotone)')
    n += 5
    return n


def block_C():
    n = 0
    witness = None
    for m, L, d, u in instances(2, 24):
        q = minperiod(u, d)
        G = m - d
        for k in range(G):
            W = weights(m, d, k, q)
            ck(W is not None, 'C Laplacian shape', m, L, d, u, k)
            ck(all(v >= 0 for v in W.values()), 'C nonnegative', m, L, d, u, k, W)
            if in_orbit(q, G, k):
                if components(W, q) > 1 and witness is None:
                    witness = (m, L, d, u, k, q)
            else:
                ck(components(W, q) == 1, 'C connected off orbit', m, L, d, u, k)
            n += 1
    ck(n == 1983, 'C form count 1983', n)
    # verdict-table row 3 says "every k"; connectivity already fails on an
    # orbit k at m = 13, so only the non-orbit form is true.
    ck(witness is not None and witness[0] == 13, 'C orbit-k disconnected witness', witness)
    return n


def zone_rhs(mask, q, m, d, k, uniform=False):
    G = m - d
    r = m % d

    def p(t):
        return bit(mask, t, q)

    def e(t):
        if uniform:
            return p(t + k) - p(t)
        return p((t + k) % G) - p(t)

    def Delta(j):
        return p(r + j) - p(j)

    tot = sum(Delta(j) * e(G - 2 * d + j) for j in range(d))
    tot += sum(e(t) * (p(t) + p(t + r)) for t in range(d))
    tot += sum(e(t) * e(G - d + t) for t in range(d))
    tot += 2 * sum(e(t) * p(t + d) for t in range(d, G - 2 * d))
    tot += sum(e(t) * (p(t - r) + p(t)) for t in range(G - 2 * d, G))
    return tot


def block_D(mmax=40):
    n = 0
    for m, L, d, u in instances(2, mmax):
        q = minperiod(u, d)
        G = m - d
        ck(m > 6 * d, 'D two-arc regime m > 6d', m, d)
        for k in range(G):
            for mask in range(1 << q):
                ck(defect(mask, q, m, d, k, G - d) == zone_rhs(mask, q, m, d, k),
                   'D zone identity', m, L, d, u, k, mask)
                n += 1
    return n


def block_E(mmax=40):
    n = 0
    nsep = 0
    nforms = 0
    for m in range(2, mmax + 1):
        memo = {}
        for _, L, d, u in instances(m, m):
            q = minperiod(u, d)
            G = m - d
            for k in range(G):
                if in_orbit(q, G, k):
                    continue
                key = (d, k, q)
                if key not in memo:
                    vals = dvals(m, d, k, q)
                    ck(max(vals) <= 0, 'E nonpositive', m, d, k, q, max(vals))
                    for mask, v in enumerate(vals):
                        if v == 0:
                            ck(minperiod(mask, q) < q, 'E zero only at smaller period',
                               m, d, k, q, mask)
                    memo[key] = vals
                    nforms += 1
                um = u & ((1 << q) - 1)
                ck(memo[key][um] < 0, 'E single-lag separation', m, L, d, u, k)
                nsep += 1
                n += 1
    return n, nsep, nforms


def cycle_form(q, k):
    """Matrix a with a_ij = 1 per edge of <k> (i != j) and a_ii = -deg."""
    a = [[0] * q for _ in range(q)]
    for x in range(q):
        y = (x + k) % q
        a[x][x] -= 1
        a[y][y] -= 1
        a[x][y] += 1
        a[y][x] += 1
    return a


def rank_frac(rows):
    """Exact rank over the rationals by Gauss-Jordan elimination."""
    A = [[Fraction(x) for x in row] for row in rows]
    nr = len(A)
    nc = len(A[0]) if nr else 0
    r = 0
    for col in range(nc):
        piv = next((i for i in range(r, nr) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(nr):
            if i != r and A[i][col] != 0:
                f = A[i][col] / A[r][col]
                A[i] = [A[i][j] - f * A[r][j] for j in range(nc)]
        r += 1
        if r == nr:
            break
    return r


def rank_mod(a):
    return rank_frac(a)


def block_F(qmax=7):
    n = 0
    for q in range(3, qmax + 1):
        # the pair differences (p_i-p_j)^2 are linearly independent
        ck(rank_frac([[(bit(mask, i, q) - bit(mask, j, q)) ** 2
                       for mask in range(1 << q)]
                      for i in range(q) for j in range(i + 1, q)])
           == q * (q - 1) // 2, 'F pair functions independent', q)
        for d in (q, 2 * q):
            for k in range(1, q):
                a = cycle_form(q, k)
                # kernel of a is the shift-invariant space, dimension gcd(q,k)
                ck(rank_mod(a) == q - gcd(q, k), 'F rank', q, k, rank_mod(a))
                for mask in range(1 << q):
                    p = [bit(mask, i, q) for i in range(q)]
                    lhs = sum(p[i] * a[i][j] * p[j] for i in range(q) for j in range(q))
                    edge_mult = sum((p[x] - p[(x + k) % q]) ** 2 for x in range(q))
                    ck(lhs == -edge_mult, 'F quadratic form = -edge multiset sum',
                       q, k, mask)
                    ck(sum(a[i][j] * (p[i] - p[j]) ** 2 for i in range(q)
                           for j in range(i + 1, q)) == edge_mult,
                       'F weighted edge sum = shifted sum', q, k, mask)
                for rho in range(q):
                    T0 = (5 * d + 1 - rho + q - 1) // q
                    prev = None
                    for T in range(T0, T0 + 4):
                        G = q * T + rho
                        m = G + d
                        W = weights(m, d, k, q)
                        ck(W is not None, 'F shape', q, d, k, rho, T)
                        cur = {ij: Fraction(v, 2) for ij, v in W.items()}
                        if prev is not None:
                            for i in range(q):
                                for j in range(i + 1, q):
                                    ck(cur[(i, j)] - prev[(i, j)] == a[i][j],
                                       'F slope = cycle Laplacian', q, d, k, rho, T,
                                       (i, j), cur[(i, j)] - prev[(i, j)], a[i][j])
                                    n += 1
                        prev = cur
    return n


def block_G(mmax=24):
    n = 0
    for m, L, d, u in instances(2, mmax):
        q = minperiod(u, d)
        G = m - d
        for k in range(G):
            rho = G % q
            for mask in range(1 << q):
                uni = zone_rhs(mask, q, m, d, k, uniform=True)
                pm = [bit(mask, c, q) for c in range(q)]
                Skm = sum(pm[c] * pm[(c + k) % q] for c in range(q))
                om = sum(pm)
                formula = (2 * (Skm - om) * (G - d - rho) // q
                           + 2 * sum(pm[(c + k) % q] * pm[c] - pm[c]
                                     for c in range(rho)))
                ck(uni == formula, 'G uniform formula', m, d, k, q, mask, uni, formula)
                n += 1
    # the slip is nonzero: the uniform part is not the full defect
    m, d, k, q = 25, 4, 2, 4
    ck(zone_rhs(1, q, m, d, k, uniform=True) == -10, 'G uniform part m25')
    ck(defect(1, q, m, d, k, (m - d) - d) == -9, 'G full defect m25')
    return n


def block_H(mmax=40):
    n = 0
    # Sec. 2.3: no lag-valid non-orbit rotation in the scanned range
    nvalid = 0
    for m, L, d, u in instances(2, mmax):
        q = minperiod(u, d)
        G = m - d
        for k in range(G):
            if in_orbit(q, G, k):
                continue
            if all(defect(u, q, m, d, k, s) == 0 for s in range(1, L)):
                nvalid += 1
    ck(nvalid == 0, 'H no lag-valid non-orbit rotation', nvalid)
    n += 1
    # Sec. 5: the kernel is not the shift-invariant space of A_k
    ck(defect(0b1010, 4, 25, 4, 19, 17) == 0, 'H m25 k19 D(G-d) = 0')
    ck(gcd(4, 19) == 1 and minperiod(0b1010, 4) == 2, 'H m25 k19 period vs gcd')
    n += 2
    # Block F regressions of the packet verifier
    W = weights(19, 3, 2, 3)
    ck((W[(0, 1)], W[(0, 2)], W[(1, 2)]) == (8, 10, 6), 'H pinned doubled weights', W)
    ck(defect(0b010010, 3, 37, 6, 2, 6) == 0, 'H m37 D_6 = 0')
    ck(defect(0b010010, 3, 37, 6, 2, 2) == 1, 'H m37 D_2 = 1')
    n += 3
    return n


# ---------------------------------------------------------------------------

def main(argv):
    extended = '--extended' in argv
    quiet = '--quiet' in argv
    res = {}
    res['A'] = block_A(10)
    res['B'] = block_B()
    res['C'] = block_C()
    res['D'] = block_D(40)
    e, sep, forms = block_E(64 if extended else 40)
    res['E'] = e
    res['E-sep'] = sep
    res['E-forms'] = forms
    res['F'] = block_F(7)
    res['G'] = block_G(24)
    res['H'] = block_H(40)
    if not quiet:
        for key, val in res.items():
            print(key, val)
        print(CHECKS, 'checks')
    print('OK')


if __name__ == '__main__':
    main(sys.argv[1:])
