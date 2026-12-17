#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-rotcls2-506.md.

Written from scratch for the audit; no code is shared with the packet
verifier docs/research/verify_506_x10_o3_rotcls2.py.  Different conventions:

  * the exact small-instance blocks work on tuples of 0/1 and count pairs
    with plain loops (the packet uses string/bitmask hybrids);
  * the big q-orbit scan uses the signed defect b = (v z) - w, kept as two
    bitmasks b+ and b-, and the lag defect
        D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}
    evaluated with popcounts of masked rotations (the packet compares
    n_11(S,s) with n_11(T,s) on the length-2m word);
  * the symbolic Q-BLOCK block extracts the polynomial parts by exact finite
    differences of the numerical defect on unit vectors (the packet builds
    an explicit polynomial table);
  * the rational rank is computed by an independent fraction-free
    elimination over Fraction.

Standard library only, exact integers, no randomness, no floating point in
any decision.  All checks are complete for the stated ranges, not proofs.

Blocks
  A  imported regression Lemma D-D (s = d), every u, m <= 12
  B  Lemma E-ID, every u, every k, every s in [0, G-q], m <= 16
  C  Lemma Q-BLOCK by finite differences, every u, every a0 in [1, L-q],
     m <= 16; plus the no-kernel elimination on m = 19, d = 3, u = 100
  D  the all-u q-orbit scan (default m <= 48; --all-u-m 72 for the note's)
  E  single lag s = G-d (m <= 26), the Laplacian structure (m <= 17),
     s = L-1 in h >= 2d (m <= 32), the pinned weights and the weight
     formula, and the s = L-1 counterexample at m = 28
  F  the E-system alone excludes every non-orbit k (default m <= 24)
  G  junction-census obstruction regressions (imported, audited)
  H  self-consistency of the bitmask scan against the tuple defect, and of
     the m-periodic n_11 formula against the length-2m word
"""

import sys
from fractions import Fraction

CHECKS = 0


def ck(cond, *msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit('CHECK FAILED: ' + ' '.join(map(str, msg)))


# ---------------------------------------------------------------------------
# words
# ---------------------------------------------------------------------------

def minperiod(u):
    n = len(u)
    for q in range(1, n + 1):
        if n % q == 0 and all(u[i] == u[i % q] for i in range(n)):
            return q
    return n


def normal_form(m, L, d, u):
    """c = 2 normal form, or None outside 5m < 6L, G >= L, 1 <= d <= h."""
    if not (5 * m < 6 * L):
        return None
    G = m - d
    if G < L or d < 1 or d >= m or d > m - L:
        return None
    p = [u[i % d] for i in range(m + d + 1)]
    w = p[:m]
    return dict(m=m, L=L, d=d, u=u, G=G, r=m % d, q=minperiod(u), rho=G % minperiod(u),
                p=p, w=w, P=w[:G], v=w[G:m])


def instances(mmax):
    """Every (m,L,d,u) of the normal form with m <= mmax, every u."""
    for m in range(2, mmax + 1):
        for L in range(2, m + 1):
            if not (5 * m < 6 * L):
                continue
            h = m - L
            if h < 1:
                continue
            for d in range(1, h + 1):
                for x in range(1 << d):
                    yield m, L, d, tuple((x >> i) & 1 for i in range(d))


def rot(v, k):
    n = len(v)
    k %= n
    return v[k:] + v[:k]


def pair11(W, s):
    N = len(W)
    return sum(1 for i in range(N) if W[i] == 1 and W[(i + s) % N] == 1)


def defect_true(nfd, z, s):
    """D_s = n_11(S,s) - n_11(T,s) on the circular words of length 2m."""
    w, v = nfd['w'], nfd['v']
    S = tuple(w) + tuple(v) + tuple(z)
    T = tuple(w) + tuple(w)
    return pair11(S, s) - pair11(T, s)


def defect_b(nfd, z, s):
    """The b-form of C2-DEFECT; independent of defect_true."""
    m, d, G, p, w = nfd['m'], nfd['d'], nfd['G'], nfd['p'], nfd['w']
    b = [(nfd['v'][j] - w[j]) if j < d else (z[j - d] - w[j]) for j in range(m)]
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


# ---------------------------------------------------------------------------
# Block A: imported Lemma D-D at s = d
# ---------------------------------------------------------------------------

def block_A(mmax):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
        for k in range(G):
            z = rot(nfd['P'], k)
            e = [z[t] - nfd['P'][t] for t in range(G)]
            rhs = -sum(x * x for x in e) + sum(e[t] * e[t + d] for t in range(G - d))
            rhs += sum((p[r + j] - p[j]) * e[j] for j in range(d))
            rhs += sum(e[t] * (p[t - r] - p[t]) for t in range(G - d, G))
            ck(defect_true(nfd, z, d) == rhs, 'D-D', m, L, d, u, k)
            n += 1
    return n


# ---------------------------------------------------------------------------
# Block B: Lemma E-ID, every k, every s in [0, G-q]
# ---------------------------------------------------------------------------

def block_B(mmax):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
        for k in range(G):
            z = rot(nfd['P'], k)
            e = [z[t] - nfd['P'][t] for t in range(G)]
            D = [defect_true(nfd, z, s) for s in range(2 * m)]
            for s in range(0, G - q + 1):
                lhs = D[(s + q) % (2 * m)] - D[s]
                rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
                rhs -= sum(e[t] * e[t + s] for t in range(G - s))
                rhs += sum((p[r + j] - p[j]) * (e[s + j] - e[G - s - q + j])
                           for j in range(q))
                ck(lhs == rhs, 'E-ID', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block C: Lemma Q-BLOCK by finite differences
# ---------------------------------------------------------------------------

def dnum(m, d, r, q, G, s, pv, ev):
    """D_s numerically for p given by its q period values pv and gap e = ev.

    w(i) = pv[(i mod m) mod q];  Delta_j = pv[(r+j) mod q] - pv[j mod q]."""
    w = lambda i: pv[(i % m) % q]
    b = [(pv[(r + j) % q] - pv[j % q]) if j < d else ev[j - d] for j in range(m)]
    lin = sum(b[j] * (w(j - s) + w(j + s)) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def zero_in_p(f, q):
    """f(p) == 0 as a polynomial in p of degree <= 2, by exact differences."""
    if f([0] * q) != 0:
        return False
    for i in range(q):
        di = [0] * q
        di[i] = 1
        if f(di) != 0:
            return False
    for i in range(q):
        for j in range(i + 1, q):
            dij = [0] * q
            dij[i] = dij[j] = 1
            fi = [0] * q
            fi[i] = 1
            fj = [0] * q
            fj[j] = 1
            if f(dij) - f(fi) - f(fj) + f([0] * q) != 0:
                return False
    return True


def even_in_e(g, G):
    """g(e) has no linear part: g(e) - g(-e) == 0 for all e (degree <= 2)."""
    zero = [0] * G
    if g(zero) != 0:
        return False
    for t in range(G):
        dt = [0] * G
        dt[t] = 1
        mt = [0] * G
        mt[t] = -1
        if g(dt) - g(mt) != 0:
            return False
    return True


def pe_coeffs(m, d, r, q, G, s):
    """Coefficient of p_c e_t in D_s, as dict (t,c) -> int."""
    out = {}
    zero_q = [0] * q
    zero_G = [0] * G
    f00 = dnum(m, d, r, q, G, s, zero_q, zero_G)
    for t in range(G):
        et = [0] * G
        et[t] = 1
        f0t = dnum(m, d, r, q, G, s, zero_q, et)
        for c in range(q):
            pc = [0] * q
            pc[c] = 1
            fct = dnum(m, d, r, q, G, s, pc, et)
            fc0 = dnum(m, d, r, q, G, s, pc, zero_G)
            out[(t, c)] = fct - fc0 - f0t + f00
    return out


def rank_fraction(M, ncols):
    M = [[Fraction(x) for x in row] for row in M]
    rank = 0
    for c in range(ncols):
        piv = next((i for i in range(rank, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for i in range(rank + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / M[rank][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[rank])]
        rank += 1
    return rank


def no_kernel(m, L, d, u, a0):
    """Kernel of the p.e map modulo sum_t e_t = 0; returns (kernel dim, q)."""
    nfd = normal_form(m, L, d, u)
    q, G, r = nfd['q'], nfd['G'], nfd['r']
    F = [pe_coeffs(m, d, r, q, G, a0 + i) for i in range(q)]
    keys = set()
    for Fi in F:
        keys |= {key for key, val in Fi.items() if val}
    rows = []
    for (t, c) in sorted(keys):
        if t == 0:
            continue
        rows.append([F[i].get((t, c), 0) - F[i].get((0, c), 0) for i in range(q)])
    rank = rank_fraction(rows, q)
    return q - rank, q


def block_C(mmax, no_kernel_a0s=(1,)):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        for a0 in range(1, L - q + 1):
            def f(pv, a0=a0):
                return sum(dnum(m, d, r, q, G, a, pv, [0] * G) for a in range(a0, a0 + q))
            ck(zero_in_p(f, q), 'Q-BLOCK p-only part', m, L, d, u, a0)
            def g(ev, a0=a0):
                return sum(dnum(m, d, r, q, G, a, [0] * q, ev) for a in range(a0, a0 + q))
            ck(even_in_e(g, G), 'Q-BLOCK e-linear part', m, L, d, u, a0)
            n += 2
    for a0 in no_kernel_a0s:
        dim, q = no_kernel(19, 16, 3, (1, 0, 0), a0)
        ck(dim == 0, 'no q-periodic weight kills p.e', dim, a0)
        n += 1
    # why the repair narrows the claim to a0 = 1: at a0 = 7 there IS a
    # nonzero q-periodic weight killing the p.e part of the block sum
    dim, q = no_kernel(19, 16, 3, (1, 0, 0), 7)
    ck(dim == 1, 'kernel at a0 = 7 is one-dimensional', dim)
    n += 1
    return n


# ---------------------------------------------------------------------------
# Block D: the all-u q-orbit scan with the signed-defect bitmask formula
# ---------------------------------------------------------------------------

def to_mask(word):
    x = 0
    for i, ch in enumerate(word):
        if ch:
            x |= 1 << i
    return x


def rot_left(x, s, n):
    """bit i of the result is x[(i - s) mod n] (left rotation by s)."""
    s %= n
    if s == 0:
        return x
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def scan_counts(mmax):
    n_inst = n_valid = 0
    for m in range(2, mmax + 1):
        for L in range(2, m + 1):
            if not (5 * m < 6 * L):
                continue
            h = m - L
            if h < 1:
                continue
            for d in range(1, h + 1):
                G = m - d
                for x in range(1 << d):
                    u = tuple((x >> i) & 1 for i in range(d))
                    p = [u[i % d] for i in range(m + d + 1)]
                    w = p[:m]
                    P = w[:G]
                    v = w[G:m]
                    wm = to_mask(w)
                    vm = to_mask(v)
                    Pm = to_mask(P)
                    n_inst += 1
                    for k in range(G):
                        zm = rot_left(Pm, k, G) if k else Pm
                        A = vm | (zm << d)
                        bp = A & ~wm
                        bm = wm & ~A
                        ok = True
                        for s in range(1, L):
                            rl = rot_left(wm, s, m)
                            rr = rot_left(wm, m - s, m)
                            lin = ((bp & rl).bit_count() - (bm & rl).bit_count()
                                   + (bp & rr).bit_count() - (bm & rr).bit_count())
                            quad = ((bp & (bp >> s)).bit_count() - (bp & (bm >> s)).bit_count()
                                    - (bm & (bp >> s)).bit_count() + (bm & (bm >> s)).bit_count())
                            if lin + quad != 0:
                                ok = False
                                break
                        if ok:
                            n_valid += 1
                            q = minperiod(u)
                            ck(k % q == 0 or (G - k) % q == 0, 'q-orbit', m, L, d, u, k)
    return n_inst, n_valid


# ---------------------------------------------------------------------------
# Block E: single-lag observations
# ---------------------------------------------------------------------------

def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def block_E(m_single, m_lap, m_L1):
    n = 0
    # (1) s = G-d separates every non-orbit rotation
    for m, L, d, u in instances(m_single):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        s = G - d
        if not (1 <= s < L):
            continue
        for k in range(G):
            if orbit(q, G, k):
                continue
            ck(defect_true(nfd, rot(nfd['P'], k), s) != 0, 'SEP G-d', m, L, d, u, k)
            n += 1
    # (2) -D_{G-d} is a Laplacian with nonnegative weights, connected off orbit
    for m, L, d, u in instances(m_lap):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        s = G - d
        if not (1 <= s < L):
            continue
        for k in range(G):
            def F(pv):
                ev = []
                for t in range(G):
                    zt = pv[((t + k) % G) % q]
                    ev.append(zt - pv[t % q])
                return dnum(m, d, nfd['r'], q, G, s, pv, ev)
            zero = [0] * q
            M2 = [[0] * q for _ in range(q)]
            for i in range(q):
                di = [0] * q
                di[i] = 1
                M2[i][i] = 2 * (F(di) - F(zero))
                for j in range(i + 1, q):
                    dj = [0] * q
                    dj[j] = 1
                    dij = [0] * q
                    dij[i] = dij[j] = 1
                    M2[i][j] = M2[j][i] = F(dij) - F(di) - F(dj) + F(zero)
            # D_{G-d} = -sum_{i<j} w_ij (p_i-p_j)^2: -M2/2 is a Laplacian,
            # i.e. M2 has row sums 0 and nonnegative off-diagonal entries.
            ok_lap = all(sum(M2[i]) == 0 for i in range(q))
            ok_lap = ok_lap and all(M2[i][j] >= 0 for i in range(q) for j in range(q) if i != j)
            ck(ok_lap, 'LAP structure', m, L, d, u, k)
            n += 1
            if not orbit(q, G, k):
                parent = list(range(q))
                def find(a):
                    while parent[a] != a:
                        a = parent[a]
                    return a
                for i in range(q):
                    for j in range(i + 1, q):
                        if M2[i][j] > 0:
                            parent[find(i)] = find(j)
                ck(len({find(i) for i in range(q)}) == 1, 'LAP connected', m, L, d, u, k)
    # (3) s = L-1 separates in the h >= 2d range
    for m, L, d, u in instances(m_L1):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        if m - L < 2 * d:
            continue
        for k in range(G):
            if orbit(q, G, k):
                continue
            ck(defect_true(nfd, rot(nfd['P'], k), L - 1) != 0, 'SEP L-1', m, L, d, u, k)
            n += 1
    return n


def block_E_pins():
    n = 0
    # pinned weights at m = 19, L = 16, d = 3, u = 100, k = 2, s = G-d = 13
    m, L, d, u, k = 19, 16, 3, (1, 0, 0), 2
    nfd = normal_form(m, L, d, u)
    q, G, r, s = nfd['q'], nfd['G'], nfd['r'], nfd['G'] - d
    def F(pv):
        ev = [pv[((t + k) % G) % q] - pv[t % q] for t in range(G)]
        return dnum(m, d, r, q, G, s, pv, ev)
    zero = [0] * q
    M2 = [[0] * q for _ in range(q)]
    for i in range(q):
        di = [0] * q
        di[i] = 1
        M2[i][i] = 2 * (F(di) - F(zero))
        for j in range(i + 1, q):
            dj = [0] * q
            dj[j] = 1
            dij = [0] * q
            dij[i] = dij[j] = 1
            M2[i][j] = M2[j][i] = F(dij) - F(di) - F(dj) + F(zero)
    ck((M2[0][1], M2[0][2], M2[1][2]) == (8, 10, 6), 'pinned weights', M2)
    n += 1
    # the weight formula w01=(G-4)/3, w02=(G-1)/3, w12=(G-7)/3 for q=d=3, rho=1, k=2
    for G in (16, 19, 22):
        m = G + 3
        L = G  # G >= L and 5m < 6L hold
        u = (0, 0, 1)
        nfd = normal_form(m, L, 3, u)
        ck(nfd is not None and nfd['rho'] == 1, 'weight formula instance', G)
        q, r = nfd['q'], nfd['r']
        s = G - 3
        def F(pv):
            ev = [pv[((t + k) % G) % q] - pv[t % q] for t in range(G)]
            return dnum(m, 3, r, q, G, s, pv, ev)
        zero = [0] * q
        w = {}
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            di = [0] * q
            di[i] = 1
            dj = [0] * q
            dj[j] = 1
            dij = [0] * q
            dij[i] = dij[j] = 1
            w[(i, j)] = F(dij) - F(di) - F(dj) + F(zero)
        ck(w[(0, 1)] == 2 * (G - 4) // 3 and w[(0, 2)] == 2 * (G - 1) // 3
           and w[(1, 2)] == 2 * (G - 7) // 3, 'weight formula', G, w)
        n += 1
    # the s = L-1 counterexample
    m, L, d, u, k = 28, 24, 4, (1, 0, 0, 0), 18
    nfd = normal_form(m, L, d, u)
    ck(nfd is not None, 'counterexample instance in range')
    ck(defect_true(nfd, rot(nfd['P'], k), L - 1) == 0, 'D_{L-1} = 0 counterexample')
    ck(not orbit(nfd['q'], nfd['G'], k), 'counterexample off orbit')
    n += 1
    return n


# ---------------------------------------------------------------------------
# Block F: the E-system excludes every non-orbit k
# ---------------------------------------------------------------------------

def block_F(mmax):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        if L - q - 1 < 1:
            continue
        for k in range(G):
            if orbit(q, G, k):
                continue
            z = rot(nfd['P'], k)
            D = [defect_true(nfd, z, s) for s in range(2 * m)]
            ck(any(D[(s + q) % (2 * m)] - D[s] != 0 for s in range(1, L - q)),
               'E-SYSTEM', m, L, d, u, k)
            n += 1
    return n


# ---------------------------------------------------------------------------
# Block G: junction-census obstruction regressions
# ---------------------------------------------------------------------------

def block_G():
    n = 0
    q, u, r, ell = 5, (0, 0, 1, 0, 1), 3, 15
    p = [u[i % q] for i in range(40)]
    def J(o):
        return tuple(p[(r - o + i) % q] for i in range(o)) + tuple(p[i] for i in range(ell - o))
    ck(J(1) == J(14), 'J1 = J14')
    ck((14 - 1) % q != 0, 'collision offsets differ mod q')
    n += 2
    q, u, r, ell = 3, (0, 0, 1), 1, 5
    p = [u[i % q] for i in range(30)]
    J4 = tuple(p[(r - 4 + i) % q] for i in range(4)) + (p[0],)
    ck(J4 == (0, 0, 1, 0, 0), 'J4 = 00100', J4)
    ck(any(J4 == tuple(p[(a + i) % q] for i in range(ell)) for a in range(q)), 'J4 p-window')
    n += 2
    W1, W2 = (0, 0, 0, 1, 1, 0, 1, 1), (0, 0, 1, 0, 0, 1, 1, 1)
    for s in range(8):
        ck(pair11(W1, s) == pair11(W2, s), 'pair lag', s)
        n += 1
    mult = lambda W: sorted(tuple(W[(i + j) % 8] for j in range(3)) for i in range(8))
    ck(mult(W1) != mult(W2), '3-mer multisets differ')
    n += 1
    return n


# ---------------------------------------------------------------------------
# Block H: self-consistency of the bitmask machinery
# ---------------------------------------------------------------------------

def block_H(mmax=12):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        w, v, P = nfd['w'], nfd['v'], nfd['P']
        wm, vm, Pm = to_mask(w), to_mask(v), to_mask(P)
        T = tuple(w) + tuple(w)
        for s in range(1, L):
            ck(pair11(T, s) == 2 * (wm & rot_left(wm, s, m)).bit_count(), 'n11T formula', m, L, d, u, s)
            n += 1
        for k in range(G):
            z = rot(P, k)
            zt = tuple(z)
            A = vm | (rot_left(Pm, k, G) << d if k else Pm << d)
            bp, bm = A & ~wm, wm & ~A
            for s in range(1, L):
                rl, rr = rot_left(wm, s, m), rot_left(wm, m - s, m)
                val = ((bp & rl).bit_count() - (bm & rl).bit_count()
                       + (bp & rr).bit_count() - (bm & rr).bit_count()
                       + (bp & (bp >> s)).bit_count() - (bp & (bm >> s)).bit_count()
                       - (bm & (bp >> s)).bit_count() + (bm & (bm >> s)).bit_count())
                ck(val == defect_true(nfd, zt, s), 'bitmask vs tuple', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv):
    quick = '--quick' in argv
    scan_m = 48
    if '--all-u-m' in argv:
        scan_m = int(argv[argv.index('--all-u-m') + 1])
    e_m = 24
    if '--e-m' in argv:
        e_m = int(argv[argv.index('--e-m') + 1])
    if quick:
        scan_m, e_m = 24, 16
    nA = block_A(8 if quick else 12)
    nB = block_B(10 if quick else 16)
    nC = block_C(10 if quick else 16)
    nG = block_G()
    nH = block_H(8 if quick else 12)
    nE = block_E(20 if quick else 26, 13 if quick else 17, 22 if quick else 32) + block_E_pins()
    iD, vD = scan_counts(scan_m)
    nF = block_F(e_m)
    print(f'A {nA}  B {nB}  C {nC}  D {iD}/{vD}  E {nE}  F {nF}  G {nG}  H {nH}')
    print(f'{CHECKS} checks')
    print('OK')


if __name__ == '__main__':
    main(sys.argv[1:])
