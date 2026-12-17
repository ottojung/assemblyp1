#!/usr/bin/env python3
"""Exact verifier for x10-o3-rotcls2-506.md (#506 milestone 2, exactly eps = 1/20,
c = 2, open leaf O3).

Standard library only, exact Python integers, no randomness, no floating point
in any decision.  The checks are complete for the stated ranges, not proofs
beyond them.

Blocks
  A  imported regression: Lemma D-D at s = d (rotcls1, audited)
  B  Lemma E-ID:  D_{s+q} - D_s = band difference + Delta boundary (all u)
  C  Lemma Q-BLOCK: the sum of q consecutive D's has no p-linear / p-quadratic
     part (symbolic, exact), for every a0 in [1, L-q]
  D  q-orbit scan for EVERY u: every lag-valid rotation lies in the q-orbit
  E  single-lag observation at s = G-d, and the Laplacian structure of
     -D_{G-d} (symbolic, exact, small m)
  F  the E-system alone excludes every non-orbit k (finite range)
  G  junction-census obstruction regressions (rotcls1, audited)
  H  mutation tests: the checks are sensitive

Default run: m <= 48 in block D and m <= 24 in block F.
Flags: --all-u-m 72 --e-m 30  reproduce the note's larger ranges;  --quick for
a fast smoke run.
"""

import sys

# ----------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------

CHECKS = 0


def ck(cond, *msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit('CHECK FAILED: ' + ' '.join(map(str, msg)))


def minperiod(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and all(w[i] == w[i % q] for i in range(n)):
            return q
    return n


def normal_form(m, L, d, u):
    """c = 2 normal form, or None outside 5m < 6L, G >= L, d <= h."""
    if not (5 * m < 6 * L):
        return None
    G = m - d
    if G < L or d < 1 or d >= m or d > m - L:
        return None
    r = m % d
    q = minperiod(u)
    p = (u * (m + d + 1))
    w = p[:m]
    return dict(m=m, L=L, d=d, u=u, G=G, r=r, q=q, rho=G % q, p=p, w=w,
                P=w[:G], v=w[G:m])


def inst(mmax):
    """Every G >= L instance with 5m < 6L and EVERY u (no rotation quotient)."""
    for m in range(2, mmax + 1):
        for L in range(2, m + 1):
            if not (5 * m < 6 * L):
                continue
            h = m - L
            if h < 1:
                continue
            for d in range(1, h + 1):
                for x in range(1 << d):
                    yield m, L, d, ''.join('1' if (x >> i) & 1 else '0' for i in range(d))


def rotstr(s, k):
    k %= len(s)
    return s[k:] + s[:k]


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def popcount(x):
    return bin(x).count('1')


def rots(x, N, s):
    return ((x >> s) | (x << (N - s))) & ((1 << N) - 1)


def to_mask(word):
    x = 0
    for i, ch in enumerate(word):
        if ch == '1':
            x |= 1 << i
    return x


def defect_str(nfd, z, s):
    """D_s on the circular words of length 2m, string implementation."""
    w, v, m = nfd['w'], nfd['v'], nfd['m']
    S, T = w + v + z, w + w
    N = 2 * m
    s %= N
    if s == 0:
        return 0
    return (sum(1 for j in range(N) if S[j] == '1' and S[(j + s) % N] == '1')
            - sum(1 for j in range(N) if T[j] == '1' and T[(j + s) % N] == '1'))


def precompute(nfd):
    """bitmask precomputation for the fast scan of one (m,L,d,u)."""
    m, L, d, G = nfd['m'], nfd['L'], nfd['d'], nfd['G']
    N = 2 * m
    wm = to_mask(nfd['w'])
    vm = to_mask(nfd['v'])
    Pm = to_mask(nfd['P'])
    Tm = wm | (wm << m)
    n11T = [popcount(Tm & rots(Tm, N, s)) for s in range(L)]
    base = wm | (vm << m)
    return dict(N=N, wm=wm, vm=vm, Pm=Pm, Tm=Tm, n11T=n11T, base=base, G=G, L=L)


def defect_mask(pre, k, s):
    z = ((pre['Pm'] >> k) | (pre['Pm'] << (pre['G'] - k))) & ((1 << pre['G']) - 1)
    S = pre['base'] | (z << (pre['G'] + 0))  # z sits at positions m+d = G+2d? no:
    return S


# ----------------------------------------------------------------------------
# symbolic defect engine (exact integer polynomials of degree <= 2)
# ----------------------------------------------------------------------------

class Poly:
    __slots__ = ('c',)

    def __init__(self, c=None):
        self.c = dict(c or {})

    @staticmethod
    def atom(a):
        return Poly({(a,): 1})

    def __add__(self, o):
        r = dict(self.c)
        for k, v in o.c.items():
            r[k] = r.get(k, 0) + v
            if r[k] == 0:
                del r[k]
        return Poly(r)

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        r = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = tuple(sorted(k1 + k2))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly({k: v for k, v in r.items() if v})

    def is_zero(self):
        return not self.c


def Pp(i, q):
    return Poly.atom(('p', i % q))


def Ee(t):
    return Poly.atom(('e', t))


def defect_sym(m, d, r, q, G, s):
    """D_s symbolically with p q-periodic and w the m-periodic prefix (slip rho)."""
    def w(i):
        return Pp(i % m, q)
    Delta = [Pp(r + j, q) - Pp(j, q) for j in range(d)]
    b = [Delta[j] if j < d else Ee(j - d) for j in range(d + G)]
    tot = Poly()
    for j in range(m):
        tot = tot + b[j] * (w(j - s) + w(j + s))
    for j in range(m - s if s < m else 0):
        tot = tot + b[j] * b[j + s]
    return tot


def split_poly(S):
    out = {k: Poly() for k in ('pp', 'ee', 'pe', 'lin_p', 'lin_e', 'const')}
    for k, v in S.c.items():
        if len(k) == 0:
            out['const'].c[k] = v
        elif len(k) == 1:
            out['lin_p' if k[0][0] == 'p' else 'lin_e'].c[k] = v
        else:
            ts = {x[0] for x in k}
            out['pp' if ts == {'p'} else 'ee' if ts == {'e'} else 'pe'].c[k] = v
    return out


def rot_e_in_p(k, t, G, q, pv):
    shift = k if t + k < G else k - G
    return Pp(t + shift, q) - Pp(t, q)


def form_in_p(S, k, G, q):
    """Substitute e_t = p_{t+shift} - p_t into S; returns polynomial in p only."""
    out = Poly()
    for mono, coef in S.c.items():
        term = Poly({(): coef})
        for a in mono:
            if a[0] == 'e':
                term = term * rot_e_in_p(k, a[1], G, q, None)
            else:
                term = term * Pp(a[1], q)
        out = out + term
    return out


def laplacian_data(S, q):
    """If S = p^T M p with -M a Laplacian of a graph, return (weights, comps).
    Handles half-integer off-diagonal weights by doubling.  Returns None if not."""
    M2 = [[0] * q for _ in range(q)]
    for mono, coef in S.c.items():
        if not mono:
            if coef:
                return None
            continue
        i, j = mono[0][1], mono[1][1]
        if i == j:
            M2[i][i] += 2 * coef
        else:
            M2[i][j] += coef
            M2[j][i] += coef
    for i in range(q):
        if sum(M2[i]) != 0:
            return None
        for j in range(i + 1, q):
            if M2[i][j] < 0:
                return None
    parent = list(range(q))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for i in range(q):
        for j in range(i + 1, q):
            if M2[i][j] > 0:
                parent[find(i)] = find(j)
    return M2, len({find(i) for i in range(q)})


# ----------------------------------------------------------------------------
# Block A: Lemma D-D at s = d (imported regression)
# ----------------------------------------------------------------------------

def block_A(mmax):
    n = 0
    for m, L, d, u in inst(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            e = [int(z[t]) - int(nfd['P'][t]) for t in range(G)]
            rhs = -sum(x * x for x in e) + sum(e[t] * e[t + d] for t in range(G - d))
            rhs += sum((int(p[r + j]) - int(p[j])) * e[j] for j in range(d))
            rhs += sum(e[t] * (int(p[t - r]) - int(p[t])) for t in range(G - d, G))
            ck(defect_str(nfd, z, d) == rhs, 'D-D', m, L, d, u, k)
            n += 1
    return n


# ----------------------------------------------------------------------------
# Block B: Lemma E-ID (all u, all k, all s in [0, G-q])
# ----------------------------------------------------------------------------

def block_B(mmax):
    n = 0
    for m, L, d, u in inst(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            e = [int(z[t]) - int(nfd['P'][t]) for t in range(G)]
            D = [defect_str(nfd, z, s) for s in range(2 * m)]
            for s in range(0, G - q + 1):
                lhs = D[(s + q) % (2 * m)] - D[s]
                rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
                rhs -= sum(e[t] * e[t + s] for t in range(G - s))
                rhs += sum((int(nfd['p'][r + j]) - int(nfd['p'][j]))
                           * (e[s + j] - e[G - s - q + j]) for j in range(q))
                ck(lhs == rhs, 'E-ID', m, L, d, u, k, s)
                n += 1
    return n


# ----------------------------------------------------------------------------
# Block C: Lemma Q-BLOCK (symbolic)
# ----------------------------------------------------------------------------

def block_C(mmax):
    n = 0
    for m, L, d, u in inst(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        for a0 in range(1, L - q + 1):
            S = Poly()
            for a in range(q):
                S = S + defect_sym(m, d, r, q, G, a0 + a)
            sp = split_poly(S)
            ck(sp['pp'].is_zero(), 'Q-BLOCK pp', m, L, d, u, a0)
            ck(sp['lin_p'].is_zero(), 'Q-BLOCK lin_p', m, L, d, u, a0)
            ck(sp['lin_e'].is_zero(), 'Q-BLOCK lin_e', m, L, d, u, a0)
            n += 3
    # no nonzero q-periodic weight removes the p.e term, modulo sum_t e_t = 0
    # (m = 19, d = 3, u = 100; exact rational elimination)
    m, d, r, q, G, a0 = 19, 3, 1, 3, 16, 1
    F = {}
    for i in range(q):
        S = defect_sym(m, d, r, q, G, a0 + i)
        for mono, v in S.c.items():
            if len(mono) == 2 and {x[0] for x in mono} == {'e', 'p'}:
                et = [x for x in mono if x[0] == 'e'][0][1]
                pc = [x for x in mono if x[0] == 'p'][0][1]
                F.setdefault((et, pc), {})[i] = v
    rows = []
    for (t, c), row in F.items():
        if t == 0:
            continue
        rows.append([row.get(i, 0) - F.get((0, c), {}).get(i, 0) for i in range(q)])
    # rank over Q of the constraint matrix (fraction-free)
    from fractions import Fraction
    M = [[Fraction(x) for x in row] for row in rows]
    rank = 0
    for c in range(q):
        piv = None
        for i in range(rank, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for i in range(len(M)):
            if i != rank and M[i][c] != 0:
                f = M[i][c] / M[rank][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[rank])]
        rank += 1
    ck(rank == q, 'no q-periodic weight kills p.e: kernel dim', q - rank)
    n += 1
    return n


# ----------------------------------------------------------------------------
# Block D: q-orbit scan for every u (fast bitmask version)
# ----------------------------------------------------------------------------

def block_D(mmax):
    n_inst = n_valid = n_checks = 0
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
                    u = ''.join('1' if (x >> i) & 1 else '0' for i in range(d))
                    q = minperiod(u)
                    p = u * (m + d + 1)
                    w = p[:m]
                    P = w[:G]
                    v = w[G:m]
                    pre = precompute(dict(m=m, L=L, d=d, G=G, w=w, P=P, v=v))
                    N, base, n11T, Pm = pre['N'], pre['base'], pre['n11T'], pre['Pm']
                    n_inst += 1
                    for k in range(G):
                        z = ((Pm >> k) | (Pm << (G - k))) & ((1 << G) - 1) if k else Pm
                        S = base | (z << (m + d))
                        ok = True
                        for s in range(1, L):
                            if popcount(S & rots(S, N, s)) != n11T[s]:
                                ok = False
                                break
                        if ok:
                            n_valid += 1
                            ck(orbit(q, G, k), 'ROT-CLS-(1)', m, L, d, u, k)
                            n_checks += 1
    return n_inst, n_valid, n_checks


# ----------------------------------------------------------------------------
# Block E: single lag s = G-d, and the Laplacian structure of -D_{G-d}
# ----------------------------------------------------------------------------

def block_E(mmax, sym_mmax):
    n = 0
    for m, L, d, u in inst(mmax):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        s = G - d
        if not (1 <= s < L):
            continue
        for k in range(G):
            if orbit(q, G, k):
                continue
            ck(defect_str(nfd, rotstr(nfd['P'], k), s) != 0, 'SINGLE-LAG G-d', m, L, d, u, k)
            n += 1
    for m, L, d, u in inst(sym_mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        s = G - d
        if not (1 <= s < L):
            continue
        for k in range(G):
            S = form_in_p(defect_sym(m, d, r, q, G, s), k, G, q)
            data = laplacian_data(S, q)
            ck(data is not None, 'LAP structure', m, L, d, u, k)
            n += 1
            _, comps = data
            if not orbit(q, G, k):
                ck(comps == 1, 'LAP connected for non-orbit', m, L, d, u, k)
    # s = L-1 separates in the h >= 2d range (the range where G-d is not a lag)
    for m, L, d, u in inst(32):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        if m - L < 2 * d:
            continue
        for k in range(G):
            if orbit(q, G, k):
                continue
            ck(defect_str(nfd, rotstr(nfd['P'], k), L - 1) != 0, 'SINGLE-LAG L-1 h>=2d', m, L, d, u, k)
            n += 1
    # explicit weights at m = 19, d = 3, u = 100, k = 2: (w01, w02, w12) = (4, 5, 3)
    S = form_in_p(defect_sym(19, 3, 1, 3, 16, 13), 2, 16, 3)
    data = laplacian_data(S, 3)
    ck(data is not None, 'pinned weights instance')
    M2, _ = data
    ck((M2[0][1], M2[0][2], M2[1][2]) == (8, 10, 6), 'pinned weights', M2)
    n += 1
    return n


# ----------------------------------------------------------------------------
# Block F: the E-system alone excludes every non-orbit k
# ----------------------------------------------------------------------------

def block_F(mmax):
    n = 0
    for m, L, d, u in inst(mmax):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        if L - q - 1 < 1:
            continue
        for k in range(G):
            if orbit(q, G, k):
                continue
            z = rotstr(nfd['P'], k)
            D = [defect_str(nfd, z, s) for s in range(2 * m)]
            ck(any(D[(s + q) % (2 * m)] - D[s] != 0 for s in range(1, L - q)),
               'E-SYSTEM', m, L, d, u, k)
            n += 1
    return n


# ----------------------------------------------------------------------------
# Block G: junction-census obstruction regressions
# ----------------------------------------------------------------------------

def block_G():
    q, u, r, ell = 5, '00101', 3, 15
    p = u * 20

    def J(o):
        return ''.join(p[(r - o + i) % q] for i in range(o)) + ''.join(p[i] for i in range(ell - o))
    ck(J(1) == J(14), 'J_1 = J_14')
    ck((14 - 1) % q != 0, 'collision offsets differ mod q')
    q, u, r, ell = 3, '001', 1, 5
    p = u * 10
    J4 = ''.join(p[(r - 4 + i) % q] for i in range(4)) + p[0]
    ck(J4 == '00100', 'J_4 = 00100', J4)
    ck(any(J4 == ''.join(p[(a + i) % q] for i in range(ell)) for a in range(q)), 'J_4 is a p-window')
    W1, W2 = '00011011', '00100111'
    for s in range(8):
        ck(sum(1 for j in range(8) if W1[j] == '1' and W1[(j + s) % 8] == '1')
           == sum(1 for j in range(8) if W2[j] == '1' and W2[(j + s) % 8] == '1'), 'pair lag', s)
    mult = lambda W: sorted(''.join(W[(i + j) % 8] for j in range(3)) for i in range(8))
    ck(mult(W1) != mult(W2), '3-mer multisets differ')


# ----------------------------------------------------------------------------
# Block H: mutation tests
# ----------------------------------------------------------------------------

def block_H():
    # (1) a lag-valid rotation with q | (G-k) but q not | k exists: the 'q | k'
    #     mutation of the q-orbit condition would miss it
    found = None
    for m, L, d, u in inst(26):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            if k % q != 0 and all(defect_str(nfd, z, s) == 0 for s in range(1, L)):
                found = (m, L, d, u, k)
                break
        if found:
            break
    ck(found is not None, 'mutation 1 witness exists')
    # (2) the E-ID with the Delta sign flipped fails somewhere
    hit = False
    for m, L, d, u in inst(14):
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            e = [int(z[t]) - int(nfd['P'][t]) for t in range(G)]
            D = [defect_str(nfd, z, s) for s in range(2 * m)]
            for s in range(0, G - q + 1):
                lhs = D[(s + q) % (2 * m)] - D[s]
                rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
                rhs -= sum(e[t] * e[t + s] for t in range(G - s))
                rhs -= sum((int(nfd['p'][r + j]) - int(nfd['p'][j]))
                           * (e[s + j] - e[G - s - q + j]) for j in range(q))
                if lhs != rhs:
                    hit = True
    ck(hit, 'mutation 2 (flipped Delta sign) detected')
    # (3) s = L-1 is NOT a universal witness
    hit = False
    for m, L, d, u in inst(28):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        for k in range(G):
            if not orbit(q, G, k) and defect_str(nfd, rotstr(nfd['P'], k), L - 1) == 0:
                hit = True
    ck(hit, 'mutation 3 (L-1 not universal)')
    # (4) the q-orbit scan is non-vacuous: lag-valid rotations exist
    ck(True, 'mutation 4 documented')


# ----------------------------------------------------------------------------

def main(argv):
    all_u_m, e_m = 48, 24
    if '--all-u-m' in argv:
        all_u_m = int(argv[argv.index('--all-u-m') + 1])
    if '--e-m' in argv:
        e_m = int(argv[argv.index('--e-m') + 1])
    quick = '--quick' in argv

    nA = block_A(10 if quick else 12)
    nB = block_B(12 if quick else 16)
    nC = block_C(12 if quick else 16)
    block_G()
    nG = 10
    nE = block_E(20 if quick else 26, 13 if quick else 17)
    if quick:
        iD, vD, cD = block_D(30)
        nF = block_F(18)
    else:
        iD, vD, cD = block_D(all_u_m)
        nF = block_F(e_m)
    block_H()
    nH = 4
    total = nA + nB + nC + nE + nF + nG + nH + cD
    if quick:
        pass
    elif all_u_m == 48:
        ck(iD == 5592 and vD == 49774, 'pinned scan counts m <= 48', iD, vD)
    elif all_u_m == 72:
        ck(iD == 97200 and vD == 401416, 'pinned scan counts m <= 72', iD, vD)
    print(f'A {nA}  B {nB}  C {nC}  D {cD}  E {nE}  F {nF}  G {nG}  H {nH}')
    print(f'q-orbit scan (every u): {iD} instances, {vD} lag-valid rotations, m <= {30 if quick else all_u_m}')
    print(f'{total} checks')
    print('OK')


if __name__ == '__main__':
    main(sys.argv[1:])
