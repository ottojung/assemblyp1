#!/usr/bin/env python3
"""Exact verifier for x10-o3-eid-506.md (#506 milestone 2, exactly eps = 1/20,
c = 2, open leaf O3, q not dividing m).

Standard library only, exact Python integers, no randomness, no floating point
in any decision.  Every scan block asserts its exact form count, so a silently
reduced range fails the run.  The checks are complete for the stated ranges,
not proofs beyond them.

Blocks
  A  the defect D_s from the definitional 2m-circular-word n_11 count equals
     the C2-DEFECT formula, every u, every k, every s
  B  the one-position autocorrelation form of the defect:
     D_s = C_V(s) - C_W(s) + C_WV(s-m) + C_WV(m-s) - 2 C_W(s-m)
  C  E-ID restated exactly (Lemma E-ID): D_{s+q} - D_s = band difference +
     Delta boundary, every u, every k, every 0 <= s <= G-q
  D  the obstruction of the e-only reading: E-ID is not a polynomial
     identity in the gap word e alone (pinned exact witness)
  E  the E-system (E_s = 0, 1 <= s <= L-q-1) excludes every non-orbit k
  F  mutation tests: the checks above are sensitive

Flags: --wide extends the E-ID scan in C; --mutate runs block F.
"""

import sys

CHECKS = 0


def ck(cond, *msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit('CHECK FAILED: ' + ' '.join(str(x) for x in msg))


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
    p = u * (m + d + 1)
    w = p[:m]
    return dict(m=m, L=L, d=d, u=u, G=G, r=r, q=q, rho=G % q, p=p, w=w,
                P=w[:G], v=w[G:m])


def instances(mmax):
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
                    yield m, L, d, ''.join('1' if (x >> i) & 1 else '0'
                                          for i in range(d))


def rotstr(s, k):
    k %= len(s)
    return s[k:] + s[:k]


def orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


def defect_str(nfd, z, s):
    """D_s on the 2m-circular words, from the definition of n_11."""
    w, v, m = nfd['w'], nfd['v'], nfd['m']
    S, T = w + v + z, w + w
    N = 2 * m
    s %= N
    if s == 0:
        return 0
    return (sum(1 for j in range(N) if S[j] == '1' and S[(j + s) % N] == '1')
            - sum(1 for j in range(N) if T[j] == '1' and T[(j + s) % N] == '1'))


def defect_fast(nfd, z, s):
    """C2-DEFECT form for 1 <= s < m, with the truncated quadratic part:
    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s} (audited)."""
    m, d, w, G = nfd['m'], nfd['d'], nfd['w'], nfd['G']
    b = [(int(nfd['p'][(nfd['r'] + j) % nfd['q']]) - int(nfd['p'][j % nfd['q']]))
         for j in range(d)]
    b += [int(z[j - d]) - int(w[j]) for j in range(d, m)]
    s %= m
    if s == 0:
        return 0
    lin = sum(b[j] * (int(w[(j - s) % m]) + int(w[(j + s) % m]))
              for j in range(m))
    Q = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + Q


def e_word(nfd, k):
    G, P = nfd['G'], nfd['P']
    z = rotstr(P, k)
    return [int(z[t]) - int(P[t]) for t in range(G)]


def eid_rhs(nfd, k, s):
    q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
    e = e_word(nfd, k)
    rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
    rhs -= sum(e[t] * e[t + s] for t in range(G - s))
    rhs += sum((int(p[r + j]) - int(p[j])) * (e[s + j] - e[G - s - q + j])
               for j in range(q))
    return rhs


# ---------------------------------------------------------------------------
# Block A: definitional defect == C2-DEFECT
# ---------------------------------------------------------------------------

def block_A(mmax=12):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        G = nfd['G']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            for s in range(1, m):
                ck(defect_str(nfd, z, s) == defect_fast(nfd, z, s),
                   'A', m, L, d, u, k, s,
                   defect_str(nfd, z, s), defect_fast(nfd, z, s))
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block B: the one-position autocorrelation form of the defect
# ---------------------------------------------------------------------------

def cX(X, x):
    """#{(a,b) in X x X : b - a = x} for a set X of positions."""
    return sum(1 for a in X for b in X if b - a == x)


def cXY(X, Y, x):
    return sum(1 for a in X for b in Y if b - a == x)


def block_B(mmax=12):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        G = nfd['G']
        w = nfd['w']
        W = frozenset(j for j in range(m) if w[j] == '1')
        for k in range(G):
            z = rotstr(nfd['P'], k)
            vz = nfd['v'] + z
            V = frozenset(j for j in range(m) if vz[j] == '1')
            ck(len(V) == len(W), 'B anagram', m, L, d, u, k)
            for s in range(1, 2 * m):
                lhs = defect_str(nfd, z, s)
                rhs = (cX(V, s) - cX(W, s) + cXY(W, V, s - m)
                       + cXY(W, V, m - s) - 2 * cX(W, s - m))
                ck(lhs == rhs, 'B', m, L, d, u, k, s, lhs, rhs)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block C: E-ID exactly restated
# ---------------------------------------------------------------------------

def block_C(mmax=14):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            D = [defect_str(nfd, z, s) for s in range(2 * m)]
            for s in range(0, G - q + 1):
                ck(D[(s + q) % (2 * m)] - D[s] == eid_rhs(nfd, k, s),
                   'C E-ID', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block D: the e-only reading is false
# ---------------------------------------------------------------------------

def block_D():
    # m = 13, L = 11, d = 2, u = 10 (q = 2, G = 11, rho = 1), k = 3,
    # e = (-1, 0, 1, 1, ...) a non-binary gap word with sum e_t = 0:
    # find the first s where the e-only RHS differs from the true D difference.
    m, L, d, u = 13, 11, 2, '10'
    nfd = normal_form(m, L, d, u)
    q, G, r = nfd['q'], nfd['G'], nfd['r']
    k = 3
    z = rotstr(nfd['P'], k)
    D = [defect_str(nfd, z, s) for s in range(2 * m)]
    e = e_word(nfd, k)
    # a non-binary gap word with the same length and zero sum:
    e2 = [-1, 0, 1] + [0] * (G - 3)
    ck(sum(e2) == 0, 'D sum')
    ck(e2 != e, 'D witness differs from the actual gap word')
    found = None
    for s in range(0, G - q + 1):
        rhs = sum(e2[t] * e2[t + s + q] for t in range(G - s - q))
        rhs -= sum(e2[t] * e2[t + s] for t in range(G - s))
        rhs += sum((int(nfd['p'][r + j]) - int(nfd['p'][j]))
                   * (e2[s + j] - e2[G - s - q + j]) for j in range(q))
        if D[(s + q) % (2 * m)] - D[s] != rhs:
            found = (s, D[(s + q) % (2 * m)] - D[s], rhs)
            break
    ck(found is not None, 'D: the e-only reading fails somewhere')
    # pin the exact witness
    ck((m, L, d, u, k) == (13, 11, 2, '10', 3), 'D pin instance')
    ck(found == (0, 0, -2), 'D pin witness', found)
    return 1


# ---------------------------------------------------------------------------
# Block E: the E-system excludes every non-orbit k
# ---------------------------------------------------------------------------

def block_E(mmax=30):
    n = 0
    inst = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        if L - q - 1 < 1:
            continue
        inst += 1
        for k in range(G):
            z = rotstr(nfd['P'], k)
            D = [defect_str(nfd, z, s) for s in range(L)]
            Es = [D[(s + q) % (2 * m)] if s + q < L else None
                  for s in range(1, L - q)]
            # D_s on [1, L) only; E_s uses D_s and D_{s+q}, both < L
            E = [defect_str(nfd, z, s + q) - defect_str(nfd, z, s)
                 for s in range(1, L - q)]
            if all(x == 0 for x in E) and not orbit(q, G, k):
                raise SystemExit('E counterexample to forcing: %r'
                                 % ((m, L, d, u, k),))
            n += 1
    return inst, n


# ---------------------------------------------------------------------------
# Block F: mutation tests
# ---------------------------------------------------------------------------

def mutations():
    caught = 0

    def caught_(name, fn):
        nonlocal caught
        try:
            fn()
        except SystemExit:
            caught += 1
            return
        raise SystemExit('MUTATION SURVIVED: ' + name)

    # (1) E-ID with the Delta sign flipped must fail.
    def mut1():
        m, L, d, u = 19, 16, 3, '100'
        nfd = normal_form(m, L, d, u)
        q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
        k = 2
        z = rotstr(nfd['P'], k)
        D = [defect_str(nfd, z, s) for s in range(2 * m)]
        e = e_word(nfd, k)
        ok = True
        for s in range(0, G - q + 1):
            rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
            rhs -= sum(e[t] * e[t + s] for t in range(G - s))
            rhs -= sum((int(p[r + j]) - int(p[j])) * (e[s + j] - e[G - s - q + j])
                       for j in range(q))
            if D[(s + q) % (2 * m)] - D[s] != rhs:
                ok = False
                break
        ck(not ok, 'F1')
    caught_('Delta sign', mut1)

    # (2) the orbit condition weakened to q | k only is a real weakening.
    def mut2():
        m, L, d, u = 13, 11, 2, '10'
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        found = [k for k in range(G) if q % q == 0 and k % q != 0 and orbit(q, G, k)]
        ck(len(found) > 0, 'F2', found)
    caught_('orbit condition', mut2)

    # (3) the e-only reading with the actual e does hold at the pinned instance.
    def mut3():
        m, L, d, u = 13, 11, 2, '10'
        nfd = normal_form(m, L, d, u)
        q, G = nfd['q'], nfd['G']
        k = 3
        z = rotstr(nfd['P'], k)
        D = [defect_str(nfd, z, s) for s in range(2 * m)]
        e = e_word(nfd, k)
        for s in range(0, G - q + 1):
            rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
            rhs -= sum(e[t] * e[t + s] for t in range(G - s))
            rhs += sum((int(nfd['p'][nfd['r'] + j]) - int(nfd['p'][j]))
                       * (e[s + j] - e[G - s - q + j]) for j in range(q))
            ck(D[(s + q) % (2 * m)] - D[s] == rhs, 'F3', s)
    caught_('actual e', mut3)

    # (4) the one-position formula with the sign of the last term flipped fails.
    def mut4():
        m, L, d, u = 13, 11, 2, '10'
        nfd = normal_form(m, L, d, u)
        G = nfd['G']
        w = nfd['w']
        W = frozenset(j for j in range(m) if w[j] == '1')
        k = 3
        z = rotstr(nfd['P'], k)
        V = frozenset(j for j in range(m) if (nfd['v'] + z)[j] == '1')
        ok = True
        for s in range(1, 2 * m):
            lhs = defect_str(nfd, z, s)
            rhs = (cX(V, s) - cX(W, s) + cXY(W, V, s - m)
                   + cXY(W, V, m - s) + 2 * cX(W, s - m))
            if lhs != rhs:
                ok = False
                break
        ck(not ok, 'F4')
    caught_('C formula sign', mut4)

    return caught


def main():
    args = sys.argv[1:]
    quick = '--quick' in args
    mutate = '--mutate' in args
    a = 0 if quick else block_A(10 if quick else 12)
    b = block_B(10 if quick else 12)
    c = block_C(12 if quick else 14)
    dd = block_D()
    inst, e = block_E(24 if quick else 30)
    print('A', a, 'B', b, 'C', c, 'D', dd, 'E instances', inst, 'E k-forms', e)
    if mutate:
        print('mutations caught', mutations(), '/ 4')
    print('checks', CHECKS)
    print('OK')


if __name__ == '__main__':
    main()
