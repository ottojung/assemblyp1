#!/usr/bin/env python3
"""Exact verifier for x10-o3-eid-506.md (#506 milestone 2, exactly eps = 1/20,
c = 2, open leaf O3, q not dividing m).

Standard library only, exact Python integers, no randomness, no floating point
in any decision.  Every scan block asserts its exact form count at the end of
main(), so a silently reduced range fails the run.  The checks are complete for
the stated ranges, not proofs beyond them.

Blocks
  A   the defect D_s from the definitional 2m-circular-word n_11 count equals
      the C2-DEFECT formula for 1 <= s < m, every u, every k
  B   Lemma POS-CORR: D_s = C_V(s) - C_W(s) + C_WV(s-m) + C_WV(m-s) - 2 C_W(s-m)
  C   Lemma E-ID restated exactly: D_{s+q} - D_s = band difference +
      Delta boundary, every u, every k, every 0 <= s <= G-q
  C2  Lemma E-RHO0 (= E-ID for rho = 0): E_s = -sum_c e_c e_{c+s}
  D   the obstruction of the e-only reading (pinned exact witness)
  E   the E-system scan: no non-orbit k has E_s = 0 for every
      1 <= s <= L-q-1  (every u; the fast exact correlation defect)
  F   the flat-word lemma behind E-FORCE at rho = 0: a binary e with
      sum e_c = 0 and all autocorrelations 0 (s = 1..q-1) is e = 0
  G   mutation tests: the checks are sensitive

Flags: --wide extends block E to m <= 50; --mutate runs block G.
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


def b_word(nfd, z):
    m, d, w, q, r, p = (nfd['m'], nfd['d'], nfd['w'], nfd['q'], nfd['r'],
                       nfd['p'])
    return ([int(p[(r + j) % q]) - int(p[j % q]) for j in range(d)]
            + [int(z[j - d]) - int(w[j]) for j in range(d, m)])


def defect_fast(nfd, z, s):
    """C2-DEFECT form for 1 <= s < m, with the truncated quadratic part:
    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}."""
    m, w = nfd['m'], nfd['w']
    b = b_word(nfd, z)
    if not (1 <= s < m):
        raise ValueError('defect_fast only for 1 <= s < m')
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
                   'A', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block B: Lemma POS-CORR
# ---------------------------------------------------------------------------

def cX(X, x):
    return sum(1 for a in X for b in X if b - a == x)


def cXY(X, Y, x):
    return sum(1 for a in X for b in Y if b - a == x)


def block_B(mmax=12):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        G = nfd['G']
        W = frozenset(j for j in range(m) if nfd['w'][j] == '1')
        for k in range(G):
            z = rotstr(nfd['P'], k)
            vz = nfd['v'] + z
            V = frozenset(j for j in range(m) if vz[j] == '1')
            ck(len(V) == len(W), 'B anagram', m, L, d, u, k)
            for s in range(1, 2 * m):
                rhs = (cX(V, s) - cX(W, s) + cXY(W, V, s - m)
                       + cXY(W, V, m - s) - 2 * cX(W, s - m))
                ck(defect_str(nfd, z, s) == rhs, 'B', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block C: Lemma E-ID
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
# Block C2: Lemma E-RHO0 (= E-ID at rho = 0)
# ---------------------------------------------------------------------------

def block_C2(mmax=20):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        if nfd['rho'] != 0:
            continue
        q, G = nfd['q'], nfd['G']
        for k in range(G):
            z = rotstr(nfd['P'], k)
            e = e_word(nfd, k)
            for s in range(1, L - q):
                ck((defect_str(nfd, z, s + q) - defect_str(nfd, z, s))
                   == -sum(e[c] * e[(c + s) % q] for c in range(q)),
                   'C2 E-RHO0', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block D: the e-only reading is false
# ---------------------------------------------------------------------------

def block_D():
    m, L, d, u = 13, 11, 2, '10'
    nfd = normal_form(m, L, d, u)
    q, G, r = nfd['q'], nfd['G'], nfd['r']
    k = 3
    z = rotstr(nfd['P'], k)
    D = [defect_str(nfd, z, s) for s in range(2 * m)]
    e = e_word(nfd, k)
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
    ck(found == (0, 0, -2), 'D pin witness', found)
    return 1


# ---------------------------------------------------------------------------
# Block E: the E-system scan (fast exact correlation defect)
# ---------------------------------------------------------------------------

def corr_circ(pa, pb, m):
    out = {}
    for a in pa:
        for b in pb:
            x = (b - a) % m
            out[x] = out.get(x, 0) + 1
    return out


def corr_lin(pa, pb):
    out = {}
    for a in pa:
        for b in pb:
            x = b - a
            out[x] = out.get(x, 0) + 1
    return out


def block_E(mmax=40):
    """Every u, every non-orbit k: some E_s is nonzero.  The defect is
    D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s} with
    w read m-periodically (circular linear correlation) and the quadratic
    part truncated (ordinary correlation)."""
    inst = 0
    forms = 0
    for m, L, d, u in instances(mmax):
        nfd = normal_form(m, L, d, u)
        q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
        if L - q - 1 < 1:
            continue
        inst += 1
        w = nfd['w']
        Wp = [j for j in range(m) if w[j] == '1']
        for k in range(G):
            if orbit(q, G, k):
                continue
            z = rotstr(nfd['P'], k)
            bp, bn = [], []
            for j in range(d):
                val = int(p[(r + j) % q]) - int(p[j % q])
                if val > 0:
                    bp.append(j)
                elif val < 0:
                    bn.append(j)
            for j in range(d, m):
                val = int(z[j - d]) - int(w[j])
                if val > 0:
                    bp.append(j)
                elif val < 0:
                    bn.append(j)
            cbpb = corr_lin(bp, bp)
            cbnb = corr_lin(bn, bn)
            cpbn = corr_lin(bp, bn)
            cbpw = corr_circ(bp, Wp, m)
            cbnw = corr_circ(bn, Wp, m)

            def D(s):
                if s == 0:
                    return 0
                lin = (cbpw.get((-s) % m, 0) - cbnw.get((-s) % m, 0)
                       + cbpw.get(s, 0) - cbnw.get(s, 0))
                Q = (cbpb.get(s, 0) - cpbn.get(s, 0)
                     - cpbn.get(-s, 0) + cbnb.get(s, 0))
                return lin + Q

            ck(not all(D(s + q) - D(s) == 0 for s in range(1, L - q)),
               'E non-orbit E-system solution', m, L, d, u, k)
            if m <= 20:
                # the fast correlation defect is the definitional one
                for s in range(1, L):
                    ck(D(s) == defect_str(nfd, z, s), 'E defect', m, L, d, u,
                       k, s)
            for s in range(1, L - q):
                forms += 1
    return inst, forms


# ---------------------------------------------------------------------------
# Block F: the flat-word lemma behind E-FORCE at rho = 0
# ---------------------------------------------------------------------------

def block_F(qmax=12):
    n = 0
    for q in range(2, qmax + 1):
        for x in range(1 << q):
            e = [(x >> c) & 1 for c in range(q)]
            if sum(e) != 0:
                continue
            if any(sum(e[c] * e[(c + s) % q] for c in range(q)) != 0
                   for s in range(1, q)):
                continue
            ck(all(v == 0 for v in e), 'F flat word', q, x)
            n += 1
    return n


# ---------------------------------------------------------------------------
# Block R: the ring form equivalent to E-ID
# ---------------------------------------------------------------------------

def _poly_mul(a, b):
    r = {}
    for i, vi in a.items():
        for j, vj in b.items():
            r[i + j] = r.get(i + j, 0) + vi * vj
    return {k: v for k, v in r.items() if v}


def _poly_add(a, b, sgn=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + sgn * v
        if r[k] == 0:
            del r[k]
    return r


def _poly_shift(a, n):
    return {k + n: v for k, v in a.items()}


def _poly_inv(a):
    return {-k: v for k, v in a.items()}


def block_R():
    """For every pinned instance: with A the ring defect
    A(x) = (1+x^m)(b w^- + b^- w) + b b^-, E(x) = sum_{t<G} e_t x^t and
    Delta(x) = sum_{c<q} Delta_c x^c, the identity
        [x^t](x^q-1)(A - E E^-) = [x^t](x^G E^- Delta - x^q E Delta^-)
    holds for every t in [q,G].  This is exactly equivalent to Lemma E-ID
    (same coefficients, algebraic rearrangement) and is the concrete target
    for a hand proof."""
    pins = [(19, 16, 3, '100', 2), (23, 20, 3, '011', 19), (14, 12, 2, '01', 1)]
    n = 0
    for m, L, d, u, k in pins:
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        w = {x: int(nfd['p'][x % q]) for x in range(m)}
        P = [int(nfd['P'][x]) for x in range(G)]
        z = [P[(a + k) % G] for a in range(G)]
        b = {}
        for j in range(d):
            val = int(nfd['p'][(r + j) % q]) - int(nfd['p'][j % q])
            if val:
                b[j] = val
        for j in range(d, m):
            val = z[j - d] - int(nfd['w'][j])
            if val:
                b[j] = val
        E = {t: z[t] - P[t] for t in range(G) if z[t] != P[t]}
        Delta = {c: int(nfd['p'][(r + c) % q]) - int(nfd['p'][c % q])
                 for c in range(q)}
        one_xm = _poly_add({0: 1}, {m: 1})
        A = _poly_add(_poly_mul(one_xm, _poly_add(_poly_mul(b, _poly_inv(w)),
                                                _poly_mul(_poly_inv(b), w))),
                      _poly_mul(b, _poly_inv(b)))
        K = _poly_add({q: 1}, {0: -1})
        Z = _poly_mul(K, _poly_add(A, _poly_mul(E, _poly_inv(E)), -1))
        target = _poly_add(_poly_mul(_poly_shift(_poly_inv(E), G), Delta),
                           _poly_mul(_poly_shift(_poly_mul(E, _poly_inv(Delta)), q),
                                     {0: 1}), -1)
        for t in range(q, G + 1):
            ck(Z.get(t, 0) == target.get(t, 0), 'R ring E-ID', m, L, d, u, k, t)
            n += 1
    return n


# ---------------------------------------------------------------------------
# Block G: mutation tests
# ---------------------------------------------------------------------------

def mutations():
    caught = 0

    def expect_failure(name, fn):
        nonlocal caught
        try:
            fn()
        except SystemExit:
            caught += 1
            return
        raise SystemExit('MUTATION SURVIVED: ' + name)

    # (1) E-ID with the Delta sign flipped: the same check must fail.
    def mut1():
        m, L, d, u, k = 13, 11, 2, '10', 1
        nfd = normal_form(m, L, d, u)
        q, G, r, p = nfd['q'], nfd['G'], nfd['r'], nfd['p']
        z = rotstr(nfd['P'], k)
        D = [defect_str(nfd, z, s) for s in range(2 * m)]
        e = e_word(nfd, k)
        ok = True
        for s in range(0, G - q + 1):
            rhs = sum(e[t] * e[t + s + q] for t in range(G - s - q))
            rhs -= sum(e[t] * e[t + s] for t in range(G - s))
            rhs -= sum((int(p[r + j]) - int(p[j]))
                       * (e[s + j] - e[G - s - q + j]) for j in range(q))
            if D[(s + q) % (2 * m)] - D[s] != rhs:
                ok = False
                break
        ck(ok, 'G1 the flipped E-ID fails')
    expect_failure('Delta sign', mut1)

    # (2) POS-CORR with the last coefficient -2 changed to -1.
    def mut2():
        m, L, d, u, k = 13, 11, 2, '10', 3
        nfd = normal_form(m, L, d, u)
        G = nfd['G']
        W = frozenset(j for j in range(m) if nfd['w'][j] == '1')
        z = rotstr(nfd['P'], k)
        V = frozenset(j for j in range(m) if (nfd['v'] + z)[j] == '1')
        for s in range(1, 2 * m):
            rhs = (cX(V, s) - cX(W, s) + cXY(W, V, s - m)
                   + cXY(W, V, m - s) - cX(W, s - m))
            ck(defect_str(nfd, z, s) == rhs, 'G2 POS-CORR with -1', s)
    expect_failure('POS-CORR coefficient', mut2)

    # (3) E-RHO0 with the autocorrelation sign flipped.
    def mut3():
        m, L, d, u, k = 14, 12, 2, '01', 1
        nfd = normal_form(m, L, d, u)
        q = nfd['q']
        z = rotstr(nfd['P'], k)
        e = e_word(nfd, k)
        for s in range(1, L - q):
            ck((defect_str(nfd, z, s + q) - defect_str(nfd, z, s))
               == sum(e[c] * e[(c + s) % q] for c in range(q)),
               'G3 E-RHO0 with the sign flipped', s)
    expect_failure('E-RHO0 sign', mut3)

    # (4) the E-system range cannot be extended down to s = 0: D_q != 0.
    def mut4():
        m, L, d, u, k = 23, 20, 3, '011', 19
        nfd = normal_form(m, L, d, u)
        z = rotstr(nfd['P'], k)
        ck(defect_str(nfd, z, nfd['q']) == 0, 'G4 D_q')
    expect_failure('E-system at s = 0', mut4)

    # (5) the truncated quadratic part: with the circular sum the pinned
    #     instance (23,20,3,'011',19) has D_s = 0 for every s, so the
    #     E-system would falsely hold at a non-orbit k.
    def mut5():
        m, L, d, u, k = 23, 20, 3, '011', 19
        nfd = normal_form(m, L, d, u)
        b = b_word(nfd, rotstr(nfd['P'], k))
        w = nfd['w']

        def D_circ(s):
            lin = sum(b[j] * (int(w[(j - s) % m]) + int(w[(j + s) % m]))
                      for j in range(m))
            return lin + sum(b[j] * b[(j + s) % m] for j in range(m))

        for s in range(1, L - nfd['q']):
            ck(D_circ(s + nfd['q']) - D_circ(s) != 0,
               'G5 circular-Q E-system holds at a non-orbit k', s)
    expect_failure('truncated quadratic part', mut5)

    # (6) the e-only witness: with e2 instead of the actual e the E-ID check
    #     fails (the actual e passes, block C).
    def mut6():
        m, L, d, u, k = 13, 11, 2, '10', 3
        nfd = normal_form(m, L, d, u)
        q, G, r = nfd['q'], nfd['G'], nfd['r']
        z = rotstr(nfd['P'], k)
        D = [defect_str(nfd, z, s) for s in range(2 * m)]
        e2 = [-1, 0, 1] + [0] * (G - 3)
        for s in range(0, G - q + 1):
            rhs = sum(e2[t] * e2[t + s + q] for t in range(G - s - q))
            rhs -= sum(e2[t] * e2[t + s] for t in range(G - s))
            rhs += sum((int(nfd['p'][r + j]) - int(nfd['p'][j]))
                       * (e2[s + j] - e2[G - s - q + j]) for j in range(q))
            ck(D[(s + q) % (2 * m)] - D[s] == rhs, 'G6 e2 passes', s)
    expect_failure('e-only witness', mut6)

    return caught


def main():
    args = sys.argv[1:]
    wide = '--wide' in args
    mutate = '--mutate' in args

    a = block_A(12)
    b = block_B(12)
    c = block_C(18)
    c2 = block_C2(24)
    dd = block_D()
    inst, forms = block_E(50 if wide else 40)
    f = block_F(12)
    rr = block_R()

    # exact form counts, pinned: a silently reduced range fails here
    if not wide:
        ck(a == 902, 'A count', a)
        ck(b == 1906, 'B count', b)
        ck(c == 10300, 'C count', c)
        ck(c2 == 40172, 'C2 count', c2)
        ck(inst == 2148, 'E instances', inst)
        ck(forms == 649180, 'E k-forms', forms)
        ck(f == 11, 'F count', f)
        ck(rr == 43, 'R count', rr)
    print('A', a, 'B', b, 'C', c, 'C2', c2, 'D', dd,
          'E instances', inst, 'E k-forms', forms, 'F', f, 'R', rr)
    if mutate:
        caught = mutations()
        ck(caught == 6, 'mutations caught', caught)
        print('mutations caught', caught, '/ 6')
    print('checks', CHECKS)
    print('OK')


if __name__ == '__main__':
    main()
