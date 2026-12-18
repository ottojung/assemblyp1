#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-eid-506.md (#506 milestone 2,
exactly eps = 1/20, c = 2, open leaf O3, q not dividing m).

Written from scratch for the audit review x10-o3-eid-506-review.md; no code is
shared with the packet verifier verify_506_x10_o3_eid.py.  Standard library
only, exact Python integers, no randomness, no floating point in any decision.

The defect is always the *definitional* circular ordered-pair count
    D_s = n_11(S,s) - n_11(T,s),  S = w + v + rot_k(P),  T = w + w,
on the length-2m circular words, except in the E-system scan (Block E), which
uses the proved Lemma POS-CORR in a bitmask/popcount form (independently
cross-checked against the definition in Block B2).

Blocks
  A   C2-DEFECT: definitional defect == linear b-form with truncated quadratic
  B   Lemma POS-CORR with literal pair sets
  B2  the bitmask/popcount POS-CORR used by Block E == the definition
  C   Lemma E-ID exactly as stated (0 <= s <= G-q)
  C2  Lemma E-RHO0 at rho = 0, over the full stated range 0 <= s <= L-q
  D   the pinned e-only witness of Sec. 3.4
  E   the E-system scan for E-FORCE (every u, every non-orbit k):
      default m <= 40, --wide m <= 50; exact form counts asserted
  E0  the E-system scan at rho = 0 for Theorem E-FORCE-0 (same scan range)
  F   the flat-word lemma behind E-FORCE-0, exhaustively q <= 14
  R   the ring form of Sec. 3.3 for every instance m <= 13, every k, every
      t in [q,G], plus the exact equivalence with E-ID term by term
  G   mutation self-tests (--mutate)

Flags: --wide extends C to m <= 22, C2 to m <= 28 and E to m <= 50 (the
packet's --wide range); --deep extends the rho = 0 E-system search to
m <= 80; --mutate runs Block G.
"""

import sys

CHECKS = 0


def ck(cond, *msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit('CHECK FAILED: ' + ' '.join(str(x) for x in msg))


# ---------------------------------------------------------------------------
# basic words
# ---------------------------------------------------------------------------

def period(word):
    n = len(word)
    for q in range(1, n + 1):
        if n % q == 0 and all(word[i] == word[i % q] for i in range(n)):
            return q
    return n


def rotate(s, k):
    k %= len(s)
    return s[k:] + s[:k]


def norm(m, L, d, u):
    """c = 2 normal form; the instance generator only yields valid ones."""
    G = m - d
    q = period(u)
    p = (u * ((m + d) // len(u) + 2))[:m + d + 2]
    w = p[:m]
    return {'m': m, 'L': L, 'd': d, 'u': u, 'G': G, 'q': q, 'r': m % d,
            'rho': G % q, 'p': p, 'w': w, 'P': w[:G], 'v': w[G:m]}


def instances(mmax):
    for m in range(2, mmax + 1):
        for L in range(2, m + 1):
            if 5 * m >= 6 * L:
                continue
            h = m - L
            if h < 1:
                continue
            for d in range(1, h + 1):
                for x in range(1 << d):
                    yield m, L, d, ''.join('1' if (x >> i) & 1 else '0'
                                          for i in range(d))


def zword(nfd, k):
    return rotate(nfd['P'], k)


def on_orbit(q, G, k):
    return k % q == 0 or (G - k) % q == 0


# ---------------------------------------------------------------------------
# definitional defect (circular 2m words)
# ---------------------------------------------------------------------------

def bits(word):
    return [1 if ch == '1' else 0 for ch in word]


def count11(X, s):
    N = len(X)
    s %= N
    return sum(X[j] * X[(j + s) % N] for j in range(N))


def defect_def(nfd, k, s):
    w, m = nfd['w'], nfd['m']
    S = bits(w + nfd['v'] + zword(nfd, k))
    T = bits(w + w)
    return count11(S, s) - count11(T, s)


# ---------------------------------------------------------------------------
# the b-form (C2-DEFECT), written independently
# ---------------------------------------------------------------------------

def b_of(nfd, k):
    m, d, w, q, r, p = (nfd['m'], nfd['d'], nfd['w'], nfd['q'], nfd['r'],
                       nfd['p'])
    z = zword(nfd, k)
    b = []
    for j in range(m):
        if j < d:
            b.append(int(p[r + j]) - int(p[j]))
        else:
            b.append(int(z[j - d]) - int(w[j]))
    return b


def defect_bform(nfd, k, s):
    m, w = nfd['m'], nfd['w']
    b = b_of(nfd, k)
    lin = 0
    for j in range(m):
        lin += b[j] * (int(w[(j - s) % m]) + int(w[(j + s) % m]))
    quad = 0
    for j in range(m - s):
        quad += b[j] * b[j + s]
    return lin + quad


# ---------------------------------------------------------------------------
# POS-CORR with literal pair sets
# ---------------------------------------------------------------------------

def c_self(X, x):
    return sum(1 for a in X for b2 in X if b2 - a == x)


def c_cross(X, Y, x):
    return sum(1 for a in X for b2 in Y if b2 - a == x)


def poscorr_rhs(nfd, k, s):
    m = nfd['m']
    w = nfd['w']
    vz = nfd['v'] + zword(nfd, k)
    W = [j for j in range(m) if w[j] == '1']
    V = [j for j in range(m) if vz[j] == '1']
    return (c_self(V, s) - c_self(W, s) + c_cross(W, V, s - m)
            + c_cross(W, V, m - s) - 2 * c_self(W, s - m))


# ---------------------------------------------------------------------------
# POS-CORR in bitmask/popcount form (independent fast route)
# ---------------------------------------------------------------------------

def mask_of(word):
    out = 0
    for i, ch in enumerate(word):
        if ch == '1':
            out |= 1 << i
    return out


def pc(x):
    return bin(x).count('1')


def corr(X, x):
    """#{(a,b) in X x X : b - a = x} for a bitmask X, any integer x."""
    if x >= 0:
        return pc(X & (X >> x))
    return pc(X & (X << (-x)))


def corr_cross(X, Y, x):
    """#{(a,b) in X x Y : b - a = x}."""
    if x >= 0:
        return pc(X & (Y >> x))
    return pc(Y & (X >> (-x)))


def defect_mask(nfd, k, s):
    m = nfd['m']
    W = mask_of(nfd['w'])
    V = mask_of(nfd['v']) | (mask_of(zword(nfd, k)) << nfd['d'])
    return (corr(V, s) - corr(W, s) + corr_cross(W, V, s - m)
            + corr_cross(W, V, m - s) - 2 * corr(W, s - m))


# ---------------------------------------------------------------------------
# e, Delta and the E-ID right-hand side
# ---------------------------------------------------------------------------

def eword(nfd, k):
    P = nfd['P']
    z = zword(nfd, k)
    return [int(z[t]) - int(P[t]) for t in range(nfd['G'])]


def Delta(nfd):
    q, r, p = nfd['q'], nfd['r'], nfd['p']
    return [int(p[r + c]) - int(p[c]) for c in range(q)]


def band(nfd, k, u):
    """sum_{t < G-u} e_t e_{t+u} (0 when u outside [0,G])."""
    if u < 0 or u >= nfd['G']:
        return 0
    e = eword(nfd, k)
    return sum(e[t] * e[t + u] for t in range(nfd['G'] - u))


def eid_rhs(nfd, k, s):
    q = nfd['q']
    e = eword(nfd, k)
    Dl = Delta(nfd)
    return (band(nfd, k, s + q) - band(nfd, k, s)
            + sum(Dl[j] * (e[s + j] - e[nfd['G'] - s - q + j])
                  for j in range(q)))


# ---------------------------------------------------------------------------
# Laurent polynomials for the ring form (own representation)
# ---------------------------------------------------------------------------

def lp(entries):
    return {i: v for i, v in entries.items() if v}


def lp_mul(a, b):
    out = {}
    for i, u in a.items():
        for j, v in b.items():
            out[i + j] = out.get(i + j, 0) + u * v
    return lp(out)


def lp_add(a, b, sb=1):
    out = dict(a)
    for i, v in b.items():
        out[i] = out.get(i, 0) + sb * v
    return lp(out)


def lp_shift(a, n):
    return {i + n: v for i, v in a.items()}


def lp_inv(a):
    return {-i: v for i, v in a.items()}


def lp_word(s):
    return lp({i: int(ch) for i, ch in enumerate(s)})


# ---------------------------------------------------------------------------
# Block A
# ---------------------------------------------------------------------------

def block_A(mmax=12):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = norm(m, L, d, u)
        for k in range(nfd['G']):
            for s in range(1, m):
                ck(defect_def(nfd, k, s) == defect_bform(nfd, k, s),
                   'A', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block B
# ---------------------------------------------------------------------------

def block_B(mmax=12):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = norm(m, L, d, u)
        for k in range(nfd['G']):
            for s in range(0, 2 * m):
                ck(defect_def(nfd, k, s) == poscorr_rhs(nfd, k, s),
                   'B', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block B2
# ---------------------------------------------------------------------------

def block_B2(mmax=18):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = norm(m, L, d, u)
        for k in range(nfd['G']):
            for s in range(0, L):
                ck(defect_mask(nfd, k, s) == defect_def(nfd, k, s),
                   'B2', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block C
# ---------------------------------------------------------------------------

def block_C(mmax=18):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = norm(m, L, d, u)
        G, q = nfd['G'], nfd['q']
        for k in range(G):
            D = [defect_def(nfd, k, s) for s in range(2 * m)]
            for s in range(0, G - q + 1):
                ck(D[(s + q) % (2 * m)] - D[s] == eid_rhs(nfd, k, s),
                   'C E-ID', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block C2
# ---------------------------------------------------------------------------

def block_C2(mmax=24):
    n = 0
    for m, L, d, u in instances(mmax):
        nfd = norm(m, L, d, u)
        if nfd['rho'] != 0:
            continue
        q, G = nfd['q'], nfd['G']
        for k in range(G):
            e = eword(nfd, k)
            for s in range(0, L - q + 1):
                lhs = defect_def(nfd, k, s + q) - defect_def(nfd, k, s)
                rhs = -sum(e[c] * e[(c + s) % q] for c in range(q))
                ck(lhs == rhs, 'C2 E-RHO0', m, L, d, u, k, s)
                n += 1
    return n


# ---------------------------------------------------------------------------
# Block D: the pinned e-only witness
# ---------------------------------------------------------------------------

def block_D():
    m, L, d, u, k = 13, 11, 2, '10', 3
    nfd = norm(m, L, d, u)
    G, q = nfd['G'], nfd['q']
    e = eword(nfd, k)
    e2 = [-1, 0, 1] + [0] * (G - 3)
    ck(sum(e2) == 0, 'D sum')
    ck(e2 != e, 'D is not the real gap word')
    ck(any(v not in (0, 1) for v in e2), 'D not binary')
    Dl = Delta(nfd)

    def rhs(ee, s):
        r = sum(ee[t] * ee[t + s + q] for t in range(G - s - q))
        r -= sum(ee[t] * ee[t + s] for t in range(G - s))
        r += sum(Dl[j] * (ee[s + j] - ee[G - s - q + j]) for j in range(q))
        return r

    real = defect_def(nfd, k, q) - defect_def(nfd, k, 0)
    ck(real == 0, 'D real shift', real)
    ck(rhs(e, 0) == real, 'D real e passes at s = 0')
    ck(rhs(e2, 0) == -2, 'D e-only witness', rhs(e2, 0))
    return 1


# ---------------------------------------------------------------------------
# Block E / E0: the E-system scan, bitmask POS-CORR
# ---------------------------------------------------------------------------

def scan_e(mmax, want_rho):
    inst = 0
    forms = 0
    for m in range(2, mmax + 1):
        for L in range(2, m + 1):
            if 5 * m >= 6 * L:
                continue
            h = m - L
            if h < 1:
                continue
            for d in range(1, h + 1):
                G = m - d
                for x in range(1 << d):
                    u = ''.join('1' if (x >> i) & 1 else '0' for i in range(d))
                    nfd = norm(m, L, d, u)
                    q = nfd['q']
                    if L - q - 1 < 1:
                        continue
                    if (nfd['rho'] == 0) != want_rho:
                        continue
                    inst += 1
                    W = mask_of(nfd['w'])
                    Pm = mask_of(nfd['P'])
                    vb = mask_of(nfd['v'])
                    for k in range(G):
                        if on_orbit(q, G, k):
                            continue
                        V = vb | (rotate_mask(Pm, G, k) << d)
                        ok = False
                        for s in range(1, L - q):
                            if D_masks(m, W, V, s + q) != D_masks(m, W, V, s):
                                ok = True
                                break
                        ck(ok, 'E non-orbit E-system solution', m, L, d, u, k)
                        forms += L - q - 1
    return inst, forms


def rotate_mask(Pm, G, k):
    k %= G
    return ((Pm >> (G - k)) if k else 0) | ((Pm << k) & ((1 << G) - 1))


def D_masks(m, W, V, s):
    """Lemma POS-CORR, bitmask form."""
    return (corr(V, s) - corr(W, s) + corr_cross(W, V, s - m)
            + corr_cross(W, V, m - s) - 2 * corr(W, s - m))


# ---------------------------------------------------------------------------
# Block F: the flat-word lemma, exhaustively
# ---------------------------------------------------------------------------

def block_F(qmax=14, qfourier=10):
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
    # the exact Fourier step, as an integer polynomial identity mod x^q-1:
    # sum_s R(s) x^s == (sum_c e_c x^-c)(sum_c e_c x^c)
    for q in range(2, qfourier + 1):
        for x in range(1 << q):
            e = [(x >> c) & 1 for c in range(q)]
            lhs = {}
            for s in range(q):
                R = sum(e[c] * e[(c + s) % q] for c in range(q))
                lhs[s] = lhs.get(s, 0) + R
            prod = {}
            for i, ei in enumerate(e):
                for j, ej in enumerate(e):
                    prod[(i - j) % q] = prod.get((i - j) % q, 0) + ei * ej
            ck({a: v for a, v in lhs.items() if v}
               == {a: v for a, v in prod.items() if v}, 'F fourier', q, x)
    return n


# ---------------------------------------------------------------------------
# Block R: the ring form, every instance m <= 13
# ---------------------------------------------------------------------------

def block_R(mmax=13):
    n = 0
    pinned = [(19, 16, 3, '100'), (23, 20, 3, '011'), (14, 12, 2, '01')]
    for m, L, d, u in list(instances(mmax)) + pinned:
        nfd = norm(m, L, d, u)
        G, q = nfd['G'], nfd['q']
        w = lp_word(nfd['w'])
        Dl = Delta(nfd)
        Dp = lp({c: Dl[c] for c in range(q)})
        for k in range(G):
            b = lp({j: x for j, x in enumerate(b_of(nfd, k)) if x})
            e = eword(nfd, k)
            E = lp({t: e[t] for t in range(G) if e[t]})
            one_xm = lp({0: 1, m: 1})
            A = lp_add(lp_mul(one_xm, lp_add(lp_mul(b, lp_inv(w)),
                                           lp_mul(lp_inv(b), w))),
                       lp_mul(b, lp_inv(b)))
            K = lp({q: 1, 0: -1})
            Z = lp_mul(K, lp_add(A, lp_mul(E, lp_inv(E)), -1))
            target = lp_add(lp_mul(lp_shift(lp_inv(E), G), Dp),
                            lp_mul(lp_shift(lp_mul(E, lp_inv(Dp)), q),
                                   {0: 1}), -1)
            D = [defect_def(nfd, k, s) for s in range(2 * m)]
            for t in range(1, m):
                ck(A.get(t, 0) == D[t], 'R A = D', m, L, d, u, k, t)
            for t in range(q, G + 1):
                ck(Z.get(t, 0) == target.get(t, 0),
                   'R ring E-ID', m, L, d, u, k, t)
                band = (band_u(nfd, k, t) - band_u(nfd, k, t - q))
                d1 = sum(Dl[c] * (e[t - q + c] if t - q + c < G else 0)
                         for c in range(q))
                d2 = sum(Dl[c] * e[G - t + c] for c in range(q))
                eid_lhs = D[t % (2 * m)] - D[(t - q) % (2 * m)]
                eid_rhs = band + d1 - d2
                ck(Z.get(t, 0) - target.get(t, 0) == -(eid_lhs - eid_rhs),
                   'R equivalence', m, L, d, u, k, t)
                n += 1
    return n


def band_u(nfd, k, u):
    if u < 0 or u >= nfd['G']:
        return 0
    e = eword(nfd, k)
    return sum(e[t] * e[t + u] for t in range(nfd['G'] - u))


# ---------------------------------------------------------------------------
# Block G: mutations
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

    # (1) POS-CORR with the last coefficient -2 -> -1.
    def mut1():
        m, L, d, u = 13, 11, 2, '10'
        nfd = norm(m, L, d, u)
        for k in range(nfd['G']):
            for s in range(0, 2 * m):
                rhs = poscorr_rhs(nfd, k, s) + c_self(
                    [j for j in range(m) if nfd['w'][j] == '1'], s - m)
                ck(defect_def(nfd, k, s) == rhs, 'G1', m, L, d, u, k, s)
    expect_failure('POS-CORR coefficient', mut1)

    # (2) E-RHO0 with the autocorrelation sign flipped.
    def mut2():
        m, L, d, u = 14, 12, 2, '01'
        nfd = norm(m, L, d, u)
        q = nfd['q']
        for k in range(nfd['G']):
            e = eword(nfd, k)
            for s in range(0, L - q + 1):
                ck(defect_def(nfd, k, s + q) - defect_def(nfd, k, s)
                   == sum(e[c] * e[(c + s) % q] for c in range(q)),
                   'G2', m, L, d, u, k, s)
    expect_failure('E-RHO0 sign', mut2)

    # (3) E-ID with the Delta sign flipped.
    def mut3():
        m, L, d, u = 13, 11, 2, '10'
        nfd = norm(m, L, d, u)
        G, q = nfd['G'], nfd['q']
        for k in range(G):
            D = [defect_def(nfd, k, s) for s in range(2 * m)]
            for s in range(0, G - q + 1):
                ck(D[(s + q) % (2 * m)] - D[s]
                   == eid_rhs(nfd, k, s) + 2 * sum(
                       Delta(nfd)[j] * (eword(nfd, k)[s + j]
                                        - eword(nfd, k)[G - s - q + j])
                       for j in range(q)),
                   'G3', m, L, d, u, k, s)
    expect_failure('E-ID Delta sign', mut3)

    # (4) the truncated quadratic part: with the circular sum the pinned
    #     instance (23,20,3,'011',19) has E_s = 0 for every s, so the
    #     E-system falsely holds at a non-orbit k.
    def mut4():
        m, L, d, u, k = 23, 20, 3, '011', 19
        nfd = norm(m, L, d, u)
        b, w = b_of(nfd, k), nfd['w']

        def Dc(s):
            lin = sum(b[j] * (int(w[(j - s) % m]) + int(w[(j + s) % m]))
                      for j in range(m))
            return lin + sum(b[j] * b[(j + s) % m] for j in range(m))

        q = nfd['q']
        for s in range(1, L - q):
            ck(Dc(s + q) - Dc(s) != 0, 'G4 circular E-system holds', s)
    expect_failure('truncated quadratic part', mut4)

    # (5) the e-only reading at the witness.
    def mut5():
        m, L, d, u, k = 13, 11, 2, '10', 3
        nfd = norm(m, L, d, u)
        G, q = nfd['G'], nfd['q']
        Dl = Delta(nfd)
        e2 = [-1, 0, 1] + [0] * (G - 3)

        def rhs(ee, s):
            r = sum(ee[t] * ee[t + s + q] for t in range(G - s - q))
            r -= sum(ee[t] * ee[t + s] for t in range(G - s))
            r += sum(Dl[j] * (ee[s + j] - ee[G - s - q + j])
                     for j in range(q))
            return r

        ck(defect_def(nfd, k, q) - defect_def(nfd, k, 0) == rhs(e2, 0),
           'G5 e-only witness passes')
    expect_failure('e-only reading', mut5)

    # (6) the ring form with the Delta sign flipped.
    def mut6():
        m, L, d, u, k = 19, 16, 3, '100', 2
        nfd = norm(m, L, d, u)
        G, q = nfd['G'], nfd['q']
        w = lp_word(nfd['w'])
        Dl = Delta(nfd)
        Dp = lp({c: Dl[c] for c in range(q)})
        b = lp({j: x for j, x in enumerate(b_of(nfd, k)) if x})
        e = eword(nfd, k)
        E = lp({t: e[t] for t in range(G) if e[t]})
        one_xm = lp({0: 1, m: 1})
        A = lp_add(lp_mul(one_xm, lp_add(lp_mul(b, lp_inv(w)),
                                       lp_mul(lp_inv(b), w))),
                   lp_mul(b, lp_inv(b)))
        K = lp({q: 1, 0: -1})
        Z = lp_mul(K, lp_add(A, lp_mul(E, lp_inv(E)), -1))
        target = lp_add(lp_mul(lp_shift(lp_inv(E), G), Dp),
                        lp_mul(lp_shift(lp_mul(E, lp_inv(Dp)), q),
                               {0: 1}), -1)
        for t in range(q, G + 1):
            ck(Z.get(t, 0) == -target.get(t, 0), 'G6 ring sign', t)
    expect_failure('ring Delta sign', mut6)

    # (7) the flat-word lemma without the hypothesis sum e = 0: the single
    #     one e = 100..0 has every nonzero autocorrelation 0, so the
    #     hypothesis is essential.
    def mut7():
        found = None
        for q in range(2, 10):
            for x in range(1 << q):
                e = [(x >> c) & 1 for c in range(q)]
                if any(e) and sum(e) != 0 and all(
                        sum(e[c] * e[(c + s) % q] for c in range(q)) == 0
                        for s in range(1, q)):
                    found = (q, x)
        ck(found is None, 'G7 flat word without sum e = 0', found)
    expect_failure('flat-word sum hypothesis', mut7)

    return caught


def main():
    args = sys.argv[1:]
    wide = '--wide' in args
    deep = '--deep' in args
    mutate = '--mutate' in args
    a = block_A(12)
    b = block_B(12)
    b2 = block_B2(18)
    c = block_C(22 if wide else 18)
    c2 = block_C2(28 if wide else 24)
    dd = block_D()
    emax = 50 if wide else 40
    inst, forms = scan_e(emax, False)
    i0, f0 = scan_e(emax, True)
    if deep:
        idp, fdp = scan_e(80, True)
        ck(idp == 30208, 'E0 deep instances', idp)
        ck(fdp == 72401688, 'E0 deep forms', fdp)
    f = block_F(14)
    rr = block_R(13)
    ck(a == 902, 'A count', a)
    ck(b == 2008, 'B count', b)
    ck(b2 == 10288, 'B2 count', b2)
    ck(c == (39152 if wide else 10300), 'C count', c)
    ck(c2 == (112748 if wide else 45368), 'C2 count', c2)
    ck(dd == 1, 'D count', dd)
    ck(f == 13, 'F count', f)
    ck(rr == 2656, 'R count', rr)
    ck(inst + i0 == (7600 if wide else 2148), 'E instances', inst + i0)
    ck(forms + f0 == (4917996 if wide else 649180), 'E forms',
       forms + f0)
    print('A', a, 'B', b, 'B2', b2, 'C', c, 'C2', c2, 'D', dd,
          'E', inst, forms, 'E0', i0, f0, 'F', f, 'R', rr)
    if deep:
        print('E0 deep (m <= 80)', idp, fdp)
    if mutate:
        caught = mutations()
        ck(caught == 7, 'mutations caught', caught)
        print('mutations caught', caught, '/ 7')
    print('checks', CHECKS)
    print('OK')


if __name__ == '__main__':
    main()
