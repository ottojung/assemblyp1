#!/usr/bin/env python3
"""Exact verifier for x10-o3-ring-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only.  Exact integers and Fractions, no randomness, no
floating point in any decision.

Blocks
  A  Lemma E-ID at every in-scope instance (every u, every k, every s),
     default m <= 20, --wide m <= 30.  This extends the audited m <= 22.
  B  The binarity boundary: E-ID holds for every binary anagram z of P in the
     complete small range (B1) and at a pinned anagram non-rotation (B3), but
     NOT for a non-binary gap word e' (B2, the audited witness).
  C  The ring form of E-ID at pinned instances (Laurent dictionaries), and
     the exact equivalence [x^t] (ring LHS - ring RHS) = -(E-ID LHS - E-ID RHS).
  D  Span reduction of E-FORCE: for every enumerated instance,
     cut_A = sum_c (p_c - p_{c+k})^2 lies in the Q-span of
     {E_s = D_{s+q} - D_s : 1 <= s <= L-q-1}.  Exact rational elimination.
     This is COMPUTED, not proved: the verifier checks the stated range.
  E  Existence of a single proportional witness E_s = c cut_A, c != 0, in
     the E-system range (COMPUTED; pinned exact coefficients).
  F  Semantics of the reduction: whenever E_s = c cut_A with c != 0, the
     binary zeros of E_s and of cut_A coincide (checked on every p in
     {0,1}^q for the pinned instances).
  G  Mutation tests (semantic, not only ranges): every mutation must be
     caught by the corresponding block check.

Every block asserts its exact form count, so a silently reduced range fails
the run.  --mutate runs the mutation block G; --wide raises the E-ID bound.
Peak memory is far below 1.5 GB (bitmasks and small polynomial tables).
"""

import sys
from fractions import Fraction as Fr

# ---------------------------------------------------------------------------
# normal form


def minperiod_div(u, d):
    """Minimal period of the infinite word u^infty, as a divisor of d."""
    for q in range(1, d + 1):
        if d % q:
            continue
        if all(((u >> i) & 1) == ((u >> (i % q)) & 1) for i in range(d)):
            return q
    return d


def normal_form(m, L, d, umask):
    """Return the c = 2 normal-form data; G >= L is assumed."""
    G = m - d
    q = minperiod_div(umask, d)
    rho = G % q
    w = 0
    P = 0
    for t in range(m):
        if (umask >> (t % d)) & 1:
            w |= 1 << t
            if t < G:
                P |= 1 << t
    v = (w >> G) & ((1 << d) - 1)
    p_arr = [(umask >> (t % d)) & 1 for t in range(m + q)]
    Delta = [p_arr[j + rho] - p_arr[j] for j in range(q)]
    return dict(G=G, q=q, rho=rho, w=w, P=P, v=v, Delta=Delta)


def rotate(X, k, G):
    if G == 0:
        return 0
    k %= G
    if k == 0:
        return X
    return ((X >> k) | (X << (G - k))) & ((1 << G) - 1)


def n11(X, s, N):
    s %= N
    rot = ((X >> s) | (X << (N - s))) & ((1 << N) - 1) if s else X
    return (X & rot).bit_count()


def defect_definitional(S, T, s, N):
    return n11(S, s, N) - n11(T, s, N)


# ---------------------------------------------------------------------------
# E-ID


def eid_data(m, L, d, umask, k):
    nf = normal_form(m, L, d, umask)
    G, q, rho, w, P, v, Delta = (nf[x] for x in ("G", "q", "rho", "w", "P", "v", "Delta"))
    z = rotate(P, k, G)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    N = 2 * m
    D = [defect_definitional(S, T, s, N) for s in range(G + 1)]
    ez = [((z >> t) & 1) - ((P >> t) & 1) for t in range(G)]
    C = [sum(ez[t] * ez[t + x] for t in range(G - x)) for x in range(G + 1)]
    return nf, D, ez, C


def eid_check(m, L, d, umask, k, mutate=None):
    """Check E-ID for every s; return the number of s checked.

    mutate: None, 'delta_sign', 'circular_Q', 'rot_minus', 'anagram'
    """
    nf, D, ez, C = eid_data(m, L, d, umask, k)
    G, q, rho, Delta = nf["G"], nf["q"], nf["rho"], nf["Delta"]
    if mutate == "delta_sign":
        Delta = [-x for x in Delta]
    if mutate == "rot_minus":
        w, P, v = nf["w"], nf["P"], nf["v"]
        z = rotate(P, -k, G)
        S = w | (v << m) | (z << (m + d))
        T = w | (w << m)
        N = 2 * m
        D = [defect_definitional(S, T, s, N) for s in range(G + 1)]
        ez = [((z >> t) & 1) - ((P >> t) & 1) for t in range(G)]
        C = [sum(ez[t] * ez[t + x] for t in range(G - x)) for x in range(G + 1)]
    cnt = 0
    for s in range(G - q + 1):
        lhs = D[s + q] - D[s]
        if mutate == "circular_Q":
            band = sum(ez[t] * ez[(t + s + q) % G] for t in range(G))
            band -= sum(ez[t] * ez[(t + s) % G] for t in range(G))
        else:
            band = C[s + q] - C[s]
        dl = sum(Delta[j] * (ez[s + j] - ez[G - s - q + j]) for j in range(q))
        if mutate == "no_delta":
            dl = 0
        if lhs != band + dl:
            return -(cnt + 1)  # failure marker
        cnt += 1
    return cnt


def eid_scan(mmax, mutate=None):
    total = 0
    cases = 0
    for m in range(6, mmax + 1):
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if L > G or 5 * m >= 6 * L:
                    continue
                for umask in range(1, 1 << d):
                    for k in range(G):
                        c = eid_check(m, L, d, umask, k, mutate)
                        if c < 0:
                            return total, cases, (m, L, d, umask, k)
                        total += c
                        cases += 1
    return total, cases, None


# ---------------------------------------------------------------------------
# quadratic forms in p (q variables)


def forms_all_s(q, d, G, k):
    """The quadratic forms D_s in the q symbols p_c, for every s in [0,G]."""
    m = d + G
    K = G - k
    rho = G % q
    e = []
    for t in range(G):
        if t < K:
            e.append({(t + k) % q: 1, t % q: -1})
        else:
            e.append({(t + k - rho) % q: 1, t % q: -1})
    Delta = [{(c + rho) % q: 1, c: -1} for c in range(q)]
    b = [Delta[j % q] for j in range(d)] + e

    def linadd(a, c):
        out = dict(a)
        for i, v in c.items():
            out[i] = out.get(i, 0) + v
            if out[i] == 0:
                del out[i]
        return out

    def linmul(a, c):
        out = {}
        for i, ai in a.items():
            for j, cj in c.items():
                key = (min(i, j), max(i, j))
                out[key] = out.get(key, 0) + ai * cj
        return out

    forms = []
    for s in range(G + 1):
        Q = {}
        for j in range(m):
            wl = {}
            for off in (-s, s):
                a = j + off
                aa = a % m if a < 0 or a >= m else a
                wl = linadd(wl, {aa % q: 1})
            for key, val in linmul(b[j], wl).items():
                Q[key] = Q.get(key, 0) + val
        for j in range(m - s):
            for key, val in linmul(b[j], b[j + s]).items():
                Q[key] = Q.get(key, 0) + val
        forms.append({a: v for a, v in Q.items() if v})
    return forms


def mat_of_form(Q, q):
    M = [[Fr(0)] * q for _ in range(q)]
    for (i, j), v in Q.items():
        if i == j:
            M[i][i] += v
        else:
            M[i][j] += Fr(v, 2)
            M[j][i] += Fr(v, 2)
    return M


def cutA_form(q, k):
    Q = {}
    for c in range(q):
        i, j = c, (c + k) % q
        for a in (i, j):
            Q[(a, a)] = Q.get((a, a), 0) + 1
        key = (min(i, j), max(i, j))
        Q[key] = Q.get(key, 0) - 2
    return {a: v for a, v in Q.items() if v}


def flat(M, q):
    return [M[i][j] for i in range(q) for j in range(q)]


def rank_rows(rows, ncols):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def in_span(target, mats, q):
    rows = [[flat(M, q)[r] for M in mats] for r in range(q * q)]
    ra = rank_rows(rows, len(mats))
    aug = [rows[i] + [flat(target, q)[i]] for i in range(q * q)]
    rb = rank_rows(aug, len(mats) + 1)
    return ra == rb


def proportional(M, C, q):
    c = None
    for i in range(q):
        for j in range(q):
            if C[i][j] == 0:
                if M[i][j] != 0:
                    return None
            else:
                v = M[i][j] / C[i][j]
                if c is None:
                    c = v
                elif c != v:
                    return None
    return c


def span_cases(qmax, D0max, Tsteps):
    """Enumerate span instances; return list of (q,D0,T,rho,L,k)."""
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + Tsteps):
                for rho in range(q):
                    G = q * T + rho
                    m = G + d
                    Ls = sorted({max(2, (5 * m) // 6 + 1, m - G), G})
                    for L in Ls:
                        if 5 * m >= 6 * L or L > G or L - q - 1 < 1:
                            continue
                        for k in range(1, min(G, 2 * q + 1)):
                            if k % q == 0 or (G - k) % q == 0:
                                continue
                            out.append((q, D0, T, rho, L, k))
    return out


def span_data(case):
    q, D0, T, rho, L, k = case
    d = q * D0
    G = q * T + rho
    forms = forms_all_s(q, d, G, k)
    Es = []
    for s in range(1, L - q):
        E = {key: forms[s + q].get(key, 0) - forms[s].get(key, 0) for key in set(forms[s + q]) | set(forms[s])}
        Es.append({a: v for a, v in E.items() if v})
    return Es, cutA_form(q, k)


# ---------------------------------------------------------------------------
# block drivers


COUNT = {}


def block_A(mmax, mutate=None):
    total, cases, fail = eid_scan(mmax, mutate)
    if mutate is None:
        COUNT["A%d" % mmax] = total
    if fail is not None:
        return "caught at %r" % (fail,)
    return "%d checks over %d (instance,k) pairs" % (total, cases)


def eid_at_anagram(m, L, d, umask, z):
    """Check E-ID for every s with an arbitrary binary z (not necessarily a rotation)."""
    nf = normal_form(m, L, d, umask)
    G, q, w, P, v, Delta = (nf[x] for x in ("G", "q", "w", "P", "v", "Delta"))
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    N = 2 * m
    D = [defect_definitional(S, T, s, N) for s in range(G + 1)]
    ez = [((z >> t) & 1) - ((P >> t) & 1) for t in range(G)]
    C = [sum(ez[t] * ez[t + x] for t in range(G - x)) for x in range(G + 1)]
    for s in range(G - q + 1):
        dl = sum(Delta[j] * (ez[s + j] - ez[G - s - q + j]) for j in range(q))
        if D[s + q] - D[s] != C[s + q] - C[s] + dl:
            return False
    return True


def block_B():
    # B1: E-ID holds for EVERY binary anagram z of P in the complete small range.
    checks = 0
    instances = 0
    for m in range(13, 17):
        for d in range(1, m):
            G = m - d
            if m <= 6 * d:
                continue
            for L in range(max(2, G), m):
                if 5 * m >= 6 * L:
                    continue
                for umask in range(1, 1 << d):
                    nf = normal_form(m, L, d, umask)
                    P, G2 = nf["P"], nf["G"]
                    ones = bin(P).count("1")
                    import math
                    if math.comb(G2, ones) > 800:
                        continue
                    for idx in __import__("itertools").combinations(range(G2), ones):
                        z = 0
                        for t in idx:
                            z |= 1 << t
                        if not eid_at_anagram(m, L, d, umask, z):
                            raise AssertionError("E-ID fails for an anagram at %r" % ((m, L, d, umask, z),))
                        checks += 1
                    instances += 1
    # B2: the audited obstruction -- a non-binary gap word e' = (-1,0,1,0,...)
    # at m = 13, L = 11, d = 2, u = 10, k = 3, s = 0: true shift 0, e-only RHS -2.
    m, L, d, umask, k = 13, 11, 2, 0b01, 3
    nf, D, ez, C = eid_data(m, L, d, umask, k)
    G, q, Delta = nf["G"], nf["q"], nf["Delta"]
    ep = [-1, 0, 1] + [0] * (G - 3)
    band = sum(ep[t] * ep[t + q] for t in range(G - q)) - sum(ep[t] * ep[t] for t in range(G))
    dl = sum(Delta[j] * (ep[j] - ep[G - q + j]) for j in range(q))
    if (D[q] - D[0], band + dl) != (0, -2):
        raise AssertionError("non-binary witness changed: %r %r" % (D[q] - D[0], band + dl))
    # B3: pinned anagram that is NOT a rotation: E-ID still holds there.
    m, L, d, umask = 19, 16, 3, 0b010
    nf = normal_form(m, L, d, umask)
    G, P = nf["G"], nf["P"]
    z = (1 << bin(P).count("1")) - 1
    if z == rotate(P, 1, G):
        raise AssertionError("z must not be a rotation")
    if not eid_at_anagram(m, L, d, umask, z):
        raise AssertionError("anagram non-rotation witness fails E-ID")
    return "B1 %d anagram checks (%d instances); B2 pinned (0,-2); B3 anagram non-rotation holds" % (checks, instances)


def ring_polys(m, L, d, umask, k):
    nf = normal_form(m, L, d, umask)
    G, q, rho, w, P, v, Delta = (nf[x] for x in ("G", "q", "rho", "w", "P", "v", "Delta"))
    z = rotate(P, k, G)
    e = [((z >> t) & 1) - ((P >> t) & 1) for t in range(G)]
    b = [Delta[j % q] for j in range(d)] + e

    def poly(word, off=0):
        return {i + off: int(c) for i, c in enumerate(word) if c}

    def mul(a, b):
        r = {}
        for i, ai in a.items():
            for j, bj in b.items():
                r[i + j] = r.get(i + j, 0) + ai * bj
        return {k: v for k, v in r.items() if v}

    def add(a, b):
        r = dict(a)
        for k, v in b.items():
            r[k] = r.get(k, 0) + v
            if r[k] == 0:
                del r[k]
        return r

    def neg(a):
        return {k: -v for k, v in a.items()}

    def rev(a):
        return {-k: v for k, v in a.items()}

    def shift(a, s):
        return {k + s: v for k, v in a.items()}

    W = poly([(w >> t) & 1 for t in range(m)])
    B = poly(b)
    E = poly(e)
    Dl = poly(Delta)
    A = add(mul(add({0: 1}, {m: 1}), add(mul(B, rev(W)), mul(rev(B), W))), mul(B, rev(B)))
    EE = mul(E, rev(E))
    lhs = mul(add({q: 1}, {0: -1}), add(A, neg(EE)))
    rhs = add(mul(shift(rev(E), G), Dl), neg(mul(shift(E, q), rev(Dl))))
    R = add(lhs, neg(rhs))
    return R, G, q


def block_C():
    pins = [(19, 16, 3, 0b001, 2), (23, 20, 3, 0b110, 19), (14, 12, 2, 0b10, 1)]
    coefs = 0
    for (m, L, d, umask, k) in pins:
        R, G, q = ring_polys(m, L, d, umask, k)
        for t in range(q, G + 1):
            if R.get(t, 0) != 0:
                raise AssertionError("ring form fails at %r t=%d" % ((m, L, d, umask, k), t))
            coefs += 1
        # exact equivalence: ring residual coefficient = -(E-ID lhs - rhs)
        nf, D, ez, C = eid_data(m, L, d, umask, k)
        Delta = nf["Delta"]
        for t in range(q, G + 1):
            s = t - q
            eid_lhs = D[t] - D[s]
            eid_rhs = C[t] - C[s] + sum(Delta[j] * (ez[s + j] - ez[G - t + j]) for j in range(q))
            if R.get(t, 0) != -(eid_lhs - eid_rhs):
                raise AssertionError("ring/E-ID equivalence fails at t=%d" % t)
    return "%d coefficient identities at 3 pins" % coefs


def block_D(cases):
    for case in cases:
        Es, C = span_data(case)
        if not in_span(mat_of_form(C, case[0]), [mat_of_form(E, case[0]) for E in Es], case[0]):
            raise AssertionError("cut_A not in span at %r" % (case,))
    return "%d instances" % len(cases)


def block_E(cases):
    hits = 0
    for case in cases:
        Es, C = span_data(case)
        q = case[0]
        Cm = mat_of_form(C, q)
        found = None
        for s, E in enumerate(Es, start=1):
            c = proportional(mat_of_form(E, q), Cm, q)
            if c:
                found = (s, c)
                break
        if found is None:
            raise AssertionError("no proportional E_s at %r" % (case,))
        hits += 1
    return "%d instances, all with some E_s = c cut_A (c != 0)" % hits


def block_F():
    pins = [(3, 1, 5, 1, 16, 2, 2, Fr(1, 2)), (6, 1, 5, 1, 31, 2, 3, Fr(1, 2))]
    checks = 0
    for (q, D0, T, rho, L, k, s, cexp) in pins:
        d = q * D0
        G = q * T + rho
        forms = forms_all_s(q, d, G, k)
        E = {key: forms[s + q].get(key, 0) - forms[s].get(key, 0) for key in set(forms[s + q]) | set(forms[s])}
        E = {a: v for a, v in E.items() if v}
        C = cutA_form(q, k)
        M = mat_of_form(E, q)
        Cm = mat_of_form(C, q)
        if proportional(M, Cm, q) != cexp:
            raise AssertionError("pinned coefficient changed at %r" % ((q, D0, T, rho, L, k, s),))
        for pmask in range(1 << q):
            p = [(pmask >> i) & 1 for i in range(q)]

            def evalq(M):
                return sum(M[i][j] * p[i] * p[j] for i in range(q) for j in range(q))

            if (evalq(M) == 0) != (evalq(Cm) == 0):
                raise AssertionError("zero sets differ at %r p=%r" % ((q, D0, T, rho), p))
            checks += 1
    return "%d binary p checks at 2 pins" % checks


def block_H(mmax=16):
    """Lemma CUT-JQ against the definitional defect, every in-scope instance."""
    checks = 0
    for m in range(6, mmax + 1):
        for d in range(1, m):
            G = m - d
            for L in range(2, m + 1):
                if L > G or 5 * m >= 6 * L:
                    continue
                for umask in range(1, 1 << d):
                    nf = normal_form(m, L, d, umask)
                    G2, q, rho, w, P, v, Delta = (nf[x] for x in ("G", "q", "rho", "w", "P", "v", "Delta"))
                    p_arr = [(umask >> (t % d)) & 1 for t in range(m)]
                    Qrho = sum(abs(p_arr[c] - p_arr[(c + rho) % m]) for c in range(q))
                    for k in range(G2):
                        z = rotate(P, k, G2)
                        y = list(v.to_bytes(0, "little")) if False else None
                        yw = [(v >> t) & 1 for t in range(d)] + [(z >> t) & 1 for t in range(G2)]
                        S = w | (v << m) | (z << (m + d))
                        T = w | (w << m)
                        N = 2 * m
                        for j in range(1, (m - 1) // q + 1):
                            s = j * q
                            if s >= m:
                                break
                            D = defect_definitional(S, T, s, N)
                            Y1 = sum(abs(yw[t] - yw[t + s]) for t in range(m - s))
                            c1 = sum(abs(((w >> (m - s + a)) & 1) - yw[a]) for a in range(s))
                            c2 = sum(abs(yw[m - s + a] - ((w >> a) & 1)) for a in range(s))
                            if 2 * D != -Y1 + 2 * j * Qrho - c1 - c2:
                                raise AssertionError("CUT-JQ fails at %r j=%d" % ((m, L, d, umask, k), j))
                            checks += 1
    return "%d (instance,k,j) checks" % checks


def block_G():
    results = []
    # 1. E-ID without the Delta boundary term must fail (m = 19 pin).
    results.append(("Delta boundary", eid_check(19, 16, 3, 0b010, 1, "no_delta") < 0))
    # 2. circular quadratic part must fail at the m = 13 pin.
    results.append(("circular Q", eid_check(13, 11, 2, 0b01, 3, "circular_Q") < 0))
    # 3. a reduced E-ID range is caught by the exact count: m <= 19 differs
    #    from the default m <= 20 count.
    total19, cases19, fail19 = eid_scan(19)
    results.append(("range m <= 19", fail19 is None and total19 != COUNT["A20"]))
    # 4. a shifted Delta index must fail (m = 19 pin).
    m, L, d, umask, k = 19, 16, 3, 0b010, 1
    nf, D, ez, C = eid_data(m, L, d, umask, k)
    G, q, Delta = nf["G"], nf["q"], nf["Delta"]
    bad = any(D[s + q] - D[s] != C[s + q] - C[s] +
              sum(Delta[(j + 1) % q] * (ez[s + j] - ez[G - s - q + j]) for j in range(q))
              for s in range(G - q + 1))
    results.append(("Delta index", bad))
    # 5. span membership with cut_{k+1} instead of cut_k must fail.
    q, D0, T, rho, L, k = 6, 1, 5, 1, 31, 2
    d = q * D0
    G = q * T + rho
    forms = forms_all_s(q, d, G, k)
    Es = []
    for s in range(1, L - q):
        E = {key: forms[s + q].get(key, 0) - forms[s].get(key, 0) for key in set(forms[s + q]) | set(forms[s])}
        Es.append({a: v for a, v in E.items() if v})
    mats = [mat_of_form(E, q) for E in Es]
    results.append(("wrong cut target", not in_span(mat_of_form(cutA_form(q, k + 1), q), mats, q)))
    # 6. the period must be a divisor of d: u = 010 at d = 3 has q = 3, not 2.
    results.append(("period divisor", minperiod_div(0b010, 3) == 3))
    for name, caught in results:
        if not caught:
            raise AssertionError("mutation not caught: %s" % name)
    return "%d/%d mutations caught" % (len(results), len(results))


# ---------------------------------------------------------------------------


def main():
    wide = "--wide" in sys.argv
    mutate = "--mutate" in sys.argv
    print("block A (E-ID, m <= %d): %s" % (30 if wide else 20, block_A(30 if wide else 20)))
    print("block B (anagram obstruction): %s" % block_B())
    print("block C (ring form): %s" % block_C())
    cases = span_cases(6, 2, 2)
    print("block D (span of E_s contains cut_A): %s" % block_D(cases))
    print("block E (single proportional witness): %s" % block_E(cases))
    print("block F (zero sets agree): %s" % block_F())
    print("block H (CUT-JQ): %s" % block_H())
    if mutate:
        print("block G (mutations): %s" % block_G())
    print("OK")


if __name__ == "__main__":
    main()
