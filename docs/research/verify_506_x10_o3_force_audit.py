#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-force-506.md
(#506 milestone 2, exactly eps = 1/20).

Written from scratch for this audit with no code shared with the packet
verifier verify_506_x10_o3_force.py.  The only engine is the *definitional*
c = 2 normal form: w is the length-m prefix of the q-periodic word p, v is the
tail w[G:m], z is the k-rotation of P = w[:G], S = w+v+z, T = w+w, and
D_s = A_s(S) - A_s(T) where A_s(X) = # ordered pairs (i,j) of 1-positions of X
with j-i = s (mod 2m).  The autocorrelation A_s is computed exactly for all s
at once with a bit-slot big-integer product X(x) * X(1/x); every slot holds a
count <= 2m < 2^16, so there are no carries between slots.

E_s = D_{s+q} - D_s.  A form is represented by its full evaluation vector on
the 2^q binary points (a multilinear form is determined by its values there);
for span/rank questions the vector is converted to subset coefficients by the
Moebius transform and compared by exact rational RREF.

Standard library only, exact integers and Fraction, no randomness, no
floating point in any decision.  Every block count is asserted against a pin,
so a silently reduced range fails the run, and every block failure is fatal
(main() exits nonzero).

Blocks
  A  the bit-slot engine against the slow pair count on small instances.
  B  limit system at S = 2q: locus equality, S0 sets and maxima, span of
     cut_gcd(q,k), q <= 8, non-orbit k <= 2q (280 cases).
  C  the same at S = 2q for q <= 6 and k <= 10q: no primitive zero, and the
     locus-equality failures (85), whose extra zeros have period 2 or 3.
  C2 d-dependence of the limit form (COMPUTED, not a theorem here): the form
     is compared across d = q..4q; this is the audit's evidence that the
     note's d-free L_s is well defined beyond the proved M-IND (which only
     moves G at fixed d).
  D  Theorem E-FORCE-K: every side condition and E_s = -cut_A as forms.
  E  the census of Sec. 5 (full family, every pin).
  F  the low-E-system witness (q=8, rho=1, k=3, p=10110110).
  G  semantic mutations (--mutate), each of which must be caught.

Usage: python3 verify_506_x10_o3_force_audit.py [--long] [--mutate]
"""
import sys
import math
import time
from fractions import Fraction

CHECKS = 0
FAILS = []


def check(cond, name, detail=''):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        raise AssertionError(f'{name} {detail}')


# ---------------------------------------------------------------- engine
SLOT = 16
SLOT_MASK = (1 << SLOT) - 1


def autocorr_all(X):
    """A_s = sum_i X_i X_{i+s mod M} for every s, exactly (no carries)."""
    M = len(X)
    fwd = rev = 0
    for i, x in enumerate(X):
        if x:
            fwd |= 1 << (SLOT * i)
            rev |= 1 << (SLOT * (M - 1 - i))
    sq = fwd * rev
    M2 = 2 * M - 1
    conv = [(sq >> (SLOT * t)) & SLOT_MASK for t in range(M2)]
    A = [0] * M
    for s in range(M):
        # pairs with i-j = s (exponent s+M-1) or i-j = s-M (exponent s-1)
        A[s] = conv[s + M - 1] + (conv[s - 1] if s >= 1 else 0)
    return A


def S_T(p, q, d, G, k):
    m = G + d
    w = [(p >> (i % q)) & 1 for i in range(m)]
    v = w[G:m]
    z = [w[(t + k) % G] for t in range(G)]
    return w + v + z, w + w


def Ds_all(p, q, d, G, k):
    S, T = S_T(p, q, d, G, k)
    AS = autocorr_all(S)
    AT = autocorr_all(T)
    return [a - b for a, b in zip(AS, AT)]


def n11_slow(X, s):
    M = len(X)
    pos = [i for i in range(M) if X[i]]
    return sum(1 for a in pos for b in pos if (b - a) % M == s)


def minperiod(p, q):
    b = [(p >> i) & 1 for i in range(q)]
    for t in range(1, q + 1):
        if q % t == 0 and all(b[i] == b[i % t] for i in range(q)):
            return t
    return q


def inv_shift(p, q, g):
    return all(((p >> i) & 1) == ((p >> ((i + g) % q)) & 1) for i in range(q))


def E_vecs(q, d, G, k, smax):
    """Evaluation vectors of E_1..E_smax on the binary cube."""
    res = [[] for _ in range(smax)]
    for p in range(1 << q):
        D = Ds_all(p, q, d, G, k)
        for s in range(1, smax + 1):
            res[s - 1].append(D[s + q] - D[s])
    return [tuple(x) for x in res]


def cut_vec(q, a):
    out = []
    for p in range(1 << q):
        tot = 0
        for c in range(q):
            x = ((p >> c) & 1) - ((p >> ((c + a) % q)) & 1)
            tot += x * x
        out.append(tot)
    return tuple(out)


def coeffs(vec, q):
    """Multilinear subset coefficients (Moebius transform over the cube)."""
    c = list(vec)
    for i in range(q):
        for mask in range(1 << q):
            if (mask >> i) & 1:
                c[mask] -= c[mask ^ (1 << i)]
    return c


def rank(rows):
    rows = [dict((i, x) for i, x in enumerate(r) if x) for r in rows]
    piv = {}
    for r in rows:
        while r:
            m = max(r)
            if m in piv:
                f = Fraction(r[m], piv[m][m])
                for mm, cc in piv[m].items():
                    r[mm] = r.get(mm, 0) - f * cc
                    if r[mm] == 0:
                        del r[mm]
            else:
                piv[m] = r
                break
    return len(piv)


def in_span(target, forms):
    return rank(forms + [target]) == rank(forms)


def limit_G(q, rho, k, s, d=None):
    """A pinned instance with G = rho (mod q) and G >= s+q+k."""
    d = d or q
    G = 6 * d + 2 + s + q + k
    return G + ((rho - G) % q)


def limit_vec(q, rho, k, s, d=None):
    d = d or q
    return E_vecs(q, d, limit_G(q, rho, k, s, d), k, s)[s - 1]


def lmin_of(m):
    L = (5 * m) // 6 + 1
    while 6 * L <= 5 * m:
        L += 1
    return L


# ---------------------------------------------------------------- block A
def block_A():
    n = 0
    for q in range(2, 5):
        for d in (q, 2 * q):
            for G in range(6 * d + 2, 6 * d + 2 + 2 * q, q):
                for k in range(0, G):
                    for p in range(1 << q):
                        S, T = S_T(p, q, d, G, k)
                        D = Ds_all(p, q, d, G, k)
                        for s in range(1, min(G, 7)):
                            check(D[s] == n11_slow(S, s) - n11_slow(T, s),
                                  'A:defect', (q, d, G, k, p, s))
                            n += 1
    check(n == 23232, 'A:count', n)
    return n


# ---------------------------------------------------------------- block B
S0_MAX = {2: 1, 3: 1, 4: 2, 5: 5, 6: 4, 7: 9, 8: 9}
S0_SET = {2: {1}, 3: {1}, 4: {1, 2}, 5: {1, 2, 3, 5}, 6: {1, 2, 3, 4},
          7: {1, 2, 3, 4, 5, 7, 9}, 8: {1, 2, 3, 4, 5, 6, 8, 9}}


def block_B():
    cases = 0
    span_ok = 0
    for q in range(2, 9):
        s0set = set()
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = math.gcd(q, k)
                forms = E_vecs(q, q, limit_G(q, rho, k, 2 * q), k, 2 * q)
                zs = set(range(1 << q))
                s0 = None
                for s in range(1, 2 * q + 1):
                    zs = {p for p in zs if forms[s - 1][p] == 0}
                    if s0 is None and all(minperiod(p, q) < q for p in zs):
                        s0 = s
                target = {p for p in range(1 << q) if inv_shift(p, q, g)}
                check(zs == target, 'B:locus', (q, rho, k, sorted(zs),
                                               sorted(target)))
                check(all(minperiod(p, q) < q for p in zs), 'B:prim',
                      (q, rho, k))
                check(s0 is not None, 'B:s0_exists', (q, rho, k))
                s0set.add(s0)
                check(in_span(coeffs(cut_vec(q, g), q),
                              [coeffs(f, q) for f in forms]), 'B:span',
                      (q, rho, k))
                span_ok += 1
                cases += 1
        check(max(s0set) == S0_MAX[q], 'B:s0max', (q, s0set))
        check(s0set == S0_SET[q], 'B:s0set', (q, s0set, S0_SET[q]))
    check(cases == 280, 'B:cases', cases)
    check(span_ok == 280, 'B:span_cases', span_ok)
    return cases


# ---------------------------------------------------------------- block C
def block_C():
    cases = 0
    locus_bad = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(1, 10 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = math.gcd(q, k)
                forms = E_vecs(q, q, limit_G(q, rho, k, 2 * q), k, 2 * q)
                zs = set(range(1 << q))
                for s in range(1, 2 * q + 1):
                    zs = {p for p in zs if forms[s - 1][p] == 0}
                check(all(minperiod(p, q) < q for p in zs), 'C:prim',
                      (q, rho, k))
                target = {p for p in range(1 << q) if inv_shift(p, q, g)}
                if zs != target:
                    locus_bad += 1
                    check(all(minperiod(p, q) in (2, 3)
                              for p in zs - target), 'C:extra_period',
                          (q, rho, k, sorted(zs - target)))
                    check(target <= zs, 'C:locus_subset', (q, rho, k))
                cases += 1
    check(cases == 550, 'C:cases', cases)
    check(locus_bad == 85, 'C:locus_bad', locus_bad)
    # the pinned example of Sec. 3.3
    forms = E_vecs(4, 4, limit_G(4, 1, 15, 8), 15, 8)
    zs = set(range(1 << 4))
    for s in range(1, 9):
        zs = {p for p in zs if forms[s - 1][p] == 0}
    target = {p for p in range(1 << 4) if inv_shift(p, 4, math.gcd(4, 15))}
    check(zs - target == {5, 10}, 'C:example', sorted(zs - target))
    return cases


# ---------------------------------------------------------------- block C2
def block_C2(long=False):
    """d-dependence of the limit form, COMPUTED (not a theorem here)."""
    slices = 0
    dep = 0
    qmax = 6 if long else 5
    dmax = 3 if long else 4
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                for s in range(1, 2 * q + 1):
                    forms = set()
                    for D0 in range(1, dmax + 1):
                        d = q * D0
                        forms.add(E_vecs(q, d, limit_G(q, rho, k, s, d),
                                         k, s)[s - 1])
                    slices += 1
                    if len(forms) > 1:
                        dep += 1
    pin = 1120 if long else 520
    check(slices == pin, 'C2:slices', slices)
    check(dep == 0, 'C2:dependence', dep)
    return slices


# ---------------------------------------------------------------- block D
def block_D():
    n = 0
    for q in range(2, 5):
        for D0 in (2, 3):
            d = q * D0
            for rho in range(q):
                G = 6 * d + 2 + ((rho - (6 * d + 2)) % q)
                m = G + d
                for k in range(1, d - q + 1):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    s = 4 * d + 1
                    while s % q != G % q:
                        s += 1
                    check(m > 6 * d, 'D:m', (q, d, G))
                    check(k <= G - d, 'D:gdiff', (q, d, G, k))
                    check(s > 4 * d, 'D:s4d', (q, d, G, k, s))
                    check(k <= G - s - q, 'D:mind', (q, d, G, k, s))
                    for L in (lmin_of(m), G):
                        check(s <= L - q - 1, 'D:range', (q, d, G, k, s, L))
                        ev = E_vecs(q, d, G, k, s)[s - 1]
                        check(ev == tuple(-x for x in cut_vec(q, k)),
                              'D:identity', (q, d, G, k, s, L))
                        n += 1
    check(n == 84, 'D:count', n)
    return n


# ---------------------------------------------------------------- block E
def census():
    instances = forms = zeros = prim = 0
    zr0 = zrnz = 0
    viol_gk = viol_gGk = viol_disj = 0
    maxz = 0
    hist = {}
    ksym_pairs = ksym_bad = 0
    for q in range(2, 7):
        for D0 in (1, 2):
            d = q * D0
            m0 = 6 * d
            for rho in range(q):
                G = m0 + 2 + ((rho - (m0 + 2)) % q)
                L0 = lmin_of(G + d)
                instances += 1
                zper = {L: set() for L in range(L0, G + 1)}
                kz = {}
                for k in range(0, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    kz[k] = set()
                    for p in range(1 << q):
                        D = Ds_all(p, q, d, G, k)
                        first = None
                        for s in range(1, G - q):
                            if D[s + q] - D[s] != 0:
                                first = s
                                break
                        forms += 1
                        stop = (first + q) if first else G
                        if stop > G:
                            stop = G
                        mp = minperiod(p, q)
                        for L in range(L0, stop + 1):
                            kz[k].add(p)
                            zper[L].add(p)
                            zeros += 1
                            hist[mp] = hist.get(mp, 0) + 1
                            if mp == q:
                                prim += 1
                            if rho == 0:
                                zr0 += 1
                            else:
                                zrnz += 1
                            if math.gcd(q, k) % mp != 0:
                                viol_gk += 1
                            if math.gcd(q, G - k) % mp != 0:
                                viol_gGk += 1
                            if (math.gcd(q, k) % mp != 0
                                    and math.gcd(q, G - k) % mp != 0):
                                viol_disj += 1
                maxz = max(maxz, max((len(v) for v in zper.values()),
                                    default=0))
                for k in kz:
                    if G - k in kz:
                        ksym_pairs += 1
                        if kz[k] != kz[G - k]:
                            ksym_bad += 1
    res = dict(instances=instances, forms=forms, zeros=zeros, prim=prim,
               rho0=zr0, rhoNZ=zrnz, viol_gk=viol_gk, viol_gGk=viol_gGk,
               viol_disj=viol_disj, maxz=maxz, hist=hist,
               ksym_pairs=ksym_pairs, ksym_bad=ksym_bad)
    check(res['instances'] == 40, 'E:instances', res['instances'])
    check(res['forms'] == 44848, 'E:forms', res['forms'])
    check(res['zeros'] == 6414, 'E:zeros', res['zeros'])
    check(res['prim'] == 0, 'E:prim', res['prim'])
    check(res['rho0'] == 1976, 'E:rho0', res['rho0'])
    check(res['rhoNZ'] == 4438, 'E:rhoNZ', res['rhoNZ'])
    check(res['rho0'] + res['rhoNZ'] == res['zeros'], 'E:split', res)
    check(res['viol_gk'] == 102, 'E:viol_gk', res['viol_gk'])
    check(res['viol_gGk'] == 102, 'E:viol_gGk', res['viol_gGk'])
    check(res['viol_disj'] == 0, 'E:viol_disj', res['viol_disj'])
    check(res['maxz'] == 10, 'E:maxz', res['maxz'])
    check(res['hist'] == {1: 5398, 2: 562, 3: 454}, 'E:hist', res['hist'])
    check(res['ksym_pairs'] == 1080, 'E:ksym_pairs', res['ksym_pairs'])
    check(res['ksym_bad'] == 0, 'E:ksym_bad', res['ksym_bad'])
    return 8


# ---------------------------------------------------------------- block F
def block_F():
    q, rho, j = 8, 1, 3
    d = q
    G = 6 * d + 2
    G += (rho - G) % q
    p = 0b01101101  # word 10110110, bit i = letter i
    check(G == 57, 'F:G', G)
    check(minperiod(p, q) == q, 'F:prim', minperiod(p, q))
    D = Ds_all(p, q, d, G, j)
    zero_s = [s for s in range(1, q) if D[s + q] - D[s] == 0]
    check(zero_s == list(range(1, q)), 'F:zero', zero_s)
    check(D[2 * q] - D[q] != 0, 'F:q', D[2 * q] - D[q])
    # non-vacuous: the forms E_1..E_7 are nonzero as forms
    forms = E_vecs(q, d, G, j, q - 1)
    check(all(any(f) for f in forms), 'F:forms_nonzero')
    return 1


# ---------------------------------------------------------------- mutations
def mutations():
    caught = total = 0

    def expect_fail(name, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except AssertionError:
            caught += 1
            return
        raise AssertionError(f'mutation {name} not caught')

    # M1: E_s defined with + instead of - -> the E-FORCE-K identity fails.
    def m1():
        q, d, G, k = 3, 6, 40, 1
        s = 25
        D = Ds_all(0, q, d, G, k)
        ev = tuple(D[s + q] + D[s] for _ in range(1 << q))
        check(ev == tuple(-x for x in cut_vec(q, k)), 'G:E_plus')

    # M2: the wrap-around term of the autocorrelation is dropped.
    def m2():
        q, d, G, k = 2, 2, 14, 1
        S, T = S_T(3, q, d, G, k)
        M = len(S)
        enc = 0
        for i, x in enumerate(S):
            if x:
                enc |= 1 << (SLOT * i)
        sq = enc * enc
        conv = [(sq >> (SLOT * t)) & SLOT_MASK for t in range(2 * M - 1)]
        A = [conv[s] for s in range(M)]  # missing the s-M / s+M terms
        check(A == autocorr_all(S), 'G:wrap')

    # M3: the limit form is taken at k+1.
    def m3():
        q, rho, k = 4, 1, 2
        zs = set(range(1 << q))
        for s in range(1, 2 * q + 1):
            f = limit_vec(q, rho, k + 1, s)
            zs = {p for p in zs if f[p] == 0}
        g = math.gcd(q, k)
        check(zs == {p for p in range(1 << q) if inv_shift(p, q, g)},
              'G:limit_k')

    # M4: the span target is shifted to cut_{g+1}.
    def m4():
        q, rho, k = 6, 1, 2
        forms = [limit_vec(q, rho, k, s) for s in range(1, 2 * q + 1)]
        g = math.gcd(q, k)
        check(in_span(coeffs(cut_vec(q, g + 1), q),
                      [coeffs(f, q) for f in forms]), 'G:cut_target')

    # M5: the limit system is cut at S = q -> a primitive zero survives.
    def m5():
        q, rho, k = 8, 2, 5
        zs = set(range(1 << q))
        for s in range(1, q + 1):
            f = limit_vec(q, rho, k, s)
            zs = {p for p in zs if f[p] == 0}
        g = math.gcd(q, k)
        check(zs == {p for p in range(1 << q) if inv_shift(p, q, g)},
              'G:range_short')

    # M6: the E-system slice of the census is one step too long.
    def m6():
        q, d, G, k, p, L = 3, 3, 20, 2, 0b101, 8
        D = Ds_all(p, q, d, G, k)
        E = [D[s + q] - D[s] for s in range(1, G - q)]
        check(all(x == 0 for x in E[:L - q]), 'G:census_L')

    for name, fn in [('E_plus', m1), ('wrap', m2), ('limit_k', m3),
                     ('cut_target', m4), ('range_short', m5),
                     ('census_L', m6)]:
        expect_fail(name, fn)
    return caught, total


# ---------------------------------------------------------------- main
def main(argv):
    long = '--long' in argv
    mutate = '--mutate' in argv
    t0 = time.time()
    results = {}
    try:
        results['A'] = block_A()
        results['B'] = block_B()
        results['C'] = block_C()
        results['C2'] = block_C2(long)
        results['D'] = block_D()
        results['E'] = census()
        results['F'] = block_F()
        if mutate:
            caught, total = mutations()
            check(caught == total, 'G:mutations', (caught, total))
            results['G'] = f'{caught}/{total}'
    except AssertionError as exc:
        print('FAIL:', exc)
        return 1
    print('OK:', results, f'checks={CHECKS}', f'secs={round(time.time() - t0, 1)}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
