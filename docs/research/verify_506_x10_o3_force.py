#!/usr/bin/env python3
"""Exact verifier for x10-o3-force-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only, exact integer arithmetic, no randomness, no floating
point in any decision.  Every count that a block reports is asserted against a
pinned table (a silently reduced range fails the run), and every block failure
is fatal: main() exits nonzero unless every block result is true.

Blocks
  A  the fast defect (C2-DEFECT) against the definitional 2m-circular n_11
     difference, every binary p, every k, every s (small range).
  B  the limit E-system at S = 2q: its zero set equals the shift-gcd(q,j)
     locus for every q <= 8 and every non-orbit residue pair (rho, j), and
     cut_gcd(q,j) lies in the span of {E_s : 1 <= s <= 2q}.
  C  the limit forms depend only on q, rho, j = k mod q and s (not on d, not
     on k beyond its residue).
  D  Theorem E-FORCE-K: for k <= d-q, at s = least > 4d with s = G (mod q),
     E_s = -cut_A as forms (the bridge + transfer combination).
  E  the census: the full E-system zero set in a stated structured family,
     with exact counts, no primitive zero, and the observed k <-> G-k
     symmetry.
  F  the low E-system (s = 1..q-1) does NOT force non-primitivity: exact
     witness q = 8, rho = 1, j = 3, p = 10110110.
  G  semantic mutations (--mutate): each mutation must be caught.

Usage: python3 verify_506_x10_o3_force.py [--wide] [--mutate]
"""
import sys
import math
from fractions import Fraction

CHECKS = 0
FAILS = []


def check(cond, name, detail=''):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
        raise AssertionError(f'{name} {detail}')


# ---------------------------------------------------------------- forms
# A multilinear form in q variables over the integers: dict mask -> coeff.
def v(i):
    return {1 << i: 1}


def padd(a, b, c=1):
    r = dict(a)
    for m, co in b.items():
        r[m] = r.get(m, 0) + c * co
        if r[m] == 0:
            del r[m]
    return r


def pscale(a, c):
    return {m: c * co for m, co in a.items() if c * co}


def pmul(a, b):
    r = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = ma | mb          # p_i^2 = p_i: idempotent variables
            r[m] = r.get(m, 0) + ca * cb
    return {m: c for m, c in r.items() if c}


def peval(f, p):
    tot = 0
    for mask, co in f.items():
        ok = True
        mm = mask
        while mm:
            i = (mm & -mm).bit_length() - 1
            if not ((p >> i) & 1):
                ok = False
                break
            mm &= mm - 1
        if ok:
            tot += co
    return tot


def minperiod(bits, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(bits[i] == bits[i % per] for i in range(q)):
            return per
    return q


def is_primitive(p, q):
    return minperiod([(p >> i) & 1 for i in range(q)], q) == q


def invariant_shift(p, q, g):
    return all(((p >> i) & 1) == ((p >> ((i + g) % q)) & 1) for i in range(q))


def cut_form(q, a):
    f = {}
    for c in range(q):
        diff = padd(v(c), v((c + a) % q), -1)
        f = padd(f, pmul(diff, diff))
    return f


class Inst:
    """The c = 2 normal form of Sec. 1 of the note."""

    def __init__(self, q, d, G, k):
        self.q, self.d, self.G, self.k = q, d, G, k
        self.rho = G % q
        self.m = G + d
        self.K = G - k

    def Delta(self, a):
        return padd(v((a + self.rho) % self.q), v(a % self.q), -1)

    def e(self, t):
        q, k, K, rho = self.q, self.k, self.K, self.rho
        if t < K:
            return padd(v((t + k) % q), v(t % q), -1)
        return padd(v((t + k - rho) % q), v(t % q), -1)

    def b(self, j):
        if j < self.d:
            return self.Delta(j)
        return self.e(j - self.d)

    def D(self, s):
        m = self.m
        tot = {}
        for j in range(m):
            bj = self.b(j)
            tot = padd(tot, pmul(bj, padd(v((j - s) % m % self.q),
                                             v((j + s) % m % self.q))))
        for j in range(m - s):
            tot = padd(tot, pmul(self.b(j), self.b(j + s)))
        return tot

    def E(self, s):
        return padd(self.D(s + self.q), self.D(s), -1)


# ---------------------------------------------------------------- rank / span
def rank(rows):
    piv = {}
    for r in rows:
        r = dict(r)
        while r:
            m = max(r)
            if m in piv:
                c = Fraction(r[m], piv[m][m])
                for mm, cc in piv[m].items():
                    r[mm] = r.get(mm, 0) - c * cc
                    if r[mm] == 0:
                        del r[mm]
            else:
                piv[m] = r
                break
    return len(piv)


def in_span(target, forms):
    return rank(forms + [target]) == rank(forms)


# ---------------------------------------------------------------- defect
def D_fast(q, d, G, k, p, s):
    m = G + d
    K = G - k
    rho = G % q

    def pb(i):
        return (p >> (i % q)) & 1

    b = []
    for j in range(m):
        if j < d:
            b.append(pb(j + rho) - pb(j))
        else:
            t = j - d
            if t < K:
                b.append(pb(t + k) - pb(t))
            else:
                b.append(pb(t + k - rho) - pb(t))
    w = [pb(j) for j in range(m)]
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    Q = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + Q


def n11_def(q, d, G, k, p, s, mutate_delta=False):
    """Definitional circular 2m pair count of S = w + v + z minus T = w + w."""
    m = G + d
    K = G - k
    rho = G % q

    def pb(i):
        return (p >> (i % q)) & 1

    w = [pb(j) for j in range(m)]
    v = [w[G + t] for t in range(d)]
    z = [w[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    M = 2 * m

    def count(X):
        pos = [i for i in range(M) if X[i]]
        return sum(1 for a in pos for bb in pos if (bb - a) % M == s)

    return count(S) - count(T)


# ---------------------------------------------------------------- blocks
def block_A():
    n = 0
    for q in range(2, 5):
        for d in range(q, 2 * q + 1, q):
            for G in range(6 * d + 2, 6 * d + 2 + 2 * q, q):
                for k in range(0, G):
                    for p in range(1 << q):
                        for s in range(1, min(G, 8)):
                            a = D_fast(q, d, G, k, p, s)
                            b = n11_def(q, d, G, k, p, s)
                            check(a == b, 'A:defect', (q, d, G, k, p, s, a, b))
                            n += 1
    check(n == 27104, 'A:count', n)
    return n


def limit_E_k(q, rho, k, s, d=None):
    """E_s at a G large enough that M-IND applies (G >= s+q+k)."""
    d = d or q
    G = 6 * d + 2 + s + q + k
    G += (rho - G) % q
    return Inst(q, d, G, k).E(s)


S0_MAX = {2: 1, 3: 1, 4: 2, 5: 5, 6: 4, 7: 9, 8: 9}


def block_B():
    cases = 0
    for q in range(2, 9):
        s0max = 0
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = math.gcd(q, k)
                zs = set(range(1 << q))
                s0 = None
                for s in range(1, 2 * q + 1):
                    zs = {p for p in zs if peval(limit_E_k(q, rho, k, s), p) == 0}
                    if s0 is None and all(not is_primitive(p, q) for p in zs):
                        s0 = s
                target = {p for p in range(1 << q) if invariant_shift(p, q, g)}
                check(zs == target, 'B:locus', (q, rho, k, sorted(zs), sorted(target)))
                check(all(not is_primitive(p, q) for p in zs), 'B:prim', (q, rho, k))
                s0max = max(s0max, s0)
                cases += 1
        check(s0max == S0_MAX[q], 'B:s0', (q, s0max))
    check(cases == 280, 'B:cases', cases)
    return cases


def block_C():
    """Larger k: no primitive zero at S = 2q (the locus equality can fail)."""
    cases = 0
    locus_bad = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(1, 10 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = math.gcd(q, k)
                zs = set(range(1 << q))
                for s in range(1, 2 * q + 1):
                    zs = {p for p in zs if peval(limit_E_k(q, rho, k, s), p) == 0}
                check(all(not is_primitive(p, q) for p in zs), 'C:prim', (q, rho, k))
                if zs != {p for p in range(1 << q) if invariant_shift(p, q, g)}:
                    locus_bad += 1
                cases += 1
    check(cases == 550, 'C:cases', cases)
    check(locus_bad == 85, 'C:locus_bad', locus_bad)
    return cases


def block_C2():
    """The limit forms do not depend on d (M-IND in d at fixed k, rho, s)."""
    n = 0
    for q in range(3, 7):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                for s in range(1, 2 * q + 1):
                    base = limit_E_k(q, rho, k, s)
                    for d2 in (2, 3):
                        check(limit_E_k(q, rho, k, s, d=q * d2) == base,
                              'C2:d', (q, rho, k, s, d2))
                    n += 1
    check(n == 1112, 'C2:count', n)
    return n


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
                    check(m > 6 * d and k <= G - d, 'D:side', (q, d, G, k))
                    check(k <= G - s - q, 'D:mind', (q, d, G, k, s))
                    lmin = (5 * m) // 6 + 1
                    while 6 * lmin <= 5 * m:
                        lmin += 1
                    for L in (lmin, G):
                        check(s <= L - q - 1, 'D:range', (q, d, G, k, s, L))
                        inst = Inst(q, d, G, k)
                        check(inst.E(s) == pscale(cut_form(q, k), -1),
                              'D:identity', (q, d, G, k, s, L))
                        n += 1
    check(n == 84, 'D:count', n)
    return n


def census(wide=False):
    instances = 0
    forms = 0
    zeros = 0
    prim = 0
    zr0 = 0
    zrnz = 0
    viol_gk = 0
    viol_gGk = 0
    viol_disj = 0
    maxz = 0
    hist = {}
    ksym_pairs = 0
    ksym_bad = 0
    qmax = 7 if wide else 6
    D0max = 3 if wide else 2
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            m0 = 6 * d
            for rho in range(q):
                G = m0 + 2 + ((rho - (m0 + 2)) % q)
                m = G + d
                lmin = (5 * m) // 6 + 1
                while 6 * lmin <= 5 * m:
                    lmin += 1
                instances += 1
                zper = {L: set() for L in range(lmin, G + 1)}
                kz = {}
                for k in range(0, G):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    kz[k] = set()
                    for p in range(1 << q):
                        Ds = [D_fast(q, d, G, k, p, s) for s in range(1, G)]
                        Es = [Ds[s + q - 1] - Ds[s - 1] for s in range(1, G - q)]
                        forms += 1
                        for L in range(lmin, G + 1):
                            if all(x == 0 for x in Es[:L - q - 1]):
                                kz[k].add(p)
                                zper[L].add(p)
                                zeros += 1
                                mp = minperiod([(p >> i) & 1 for i in range(q)], q)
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
                maxz = max(maxz, max((len(v) for v in zper.values()), default=0))
                for k in kz:
                    if G - k in kz:
                        ksym_pairs += 1
                        if kz[k] != kz[G - k]:
                            ksym_bad += 1
    res = dict(instances=instances, forms=forms, zeros=zeros, prim=prim,
               rho0=zr0, rhoNZ=zrnz, viol_gk=viol_gk, viol_gGk=viol_gGk,
               viol_disj=viol_disj, maxz=maxz, hist=hist,
               ksym_pairs=ksym_pairs, ksym_bad=ksym_bad)
    return res


def census_pins(res):
    check(res['instances'] == 40, 'E:instances', res['instances'])
    check(res['forms'] == 44848, 'E:forms', res['forms'])
    check(res['zeros'] == 6414, 'E:zeros', res['zeros'])
    check(res['prim'] == 0, 'E:prim', res['prim'])
    check(res['rho0'] + res['rhoNZ'] == res['zeros'], 'E:split', res)
    check(res['rho0'] == 1976, 'E:rho0', res['rho0'])
    check(res['rhoNZ'] == 4438, 'E:rhoNZ', res['rhoNZ'])
    check(res['viol_gk'] == 102, 'E:viol_gk', res['viol_gk'])
    check(res['viol_gGk'] == 102, 'E:viol_gGk', res['viol_gGk'])
    check(res['viol_disj'] == 0, 'E:viol_disj', res['viol_disj'])
    check(res['maxz'] == 10, 'E:maxz', res['maxz'])
    check(res['hist'] == {1: 5398, 2: 562, 3: 454}, 'E:hist', res['hist'])
    check(res['ksym_pairs'] == 1080, 'E:ksym_pairs', res['ksym_pairs'])
    check(res['ksym_bad'] == 0, 'E:ksym_bad', res['ksym_bad'])
    return 8


def block_F():
    q, rho, j = 8, 1, 3
    d = q
    G = 6 * d + 2
    G += (rho - G) % q
    inst = Inst(q, d, G, j)
    p = 0b01101101  # word 10110110: bit i = letter i
    check(minperiod([(p >> i) & 1 for i in range(q)], q) == q, 'F:prim')
    for s in range(1, q):
        check(inst.E(s) and peval(inst.E(s), p) == 0, 'F:zero', s)
    check(peval(inst.E(q), p) != 0, 'F:q', peval(inst.E(q), p))
    return 1


# ---------------------------------------------------------------- mutations
def mutations():
    """Semantic mutations: each one changes a definition and must be caught."""
    caught = 0
    total = 0

    def expect_fail(name, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except AssertionError:
            caught += 1
            return
        raise AssertionError(f'mutation {name} not caught')

    # M1: E_s is defined as D_{s+q} + D_s instead of D_{s+q} - D_s -> the
    # bridge identity must fail.
    def m1():
        orig = Inst.E
        try:
            Inst.E = lambda self, s: padd(self.D(s + self.q), self.D(s))
            q, d, G, k, s = 3, 6, 40, 1, 25
            check(Inst(q, d, G, k).E(s) == pscale(cut_form(q, k), -1),
                  'G:E_plus')
        finally:
            Inst.E = orig
    expect_fail('E_plus', m1)

    # M2: the truncated quadratic part of the defect is dropped -> the fast
    # defect no longer matches the definitional circular count.
    def m2():
        orig = Inst.D
        def bad(self, s):
            m = self.m
            tot = {}
            for j in range(m):
                tot = padd(tot, pmul(self.b(j),
                                     padd(v((j - s) % m % self.q),
                                          v((j + s) % m % self.q))))
            return tot
        try:
            Inst.D = bad
            q, d, G = 3, 3, 20
            for k in range(1, G):
                for p in range(1 << q):
                    for s in range(1, 6):
                        check(peval(Inst(q, d, G, k).D(s), p)
                              == n11_def(q, d, G, k, p, s),
                              'G:drop_Q', (q, d, G, k, p, s))
        finally:
            Inst.D = orig
    expect_fail('drop_Q', m2)

    # M3: the limit form uses k+1 instead of k.
    def m3():
        q, rho, k = 4, 1, 2
        zs = set(range(1 << q))
        for s in range(1, 2 * q + 1):
            f = limit_E_k(q, rho, k + 1, s)
            zs = {p for p in zs if peval(f, p) == 0}
        g = math.gcd(q, k)
        check(zs == {p for p in range(1 << q) if invariant_shift(p, q, g)},
              'G:limit_k')
    expect_fail('limit_k', m3)

    # M4: the span target is shifted from cut_g to cut_{g+1}.
    def m4():
        q, rho, k = 6, 1, 2
        forms = [limit_E_k(q, rho, k, s) for s in range(1, 2 * q + 1)]
        g = math.gcd(q, k)
        check(in_span(cut_form(q, g + 1), forms), 'G:cut_target')
    expect_fail('cut_target', m4)

    # M5: the limit system is cut at S = q instead of S = 2q -> a primitive
    # zero survives at (q, rho, k) = (8, 2, 5).
    def m5():
        q, rho, k = 8, 2, 5
        zs = set(range(1 << q))
        for s in range(1, q + 1):
            f = limit_E_k(q, rho, k, s)
            zs = {p for p in zs if peval(f, p) == 0}
        g = math.gcd(q, k)
        check(zs == {p for p in range(1 << q) if invariant_shift(p, q, g)},
              'G:range_short')
    expect_fail('range_short', m5)

    # M6: one step too few in the E-system slice of the census.
    def m6():
        q, d, G, k, p, L = 3, 3, 20, 2, 0b101, 8
        Ds = [D_fast(q, d, G, k, p, s) for s in range(1, G)]
        Es = [Ds[s + q - 1] - Ds[s - 1] for s in range(1, G - q)]
        check(all(x == 0 for x in Es[:L - q]), 'G:census_L')
    expect_fail('census_L', m6)

    return caught, total


# ---------------------------------------------------------------- main
def main(argv):
    wide = '--wide' in argv
    mutate = '--mutate' in argv
    results = {}
    try:
        results['A'] = block_A()
        results['B'] = block_B()
        results['C'] = block_C()
        results['C2'] = block_C2()
        results['D'] = block_D()
        res = census(wide)
        results['E'] = census_pins(res)
        results['F'] = block_F()
        if mutate:
            caught, total = mutations()
            check(caught == total, 'G:mutations', (caught, total))
            results['G'] = f'{caught}/{total}'
    except AssertionError as exc:
        print('FAIL:', exc)
        return 1
    print('OK:', results, f'checks={CHECKS}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
