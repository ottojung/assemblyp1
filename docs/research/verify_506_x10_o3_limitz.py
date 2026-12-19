#!/usr/bin/env python3
"""Exact verifier for x10-o3-limitz-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only, exact integers and Fraction arithmetic, no randomness,
no floating point in any decision.

Every count a block reports is asserted against a pinned table (expect()), so
a silently reduced range fails the run, and every block failure is fatal:
check() raises AssertionError and main() returns nonzero unless every block
result is true.

Blocks
  A  Theorem TAIL-CUT: at d = q D0 with D0 >= 2 and d >= q+k, for
     s = rho (mod q), s >= 4d+1, the limit form L_s equals -cut_k
     (the instance is the theorem's own (G', d), not a pinned limit).
  B  Corollary LIMIT-CONTAIN: with S0 the least tail s, no primitive
     zero of L_1..L_S0, and every zero is k-invariant (zero set inside
     the shift-gcd(q,k) locus).
  C  Corollaries E-FORCE-RANGE and ROT-CLS-RANGE: direct scan of every
     binary p at instances with S0 <= L-q-1 and G >= S0+q+k: no primitive
     E-system zero, and no primitive p with rot_k(P) lag-valid.
  D  The two computed statements kept as evidence (COMPUTED, not proved):
     (i) the reverse inclusion: at every p of the shift-gcd locus and
     every s <= 8q, L_s(p) = 0; (ii) the eventual q-periodicity of
     s -> L_s (its exact stabilization index per case is pinned).
  M  semantic mutations (--mutate): each mutation is applied to Block A
     with the side-condition assertions disabled and a reduced range, and
     must make the identity assertion fail.

Usage: python3 verify_506_x10_o3_limitz.py [--deep] [--mutate]
"""
import sys
from fractions import Fraction
from math import gcd

CHECKS = 0
MUT = None
DEEP = False
PINS = True


def check(cond, name, detail=''):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f'{name} {detail}')


def expect(actual, pinned, name):
    global CHECKS
    if not PINS:
        return
    CHECKS += 1
    if actual != pinned:
        raise AssertionError(f'{name} actual {actual!r} pinned {pinned!r}')


# ---------------------------------------------------------------- forms
# A multilinear form in q variables over Q: dict mask -> Fraction.
def v(i):
    return {1 << i: 1}


def padd(a, b, c=1):
    r = dict(a)
    for m, co in b.items():
        r[m] = r.get(m, 0) + c * co
        if r[m] == 0:
            del r[m]
    return r


def pmul(a, b):
    r = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = ma | mb                    # p_i^2 = p_i: idempotent variables
            r[m] = r.get(m, 0) + ca * cb
    return {m: c for m, c in r.items() if c}


def peval(f, p):
    return sum(co for mask, co in f.items() if mask & ~p == 0)


def eval_vector(f, q):
    """Evaluation of a multilinear form on every binary word (SOS DP)."""
    n = 1 << q
    arr = [0] * n
    for mask, co in f.items():
        arr[mask] += co
    for i in range(q):
        bit = 1 << i
        for p in range(n):
            if p & bit:
                arr[p] += arr[p ^ bit]
    return arr


def is_zero_form(f, q):
    return all(c == 0 for c in eval_vector(f, q))


def minperiod(bits, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(bits[i] == bits[i % per] for i in range(q)):
            return per
    return q


def is_primitive(p, q):
    return minperiod([(p >> i) & 1 for i in range(q)], q) == q


def periodic_locus(q, g):
    """{p : p_i = p_{i+g} for every i}, as a set of masks."""
    return {p for p in range(1 << q)
            if all(((p >> i) & 1) == ((p >> ((i + g) % q)) & 1) for i in range(q))}


def cut_form(q, a):
    f = {}
    for c in range(q):
        diff = padd(v(c), v((c + a) % q), -1)
        f = padd(f, pmul(diff, diff))
    return f


# ---------------------------------------------------------------- rank/span
def rref_pivots(rows):
    piv = {}
    for r in rows:
        r = dict(r)
        while r:
            m = max(r)
            if m in piv:
                c = Fraction(r[m], piv[m][m])
                for mm, cc in piv[m].items():
                    r[mm] = r.get(mm, Fraction(0)) - c * cc
                    if r[mm] == 0:
                        del r[mm]
            else:
                piv[m] = r
                break
    return piv


def rank(rows):
    return len(rref_pivots(rows))


def in_span(target, forms):
    return rank(forms + [target]) == rank(forms)


# ---------------------------------------------------------------- instance
class Inst:
    """The c = 2 normal form: w is the length-m prefix of the q-periodic p,
    v = w[G:m], z = rot_k(P), S = w+v+z, T = w+w, and D_s is C2-DEFECT."""

    def __init__(self, q, d, G, k):
        self.q, self.d, self.G, self.k = q, d, G, k
        self.rho = G % q
        self.m = G + d
        self.K = G - k
        self._blist = [self._b(j) for j in range(self.m)]
        self._cache = {}

    def A(self, a):                       # Delta_a
        return padd(v((a + self.rho) % self.q), v(a % self.q), -1)

    def F(self, a):                       # f_k(a)
        kk = self.k + 1 if MUT == 'F_shift' else self.k
        return padd(v((a + kk) % self.q), v(a % self.q), -1)

    def H(self, a):                       # f_{k-rho}(a)
        return padd(v((a + self.k - self.rho) % self.q), v(a % self.q), -1)

    def e(self, t):
        return self.F(t) if t < self.K else self.H(t)

    def _b(self, j):
        if j < self.d:
            return self.A(j)
        return self.e(j - self.d)

    def D(self, s):
        if s in self._cache:
            return self._cache[s]
        m = self.m
        tot = {}
        for j in range(m):
            bj = self._blist[j]
            tot = padd(tot, pmul(bj, padd(v((j - s) % m % self.q),
                                             v((j + s) % m % self.q))))
        if MUT != 'Q_drop':
            for j in range(m - s):
                tot = padd(tot, pmul(self._blist[j], self._blist[j + s]))
        self._cache[s] = tot
        return tot

    def E(self, s):
        return padd(self.D(s + self.q), self.D(s), -1)


def n11_def(q, d, G, k, p, s):
    """Definitional circular 2m pair count of S = w+v+z minus T = w+w."""
    m = G + d

    def pb(i):
        return (p >> (i % q)) & 1

    w = [pb(j) for j in range(m)]
    vv = [w[G + t] for t in range(d)]
    z = [w[(t + k) % G] for t in range(G)]
    S = w + vv + z
    T = w + w
    M = 2 * m

    def count(X):
        pos = [i for i in range(M) if X[i]]
        return sum(1 for a in pos for bb in pos if (bb - a) % M == s)

    return count(S) - count(T)


def limit_forms(q, rho, k, S, d=None, G=None):
    """The limit forms L_1..L_S at a pinned admissible instance."""
    if d is None:
        d = q
    if G is None:
        G = q * (6 + q) + rho
        while G <= 5 * d or G < S + q + k:
            G += q
    kk = k + 1 if MUT == 'limit_k_plus1' else k
    inst = Inst(q, d, G, kk)
    return [inst.E(s) for s in range(1, S + 1)]


def tail_start(q, k, rho):
    """S0: the least tail s = rho (mod q) with s >= 4 d + 1, d = q D0."""
    D0 = max(2, 1 + (k + q - 1) // q)
    d = q * D0
    s = 4 * d + 1 + ((rho - 4 * d - 1) % q)
    return d, s


# ---------------------------------------------------------------- block A
def block_A(qmax=8, kmax=4, reduced=False):
    """Theorem TAIL-CUT at the theorem's own instance (G', d)."""
    if reduced:
        qmax, kmax = 4, 2
    count = 0
    dcount = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                D0 = max(2, 1 + (k + q - 1) // q)
                for DD in (D0, D0 + 1):
                    if MUT == 'd_below':
                        DD = D0 - 1
                    d = q * DD
                    if MUT is None:
                        check(DD >= 2, 'A:D0', (q, rho, k, DD))
                        check(d >= q + k, 'A:d>=q+k', (q, rho, k, DD))
                        check(k <= d - q, 'A:k<=d-q', (q, rho, k, DD))
                    s = 4 * d + 1 + ((rho - 4 * d - 1) % q)
                    if MUT == 's_off':
                        s += 1
                    if MUT is None:
                        check(s >= 4 * d + 1, 'A:s>=4d+1', (q, rho, k, DD, s))
                        check(s % q == rho % q, 'A:s=rho', (q, rho, k, DD, s))
                    G = s + d
                    if MUT is None:
                        check(G >= s + q + k, 'A:G>=s+q+k', (q, rho, k, DD, s))
                        check(s <= G - q - 1, 'A:E-range', (q, rho, k, DD, s))
                    kk = k - 1 if MUT == 'k_minus1' else k
                    inst = Inst(q, d, G, kk)
                    lhs = inst.E(s)
                    sign = -1 if MUT == 'sign_flip' else 1
                    a = k + 1 if MUT == 'cut_k_plus1' else k
                    target = cut_form(q, a)
                    ok = is_zero_form(padd(lhs, target, sign), q)
                    check(ok, 'A:tail-cut', (q, rho, k, DD, s))
                    count += 1
                    if q <= 3 and DD == D0:
                        for p in range(1 << q):
                            dl = (n11_def(q, d, G, kk, p, s + q)
                                  - n11_def(q, d, G, kk, p, s))
                            check(dl == peval(lhs, p), 'A:definitional-E', (q, rho, k, s, p))
                            check(dl == -peval(target, p), 'A:definitional-cut', (q, rho, k, s, p))
                            dcount += 1
    if not reduced:
        expect(count, 1120 if not DEEP else 2040, 'A:count')
        expect(dcount, 144 if not DEEP else 180, 'A:definitional-count')
        # sharpness witness: d < q+k, the identity fails (Sec. 2.4 of the note)
        q, rho, k, D0 = 3, 1, 5, 2
        d = q * D0
        s = 4 * d + 1 + ((rho - 4 * d - 1) % q)
        G = s + d
        inst = Inst(q, d, G, k)
        lhs = inst.E(s)
        ck = cut_form(q, k)
        check(s == 25, 'A:witness-s', s)
        check(peval(lhs, 1) == -3, 'A:witness-L', peval(lhs, 1))
        check(-peval(ck, 1) == -2, 'A:witness-cut', -peval(ck, 1))
        check(not is_zero_form(padd(lhs, ck), q), 'A:witness-fails')


# ---------------------------------------------------------------- block B
def block_B(qmax=7, kmax=3):
    """Corollary LIMIT-CONTAIN: no primitive zero among L_1..L_S0."""
    if MUT is not None:
        qmax, kmax = 4, 1
    cases = 0
    zeros = 0
    prim_zeros = 0
    outside_locus = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                d, S0 = tail_start(q, k, rho)
                forms = limit_forms(q, rho, k, S0)
                ev = [eval_vector(f, q) for f in forms]
                loc = periodic_locus(q, g)
                check(len(loc) == (1 << g), 'B:locus-size', (q, k, g))
                for p in range(1 << q):
                    if all(e[p] == 0 for e in ev):
                        zeros += 1
                        if is_primitive(p, q):
                            prim_zeros += 1
                        if p not in loc:
                            outside_locus += 1
                cases += 1
    check(prim_zeros == 0, 'B:no-primitive-zero', prim_zeros)
    check(outside_locus == 0, 'B:zero-inside-locus', outside_locus)
    check(zeros > 0, 'B:nonvacuous', zeros)
    expect((cases, zeros, prim_zeros, outside_locus),
           (273, 714, 0, 0) if not DEEP else (560, 1848, 0, 0), 'B:pins')


# ---------------------------------------------------------------- block C
def block_C(qmax=4, kmax=2):
    """Direct E-FORCE and ROT-CLS-(1) at instances in the proved range."""
    if MUT is not None:
        qmax, kmax = 2, 1
    e_ceck = 0
    e_bad = 0
    r_bad = 0
    instances = 0
    for q in range(2, qmax + 1):
        for rho in range(1, q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                d, S0 = tail_start(q, k, rho)
                for extra in (0, q):
                    G = S0 + q + k + extra
                    m = G + d
                    L = max(S0 + q + 1, (5 * m) // 6 + 1)
                    if L > G:
                        continue
                    check(5 * m < 6 * L, 'C:admissible', (q, rho, k, G, L))
                    check(S0 <= L - q - 1, 'C:S0-range', (q, rho, k, G, L, S0))
                    check(G >= S0 + q + k, 'C:G-range', (q, rho, k, G, L, S0))
                    kk = k - 1 if MUT == 'k_minus1' else k
                    inst = Inst(q, d, G, kk)
                    Es = [inst.E(s) for s in range(1, L - q - 1 + 1)]
                    ev = [eval_vector(f, q) for f in Es]
                    for p in range(1 << q):
                        if not is_primitive(p, q):
                            continue
                        e_ceck += 1
                        if all(e[p] == 0 for e in ev):
                            e_bad += 1
                        # ROT-CLS-(1): rot_k(P) lag-valid would force E_s = 0
                        if all(peval(inst.D(s), p) == 0 for s in range(1, L)):
                            r_bad += 1
                    instances += 1
    check(e_bad == 0, 'C:E-FORCE', e_bad)
    check(r_bad == 0, 'C:ROT-CLS', r_bad)
    expect((instances, e_ceck, e_bad, r_bad),
           (20, 216, 0, 0) if not DEEP else (78, 1764, 0, 0), 'C:pins')


# ---------------------------------------------------------------- block D
def block_D(qmax=7, kmax=2, S=6):
    """COMPUTED evidence: reverse inclusion and eventual q-periodicity."""
    if MUT is not None:
        qmax, kmax = 3, 1
    loc_checks = 0
    loc_fail = 0
    per_cases = 0
    per_max = {}
    early_fail = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                forms = limit_forms(q, rho, k, S * q)
                keys = [tuple(sorted(f.items())) for f in forms]
                ev = [eval_vector(f, q) for f in forms]
                for p in periodic_locus(q, g):
                    for s in range(1, S * q + 1):
                        loc_checks += 1
                        if ev[s - 1][p] != 0:
                            loc_fail += 1
                s0 = None
                for cand in range(1, S * q - q + 1):
                    if all(keys[s - 1] == keys[s - 1 + q]
                           for s in range(cand, S * q - q + 1)):
                        s0 = cand
                        break
                check(s0 is not None, 'D:stabilizes', (q, rho, k))
                per_cases += 1
                per_max[q] = max(per_max.get(q, 0), s0)
                if any(keys[s - 1] != keys[s - 1 + q] for s in range(1, s0)):
                    early_fail += 1
    check(loc_fail == 0, 'D:locus-subset-zeros', loc_fail)
    expect(loc_checks, 16656 if not DEEP else 76320, 'D:locus-checks')
    expect(per_cases, 182 if not DEEP else 420, 'D:period-cases')
    expect(tuple(sorted(per_max.items())),
           ((2, 1), (3, 5), (4, 7), (5, 9), (6, 11), (7, 13)) if not DEEP
           else ((2, 1), (3, 8), (4, 11), (5, 14), (6, 17), (7, 20), (8, 23)),
           'D:per-max')
    expect(early_fail, 125 if not DEEP else 315, 'D:early-fail')


# ---------------------------------------------------------------- block E
def block_E(qmax=7, kmax=2):
    """COMPUTED: cut_g (and cut_k) in the span of one tail cycle of L_s."""
    if MUT is not None:
        qmax, kmax = 3, 1
    count = 0
    distinct = 0
    bad = 0

    def as_row(vec):
        return {i: Fraction(x) for i, x in enumerate(vec) if x}

    for q in range(2, qmax + 1):
        for rho in range(1, q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                d, S0 = tail_start(q, k, rho)
                forms = limit_forms(q, rho, k, S0 + q - 1)
                cyc = [as_row(eval_vector(f, q))
                       for f in forms[S0 - 1:S0 + q - 1]]
                cg = as_row(eval_vector(cut_form(q, g), q))
                ck = as_row(eval_vector(cut_form(q, k), q))
                if not in_span(cg, cyc):
                    bad += 1
                if not in_span(ck, cyc):
                    bad += 1
                if any(cg.get(i, 0) != ck.get(i, 0) for i in range(1 << q)):
                    distinct += 1
                count += 1
    check(bad == 0, 'E:span', bad)
    check(distinct > 0, 'E:nonvacuous', distinct)
    expect((count, distinct, bad), (140, 52, 0) if not DEEP else (336, 114, 0), 'E:pins')


# ---------------------------------------------------------------- main
def main(argv):
    global MUT, DEEP, PINS, CHECKS
    deep = '--deep' in argv
    mutate = '--mutate' in argv
    DEEP = deep
    try:
        if not mutate:
            block_A(qmax=9 if deep else 8, kmax=5 if deep else 4)
            block_B(qmax=8 if deep else 7, kmax=4 if deep else 3)
            block_C(qmax=5 if deep else 4, kmax=3 if deep else 2)
            block_D(qmax=8 if deep else 7, kmax=3 if deep else 2, S=8 if deep else 6)
            block_E(qmax=8 if deep else 7, kmax=3 if deep else 2)
            print(f'OK ({CHECKS} checks)')
            return 0
        PINS = False
        caught = {}
        for name in ('d_below', 'F_shift', 'cut_k_plus1', 'k_minus1',
                     'sign_flip', 'Q_drop'):
            MUT = name
            CHECKS = 0
            try:
                block_A(reduced=True)
            except AssertionError:
                caught[name] = True
            else:
                caught[name] = False
        MUT = None
        print('mutation results:', caught)
        check(all(caught.values()), 'M:all-caught', caught)
        check(len(caught) == 6, 'M:targets', len(caught))
        print(f'MUTATE OK ({CHECKS} checks, {sum(caught.values())}/{len(caught)} caught)')
        return 0
    except AssertionError as exc:
        print(f'FAILED: {exc}')
        return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
