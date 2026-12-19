#!/usr/bin/env python3
"""Exact verifier for x10-o3-limit-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only, exact integer and Fraction arithmetic, no randomness,
no floating point in any decision.

Every count a block reports is asserted against a pinned table (expect()), so
a silently reduced range fails the run, and every block failure is fatal:
check() raises AssertionError and main() returns nonzero unless every block
result is true.  Coverage assertions pin the exact case classes of every scan,
so a scan that skips a case class fails even if its total count is unchanged.

Blocks
  A  the fast defect (C2-DEFECT) against the definitional 2m-circular n_11
     difference, every binary p, small range.
  B  Theorem d-IND: D_s at m = G+d equals D_s at m+q (d -> d+q at fixed G),
     for every 1 <= s <= G-k, over a pinned family; every case class
     (d >= s, d < s < d+q, d+q <= s) is covered.
  C  Corollary L-IND: E_s is independent of d, directly.
  D  LIMIT-Z at S = 2q: the zero set of L_1..L_2q equals the shift-gcd(q,k)
     locus, and cut_gcd(q,k) and cut_k lie in the span of the same forms.
  E  the extended scan q <= 6, k <= 10q: no primitive zero at S = 2q, and the
     count of cases where the locus equality fails at S = 2q.
  F  S0(q,rho,k) (least prefix with no primitive zero) and its maxima/range
     sets over q <= 8.
  G  the low-E-system witness (context guard).
  M  semantic mutations (--mutate): each mutation is applied to its
     designated block (count pins disabled, reduced range) and must be caught
     by that block's semantic assertion.

Usage: python3 verify_506_x10_o3_limit.py [--deep] [--mutate]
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
    """The c = 2 normal form (Sec. 1 of the note)."""

    def __init__(self, q, d, G, k):
        self.q, self.d, self.G, self.k = q, d, G, k
        self.rho = G % q
        self.m = G + d
        self.K = G - k
        self._blist = [self._b(j) for j in range(self.m)]
        self._cache = {}

    def A(self, a):                       # Delta_a
        if MUT == 'Delta_shift':
            return padd(v((a + self.rho + 1) % self.q), v(a % self.q), -1)
        return padd(v((a + self.rho) % self.q), v(a % self.q), -1)

    def F(self, a):                       # f_k(a)
        return padd(v((a + self.k) % self.q), v(a % self.q), -1)

    def H(self, a):                       # f_{k-rho}(a)
        return padd(v((a + self.k - self.rho) % self.q), v(a % self.q), -1)

    def e(self, t):
        if MUT == 'b_run_switch':
            return self.H(t) if t < self.K else self.F(t)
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
    K = G - k
    rho = G % q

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


# ---------------------------------------------------------------- blocks
def block_A():
    """The fast defect against the definitional circular pair count."""
    count = 0
    for q in range(2, 4):
        for D0 in range(1, 3):
            d = q * D0
            for rho in range(q):
                G = q * 7 + rho
                for k in range(1, min(G, 2 * q + 2)):
                    inst = Inst(q, d, G, k)
                    for s in range(0, G + 1):
                        for p in range(1 << q):
                            check(n11_def(q, d, G, k, p, s) == peval(inst.D(s), p),
                                  'A:defect', (q, D0, rho, k, s, p))
                            count += 1
    expect(count, 8968, 'A:count')


def block_B(qmax=5, D0max=3, tvals=2, s_cap=2):
    """Theorem d-IND over a pinned family, with case coverage asserted."""
    count = 0
    partial = 0
    cases = {'d_ge_s': 0, 'd_lt_s_lt_dq': 0, 'dq_le_s': 0}
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (6 * D0 + 1, 6 * D0 + 2)[:tvals]:
                    G = q * T + rho
                    kset = sorted(set(range(1, min(G, 2 * q + 1))) |
                                  set(range(max(1, G - 2 * q), G)))
                    for k in kset:
                        smax = min(G - k, s_cap * q)
                        if smax < 1:
                            continue
                        if MUT == 'dstep_minus':
                            d2 = d - q
                        else:
                            d2 = d + q
                        if d2 < 1:
                            continue
                        left = Inst(q, d, G, k)
                        right = Inst(q, d2, G, k)
                        for s in range(1, smax + 1):
                            check(is_zero_form(padd(right.D(s), left.D(s), -1), q),
                                  'B:d-IND', (q, D0, rho, T, k, s))
                            count += 1
                            if k >= q and s <= d:
                                partial += 1
                            if d >= s:
                                cases['d_ge_s'] += 1
                            elif d + q <= s:
                                cases['dq_le_s'] += 1
                            else:
                                cases['d_lt_s_lt_dq'] += 1
    expect(count, 8388 if not DEEP else 16380, 'B:count')
    expect(partial, 5514 if not DEEP else 10590, 'B:partial-theorem comparisons')
    expect(cases, {'d_ge_s': 7214, 'd_lt_s_lt_dq': 930, 'dq_le_s': 244} if not DEEP
           else {'d_ge_s': 14090, 'd_lt_s_lt_dq': 1890, 'dq_le_s': 400}, 'B:cases')
    # range assertion: every case class of the proof is nonempty
    check(all(x > 0 for x in cases.values()), 'B:coverage', cases)


def block_C(qmax=8, D0max=4):
    """Corollary L-IND: E_s (the limit form) is independent of d."""
    count = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                G = q * (6 + q) + rho
                while G < 3 * q + k:
                    G += q
                base = [Inst(q, q, G, k).E(s) for s in range(1, 2 * q + 1)]
                for D0 in range(2, D0max + 1):
                    forms = [Inst(q, q * D0, G, k).E(s) for s in range(1, 2 * q + 1)]
                    for s in range(1, 2 * q + 1):
                        check(is_zero_form(padd(forms[s - 1], base[s - 1], -1), q),
                              'C:L-IND', (q, rho, k, D0, s))
                        count += 1
    expect(count, 11088 if not DEEP else 24000, 'C:count')


def limit_scan(qmax):
    """For every q <= qmax, rho, non-orbit k <= 2q: locus and span data."""
    data = {}
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                forms = limit_forms(q, rho, k, 2 * q)
                nform = q if MUT == 'limit_S_q' else 2 * q
                vecs = [eval_vector(f, q) for f in forms[:nform]]
                zs = {p for p in range(1 << q) if all(vec[p] == 0 for vec in vecs)}
                target = periodic_locus(q, g)
                span_g = in_span(cut_form(q, g + 1) if MUT == 'span_g_plus1'
                                 else cut_form(q, g), forms)
                span_k = in_span(cut_form(q, k - 1) if MUT == 'span_k_minus1'
                                 else cut_form(q, k), forms)
                s0 = None
                live = set(range(1 << q))
                for S, vec in enumerate(vecs, 1):
                    live = {p for p in live if vec[p] == 0}
                    if not any(is_primitive(p, q) for p in live):
                        s0 = S
                        break
                data[(q, rho, k)] = dict(zs=zs, target=target, span_g=span_g,
                                        span_k=span_k, s0=s0)
    return data


def block_D(data, qmax=9):
    """LIMIT-Z at S = 2q and the span certificates."""
    ncases = nlocus = nspan_g = nspan_k = nprim = 0
    for (q, rho, k), rec in data.items():
        if q > qmax:
            continue
        ncases += 1
        check(rec['target'] <= rec['zs'], 'D:locus-contains-gcd', (q, rho, k))
        check(rec['zs'] == rec['target'], 'D:locus-equal', (q, rho, k))
        check(rec['span_g'], 'D:span-cut_g', (q, rho, k))
        check(rec['span_k'], 'D:span-cut_k', (q, rho, k))
        check(not any(is_primitive(p, q) for p in rec['zs']),
              'D:primitive-zeros', (q, rho, k))
        nlocus += 1
        nspan_g += 1
        nspan_k += 1
    expect(ncases, 408 if not DEEP else 570, 'D:cases')
    expect(nlocus, 408 if not DEEP else 570, 'D:locus-equal')
    expect(nspan_g, 408 if not DEEP else 570, 'D:span-cut_g')
    expect(nspan_k, 408 if not DEEP else 570, 'D:span-cut_k')
    expect(nprim, 0, 'D:primitive-zeros')
    # non-vacuity: the gcd locus has exactly 2^g words
    for q in (2, 3):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                check(len(periodic_locus(q, g)) == 2 ** g, 'D:locus-size', (q, g))


def block_E():
    """Extended scan: q <= 6, k <= 10q, no primitive zero at S = 2q."""
    ncases = nfail_locus = nprim = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(1, 10 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                forms = limit_forms(q, rho, k, 2 * q)
                vecs = [eval_vector(f, q) for f in forms]
                zs = {p for p in range(1 << q) if all(vec[p] == 0 for vec in vecs)}
                ncases += 1
                if zs != periodic_locus(q, g):
                    nfail_locus += 1
                if any(is_primitive(p, q) for p in zs):
                    nprim += 1
    expect(ncases, 550, 'E:cases')
    expect(nfail_locus, 85, 'E:locus-inequalities')
    expect(nprim, 0, 'E:primitive-zeros')


def block_F(data):
    """S0 maxima and range sets over q <= 8, every rho, non-orbit k <= 2q."""
    s0max = {}
    s0set = {}
    for (q, rho, k), rec in data.items():
        if q > 8:
            continue
        s0 = rec['s0']
        check(s0 is not None, 'F:S0-exists', (q, rho, k))
        s0max[q] = max(s0max.get(q, 0), s0)
        s0set.setdefault(q, set()).add(s0)
    expect(s0max, {2: 1, 3: 1, 4: 2, 5: 5, 6: 4, 7: 9, 8: 9}, 'F:S0-max')
    expect({q: sorted(v) for q, v in s0set.items()},
           {2: [1], 3: [1], 4: [1, 2], 5: [1, 2, 3, 5], 6: [1, 2, 3, 4],
            7: [1, 2, 3, 4, 5, 7, 9], 8: [1, 2, 3, 4, 5, 6, 8, 9]}, 'F:S0-sets')


def block_G():
    """The low-E-system witness: s = 1..q-1 does not force non-primitivity."""
    q, rho, k = 8, 1, 3
    p = 0b01101101
    inst = Inst(q, q, q * 8 + rho, k)
    vals = [peval(inst.E(s), p) for s in range(1, q + 1)]
    expect(vals[:q - 1], [0] * (q - 1), 'G:low-E-zero')
    check(vals[q - 1] != 0, 'G:E_q-nonzero', vals)
    check(is_primitive(p, q), 'G:witness-primitive')


# ---------------------------------------------------------------- mutations
MUTATION_TARGETS = {
    'Delta_shift': 'A',
    'Q_drop': 'A',
    'b_run_switch': 'A',
    'dstep_minus': 'B',
    'span_k_minus1': 'D',
    'limit_S_q': 'D',
    'span_g_plus1': 'D',
    'limit_k_plus1': 'D',
}


def run_workload(workload='full'):
    block_A()
    if workload == 'deep':
        block_B(qmax=6, D0max=3)
        block_C(qmax=9, D0max=5)
        data = limit_scan(10)
        block_D(data, qmax=10)
        block_E()
        block_F(data)
        block_G()
        return
    if workload == 'full':
        block_B()
        block_C()
        data = limit_scan(9)
        block_D(data)
        block_E()
        block_F(data)
        block_G()
        return
    raise ValueError(workload)


def run_mutation(name):
    """Run the designated block of a mutation on a reduced range."""
    if MUTATION_TARGETS[name] == 'A':
        block_A()
    elif MUTATION_TARGETS[name] == 'B':
        block_B(qmax=4, D0max=2, tvals=1)
    else:
        data = limit_scan(8)
        block_D(data, qmax=8)


def main(argv):
    global DEEP, MUT, PINS
    DEEP = '--deep' in argv
    if '--mutate' in argv:
        caught = []
        PINS = False
        for name in MUTATION_TARGETS:
            MUT = name
            try:
                run_mutation(name)
            except AssertionError:
                caught.append(name)
            finally:
                MUT = None
        PINS = True
        expect(sorted(caught), sorted(MUTATION_TARGETS), 'M:mutations-caught')
        print(f'OK ({CHECKS} checks, {len(caught)}/{len(MUTATION_TARGETS)} mutations caught)')
        return 0
    try:
        run_workload('deep' if DEEP else 'full')
    except AssertionError as error:
        print(f'FAIL: {error}')
        return 1
    print(f'OK ({CHECKS} checks)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
