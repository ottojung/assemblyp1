#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-limit-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for this audit; it shares no code with the packet
verifier verify_506_x10_o3_limit.py.  Standard library only, exact integer
and Fraction arithmetic, no randomness, no floating point in any decision.

Representation: a multilinear form in p_0..p_{q-1} is a sparse dict
mask -> integer coefficient, reduced by p_i^2 = p_i.  The defect D_s is
computed from the C2-DEFECT formula, but every sum over the length-m word is
collapsed to residue classes (each run of b is q-periodic in j), which is
exact and independent of the packet's dense evaluation-vector engine.  The
definitional 2m-circular pair count is built separately and compared with
the formula on a small range.

Blocks
  DEF  definitional 2m-circular pair count against C2-DEFECT
  DIND Theorem FULL d-IND over a pinned family, with the three case classes
  DEC  the eight-piece decomposition and the d-step total identity
  PART the per-piece proof of Theorem PARTIAL d-IND: its step-4 identity
  VAN  the vanishing display of Sec. 2.2 (correct and displayed forms)
  LIND Corollary L-IND slices
  LIM  the S = 2q limit scan (q <= 9; q = 10 with --deep)
  EXT  the extended q <= 6, k <= 10q scan
  OBS  the obstruction counters (periodicity, translation variance, extras)
  LOW  the low-E witness
  MUT  semantic mutations (--mutate)

Every count is pinned and asserted; every block failure is fatal.

Usage: python3 verify_506_x10_o3_limit_audit.py [--deep] [--mutate] [--print-pins]
"""
import sys
from fractions import Fraction
from math import gcd

CHECKS = 0
PINS = True
PRINT_PINS = False
MUT = None
DEEP = False
PINS_TABLE = {
    'DEC:cases': {'d>=s': 681, 'd<s<d+q': 160, 'd+q<=s': 67},
    'DEC:count': 908,
    'DEC:small-K': 48,
    'DEF:count': 394,
    'DIND:cases': {'d>=s': 7214, 'd<s<d+q': 930, 'd+q<=s': 244},
    'DIND:count': 8388,
    'DIND:partial': 5514,
    'EXT:cases': 550,
    'EXT:extra-zeros': [0, 5, 10, 15],
    'EXT:locus-failures': 85,
    'EXT:primitive': 0,
    'LIM:cases': 408,
    'LIM:cases:deep': 570,
    'LIM:locus': 408,
    'LIM:locus:deep': 570,
    'LIM:primitive': 0,
    'LIM:primitive:deep': 0,
    'LIM:s0-max': [1, 1, 2, 5, 4, 9, 9],
    'LIM:s0-sets': {2: [1], 3: [1], 4: [1, 2], 5: [1, 2, 3, 5], 6: [1, 2, 3, 4],
                    7: [1, 2, 3, 4, 5, 7, 9], 8: [1, 2, 3, 4, 5, 6, 8, 9]},
    'LIM:span-g': 408,
    'LIM:span-g:deep': 570,
    'LIM:span-k': 408,
    'LIM:span-k:deep': 570,
    'LIND:count': 11088,
    'LOW:zero': [0, 0, 0, 0, 0, 0, 0],
    'MUT:caught': ['dstep_s_plus1', 'limit_S_q', 'q_drop', 'span_g_plus1', 'span_k_minus1'],
    'OBS:note-example': (-2, -2),
    'OBS:periodicity': (1024, 539),
    'OBS:translation': (4, 3),
    'PART:bad-S': 604,
    'PART:bad-w': 408,
    'PART:total': 992,
    'VAN:count': 72,
    'VAN:witness': (0, 1, 0),
}


def check(cond, name, detail=''):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f'{name} {detail}')


def pname(name):
    return name + (':deep' if DEEP else '')


def expect(actual, name):
    global CHECKS
    if PRINT_PINS:
        PINS_TABLE[name] = actual
        return
    if not PINS:
        return
    CHECKS += 1
    if name not in PINS_TABLE:
        raise AssertionError(f'{name}: no pinned value (actual {actual!r})')
    if actual != PINS_TABLE[name]:
        raise AssertionError(f'{name}: actual {actual!r} pinned {PINS_TABLE[name]!r}')


# ---------------------------------------------------------------- forms
def fvar(q, i):
    return {1 << (i % q): 1}


def fadd(a, b, cb=1):
    r = dict(a)
    for mask, co in b.items():
        val = r.get(mask, 0) + cb * co
        if val:
            r[mask] = val
        elif mask in r:
            del r[mask]
    return r


def fmul(a, b):
    r = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            mask = ma | mb                      # p_i^2 = p_i
            r[mask] = r.get(mask, 0) + ca * cb
    return {mask: co for mask, co in r.items() if co}


def feval(f, p):
    return sum(co for mask, co in f.items() if mask & ~p == 0)


def form_values(f, q):
    return [feval(f, p) for p in range(1 << q)]


def rank(rows):
    """Exact rank over Q of sparse integer rows (RREF, lowest mask pivot)."""
    piv = {}
    for row in rows:
        r = {m: Fraction(c) for m, c in row.items()}
        while r:
            m = min(r)
            if m in piv:
                c = r[m] / piv[m][m]
                for mm, cc in piv[m].items():
                    val = r.get(mm, Fraction(0)) - c * cc
                    if val:
                        r[mm] = val
                    elif mm in r:
                        del r[mm]
            else:
                piv[m] = r
                break
    return len(piv)


def in_span(target, forms):
    return rank(list(forms) + [target]) == rank(forms)


def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(((p >> i) & 1) == ((p >> (i % per)) & 1) for i in range(q)):
            return per
    return q


def is_primitive(p, q):
    return minperiod(p, q) == q


def periodic_locus(q, g):
    return {p for p in range(1 << q)
            if all(((p >> i) & 1) == ((p >> ((i + g) % q)) & 1) for i in range(q))}


def cut_form(q, a):
    f = {}
    for c in range(q):
        diff = fadd(fvar(q, c), fvar(q, c + a), -1)
        f = fadd(f, fmul(diff, diff))
    return f


def resonances(q, lo, hi):
    """Counts of integers j in [lo,hi) by residue j mod q."""
    out = [0] * q
    if hi <= lo:
        return out
    for c in range(q):
        first = lo + ((c - lo) % q)
        if first < hi:
            out[c] = (hi - first + q - 1) // q
    return out


def S_form(q, t):
    out = {}
    for c in range(q):
        out = fadd(out, fmul(fvar(q, c), fvar(q, c + t)))
    return out


def mobius(f, q):
    """Monomial coefficients from the values of f on the binary cube."""
    out = {}
    for T in range(1 << q):
        tot = 0
        U = T
        while True:
            val = sum(co for mask, co in f.items() if mask & ~U == 0)
            if (bin(T).count('1') - bin(U).count('1')) % 2:
                tot -= val
            else:
                tot += val
            if U == 0:
                break
            U = (U - 1) & T
        if tot:
            out[T] = tot
    return out


# ---------------------------------------------------------------- instances
class Instance:
    """The c = 2 normal form with the defect from C2-DEFECT.

    Runs of b on [0,m):  [0,d) -> A(j),  [d,m-k) -> F(j),  [m-k,m) -> H(j).
    Every run is q-periodic in j (d = 0 mod q), so sums over j collapse to
    residue classes; the collapse is checked against the direct sum in DEF.
    """

    def __init__(self, q, d, G, k):
        self.q, self.d, self.G, self.k = q, d, G, k
        self.rho = G % q
        self.m = G + d
        self.K = G - k
        self._cache = {}
        self.runs = ((0, d), (d, self.m - k), (self.m - k, self.m))

    def p(self, a):
        return fvar(self.q, a)

    def A(self, a):
        return fadd(self.p(a + self.rho), self.p(a), -1)

    def F(self, a):
        return fadd(self.p(a + self.k), self.p(a), -1)

    def H(self, a):
        return fadd(self.p(a + self.k - self.rho), self.p(a), -1)

    def W(self, a):
        return fadd(self.A(a), self.F(a), -1)

    def runform(self, run, c):
        return (self.A(c), self.F(c), self.H(c))[run]

    def b(self, j):
        if j < self.d:
            return self.A(j)
        if j < self.m - self.k:
            return self.F(j)
        return self.H(j)

    def D_direct(self, s):
        q = self.q
        tot = {}
        for j in range(self.m):
            tot = fadd(tot, fmul(self.b(j), fadd(self.p((j - s) % self.m), self.p((j + s) % self.m))))
        for j in range(self.m - s):
            tot = fadd(tot, fmul(self.b(j), self.b(j + s)))
        return tot

    def D(self, s):
        if s in self._cache:
            return self._cache[s]
        q = self.q
        if s < 0 or s >= self.m:
            raise ValueError('D_s outside 0 <= s < m')
        lin = {}
        for run, (lo, hi) in enumerate(self.runs):
            for c, cnt in enumerate(resonances(q, lo, hi)):
                if cnt:
                    lin = fadd(lin, fmul(self.runform(run, c), fadd(self.p(c - s), self.p(c + s))), cnt)
        quad = {}
        for run, (lo, hi) in enumerate(self.runs):
            for run2, (lo2, hi2) in enumerate(self.runs):
                a = max(lo, lo2 - s)
                b = min(hi, hi2 - s, self.m - s)
                for c, cnt in enumerate(resonances(q, a, b)):
                    if cnt:
                        quad = fadd(quad, fmul(self.runform(run, c), self.runform(run2, c + s)), cnt)
        # the circular slip: w_{j-s} = p_{j-s} + Delta_{j-s} for j < s, and
        # w_{j+s} = p_{j+s} - Delta_{j+s-rho} for j >= m-s
        slip = {}
        for run, (lo, hi) in enumerate(self.runs):
            for c, cnt in enumerate(resonances(q, max(lo, 0), min(hi, s))):
                if cnt:
                    slip = fadd(slip, fmul(self.runform(run, c), self.A(c - s)), cnt)
            for c, cnt in enumerate(resonances(q, max(lo, self.m - s), min(hi, self.m))):
                if cnt:
                    slip = fadd(slip, fmul(self.runform(run, c), self.A(c + s - self.rho)), -cnt)
        out = fadd(fadd(lin, quad), slip)
        self._cache[s] = out
        return out

    def E(self, s):
        return fadd(self.D(s + self.q), self.D(s), -1)


def limit_forms(q, rho, k, S, d=None, G=None):
    """L_1..L_S at an admissible instance; (d,G)-independent by L-IND."""
    if d is None:
        d = q
    if G is None:
        G = q * (6 + q) + rho
        while G <= 5 * d or G < S + q + k:
            G += q
    inst = Instance(q, d, G, k)
    return [inst.E(s) for s in range(1, S + 1)]


def n11_form(q, d, G, k, s):
    """Definitional ordered pair count difference on the 2m circle, as a form."""
    m = G + d
    pb = lambda i: fvar(q, i)
    w = [pb(j) for j in range(m)]
    vv = [w[G + t] for t in range(d)]
    z = [w[(t + k) % G] for t in range(G)]
    S = w + vv + z
    T = w + w
    M = 2 * m

    def count(X):
        tot = {}
        for a in range(M):
            tot = fadd(tot, fmul(X[a], X[(a + s) % M]))
        return tot
    return fadd(count(S), count(T), -1)


def word_S(q, d, G, k, p):
    m = G + d
    pb = lambda i: (p >> (i % q)) & 1
    w = [pb(j) for j in range(m)]
    vv = [w[G + t] for t in range(d)]
    z = [w[(t + k) % G] for t in range(G)]
    return w + vv + z


# ---------------------------------------------------------------- blocks
def block_DEF():
    count = 0
    for q in (2, 3):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = q * 6 + rho
                for k in range(1, min(G, 2 * q + 2)):
                    I = Instance(q, d, G, k)
                    for s in range(0, min(G + 1, 2 * q + 1)):
                        if MUT != 'delta_shift':
                            ref = n11_form(q, d, G, k, s)
                        else:
                            ref = n11_form(q, d, G, k, s)
                        direct = I.D_direct(s) if MUT != 'q_drop' else {m: c for m, c in I.D_direct(s).items() if bin(m).count('1') < 2}
                        check(I.D(s) == direct, 'DEF:residue-collapse', (q, D0, rho, k, s))
                        check(I.D(s) == ref, 'DEF:formula', (q, D0, rho, k, s))
                        count += 1
    expect(count, 'DEF:count')


def block_DIND(qmax=5, D0max=3, tvals=2, scap=2):
    count = partial = 0
    cases = {'d>=s': 0, 'd<s<d+q': 0, 'd+q<=s': 0}
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for rho in range(q):
                for T in (6 * D0 + 1, 6 * D0 + 2)[:tvals]:
                    G = q * T + rho
                    kset = sorted(set(range(1, min(G, 2 * q + 1))) | set(range(max(1, G - 2 * q), G)))
                    for k in kset:
                        smax = min(G - k, scap * q)
                        if smax < 1:
                            continue
                        d2 = d + q
                        left, right = Instance(q, d, G, k), Instance(q, d2, G, k)
                        for s in range(1, smax + 1):
                            if MUT == 'dstep_s_plus1':
                                check(right.D(s + 1) == left.D(s), 'DIND:step', (q, D0, rho, T, k, s))
                            else:
                                check(right.D(s) == left.D(s), 'DIND:step', (q, D0, rho, T, k, s))
                            count += 1
                            if k >= q and s <= d:
                                partial += 1
                            if d >= s:
                                cases['d>=s'] += 1
                            elif d + q <= s:
                                cases['d+q<=s'] += 1
                            else:
                                cases['d<s<d+q'] += 1
    expect(count, 'DIND:count')
    expect(partial, 'DIND:partial')
    expect(cases, 'DIND:cases')
    check(all(x > 0 for x in cases.values()), 'DIND:coverage', cases)


def window_sum(I, lo, hi, g):
    out = {}
    for c in range(lo, hi):
        out = fadd(out, g(c))
    return out


def period_sum(I, g):
    out = {}
    for c in range(I.q):
        out = fadd(out, g(c))
    return out


def decomposition(I, s):
    b0 = lambda j: I.F(j - I.d)
    c = lambda j: fadd(I.b(j), b0(j), -1)
    out = {key: {} for key in ('P1', 'P2', 'R_lin', 'R_t1', 'R_t2', 'R_cb0', 'R_b0c', 'R_cc')}
    for j in range(I.m):
        out['P1'] = fadd(out['P1'], fmul(b0(j), fadd(I.p(j - s), I.p(j + s))))
        out['R_lin'] = fadd(out['R_lin'], fmul(c(j), fadd(I.p(j - s), I.p(j + s))))
        if j < s:
            out['R_t1'] = fadd(out['R_t1'], fmul(I.b(j), I.A(j - s)))
        if j >= I.m - s:
            out['R_t2'] = fadd(out['R_t2'], fmul(I.b(j), I.A(j + s - I.rho)), -1)
    for j in range(I.m - s):
        out['P2'] = fadd(out['P2'], fmul(b0(j), b0(j + s)))
        out['R_cb0'] = fadd(out['R_cb0'], fmul(c(j), b0(j + s)))
        out['R_b0c'] = fadd(out['R_b0c'], fmul(b0(j), c(j + s)))
        out['R_cc'] = fadd(out['R_cc'], fmul(c(j), c(j + s)))
    return out


def dstep_claim(I, s):
    out = {}
    for c in range(I.q):
        out = fadd(out, fmul(I.W(c), fadd(I.p(c - s + I.rho), I.p(c + s + I.k))))
    return out


def block_DEC(qmax=4, D0max=2):
    count = 0
    cases = {'d>=s': 0, 'd<s<d+q': 0, 'd+q<=s': 0}
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for rho in range(q):
                G = q * (6 * D0 + 1) + rho
                for k in range(1, min(G, 2 * q + 2)):
                    for s in range(1, min(G - k, 2 * q) + 1):
                        I0, I1 = Instance(q, d, G, k), Instance(q, d + q, G, k)
                        parts0, parts1 = decomposition(I0, s), decomposition(I1, s)
                        keys = ('P1', 'P2', 'R_lin', 'R_t1', 'R_t2', 'R_cb0', 'R_b0c', 'R_cc')
                        total = {}
                        for key in keys:
                            total = fadd(total, fadd(parts1[key], parts0[key], -1))
                        check(total == dstep_claim(I0, s), 'DEC:total', (q, D0, rho, k, s))
                        check(fadd(parts1['P1'], parts0['P1'], -1) ==
                              period_sum(I0, lambda c: fmul(I0.F(c), fadd(I0.p(c - s), I0.p(c + s)))),
                              'DEC:P1', (q, D0, rho, k, s))
                        check(fadd(parts1['P2'], parts0['P2'], -1) ==
                              period_sum(I0, lambda c: fmul(I0.F(c), I0.F(c + s))),
                              'DEC:P2', (q, D0, rho, k, s))
                        check(fadd(fadd(parts1['P1'], parts0['P1'], -1),
                                   fadd(parts1['P2'], parts0['P2'], -1)) ==
                              period_sum(I0, lambda c: fmul(I0.F(c), fadd(I0.p(c - s), I0.p(c + s + I0.k)))),
                              'DEC:P1P2', (q, D0, rho, k, s))
                        check(fadd(parts1['R_lin'], parts0['R_lin'], -1) ==
                              period_sum(I0, lambda c: fmul(I0.W(c), fadd(I0.p(c - s), I0.p(c + s)))),
                              'DEC:Rlin', (q, D0, rho, k, s))
                        check(fadd(parts1['R_t2'], parts0['R_t2'], -1) == {},
                              'DEC:Rt2', (q, D0, rho, k, s))
                        check(fadd(parts1['R_cb0'], parts0['R_cb0'], -1) ==
                              period_sum(I0, lambda c: fmul(I0.W(c), I0.F(c + s))),
                              'DEC:Rcb0', (q, D0, rho, k, s))
                        check(fadd(parts1['R_t1'], parts0['R_t1'], -1) ==
                              window_sum(I0, I0.d, min(I0.d + q, s), lambda c: fmul(I0.W(c), I0.A(c - s))),
                              'DEC:Rt1', (q, D0, rho, k, s))
                        if d >= s:
                            wlo, whi = 0, q
                        elif s < d + q:
                            wlo, whi = 0, d + q - s
                        else:
                            wlo, whi = 0, 0
                        check(fadd(parts1['R_b0c'], parts0['R_b0c'], -1) ==
                              window_sum(I0, wlo, whi, lambda c: fmul(I0.F(c), I0.W(c + s))),
                              'DEC:Rb0c', (q, D0, rho, k, s))
                        check(fadd(parts1['R_cc'], parts0['R_cc'], -1) ==
                              window_sum(I0, wlo, whi, lambda c: fmul(I0.W(c), I0.W(c + s))),
                              'DEC:Rcc', (q, D0, rho, k, s))
                        if d >= s:
                            cases['d>=s'] += 1
                        elif d + q <= s:
                            cases['d+q<=s'] += 1
                        else:
                            cases['d<s<d+q'] += 1
                        count += 1
    expect(count, 'DEC:count')
    expect(cases, 'DEC:cases')
    check(all(x > 0 for x in cases.values()), 'DEC:coverage', cases)
    # a slice with q > G-k, where only the d >= s case can occur
    small = 0
    for q in (3, 4, 5):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for T in (1, 2):
                    G = q * T + rho
                    for k in range(G - 1, G):
                        if k < 1:
                            continue
                        for s in range(1, min(G - k, 2) + 1):
                            I0, I1 = Instance(q, d, G, k), Instance(q, d + q, G, k)
                            parts0, parts1 = decomposition(I0, s), decomposition(I1, s)
                            total = {}
                            for key in ('P1', 'P2', 'R_lin', 'R_t1', 'R_t2', 'R_cb0', 'R_b0c', 'R_cc'):
                                total = fadd(total, fadd(parts1[key], parts0[key], -1))
                            check(total == dstep_claim(I0, s), 'DEC:small-K-total', (q, D0, rho, T, k, s))
                            small += 1
    expect(small, 'DEC:small-K')


def block_PART():
    """The per-piece proof's step 4, S'_{j+s} = S_{j-s}; it is false."""
    bad_w = bad_S = total = 0
    witness = None
    for q in (2, 3):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = q * 6 + rho
                for k in range(1, min(G, 2 * q + 1)):
                    for s in range(1, min(G - k, q) + 1):
                        for p in range(1 << q):
                            m, mq = G + d, G + d + q
                            S = word_S(q, d, G, k, p)
                            Sp = word_S(q, d + q, G, k, p)
                            total += 1
                            if any(S[(j - s) % (2 * m)] != ((p >> ((j - s) % q)) & 1) for j in range(m)):
                                bad_w += 1
                            if any(Sp[(j + s) % (2 * mq)] != S[(j - s) % (2 * m)] for j in range(m)):
                                bad_S += 1
                                if witness is None:
                                    witness = (q, d, G, k, s, p)
                            check(Instance(q, d, G, k).D(s) == Instance(q, d + q, G, k).D(s),
                                  'PART:theorem', (q, d, G, k, s))
    expect(total, 'PART:total')
    expect(bad_w, 'PART:bad-w')
    expect(bad_S, 'PART:bad-S')
    check(bad_S > 0, 'PART:step4-refuted', witness)


def block_VAN():
    count = 0
    for q in (3, 4, 5):
        for rho in range(q):
            for k in (1, 2):
                for s in (1, 2, q - 1):
                    I = Instance(q, q, q * 6 + rho, k)
                    lhs = period_sum(I, lambda c: fmul(I.W(c), I.p(c - s + I.rho)))
                    check(lhs == fadd(S_form(q, s), S_form(q, s + k - rho), -1),
                          'VAN:first', (q, rho, k, s))
                    rhs = period_sum(I, lambda c: fmul(I.W(c), I.p(c + s + I.k)))
                    check(rhs == fadd(S_form(q, s + k - rho), S_form(q, s), -1),
                          'VAN:second', (q, rho, k, s))
                    count += 1
    expect(count, 'VAN:count')
    # explicit witness: the displayed S(s+rho-k) is wrong
    q, rho, k, s, p = 5, 2, 1, 3, 0b10110
    I = Instance(q, q, q * 6 + rho, k)
    lhs = feval(period_sum(I, lambda c: fmul(I.W(c), I.p(c - s + I.rho))), p)
    S = lambda t: sum(((p >> (c % q)) & 1) * ((p >> ((c + t) % q)) & 1) for c in range(q))
    expect((lhs, S(s) - S(s + rho - k), S(s) - S(s + k - rho)), 'VAN:witness')


def block_LIND(qmax=8, D0max=4):
    count = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                G = q * (6 + q) + rho
                base = [Instance(q, q, G, k).E(s) for s in range(1, 2 * q + 1)]
                for D0 in range(2, D0max + 1):
                    forms = [Instance(q, q * D0, G, k).E(s) for s in range(1, 2 * q + 1)]
                    for i, s in enumerate(range(1, 2 * q + 1)):
                        check(forms[i] == base[i], 'LIND:slice', (q, rho, k, D0, s))
                        count += 1
    expect(count, 'LIND:count')


def limit_scan(qmax):
    data = {}
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                forms = limit_forms(q, rho, k, 2 * q)
                nform = q if MUT == 'limit_S_q' else 2 * q
                vecs = [form_values(f, q) for f in forms[:nform]]
                zs = {p for p in range(1 << q) if all(vec[p] == 0 for vec in vecs)}
                target = periodic_locus(q, g)
                span_g = in_span(cut_form(q, g + 1) if MUT == 'span_g_plus1' else cut_form(q, g), forms)
                span_k = in_span(cut_form(q, k - 1) if MUT == 'span_k_minus1' else cut_form(q, k), forms)
                live = set(range(1 << q))
                s0 = None
                for S, vec in enumerate(vecs, 1):
                    live = {p for p in live if vec[p] == 0}
                    if not any(is_primitive(p, q) for p in live):
                        s0 = S
                        break
                data[(q, rho, k)] = dict(zs=zs, target=target, span_g=span_g, span_k=span_k, s0=s0)
    return data


def block_LIM(data, qmax):
    ncases = nlocus = nspan_g = nspan_k = nprim = 0
    for (q, rho, k), rec in data.items():
        if q > qmax:
            continue
        ncases += 1
        check(rec['target'] <= rec['zs'], 'LIM:contains', (q, rho, k))
        check(rec['zs'] == rec['target'], 'LIM:locus', (q, rho, k))
        check(rec['span_g'], 'LIM:span-g', (q, rho, k))
        check(rec['span_k'], 'LIM:span-k', (q, rho, k))
        check(not any(is_primitive(p, q) for p in rec['zs']), 'LIM:primitive', (q, rho, k))
        nlocus += 1
        nspan_g += 1
        nspan_k += 1
    expect(ncases, pname('LIM:cases'))
    expect(nlocus, pname('LIM:locus'))
    expect(nspan_g, pname('LIM:span-g'))
    expect(nspan_k, pname('LIM:span-k'))
    expect(nprim, pname('LIM:primitive'))
    for q in (2, 3, 4):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                check(len(periodic_locus(q, g)) == 2 ** g, 'LIM:locus-size', (q, g))
                check(0 in periodic_locus(q, g), 'LIM:constant-zero', (q, g))
    s0max, s0set = {}, {}
    for (q, rho, k), rec in data.items():
        if q <= 8:
            check(rec['s0'] is not None, 'LIM:s0-exists', (q, rho, k))
            s0max[q] = max(s0max.get(q, 0), rec['s0'])
            s0set.setdefault(q, set()).add(rec['s0'])
    expect([s0max[q] for q in range(2, 9)], 'LIM:s0-max')
    expect({q: sorted(v) for q, v in s0set.items()}, 'LIM:s0-sets')


def block_EXT():
    ncases = nfail = nprim = 0
    for q in range(2, 7):
        for rho in range(q):
            for k in range(1, 10 * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                forms = limit_forms(q, rho, k, 2 * q)
                zs = {p for p in range(1 << q) if all(feval(f, p) == 0 for f in forms)}
                ncases += 1
                if zs != periodic_locus(q, gcd(q, k)):
                    nfail += 1
                if any(is_primitive(p, q) for p in zs):
                    nprim += 1
    expect(ncases, 'EXT:cases')
    expect(nfail, 'EXT:locus-failures')
    expect(nprim, 'EXT:primitive')
    forms = limit_forms(4, 1, 15, 8)
    zs = {p for p in range(16) if all(feval(f, p) == 0 for f in forms)}
    expect(sorted(zs), 'EXT:extra-zeros')


def block_OBS():
    q = 8
    diff = total = 0
    for rho in range(q):
        for k in range(1, 2 * q + 1):
            G = q * (6 + q) + rho
            while G < 3 * q + k:
                G += q
            I = Instance(q, q, G, k)
            for s in range(1, q + 1):
                total += 1
                if I.E(s + q) != I.E(s):
                    diff += 1
    expect((total, diff), 'OBS:periodicity')
    q, rho, k, s = 4, 1, 2, 1
    I = Instance(q, q, q * 6 + rho, k)
    co = mobius(I.E(s), q)
    expect((co.get((1 << 0) | (1 << 2)), co.get((1 << 1) | (1 << 3))), 'OBS:translation')
    I = Instance(4, 4, 4 * 6 + 1, 1)
    co = mobius(I.E(2), 4)
    expect((co.get((1 << 0) | (1 << 1)), co.get((1 << 2) | (1 << 3))), 'OBS:note-example')


def block_LOW():
    q, rho, k, p = 8, 1, 3, 0b01101101
    I = Instance(q, q, q * 8 + rho, k)
    vals = [feval(I.E(s), p) for s in range(1, q + 1)]
    expect(vals[:q - 1], 'LOW:zero')
    check(vals[q - 1] != 0, 'LOW:E-q', vals)
    check(is_primitive(p, q), 'LOW:primitive')


# ---------------------------------------------------------------- workload
MUTATIONS = ('dstep_s_plus1', 'q_drop', 'limit_S_q', 'span_g_plus1', 'span_k_minus1')


def run_blocks(workload='full'):
    block_DEF()
    block_DIND()
    block_DEC()
    block_PART()
    block_VAN()
    block_LIND()
    qmax = 10 if workload == 'deep' else 9
    data = limit_scan(qmax)
    block_LIM(data, qmax)
    block_EXT()
    block_OBS()
    block_LOW()


def run_mutation(name):
    if name == 'dstep_s_plus1':
        block_DIND(qmax=4, D0max=2, tvals=1)
    elif name == 'q_drop':
        block_DEF()
    else:
        data = limit_scan(6)
        block_LIM(data, 6)


def main(argv):
    global DEEP, MUT, PINS, PRINT_PINS
    DEEP = '--deep' in argv
    if '--print-pins' in argv:
        PRINT_PINS = True
        PINS = False
        run_blocks('full')
        print('PINS_TABLE = {')
        for key in sorted(PINS_TABLE):
            print(f'    {key!r}: {PINS_TABLE[key]!r},')
        print('}')
        return 0
    if '--mutate' in argv:
        PINS = False
        caught = []
        for name in MUTATIONS:
            MUT = name
            try:
                run_mutation(name)
            except AssertionError:
                caught.append(name)
            finally:
                MUT = None
        PINS = True
        expect(sorted(caught), 'MUT:caught')
        print(f'OK ({CHECKS} checks, {len(caught)}/{len(MUTATIONS)} mutations caught)')
        return 0 if len(caught) == len(MUTATIONS) else 1
    try:
        run_blocks('deep' if DEEP else 'full')
    except AssertionError as error:
        print(f'FAIL: {error}')
        return 1
    print(f'OK ({CHECKS} checks)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
