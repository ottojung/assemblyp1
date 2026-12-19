#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-limitz-506.md.

Written from scratch for this audit; no code is shared with the packet
verifier verify_506_x10_o3_limitz.py.  The only engine is the definitional
c = 2 normal form: w is the length-m prefix of the q-periodic word p,
v = w[G:m], z = rot_k(P) with P = w[:G], S = w + v + z, T = w + w, and
D_s = (# ordered pairs of 1-positions at circular distance s in S)
     - (the same count in T), on the 2m-circular words.

A quadratic form is handled by its full evaluation vector on {0,1}^q and by
its canonical multilinear coefficient vector (exact subset Moebius inversion
over the rationals); form equality is equality of those coefficients.

Standard library only, exact integers and Fraction, no randomness, no
floating point in any decision.  Every block count is asserted against a
pin and every failure is fatal.

Blocks
  A  Theorem TAIL-CUT at the theorem's instance (G', d) = (s+d, d), all
     side conditions, orbit k included, plus the M-IND and L-IND steps.
  B  Corollary LIMIT-CONTAIN: S0 <= 4d+q, no primitive zero of L_1..L_S0,
     every zero k-invariant.
  C  Corollaries E-FORCE-RANGE / ROT-CLS-RANGE at instances with the
     instance's own rho = G mod q: no primitive E-system zero, no
     primitive lag-valid p.
  D  Computed statements: locus inside the zero set of L_1..L_S, the
     prefix zero set equals the locus, and the eventual q-periodicity.
  E  cut_g and cut_k in the span of one tail cycle.
  F  Statement arithmetic: the Sec. 2.4 witness, the h >= 2d sentence,
     the S0 bounds and the exact-range formulas.

Usage: python3 verify_506_x10_o3_limitz_audit.py [--collect] [--long]
"""
import sys
from fractions import Fraction
from math import gcd

CHECKS = 0
PINS = True
COLLECT = {}
LONG = False


def check(cond, name, detail=''):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f'{name} {detail}')


def pin(actual, expected, name):
    """Assert a block count against its pin (recorded, never silently skipped)."""
    global CHECKS
    COLLECT[name] = actual
    if not PINS:
        return
    CHECKS += 1
    if actual != expected:
        raise AssertionError(f'{name}: actual {actual!r} != pinned {expected!r}')


# ---------------------------------------------------------------- forms
def moebius(values, q):
    """Canonical multilinear coefficients over Q by exact subset inversion."""
    co = [Fraction(x) for x in values]
    for i in range(q):
        bit = 1 << i
        for mask in range(1 << q):
            if mask & bit:
                co[mask] -= co[mask ^ bit]
    return tuple(co)


def cut_values(q, a):
    out = []
    for p in range(1 << q):
        bits = [(p >> i) & 1 for i in range(q)]
        out.append(sum((bits[c] - bits[(c + a) % q]) ** 2 for c in range(q)))
    return out


def minperiod(p, q):
    bits = [(p >> i) & 1 for i in range(q)]
    for per in range(1, q + 1):
        if q % per == 0 and all(bits[i] == bits[i % per] for i in range(q)):
            return per
    return q


def is_primitive(p, q):
    return minperiod(p, q) == q


def locus(q, g):
    return {p for p in range(1 << q)
            if all(((p >> i) & 1) == ((p >> ((i + g) % q)) & 1) for i in range(q))}


# ---------------------------------------------------------------- definitional instance
class Instance:
    """The c = 2 normal form and its definitional 2m-circular defect."""

    def __init__(self, q, d, G, k):
        self.q, self.d, self.G, self.k = q, d, G, k
        self.rho = G % q
        self.m = G + d
        self.M = 2 * self.m
        self.mask = (1 << self.M) - 1
        self._words = {}
        self._D = {}

    def words(self, p):
        got = self._words.get(p)
        if got is not None:
            return got
        q, d, G, k, m = self.q, self.d, self.G, self.k, self.m
        w = [(p >> (j % q)) & 1 for j in range(m)]
        v = w[G:m]
        z = [w[(t + k) % G] for t in range(G)]
        S, T = w + v + z, w + w
        xs = xt = 0
        for i, b in enumerate(S):
            xs |= b << i
        for i, b in enumerate(T):
            xt |= b << i
        self._words[p] = (xs, xt)
        return xs, xt

    def pairs(self, x, s):
        s %= self.M
        r = ((x << s) | (x >> (self.M - s))) & self.mask if s else x
        return (x & r).bit_count()

    def D(self, p, s):
        key = (p, s)
        got = self._D.get(key)
        if got is not None:
            return got
        xs, xt = self.words(p)
        val = self.pairs(xs, s) - self.pairs(xt, s)
        self._D[key] = val
        return val

    def E(self, p, s):
        return self.D(p, s + self.q) - self.D(p, s)

    def E_values(self, s):
        return [self.E(p, s) for p in range(1 << self.q)]

    def D_values(self, s):
        return [self.D(p, s) for p in range(1 << self.q)]


def least_s(q, rho, d):
    return 4 * d + 1 + ((rho - 4 * d - 1) % q)


def least_D0(q, k):
    return max(2, 1 + (k + q - 1) // q)


def limit_instance(q, rho, k, Smax, d=None):
    """An admissible instance for the limit forms L_1..L_Smax."""
    if d is None:
        d = q
    G = q * (6 + q) + rho
    while G < Smax + q + k:
        G += q
    return Instance(q, d, G, k)


# ---------------------------------------------------------------- linear algebra
def rref(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    pivots = []
    r = 0
    width = len(rows[0]) if rows else 0
    for c in range(width):
        sel = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                sel = i
                break
        if sel is None:
            continue
        rows[r], rows[sel] = rows[sel], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
        if r == len(rows):
            break
    return rows[:r]


def rank(rows):
    return len(rref(rows))


def in_span(target, forms):
    return rank(forms + [target]) == rank(forms)


# ---------------------------------------------------------------- block A
def block_A(qmax=5, kmax=3):
    """Theorem TAIL-CUT at the theorem's own instance (G', d)."""
    cases = 0
    form_checks = 0
    mind_checks = 0
    lind_checks = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                D0 = least_D0(q, k)
                for DD in (D0, D0 + 1):
                    d = q * DD
                    check(DD >= 2, 'A:D0>=2', (q, rho, k, DD))
                    check(d >= q + k, 'A:d>=q+k', (q, rho, k, DD))
                    check(k <= d - q, 'A:k<=d-q', (q, rho, k, DD))
                    s = least_s(q, rho, d)
                    check(s >= 4 * d + 1, 'A:s>=4d+1', (q, rho, k, s))
                    check(s % q == rho % q, 'A:s=rho', (q, rho, k, s))
                    G = s + d
                    check(G % q == rho, 'A:G=rho', (q, rho, k, G))
                    check(G >= s + q + k, 'A:G>=s+q+k', (q, rho, k, G))
                    check(s <= G - q - 1, 'A:E-range', (q, rho, k, s))
                    check(s <= G + d - q - 1, 'A:MIND-range', (q, rho, k, s))
                    inst = Instance(q, d, G, k)
                    lhs = moebius(inst.E_values(s), q)
                    target = moebius(cut_values(q, k), q)
                    announced = moebius([-x for x in cut_values(q, k)], q)
                    check(lhs == announced, 'A:tail-cut', (q, rho, k, DD, s))
                    form_checks += 1
                    # M-IND one step: E_s(G) = E_s(G+q) at fixed d
                    inst2 = Instance(q, d, G + q, k)
                    check([inst.E(p, s) for p in range(1 << q)]
                          == [inst2.E(p, s) for p in range(1 << q)],
                          'A:MIND-step', (q, rho, k, DD, s))
                    mind_checks += 1
                    # L-IND: E_s at (G, d) equals E_s at (G, q)
                    inst3 = Instance(q, q, G, k)
                    check([inst.E(p, s) for p in range(1 << q)]
                          == [inst3.E(p, s) for p in range(1 << q)],
                          'A:LIND-step', (q, rho, k, DD, s))
                    lind_checks += 1
                    cases += 1
    pin(cases, 324, 'A:cases')
    pin(form_checks, 324, 'A:form-checks')
    pin(mind_checks, 324, 'A:mind-steps')
    pin(lind_checks, 324, 'A:lind-steps')

    # Sec. 2.4 witness: outside d >= q+k the identity fails
    q, rho, k, D0 = 3, 1, 5, 2
    d = q * D0
    s = least_s(q, rho, d)
    G = s + d
    inst = Instance(q, d, G, k)
    check(s == 25 and G == 31, 'A:witness-instance', (s, G))
    check(inst.E(1, s) == -3, 'A:witness-L', inst.E(1, s))
    check(-cut_values(q, k)[1] == -2, 'A:witness-cut', cut_values(q, k)[1])
    check(d < q + k, 'A:witness-outside', d)


# ---------------------------------------------------------------- block B
def block_B(qmax=6, kmax=2):
    """Corollary LIMIT-CONTAIN: S0, no primitive zero, zeros k-invariant."""
    cases = 0
    zeros = 0
    prim_zeros = 0
    outside = 0
    s0_bound_cases = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                if k % q == 0:
                    continue
                d0 = q * least_D0(q, k)
                S0 = least_s(q, rho, d0)
                check(S0 <= 4 * d0 + q, 'B:S0-bound', (q, rho, k, S0, d0))
                s0_bound_cases += 1
                inst = limit_instance(q, rho, k, S0)
                check(inst.G % q == rho, 'B:G=rho', (q, rho, k))
                check(inst.G >= S0 + q + k, 'B:G-range', (q, rho, k))
                ev = [inst.E_values(s) for s in range(1, S0 + 1)]
                check(any(any(e[p] for e in ev) for p in range(1 << q) if is_primitive(p, q)),
                      'B:force-nonvacuous', (q, rho, k))
                for p in range(1 << q):
                    if all(e[p] == 0 for e in ev):
                        zeros += 1
                        if is_primitive(p, q):
                            prim_zeros += 1
                        if any(((p >> c) & 1) != ((p >> ((c + k) % q)) & 1) for c in range(q)):
                            outside += 1
                cases += 1
    check(prim_zeros == 0, 'B:no-primitive-zero', prim_zeros)
    check(outside == 0, 'B:zeros-k-invariant', outside)
    check(zeros > 0, 'B:nonvacuous', zeros)
    pin((cases, zeros, prim_zeros, outside), (140, 416, 0, 0), 'B:pins')
    pin(s0_bound_cases, 140, 'B:s0-bound-cases')


# ---------------------------------------------------------------- block C
def block_C(qmax=4, kmax=2):
    """E-FORCE / ROT-CLS at instances whose own rho = G mod q is in range."""
    instances = 0
    primitive_points = 0
    e_bad = 0
    r_bad = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                d0 = q * least_D0(q, k)
                S0 = least_s(q, rho, d0)
                for extra in (0, q):
                    base = S0 + q + k + extra
                    G = base + ((rho - base) % q)          # G = rho (mod q)
                    m = G + d0
                    L = max(S0 + q + 1, (5 * m) // 6 + 1)
                    if L > G:
                        continue
                    check(G % q == rho, 'C:G=rho', (q, rho, k, G))
                    check(5 * m < 6 * L, 'C:admissible', (q, rho, k, G, L))
                    check(S0 <= L - q - 1, 'C:S0-range', (q, rho, k, G, L))
                    check(G >= S0 + q + k, 'C:G-range', (q, rho, k, G, L))
                    inst = Instance(q, d0, G, k)
                    Es = [inst.E_values(s) for s in range(1, L - q)]
                    Ds = [inst.D_values(s) for s in range(1, L)]
                    for p in range(1 << q):
                        if not is_primitive(p, q):
                            continue
                        primitive_points += 1
                        if all(e[p] == 0 for e in Es):
                            e_bad += 1
                        if all(x[p] == 0 for x in Ds):
                            r_bad += 1
                    instances += 1
    check(e_bad == 0, 'C:E-FORCE', e_bad)
    check(r_bad == 0, 'C:ROT-CLS', r_bad)
    pin((instances, primitive_points, e_bad, r_bad), (56, 536, 0, 0), 'C:pins')


# ---------------------------------------------------------------- block D
def block_D(qmax=6, kmax=2, S=6):
    """Computed statements: locus inside zeros, prefix equality, periodicity."""
    loc_checks = 0
    loc_fail = 0
    prefix_equal = 0
    prefix_fail = 0
    per_cases = 0
    per_max = {}
    early = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                inst = limit_instance(q, rho, k, S * q)
                ev = [inst.E_values(s) for s in range(1, S * q + 1)]
                lock = locus(q, g)
                for p in lock:
                    for s in range(S * q):
                        loc_checks += 1
                        if ev[s][p] != 0:
                            loc_fail += 1
                zeros = {p for p in range(1 << q) if all(e[p] == 0 for e in ev)}
                if zeros == lock:
                    prefix_equal += 1
                else:
                    prefix_fail += 1
                keys = [tuple(e) for e in ev]
                s0 = None
                for cand in range(1, S * q - q + 1):
                    if all(keys[s - 1] == keys[s - 1 + q] for s in range(cand, S * q - q + 1)):
                        s0 = cand
                        break
                check(s0 is not None, 'D:stabilizes', (q, rho, k))
                per_cases += 1
                per_max[q] = max(per_max.get(q, 0), s0)
                if any(keys[s - 1] != keys[s - 1 + q] for s in range(1, s0)):
                    early += 1
    check(loc_fail == 0, 'D:locus-subset-zeros', loc_fail)
    check(prefix_fail == 0, 'D:prefix-equals-locus', prefix_fail)
    pin(loc_checks, 10608, 'D:locus-checks')
    pin((prefix_equal, prefix_fail), (110, 0), 'D:prefix-pins')
    pin(per_cases, 110, 'D:period-cases')
    pin(tuple(sorted(per_max.items())), ((2, 1), (3, 5), (4, 7), (5, 9), (6, 11)), 'D:per-max')
    pin(early, 70, 'D:early')


# ---------------------------------------------------------------- block E
def block_E(qmax=5, kmax=2):
    """cut_g and cut_k in the span of one tail cycle L_S0..L_{S0+q-1}."""
    cases = 0
    distinct = 0
    for q in range(2, qmax + 1):
        for rho in range(1, q):
            for k in range(1, kmax * q + 1):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                g = gcd(q, k)
                d0 = q * least_D0(q, k)
                S0 = least_s(q, rho, d0)
                inst = limit_instance(q, rho, k, S0 + q - 1)
                cyc = [inst.E_values(s) for s in range(S0, S0 + q)]
                cg = cut_values(q, g)
                ck = cut_values(q, k)
                if not in_span(cg, cyc):
                    raise AssertionError(('E:span-cut-g', q, rho, k))
                if not in_span(ck, cyc):
                    raise AssertionError(('E:span-cut-k', q, rho, k))
                if cg != ck:
                    distinct += 1
                cases += 1
    pin((cases, distinct), (40, 12), 'E:pins')


# ---------------------------------------------------------------- block F
def block_F():
    """Statement arithmetic: h >= 2d sentence, S0 bounds, exact ranges."""
    # h >= 2d: the note's inference needs d >= q+k at the instance.
    q, d, k, h, L = 4, 4, 21, 8, 122
    m = L + h
    G = m - d
    rho = G % q
    d0 = q * least_D0(q, k)
    S0 = least_s(q, rho, d0)
    check(h >= 2 * d, 'F:h>=2d', (h, d))
    check(L >= S0 + q + 1, 'F:L-range', (L, S0, q))
    check(not (G >= S0 + q + k), 'F:auto-G-false', (G, S0 + q + k))
    check(d < q + k, 'F:instance-d-small', d)
    check(k % q != 0 and (G - k) % q != 0, 'F:instance-non-orbit', (q, k, G))
    check(5 * m < 6 * L and L <= G, 'F:instance-admissible', (m, L, G))
    # the packet's Block C uses S0 for a rho that is not the instance's rho
    q, rho, k = 2, 1, 1
    d0 = q * least_D0(q, k)
    S0 = least_s(q, rho, d0)
    G = S0 + q + k
    check(G % q != rho, 'F:blockC-rho-mismatch', (q, rho, k, G))
    check(G < least_s(q, G % q, d0) + q + k, 'F:blockC-range-fails', (q, rho, k, G))

    # d* <= 2q+k and S0* <= 9q+4k, for every scanned (q,k,rho)
    for q in range(2, 8):
        for k in range(1, 3 * q + 1):
            d0 = q * least_D0(q, k)
            check(d0 <= 2 * q + k, 'F:d-star', (q, k, d0))
            for rho in range(q):
                S0 = least_s(q, rho, d0)
                check(S0 <= 9 * q + 4 * k, 'F:S0-star', (q, k, rho, S0))
                check(S0 <= 4 * d0 + q, 'F:S0-bound', (q, k, rho, S0))
    # k < q: the maximum of S0 over rho is 9q, attained at rho = 0
    for q in range(2, 9):
        for k in range(1, q):
            d0 = q * least_D0(q, k)
            vals = {rho: least_s(q, rho, d0) for rho in range(q)}
            check(max(vals.values()) == 9 * q, 'F:S0-max-9q', (q, k, vals))
            check(vals[0] == 9 * q, 'F:S0-max-at-0', (q, k))


# ---------------------------------------------------------------- block G
def block_G(qmax=3):
    """Cross-check the definitional engine against direct counts and C2-DEFECT."""
    # direct pair count vs the bitmask count on small words
    cmp1 = 0
    for M in (4, 6, 8, 12):
        for x in range(1 << M):
            inst = Instance(1, 1, 1, 1)          # only for the pair counter
            inst.M = M
            inst.mask = (1 << M) - 1
            for s in range(M):
                direct = sum(1 for a in range(M) if (x >> a) & 1 and (x >> ((a + s) % M)) & 1)
                check(inst.pairs(x, s) == direct, 'G:pair-count', (M, x, s))
                cmp1 += 1
    # C2-DEFECT formula vs the definitional defect
    cmp2 = 0
    for q in range(2, qmax + 1):
        for d in (q, 2 * q):
            for G in range(2 * q + 2, 3 * q + 3):
                m = G + d
                rho = G % q
                for k in range(1, G):
                    inst = Instance(q, d, G, k)
                    for p in range(1 << q):
                        w = [(p >> (j % q)) & 1 for j in range(m)]
                        Delta = [((p >> ((a + rho) % q)) & 1) - ((p >> (a % q)) & 1)
                                 for a in range(d)]
                        b = list(Delta)
                        for t in range(G):
                            if t < G - k:
                                b.append(((p >> ((t + k) % q)) & 1) - ((p >> (t % q)) & 1))
                            else:
                                b.append(((p >> ((t + k - rho) % q)) & 1) - ((p >> (t % q)) & 1))
                        for s in range(1, min(m - 1, 3 * q)):
                            val = 0
                            for j in range(m):
                                val += b[j] * (w[(j - s) % m] + w[(j + s) % m])
                            for j in range(m - s):
                                val += b[j] * b[j + s]
                            check(val == inst.D(p, s), 'G:c2-defect', (q, d, G, k, p, s))
                            cmp2 += 1
    pin((cmp1, cmp2), (51648, 5072), 'G:pins')


# ---------------------------------------------------------------- main
def main(argv):
    global PINS, COLLECT, LONG
    if '--collect' in argv:
        PINS = False
    LONG = '--long' in argv
    try:
        if LONG:
            PINS = False
            block_A(qmax=6)
            block_B(qmax=7)
            block_C(qmax=5)
            block_D(qmax=7, S=7)
            block_E(qmax=6)
            block_F()
            block_G(qmax=4)
        else:
            block_A()
            block_B()
            block_C()
            block_D()
            block_E()
            block_F()
            block_G()
        if PINS:
            print(f'OK ({CHECKS} checks)')
        else:
            for name in sorted(COLLECT):
                print(f'{name}: {COLLECT[name]}')
        return 0
    except AssertionError as exc:
        print(f'FAILED: {exc}')
        return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
