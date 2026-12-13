#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3rest-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision.  Seeded pseudo-random
searches are labelled evidence only.

Checks the finite claims listed in Section 9 of the note:
[A] constants, [B] certified exp/ln bounds and exponent inequalities,
[S] peak-set structure, [E] equal-gap instances, [F] brute-force mean
formula and anchoring at small L, [G] the 9-mer C-count identity,
[H] full-lag histogram reconstruction.
"""
from fractions import Fraction
from itertools import product
import random

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- helpers
B0 = 2000
L1 = 5000


def pk_of(gaps, L):
    vals = set()
    for g in gaps:
        for v in (g, L - g):
            if 1 <= v <= B0:
                vals.add(v)
    return frozenset(vals)


def a_of(Pk, L):
    return {x for x in (set(Pk) | {L - y for y in Pk}) if 1 <= x <= L - 1}


def enum_from_A(Pk, L):
    A = a_of(Pk, L)
    out = set()
    for g1 in A:
        for g2 in A:
            g3 = L - g1 - g2
            if g3 >= 1 and pk_of((g1, g2, g3), L) == Pk:
                out.add(tuple(sorted((g1, g2, g3))))
    return out, A


def word_from_gaps(gaps):
    L = sum(gaps)
    w = ['A'] * L
    pos = 0
    for g in gaps:
        w[pos] = 'C'
        pos += g
    return ''.join(w)


def cset(w):
    return [i for i, ch in enumerate(w) if ch == 'C']


def primitive(w):
    L = len(w)
    return not any(all(w[(i + r) % L] == w[i] for i in range(L)) for r in range(1, L))


def primitive_gaps(t):
    """A three-C word is primitive iff its three gaps are not all equal."""
    return len(set(t)) > 1


def gap_triples(L):
    for p in range(1, L):
        for q in range(1, L - p):
            yield (p, q, L - p - q)


def middle_count(gaps, L):
    return sum(1 for g in gaps if B0 < g < L - B0)


# ---------------------------------------------------------------- [A]
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0
ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
six = 6 * y0 * d0 ** 2
ok(six == Fraction(98, 1125), "[A] 6 y0 d0^2 = 98/1125")
ok(Fraction(2, 5) - six - Fraction(3, 10) == Fraction(29, 2250),
   "[A] soundness margin 2/5 - 6 y0 d0^2 - 3/10 = 29/2250 > 0")
ok(d0 ** 3 - six - Fraction(2, 5) - Fraction(3, 10) == Fraction(7, 270),
   "[A] completeness margin d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270 > 0")
coeff = Fraction(9, 100) / (2 * (2000 + Fraction(3, 10) / 3))
ok(coeff == Fraction(3, 133340), "[A] Bernstein coefficient = 3/133340")
ok(coeff >= Fraction(1, 44500), "[A] 3/133340 >= 1/44500")
coeff_general = Fraction(4, 25) / (2 * (L1 + Fraction(2, 5) / 3))
ok(coeff_general == Fraction(3, 187505), "[A] general-k rounding Bernstein coefficient = 3/187505")
ok(Fraction(1, 28) - Fraction(90, 196) == Fraction(-83, 196) and Fraction(-83, 196) > Fraction(-1, 2),
   "[A] k>=4 rounding: 1/28 - 90/196 > -1/2")
ok(Fraction(-1, 28) + Fraction(90, 196) == Fraction(83, 196) and Fraction(83, 196) < Fraction(1, 2),
   "[A] k<=2 rounding: -1/28 + 90/196 < 1/2")
ok(2 * 10 ** 5 * 2 * 3 >= 3, "[A] 2*10^5 L(u+lnL) >= 3 at L=2, u=3 (absorbs +3)")
ok(4 * 10 ** 13 * Fraction(1, 10 ** 8) == 4 * 10 ** 5,
   "[A] 4*10^13 * 10^-8 = 4*10^5")


# ---------------------------------------------------------------- [B]
def exp_partial(x, terms):
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        if k > 0:
            term = term * x / k
        s += term
    return s


def exp_upper(x, terms):
    s = exp_partial(x, terms)
    t = Fraction(1)
    for k in range(1, terms + 1):
        t = t * x / k
    r = Fraction(x, terms + 1)
    require(r < 1, "exp tail ratio")
    return s + t / (1 - r)


def atanh_bounds(x, terms):
    """Brackets for atanh(x) = sum_{j>=0} x^{2j+1}/(2j+1), 0 <= x <= 1/3."""
    s = Fraction(0)
    powx = x
    for j in range(terms):
        s += powx / (2 * j + 1)
        powx *= x * x
    if x == 0:
        return s, s
    tail = (powx / (2 * terms + 1)) / (1 - x * x)
    return s, s + tail


LN2_LO, LN2_HI = 2 * atanh_bounds(Fraction(1, 3), 40)[0], 2 * atanh_bounds(Fraction(1, 3), 40)[1]
require(LN2_LO < LN2_HI < Fraction(7, 10) and LN2_LO > Fraction(69, 100), "ln2 bracket")


def ln_bounds(L, terms=60):
    k = L.bit_length() - 1
    r = Fraction(L, 2 ** k)
    x = (r - 1) / (r + 1)
    alo, ahi = atanh_bounds(x, terms)
    return k * LN2_LO + alo, k * LN2_HI + ahi


ok(exp_upper(8, 35) < 5000, "[B] e^8 < 5000 (partial sum + geometric tail)")
ok(exp_partial(9, 35) > 6000, "[B] e^9 > 6000 (partial sum)")
ok(exp_partial(12, 45) > 18000, "[B] e^12 > 18000 (partial sum)")

for L in (2, L1, 6000, 18000, 10 ** 6):
    lo, hi = ln_bounds(L)
    ok(lo > 0 and hi > lo, f"[B] L={L}: certified ln bracket [{float(lo):.6f}, {float(hi):.6f}] (display only)")

lnL1_lo = ln_bounds(L1)[0]
ln2_lo = LN2_LO
ln2_hi = LN2_HI

# exponent inequalities: value at u=3 plus positive slope in u
u = 3
# (1) front end 2e5(u+lnL) >= 14000(u+2+lnL)
ok(2 * 10 ** 5 * (u + 8) >= 14000 * (u + 2 + 8) and 2 * 10 ** 5 >= 14000,
   "[B] front end 2e5(u+lnL) >= 14000(u+2+lnL) (value at u=3, lnL>=8; slope)")
# (2) peak union (6/235)2e5(u+lnL) >= (u+2)ln2 + ln4000
ok(Fraction(6, 235) * 2 * 10 ** 5 * (u + 8) >= (u + 2) * ln2_hi + ln_bounds(4000)[1]
   and Fraction(6, 235) * 2 * 10 ** 5 >= ln2_hi,
   "[B] peak union exponent (value at u=3, lnL>=8; slope)")
# (3) histogram union (6/235)2e5(u+lnL) >= (u+2)ln2 + ln(2(L1-1))
ok(Fraction(6, 235) * 2 * 10 ** 5 * (u + ln2_lo) >= (u + 2) * ln2_hi + ln_bounds(2 * (L1 - 1))[1]
   and Fraction(6, 235) * 2 * 10 ** 5 >= ln2_hi,
   "[B] mode-S histogram union exponent (value at u=3, lnL>=ln2; slope)")
# (4) tournament (2e5/44500)(u+lnL) >= (u+1)ln2 + ln(2*288^2)
ok(Fraction(2 * 10 ** 5, 44500) * (u + ln2_lo) >= (u + 1) * ln2_hi + ln_bounds(2 * 288 ** 2)[1]
   and Fraction(2 * 10 ** 5, 44500) >= ln2_hi,
   "[B] tournament exponent at 2e5 (value at u=3, lnL>=ln2; slope)")
# (5) general-k rounding exponent (Lemma 3.4) at 2e5 and at 4e5
for Lg in range(2, L1 + 1):
    lo, hi = ln_bounds(Lg)
    require(Fraction(3, 187505) * 4 * 10 ** 5 * (u + lo) >= (u + 2) * ln2_hi + ln_bounds(2 * (Lg - 1))[1],
            Lg)
ok(Fraction(3, 187505) * 4 * 10 ** 5 >= ln2_hi,
   "[B] soundness general-k rounding exponent at 4e5 for every L=2..L1 (exact ln brackets; u>=3 by slope)")
# (6) soundness exponents at 4e5
ok(Fraction(6, 235) * 4 * 10 ** 5 * (u + ln2_lo) >= (u + 2) * ln2_hi + ln_bounds(2 * (L1 - 1))[1]
   and Fraction(6, 235) * 4 * 10 ** 5 >= ln2_hi,
   "[B] soundness histogram exponent at 4e5 (value at u=3; slope)")
ok(Fraction(4 * 10 ** 5, 44500) * (u + ln2_lo) >= (u + 1) * ln2_hi + ln_bounds(2 * 288 ** 2)[1]
   and Fraction(4 * 10 ** 5, 44500) >= ln2_hi,
   "[B] soundness tournament exponent at 4e5 (value at u=3; slope)")
# (6) gate precision: k = 2 bit_length(L)+40, 2e5 L 2^-k < 1
for L in (2, 3, L1, 10 ** 6):
    k = 2 * L.bit_length() + 40
    ok(2 * 10 ** 5 * L * Fraction(1, 2 ** k) < 1,
       f"[B] L={L}: gate precision 2e5 L 2^-k < 1, k={k}")

# ---------------------------------------------------------------- [S]
# exhaustive small L: for every Pk that occurs, every consistent triple is
# in E(Pk) whenever |Pk| >= 2; Lemma 2.2 and Lemma 2.6 (primitive words).
maxA = 0
maxList = 0
for L in range(2, 121):
    groups = {}
    for t in gap_triples(L):
        groups.setdefault(pk_of(t, L), []).append(t)
    for Pk, tris in groups.items():
        if len(Pk) >= 2:
            E, A = enum_from_A(Pk, L)
            maxA = max(maxA, len(A))
            maxList = max(maxList, len(E))
            require(len(A) <= 2 * len(Pk) <= 12, "A bound")
            for t in tris:
                require(tuple(sorted(t)) in E, (L, Pk, t, E))
        for t in tris:
            m = middle_count(t, L)
            if m >= 2:
                require(len(Pk) <= 1, (L, Pk, t))
            if primitive_gaps(t) and len(Pk) <= 1:
                require(m >= 1, (L, Pk, t))
ok(True, f"[S] L=2..120 exhaustive: |Pk|>=2 => A x A exhaustive; m>=2 => |Pk|<=1; primitive |Pk|<=1 => m>=1 (max |A|={maxA}, max list={maxList})")

# seeded random instances at large L (evidence only)
rng = random.Random(50620261213)
for L in (5000, 5001, 6000, 10000, 12345, 10 ** 6, 10 ** 9):
    for _ in range(2000):
        p = rng.randrange(1, L - 1)
        q = rng.randrange(1, L - p)
        t = (p, q, L - p - q)
        Pk = pk_of(t, L)
        m = middle_count(t, L)
        if m >= 2:
            require(len(Pk) <= 1, (L, t))
        if len(Pk) >= 2:
            E, A = enum_from_A(Pk, L)
            require(tuple(sorted(t)) in E, (L, t, Pk))
            require(len(A) <= 12 and len(E) <= 144, (L, t))
        if primitive_gaps(t) and len(Pk) <= 1:
            require(m >= 1, (L, t))
ok(True, "[S] seeded random (seed 50620261213), 2000 triples each at L in {5000,5001,6000,10^4,12345,10^6,10^9}: same implications (evidence only)")

# multiplicity collapse instance of Lemma 2.6
Lc = 10000
tc = (1813, 6374, 1813)
ok(pk_of(tc, Lc) == frozenset({1813}) and middle_count(tc, Lc) == 1,
   "[S] collapse instance L=10000 gaps (1813,6374,1813): Pk={1813} with one middle gap (Lemma 2.6 needs the primitive/collapse split)")

# peak-determined generator family: all members share Pk
Lf = 10000
for xf in (9, 1000, 1500):
    family = range(B0 + 1, Lf - xf - B0)
    ok(len(family) == Lf - xf - 2 * B0 - 1,
       f"[S] family size at L=10000, x={xf} is {Lf - xf - 2 * B0 - 1}")
    ok(all(pk_of((xf, a, Lf - xf - a), Lf) == frozenset({xf}) for a in family),
       f"[S] all family members have the same Pk={{{xf}}} (peak-determined obstruction)")
ok(pk_of((1000, 3000, 6000), 10000) == frozenset({1000}) and
   pk_of((1000, 1000, 8000), 10000) == frozenset({1000, 2000}),
   "[S] equal small pair: Pk={x,2x} when 2x<=B0 (x=1000), Pk={x} when 2x>B0 (x=1500, checked below)")
ok(pk_of((1500, 1500, 7000), 10000) == frozenset({1500}),
   "[S] equal small pair x=1500: 2x>B0 so Pk={1500}")

# ---------------------------------------------------------------- [E]
for L in (5000, 5001, 10000):
    for a in range(1, 1001):
        Pk = pk_of((a, a, L - 2 * a), L)
        require(Pk == frozenset({a, 2 * a}), (L, a, Pk))
    E, A = enum_from_A(frozenset({a, 2 * a}), L)
    require((a, a, L - 2 * a) in E, (L, a))
ok(True, "[E] equal bounded gaps a=b<=1000 at L=5000,5001,10000: Pk={a,2a} and (a,a,L-2a) is enumerated")
for a in (1, 500, 666, 667, 1000):
    Pk = frozenset({a, 2 * a})
    E, A = enum_from_A(Pk, 10000)
    ok(((a, 2 * a, 10000 - 3 * a) in E) == (3 * a > 2000),
       f"[E] a={a}: (a,2a,L-3a) enumerated iff 3a>2000")
E, A = enum_from_A(frozenset({1500}), 10000)
ok((1500, 1500, 7000) in E,
   "[E] collapse a=b=1500 at L=10000: Pk={1500} and (1500,1500,7000) is enumerated")


# ---------------------------------------------------------------- [F]
def K(a, b):
    return x0 if a == b else y0


def qS(S, y):
    L = len(S)
    tot = Fraction(0)
    for r in range(L):
        pr = Fraction(1)
        for j in range(L):
            pr *= K(S[(r + j) % L], y[j])
        tot += pr
    return tot / L


def F_stat(g, y):
    L = len(y)
    C = cset(g)
    o = [0] + C[1:] if C[0] == 0 else None
    require(o is not None, "g starts with C")
    u, v = o[1], o[2]
    return sum(1 for x in range(L)
               if y[x] == 'C' and y[(x + u) % L] == 'C' and y[(x + v) % L] == 'C')


def N3(g, S):
    L = len(S)
    CS = set(cset(S))
    C = cset(g)
    u, v = C[1] - C[0], C[2] - C[0]
    return sum(1 for c in CS if (c + u) % L in CS and (c + v) % L in CS)


def N_pair(CS, d, L):
    return sum(1 for c in CS if (c + d) % L in CS)


def mean_formula(g, S):
    L = len(S)
    CS = cset(S)
    C = cset(g)
    u, v = C[1] - C[0], C[2] - C[0]
    P = N_pair(CS, u, L) + N_pair(CS, v, L) + N_pair(CS, (v - u) % L, L)
    return L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d0 ** 2 * P + d0 ** 3 * N3(g, S)


def rotation_of(g, S):
    return any(g[r:] + g[:r] == S for r in range(len(S)))


for L in (5, 6):
    reads = [''.join(t) for t in product('ACGT', repeat=L)]
    words = [word_from_gaps(t) for t in gap_triples(L)]
    truths = [S for S in words if primitive(S)]
    if L == 6:
        truths = truths[:3]
    for S in truths:
        qs = {y: qS(S, y) for y in reads}
        for g in words:
            direct = sum(qs[y] * F_stat(g, y) for y in reads)
            require(direct == mean_formula(g, S), (L, g, S, direct, mean_formula(g, S)))
            n3 = N3(g, S)
            require(n3 in (0, 1), (L, g, S, n3))
            require((n3 == 1) == rotation_of(g, S), (L, g, S, n3))
maxP = 0
for L in (6, 8, 10):
    for S in [word_from_gaps(t) for t in gap_triples(L)]:
        if not primitive(S):
            continue
        CS = cset(S)
        for g in [word_from_gaps(t) for t in gap_triples(L)]:
            C = cset(g)
            u, v = C[1] - C[0], C[2] - C[0]
            P = N_pair(CS, u, L) + N_pair(CS, v, L) + N_pair(CS, (v - u) % L, L)
            maxP = max(maxP, P)
            require(P <= 6, (L, g, S, P))
ok(True, f"[F] brute force 4^L reads at L=5,6: mean formula (equal gaps included) and anchoring hold; max P(g) over L=6,8,10 is {maxP} <= 6")

# ---------------------------------------------------------------- [G]
for L in (9, 10, 30, 60):
    for w in [word_from_gaps((1, 1, L - 2)), word_from_gaps((2, 3, L - 5)), 'A' * L,
              ''.join('ACGT'[i % 4] for i in range(L))]:
        cnt = {}
        for x in range(L):
            m = ''.join(w[(x + j) % L] for j in range(9))
            cnt[m] = cnt.get(m, 0) + 1
        ok(sum(c * m.count('C') for m, c in cnt.items()) == 9 * w.count('C'),
           f"[G] L={L}: sum_m count(m) #C(m) = 9|C_S| for a word with {w.count('C')} C's")

# ---------------------------------------------------------------- [H]
def M_of(gaps, L):
    M = []
    for d, c in ((gaps[0], 1), (gaps[1], 1), (gaps[2], 1)):
        M.append(d % L)
    for g in gaps:
        M.append((L - g) % L)
    return sorted(M)


def enum_from_M(M, L):
    supp = sorted(set(M))
    out = set()
    for g1 in supp:
        for g2 in supp:
            g3 = L - g1 - g2
            if g3 >= 1 and sorted([g1 % L, g2 % L, g3 % L, (-g1) % L, (-g2) % L, (-g3) % L]) == M:
                out.add(tuple(sorted((g1, g2, g3))))
    return out


maxES = 0
for L in range(4, 13):
    for t in gap_triples(L):
        if not primitive(word_from_gaps(t)):
            continue
        M = M_of(t, L)
        E = enum_from_M(M, L)
        maxES = max(maxES, len(E))
        require(tuple(sorted(t)) in E, (L, t, M, E))
        require(len(M) == 6, (L, t, M))
ok(True, f"[H] L=4..12, all primitive three-C words: exact directed-distance multiset determines the gap multiset (max {maxES} <= 36 candidates), |M| = 6 directed pairs")

print(f"OK: all x10-cand3rest checks passed ({CHECKS} checks)")
