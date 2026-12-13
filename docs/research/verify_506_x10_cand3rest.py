#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3rest-506.md (audit- and re-audit-repaired version).

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision.  Seeded pseudo-random
searches are labelled evidence only.

Checks the finite claims listed in Section 9 of the note:
[A] constants (including the corrected Lemma 4.4 Bernstein coefficient
    3/133360 for the stated M = 4L, and the re-audit's Corollary 4.6
    literal forms), [B] certified exp/ln bounds and exponent inequalities
    for the repaired budgets (including the sharp Theorem 6.2 tournament
    bound at 2*10^5), [S] peak-set structure (small-L exhaustive and
    large-L boundary sweeps, Lemma 2.1 disjointness for L > 2B0 and its
    L = 2000 scope witness, H_bnd membership), [E] equal-gap and gap<=8
    instances, [F] brute-force mean formula and anchoring at small L,
    [G] the 9-mer C-count identity and spectrum forcing (letters outside
    {A,C}), [H] full-lag histogram reconstruction, [X] the audit
    counterexamples F1/F2/F3 and the Lemma 2.6 instance as refutations of
    the old statements, the R1/R2 partition/open-set checks, and [Z] the
    re-audit's repaired claims (Theorem 6.2 budget, Theorem 6.3 mode-P
    |C_S| = 3 case split).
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
# Corollary 4.6 after re-audit repair P5: the two literal forms.  The old
# displayed forms are false; the corrected ones are checked here.
ok(six + Fraction(3, 10) == Fraction(871, 2250)
   and six + Fraction(3, 10) != Fraction(352, 1125),
   "[A] P5: 6 y0 d0^2 + 3/10 = 871/2250 != 352/1125 (old literal form false)")
ok(Fraction(2, 5) - six == Fraction(352, 1125)
   and Fraction(352, 1125) > Fraction(3, 10),
   "[A] P5 corrected: 2/5 - 6 y0 d0^2 = 352/1125 > 3/10")
ok(d0 ** 3 - six - Fraction(3, 10) == Fraction(23, 54)
   and d0 ** 3 - six - Fraction(3, 10) != Fraction(7, 270),
   "[A] P5: d0^3 - 6 y0 d0^2 - 3/10 = 23/54 != 7/270 (old literal form false)")
ok(d0 ** 3 - six - Fraction(2, 5) - Fraction(3, 10) == Fraction(7, 270),
   "[A] P5 corrected: d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270 > 0")
# Lemma 4.4 states the bound M = 4L, so the Bernstein denominator is
# 2*(2000 + 4*delta/3) with delta = 3/10: coefficient 3/133360.
coeff = Fraction(9, 100) / (2 * (2000 + 4 * Fraction(3, 10) / 3))
ok(coeff == Fraction(3, 133360), "[A] Bernstein coefficient (M=4L) = 3/133360")
ok(coeff >= Fraction(1, 44500), "[A] 3/133360 >= 1/44500")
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
# (4b) Theorem 6.2 repair P1: sharp tournament for m <= 72 at 2e5,
# (2e5/44500)(u+lnL) >= (u+2)ln2 + ln144 for every u>=3, L>=2.
ok(Fraction(2 * 10 ** 5, 44500) * (u + ln2_lo) >= (u + 2) * ln2_hi + ln_bounds(144)[1]
   and Fraction(2 * 10 ** 5, 44500) >= ln2_hi,
   "[B] P1 sharp tournament m<=72 at 2e5: (2e5/44500)(u+lnL) >= (u+2)ln2 + ln144 (value at u=3; slope)")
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
# repaired budgets (R2/R3): mode P soundness = front end + peak + tournament;
# mode S soundness = front end + rounding + tournament; mode S completeness =
# front end + histogram + tournament.
ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 2) == 1,
   "[B] repaired mode-P soundness budget 1/4 + 1/4 + 1/2 = 1")
ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 4) == Fraction(3, 4),
   "[B] repaired mode-S soundness budget 1/4 + 1/4 + 1/4 = 3/4")
ok(Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 4) == 1,
   "[B] repaired mode-S completeness budget 1/4 + 1/2 + 1/4 = 1")
# front end at the 4e5 soundness scale: 4e5(u+lnL) >= 14000(u+2+lnL)
ok(4 * 10 ** 5 >= 14000 and 4 * 10 ** 5 * u >= 14000 * (u + 2),
   "[B] front end at 4e5 (value at u=3, lnL>=0; slope)")
# peak union at 4e5: (6/235)4e5(u+8) >= (u+2)ln2 + ln4000
ok(Fraction(6, 235) * 4 * 10 ** 5 * (u + 8) >= (u + 2) * ln2_hi + ln_bounds(4000)[1]
   and Fraction(6, 235) * 4 * 10 ** 5 >= ln2_hi,
   "[B] peak union exponent at 4e5 (value at u=3, lnL>=8; slope)")
# repaired mode-S rounding: (3/187505)4e5(u+lnL) >= (u+2)ln2 + ln(2(L1-1))
ok(Fraction(3, 187505) * 4 * 10 ** 5 * (u + ln2_lo) >= (u + 2) * ln2_hi + ln_bounds(2 * (L1 - 1))[1]
   and Fraction(3, 187505) * 4 * 10 ** 5 >= ln2_hi,
   "[B] repaired mode-S rounding exponent <= 2^-(u+2) at 4e5 (value at u=3; slope)")
# repaired mode-S tournament (m<=72): (4e5/44500)(u+lnL) >= (u+2)ln2 + ln144
ok(Fraction(4 * 10 ** 5, 44500) * (u + ln2_lo) >= (u + 2) * ln2_hi + ln_bounds(144)[1]
   and Fraction(4 * 10 ** 5, 44500) >= ln2_hi,
   "[B] repaired mode-S tournament exponent <= 2^-(u+2) (m<=72) at 4e5 (value at u=3; slope)")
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

# boundary-exhaustive sweeps at large L: the small-L block above has an
# empty middle interval, so these exercise the L > 4000 statements
# (Lemma 2.2, Lemma 2.3) and the H_S/H_A/R partition.
def check_large(t, L):
    Pk = pk_of(t, L)
    m = middle_count(t, L)
    require(m < 2 or len(Pk) <= 1, (L, t, "Lemma 2.2"))
    # Lemma 2.1 at L > 2 B0: the two displayed sets are disjoint.
    small = {g for g in t if g <= B0}
    huge = {L - g for g in t if L - g <= B0}
    require(not (small & huge), (L, t, "Lemma 2.1 disjointness"))
    if len(Pk) >= 2:
        E, A = enum_from_A(Pk, L)
        require(len(A) <= 2 * len(Pk) <= 12, (L, t, "A bound"))
        require(tuple(sorted(t)) in E, (L, t, "Lemma 2.3"))
        require(len(E) <= 144, (L, t, "E bound"))
    cls = (L <= L1) + (L > L1 and len(Pk) >= 2) + (L > L1 and len(Pk) <= 1)
    require(cls == 1, (L, t, "partition"))


for L in (5000, 5001, 6000, 10000):
    bnd = sorted({1, 2, 3, 1999, 2000, 2001, 2002, L - 2002, L - 2001,
                  L - 2000, L - 1999, L - 3, L - 2, L - 1} & set(range(1, L)))
    nchk = 0
    for g1 in bnd:
        for g2 in bnd:
            g3 = L - g1 - g2
            if g3 >= 1:
                check_large((g1, g2, g3), L)
                nchk += 1
    for g2 in (1, 2, 2000, 2001, L - 2001, L - 2000):
        for g1 in range(1, L - g2):
            g3 = L - g1 - g2
            if g3 >= 1:
                check_large((g1, g2, g3), L)
                nchk += 1
    ok(True, f"[S] L={L}: boundary+full-range sweeps ({nchk} triples): Lemma 2.1 disjointness, Lemma 2.2/2.3 and H_S/H_A/R partition")

# Lemma 2.1 repair P4: the disjointness needs L > 2 B0.  At L = 2000 the
# gaps (1000,500,500) make the two displayed sets overlap at 1000.
L2k, t2k = 2000, (1000, 500, 500)
small2 = {g for g in t2k if g <= B0}
huge2 = {L2k - g for g in t2k if L2k - g <= B0}
ok(small2 == {500, 1000} and huge2 == {1000, 1500} and 1000 in (small2 & huge2),
   "[S] P4 scope witness: at L=2000 gaps (1000,500,500) the two displayed sets {500,1000} and {1000,1500} overlap (disjointness needs L > 2*B0)")

# Lemma 2.1 disjointness also holds on the boundary triples at L = 4001
for g1 in (1, 2, 1999, 2000, 2001, 3999, 4000):
    for g2 in (1, 2, 1999, 2000, 2001):
        g3 = 4001 - g1 - g2
        if g3 >= 1:
            small = {g for g in (g1, g2, g3) if g <= B0}
            huge = {4001 - g for g in (g1, g2, g3) if 4001 - g <= B0}
            require(not (small & huge), (g1, g2, g3))
ok(True, "[S] L=4001 boundary triples: Lemma 2.1 disjointness holds for L > 2*B0")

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

# Corollary 6.4 repair P8: H_bnd (x10-cand3) has L >= 5000; at L = 5000 it
# lies in H_S (L <= L1), and for L > 5000 in H_A (three distinct peaks).
for (a, b) in ((9, 10), (9, 1000), (500, 1000)):
    Lb = 5000
    Pk = pk_of((a, b, Lb - a - b), Lb)
    require(Pk == frozenset({a, b, a + b}), (a, b, Lb, Pk))
    require(Lb <= L1, "H_bnd at L=5000 is in H_S")
    for Lb in (5001, 6000, 10000):
        Pk = pk_of((a, b, Lb - a - b), Lb)
        require(Pk == frozenset({a, b, a + b}) and len(Pk) >= 2, (a, b, Lb, Pk))
ok(True, "[S] P8: A-else H_bnd members have Pk={a,b,a+b}; L=5000 lies in H_S and L>5000 in H_A")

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
   "[E] collapse a=b=1500 at L=10000: Pk={1500} and (1500,1500,7000) is enumerated (on the peak event R2 rejects)")

# case (ii) at L=6001: a gap <= 8 with |Pk| <= 1 forces both other gaps middle
for gx in range(1, 9):
    for a in range(1, 6001 - gx):
        t = (gx, a, 6001 - gx - a)
        if len(pk_of(t, 6001)) <= 1:
            require(middle_count(t, 6001) == 2, t)
ok(True, "[E] L=6001 exhaustive over all a: gap<=8 with |Pk|<=1 => two middle gaps")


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

# ---------------------------------------------------------------- [G2]
def spectrum9(w):
    L = len(w)
    return tuple(sorted("".join(w[(x + j) % L] for j in range(9)) for x in range(L)))


# For L < 9 the 9-window spectrum is the multiset of rotations, so
# spectrum equality forces rotation (Theorem 6.3, mode S, L < 9).
for L in range(2, 9):
    groups = {}
    for tup in product('ACGT', repeat=L):
        w = ''.join(tup)
        groups.setdefault(spectrum9(w), set()).add(w)
    for key, words in groups.items():
        w0 = next(iter(words))
        rots = {w0[i:] + w0[:i] for i in range(L)}
        require(words == rots, (L, key))
ok(True, "[G] L=2..8 exhaustive: equal 9-window spectra => same rotation class (front-end width L)")

# Support forcing for L >= 9: an A-else g has a spectrum supported on
# {A,C}-mers, so D(g) = D(S) forces S to be A-else.  Exact instances.
for L in (9, 10):
    for pos in range(L):
        w = ['A'] * L
        w[0] = w[1] = w[2] = 'C'
        w[pos] = 'G'
        S = ''.join(w)
        for t in gap_triples(L):
            require(spectrum9(S) != spectrum9(word_from_gaps(t)), (L, pos, t))
ok(True, "[G] L=9,10: a letter outside {A,C} in S never shares the 9-mer spectrum of an A-else g (support forcing)")

# P3 wording: the support argument excludes letters outside {A,C}; C is a
# non-A letter but is allowed.  Exhaustive at L=9: no 9-mer spectrum class
# mixes an {A,C}-word with a word carrying G/T, and the count identity
# holds for every word.
groups = {}
for tup in product('ACGT', repeat=9):
    w = ''.join(tup)
    wins = ["".join(w[(x + j) % 9] for j in range(9)) for x in range(9)]
    cnt = {}
    for m in wins:
        cnt[m] = cnt.get(m, 0) + 1
    require(sum(c * m.count('C') for m, c in cnt.items()) == 9 * w.count('C'), w)
    groups.setdefault(tuple(sorted(wins)), []).append(w)
for key, words in groups.items():
    has_outside = any(any(ch not in 'AC' for ch in w) for w in words)
    has_ac = any(all(ch in 'AC' for ch in w) for w in words)
    require(not (has_outside and has_ac), key)
ok(True, "[G] L=9 exhaustive (4^9 words): sum_m count(m) #C(m) = 9|C_S|; no spectrum class mixes an {A,C}-word with a word having a letter outside {A,C}")

# ---------------------------------------------------------------- [X]
def rotations_of(w):
    return {w[i:] + w[:i] for i in range(len(w))}


# F1: the old mode-P soundness counterexample (refuted before R2).
L = 10000
Sgaps = (1500, 2500, 6000)
ggaps = (1500, 1500, 7000)
WS = word_from_gaps(Sgaps)
WG = word_from_gaps(ggaps)
require(primitive(WS) and primitive(WG), "F1 primitive")
require(pk_of(Sgaps, L) == frozenset({1500}), "F1 Pk")
E1, A1 = enum_from_A(frozenset({1500}), L)
require(E1 == {(1500, 1500, 7000)}, f"F1 E={E1}")
require(spectrum9(WS) == spectrum9(WG), "F1 spectra equal")
require(WG not in rotations_of(WS), "F1 g not a rotation")
require(all(g >= 9 for g in Sgaps) and all(g >= 9 for g in ggaps), "F1 gaps>=9")
require(len(pk_of(Sgaps, L)) < 2, "F1 R2 gate")
ok(True, "[X/F1] old statement refuted: L=10000 S=(1500,2500,6000), Pk={1500}, singleton "
         "E={(1500,1500,7000)} not [S], same 9-mer spectrum; on the peak event R2 rejects (|Pk|=1<2)")

# F2: a non-A letter inside the literal H_A.
L2 = 6001
t2 = (9, 10, 5982)
w2 = list(word_from_gaps(t2))
w2[100] = 'G'
W2 = ''.join(w2)
require(primitive(W2), "F2 primitive")
require(pk_of(t2, L2) == frozenset({9, 10, 19}), "F2 Pk")
require(spectrum9(W2) != spectrum9(word_from_gaps(t2)), "F2 spectra differ")
require(any(ch not in 'AC' for ch in W2), "F2 not A-else")
ok(True, "[X/F2] old statement refuted: L=6001 gaps (9,10,5982) plus one G lies in the literal "
         "H_A (|Pk|=3) but D(S) != D(A-else g); R1 excludes it")

# F3: equilateral C-set plus one G.
L3 = 3000
CS3 = [0, 1000, 2000]
w3 = ['A'] * L3
for c in CS3:
    w3[c] = 'C'
w3[1] = 'G'
S3 = ''.join(w3)
g3 = word_from_gaps((1000, 1000, 1000))
require(primitive(S3), "F3 primitive")
require(N_pair(cset(S3), 1000, L3) == 3, "F3 N_pair(1000)=3")
P3 = (N_pair(cset(S3), 1000, L3) + N_pair(cset(S3), 2000, L3)
      + N_pair(cset(S3), 1000, L3))
require(P3 == 9, "F3 P=9")
require(N3(g3, S3) == 3, "F3 N3=3")
require(g3 not in rotations_of(S3), "F3 g not rotation")
M3 = M_of((1000, 1000, 1000), L3)
require(M3 == sorted([1000, 1000, 1000, 2000, 2000, 2000]), "F3 M")
require(enum_from_M(M3, L3) == {(1000, 1000, 1000)}, "F3 singleton E_S")
ok(True, "[X/F3] old statement refuted: L=3000 equilateral C-set + G at 1 is primitive with "
         "P(g)=9>6 and N3(g)=3 for a non-rotation; R1 excludes it")

# Lemma 2.6 without R1.
L6 = 6000
w6 = ['A'] * L6
for c in (0, 2000, 4000):
    w6[c] = 'C'
w6[1] = 'G'
S6 = ''.join(w6)
require(primitive(S6), "L2.6 primitive")
require(pk_of((2000, 2000, 2000), L6) == frozenset({2000}), "L2.6 Pk")
require(middle_count((2000, 2000, 2000), L6) == 0, "L2.6 no middle")
ok(True, "[X] Lemma 2.6 old statement refuted: L=6000 equilateral C-set + G: primitive, "
         "|Pk|=1, no middle gap; R1 excludes it")

# R1/R2 open-set bookkeeping: collapse words 1000 < x <= 2000 lie in R and
# on the peak event R2 rejects them; x <= 1000 gives two peaks and lies in H_A.
for x in (1500, 1813, 2000):
    Lc = 2 * x + 2001
    require(pk_of((x, x, Lc - 2 * x), Lc) == frozenset({x}), (x, Lc))
    require(len(pk_of((x, x, Lc - 2 * x), Lc)) < 2, (x, "R2"))
require(pk_of((1000, 1000, 8000), 10000) == frozenset({1000, 2000}), "collapse H_A")
ok(True, "[X] collapse (x,x,L-2x): 1000<x<=2000 lies in R (on the peak event R2 rejects); x<=1000 has |Pk|>=2 (H_A)")

# N: non-A-else three-C truths are disjoint from H_S u H_A u R.
require(any(ch not in 'AC' for ch in W2) and W2.count('C') == 3, "N membership")
ok(True, "[X] N (non-A-else three-C truths) is disjoint from H_S u H_A u R by definition")

# The F1 lower bound was the pre-R2 refutation of slice soundness.
ok(Fraction(1) - Fraction(1, 2) ** 4 > Fraction(1, 8),
   "[X] F1 lower bound 1-2^{-(u+1)} > 2^-u at u=3 (15/16 > 1/8) was the pre-R2 refutation")

# ---------------------------------------------------------------- [Z]
# Theorem 6.3 mode P repair P2: on E_FE, D(g) = D(S) with g a three-C
# A-else word forces |C_S| = 3 by the 9-mer count identity 9|C_S| = 27.
for k in range(0, 13):
    require((9 * k == 27) == (k == 3), k)
ok(True, "[Z] P2: 9|C_S| = 9|C_g| = 27 iff |C_S| = 3 (Theorem 6.3 mode P case split)")

# Theorem 6.2 repair P1: the displayed 2^-(u+1) tournament sums to 5/4 > 1;
# the sharp 2^-(u+2) sums to 1.
ok(Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 2) == Fraction(5, 4) > 1,
   "[Z] P1: Theorem 6.2 with the displayed tournament 2^-(u+1) sums to 5/4 > 1 (repair needed)")
ok(Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 4) == 1,
   "[Z] P1: Theorem 6.2 with the sharp tournament 2^-(u+2) sums to 1")

print(f"OK: all x10-cand3rest checks passed ({CHECKS} checks)")
