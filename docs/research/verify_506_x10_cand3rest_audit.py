#!/usr/bin/env python3
"""Independent audit verifier for x10-cand3rest-506.md (session 50).

Standard library and fractions.Fraction only. Exact integer/Fraction
arithmetic; string equality only on literal DNA words; no floating point
anywhere (no float() conversions); one seeded random block is labelled
evidence only. This code shares no implementation with the note's
verifier: the model sums use integer channel weights (57/60, 1/60) with
the law-first summation order, the ln brackets use an independently
coded atanh series, and the structural checks use boundary-exhaustive
gap families plus the counterexamples F1/F2/F3 of the audit note.

Blocks:
[A] channel constants, margins, Bernstein coefficients (correct 3/133360),
    rounding margins, integer gate forms, scale arithmetic.
[B] certified exp/ln brackets and every exponent inequality in the exact
    form the theorems need, for all u >= 3 (value at u=3 + positive slope,
    analytic, no finite-u loop).
[S] peak-set structure: boundary-exhaustive checks at L in
    {5000,5001,6000,10000,60000} plus one seeded evidence block.
[E] equal-gap case (i) and the (a,2a,.) enumeration condition.
[F] brute-force mean formula (integer weights) and anchoring at L=5,6;
    P(g) <= 6 census for A-else primitive truths at L=6,8,10.
[G] 9-mer count identity and spectra of the F1/F2 instances.
[H] mode-S histogram reconstruction at small L; mirror indistinguishability.
[X] counterexamples: F1 (mode-P singleton mis-decode), F2 (ACGT letter in
    H_A), F3 (mode-S equilateral-plus-letter), Lemma 2.6 / Cor 4.2 /
    Lemma 4.3 unrestricted-scope failures, remainder family counts.
"""
from collections import Counter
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


B0 = 2000
L1 = 5000

# ---------------------------------------------------------------- helpers

def pk_of(gaps, L):
    vals = set()
    for g in gaps:
        for v in (g % L, (-g) % L):
            if 1 <= v <= B0:
                vals.add(v)
    return frozenset(vals)


def a_set(Pk, L):
    out = set()
    for y in Pk:
        out.add(y)
        out.add(L - y)
    return frozenset(x for x in out if 1 <= x <= L - 1)


def enum_A(Pk, L):
    A = a_set(Pk, L)
    out = set()
    for g1 in A:
        for g2 in A:
            g3 = L - g1 - g2
            if g3 >= 1 and pk_of((g1, g2, g3), L) == Pk:
                out.add(tuple(sorted((g1, g2, g3))))
    return out, A


def word_C_at(positions, L, letter_updates=None):
    w = ["A"] * L
    for p in positions:
        w[p % L] = "C"
    if letter_updates:
        for p, ch in letter_updates.items():
            w[p % L] = ch
    return "".join(w)


def word_from_gaps(gaps, updates=None):
    L = sum(gaps)
    w = ["A"] * L
    p = 0
    for g in gaps:
        w[p] = "C"
        p += g
    if updates:
        for i, ch in updates.items():
            w[i % L] = ch
    return "".join(w)


def c_positions(w):
    return [i for i, ch in enumerate(w) if ch == "C"]


def is_primitive_literal(w):
    # exact: a nontrivial rotation fixes w iff w occurs in w+w off position 0
    L = len(w)
    return (w + w).find(w, 1) >= L


def rotation_gap_classes(word):
    """Cyclic gap sequences (ordered triples) of a three-C word, all rotations."""
    cs = c_positions(word)
    L = len(word)
    if len(cs) != 3:
        return None
    ext = cs + [c + L for c in cs]
    out = set()
    for i in range(3):
        a, b, c = ext[i], ext[i + 1], ext[i + 2]
        out.add((b - a, c - b, L - (c - a)))
    return out


def gap_triples_ordered(L):
    for p in range(1, L):
        for q in range(1, L - p):
            yield (p, q, L - p - q)


def middle_count(gaps, L):
    return sum(1 for g in gaps if B0 < g < L - B0)


def npair(CS, d, L):
    S = set(CS)
    return sum(1 for c in S if (c + d) % L in S)


# ---------------------------------------------------------------- [A]
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0
require(d0 == Fraction(14, 15), "d0")
six = 6 * y0 * d0 ** 2
ok(six == Fraction(98, 1125), "[A] 6*y0*d0^2 = 98/1125")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(Fraction(2, 5) - six - Fraction(3, 10) == Fraction(29, 2250) > 0,
   "[A] soundness margin 29/2250 > 0")
ok(d0 ** 3 - six - Fraction(2, 5) - Fraction(3, 10) == Fraction(7, 270) > 0,
   "[A] completeness margin 7/270 > 0")
# Bernstein coefficient for Lemma 4.4 with its stated bound M = 4L:
# delta^2 / (2*(2000 + 4*delta/3)) at delta=3/10 is 9/400080 = 3/133360.
coeff44 = Fraction(9, 100) / (2 * (2000 + 4 * Fraction(3, 10) / 3))
ok(coeff44 == Fraction(3, 133360), "[A] Lemma 4.4 Bernstein coefficient (M=4L) = 3/133360")
ok(coeff44 >= Fraction(1, 44500), "[A] 3/133360 >= 1/44500 (4005 >= 4000.8)")
# the note verifier's 3/133340 uses M=L in code; it also passes but is not
# the coefficient the stated proof (M=4L) justifies.
note_coeff = Fraction(9, 100) / (2 * (2000 + Fraction(3, 10) / 3))
ok(note_coeff == Fraction(3, 133340) and note_coeff >= coeff44,
   "[A] note-verifier coefficient 3/133340 >= correct 3/133360 (verifier/proof mismatch, harmless)")
# lag Bernstein coefficient (6/235): Var<=3L, M=L, delta=2/5
ok(Fraction(4, 25) / (2 * (3 + Fraction(2, 5) / 3)) == Fraction(6, 235),
   "[A] lag Bernstein coefficient = 6/235 for every L (Var<=3L, M=L)")
# general-k rounding coefficient at L1: (4/25)/(2*(L1+2/15))
coeff_gk = Fraction(4, 25) / (2 * (L1 + Fraction(2, 5) / 3))
ok(coeff_gk == Fraction(3, 187505), "[A] general-k coefficient = 3/187505")
# rounding margins (Lemma 3.1/3.2 arithmetic)
ok(Fraction(2, 5) * Fraction(225, 196) == Fraction(90, 196) < Fraction(1, 2),
   "[A] rounding error bound 90/196 < 1/2")
ok(Fraction(1, 28) - Fraction(90, 196) == Fraction(-83, 196) > Fraction(-1, 2),
   "[A] k>=4 lower margin -83/196 > -1/2")
ok(-Fraction(1, 28) + Fraction(90, 196) == Fraction(83, 196) < Fraction(1, 2),
   "[A] k<=2 upper margin 83/196 < 1/2")
# background integer forms: bg=(L+336)/3600, bg+2/5=(L+1776)/3600
ok(3600 * y0 ** 2 == 1 and 3600 * 6 * y0 * d0 == 336 and 3600 * Fraction(2, 5) == 1440,
   "[A] 3600*bg = L+336 and 3600*(bg+2/5) = L+1776")
ok(d0 ** 2 == Fraction(196, 225) and 3600 * Fraction(196, 225) == 3136,
   "[A] rounding denominator 3136 n")
# |E phi| <= 3 even with the unrestricted P<=9, N3<=3 (Lemma 4.4 repair):
ephi_max = 9 * y0 * d0 ** 2 + 3 * d0 ** 3
ok(ephi_max == Fraction(2891, 1125) <= 3, "[A] |E phi| <= 2891/1125 <= 3 with P<=9, N3<=3")
# scale arithmetic
ok(4 * 10 ** 13 * Fraction(1, 10 ** 8) == 4 * 10 ** 5,
   "[A] 4e13 * 1e-8 = 4e5 (C0 and c_q)")
ok(2 * 10 ** 5 * 2 * 3 >= 3, "[A] 2e5*L*(u+lnL) >= 3 at L=2,u=3 (absorbs constants)")

# ---------------------------------------------------------------- [B]
def atanh_series(x, terms):
    """Partial sum and certified upper tail for atanh(x), 0 <= x <= 1/3."""
    s = Fraction(0)
    pw = x
    for j in range(terms):
        s += pw / (2 * j + 1)
        pw *= x * x
    if x == 0:
        return s, s
    tail = (pw / (2 * terms + 1)) / (1 - x * x)
    return s, s + tail


_AT40 = atanh_series(Fraction(1, 3), 40)
LN2_LO, LN2_HI = 2 * _AT40[0], 2 * _AT40[1]
ok(Fraction(69, 100) < LN2_LO < LN2_HI < Fraction(7, 10),
   "[B] 69/100 < ln2 bracket < 7/10 (40-term atanh(1/3))")


def ln_bracket(N, terms=40):
    e = N.bit_length() - 1
    r = Fraction(N, 2 ** e)
    x = (r - 1) / (r + 1)
    lo_s, hi_s = atanh_series(x, terms)
    return e * LN2_LO + 2 * lo_s, e * LN2_HI + 2 * hi_s


def exp_partial(x, terms):
    s = Fraction(0)
    t = Fraction(1)
    for k in range(terms):
        if k:
            t = t * x / k
        s += t
    return s


def exp_upper_cert(x, terms):
    s = exp_partial(x, terms)
    t = Fraction(1)
    for k in range(1, terms + 1):
        t = t * x / k
    r = Fraction(x, terms + 1)
    require(r < 1, "exp tail")
    return s + t / (1 - r)


ok(exp_upper_cert(8, 40) < 5000, "[B] e^8 < 5000 (certified upper)")
ok(exp_partial(9, 40) > 6000, "[B] e^9 > 6000 (partial sum lower)")
ok(exp_partial(10, 45) > 9998, "[B] e^10 > 9998")
for NN in (2, 9, 4000, 9998, L1, 6000, 10 ** 6):
    lo, hi = ln_bracket(NN)
    require(lo > 0 and hi > lo, f"ln bracket {NN}")
ok(True, "[B] ln brackets positive and ordered at sampled N (exact Fractions)")

# Every exponent inequality below is proved for ALL u >= 3 and ALL relevant
# L by: value at u=3 (with the worst-case certified ln bound) + positive
# slope in u.  Slopes are exact Fraction comparisons with LN2_HI.
LN4000_HI = ln_bracket(4000)[1]
LN9998_HI = ln_bracket(9998)[1]          # 2*(L1-1) max in mode S
LN2L_LO = LN2_LO                          # ln L >= ln 2 for L >= 2
U3 = 3

# (B1) front end: 2e5(u+s) >= 14000(u+2+s), s = ln L >= 0 suffices.
require(186000 * 3 >= 28000 and 2 * 10 ** 5 >= 14000, "B1")
ok(True, "[B] front end 2e5(u+lnL) >= 14000(u+2+lnL) for all u>=3 (186000*3>=28000, slope)")

# (B2) mode-P peak union at scale 2e5, L>L1 so lnL>8 (e^8<5000<=L):
# need (6/235)*2e5*(u+8) >= (u+2)ln2 + ln4000.
require(Fraction(6, 235) * 2 * 10 ** 5 * (U3 + 8) >= (U3 + 2) * LN2_HI + LN4000_HI, "B2 base")
require(Fraction(6, 235) * 2 * 10 ** 5 >= LN2_HI, "B2 slope")
ok(True, "[B] peak union exponent at 2e5 for all u>=3 (base u=3, lnL>=8, slope)")

# (B3) mode-S histogram at 2e5 (completeness target 2^-u/2):
# need (6/235)*2e5*(u+lnL) >= u*ln2 + ln(4(L-1)); lnL>=ln2, L<=L1 worst case.
need3_rhs = U3 * LN2_HI + ln_bracket(4 * (L1 - 1))[1]
require(Fraction(6, 235) * 2 * 10 ** 5 * (U3 + LN2L_LO) >= need3_rhs, "B3 base")
require(Fraction(6, 235) * 2 * 10 ** 5 >= LN2_HI, "B3 slope")
ok(True, "[B] mode-S histogram exponent at 2e5 for all u>=3, L<=5000 (base+slope)")

# (B4) mode-P tournament completeness at 2e5 (m<=288, target 2^-(u+2)):
# need (2e5/44500)(u+lnL) >= (u+2)ln2 + ln574.
require(Fraction(2 * 10 ** 5, 44500) * (U3 + LN2L_LO) >= (U3 + 2) * LN2_HI + ln_bracket(574)[1], "B4 base")
require(Fraction(2 * 10 ** 5, 44500) >= LN2_HI, "B4 slope")
ok(True, "[B] mode-P tournament completeness exponent at 2e5, all u>=3 (base+slope)")

# (B5) mode-S tournament completeness at 2e5 (m<=72, target 2^-(u+1)):
# need ... >= (u+1)ln2 + ln142.
require(Fraction(2 * 10 ** 5, 44500) * (U3 + LN2L_LO) >= (U3 + 1) * LN2_HI + ln_bracket(142)[1], "B5 base")
ok(True, "[B] mode-S tournament completeness exponent at 2e5, all u>=3 (base+slope)")

# (B6) soundness general-k rounding at 4e5 (Lemma 3.2 event <= 2^-u/2):
# need (3/187505)*4e5*(u+lnL) >= u*ln2 + ln(4(L-1)); worst RHS at L=L1 for
# the log term, smallest LHS at lnL=ln2.  Analytic for all L<=L1, u>=3.
cg = Fraction(3, 187505) * 4 * 10 ** 5
require(cg * (U3 + LN2L_LO) >= U3 * LN2_HI + ln_bracket(4 * (L1 - 1))[1], "B6 base")
require(cg >= LN2_HI, "B6 slope")
ok(True, "[B] general-k rounding exponent at 4e5 for all u>=3, L<=5000 (analytic worst case)")

# (B7) soundness histogram + tournament at 4e5 (targets 2^-u/2, 2^-(u+1) w/ m<=288):
require(Fraction(6, 235) * 4 * 10 ** 5 * (U3 + LN2L_LO) >= U3 * LN2_HI + ln_bracket(4 * (L1 - 1))[1], "B7a")
require(Fraction(4 * 10 ** 5, 44500) * (U3 + LN2L_LO) >= (U3 + 1) * LN2_HI + ln_bracket(576)[1], "B7b")
ok(True, "[B] soundness histogram/tournament exponents at 4e5, all u>=3 (base+slope)")

# repaired mode-P soundness budget (audit repair): FE 2^-(u+2) + peak
# 2^-(u+2) + tournament (m<=288) 2^-(u+1) = 2^-u exactly.
ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 2) == 1,
   "[B] repaired mode-P soundness budget 1/4+1/4+1/2 = 1 (times 2^-u)")

# (B8/B9) repaired mode-S soundness forms at 4e5, each <= 2^-(u+2):
# rounding: (3/187505)*4e5*(u+lnL) >= (u+2)ln2 + ln(2(L-1)), worst case analytic.
require(cg * (U3 + LN2L_LO) >= (U3 + 2) * LN2_HI + LN9998_HI, "B8 base")
require(cg >= LN2_HI, "B8 slope")
ok(True, "[B] repaired mode-S rounding exponent <= 2^-(u+2) at 4e5, all u>=3 (base+slope)")
# tournament m<=72: (4e5/44500)(u+lnL) >= (u+2)ln2 + ln144.
require(Fraction(4 * 10 ** 5, 44500) * (U3 + LN2L_LO) >= (U3 + 2) * LN2_HI + ln_bracket(144)[1], "B9 base")
ok(True, "[B] repaired mode-S tournament exponent <= 2^-(u+2) (m<=72) at 4e5, all u>=3 (base+slope)")
ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 4) == Fraction(3, 4),
   "[B] repaired mode-S soundness budget FE+rounding+tournament = 3/4 (times 2^-u)")

# gate precision, analytic: 2^k = 2^40 * (2^bitlen)^2 > 2^40 * L^2 >= 2e5*L
# iff 2^40 * L >= 2e5; holds at L=2 and is monotone.
require(2 ** 40 * 2 >= 2 * 10 ** 5, "gate")
for NN in (2, 3, L1, 10 ** 6, 10 ** 12):
    k = 2 * NN.bit_length() + 40
    require(2 * 10 ** 5 * NN < 2 ** k, f"gate precision {NN}")
ok(True, "[B] gate precision 2e5*L < 2^k for all L (2^40*2>=2e5, monotone; instances exact)")

# ---------------------------------------------------------------- [S]
def check_triple(t, L):
    Pk = pk_of(t, L)
    m = middle_count(t, L)
    if L > 4000:
        require(m < 2 or len(Pk) <= 1, (L, t, "Lemma2.2"))
        if len(Pk) >= 2:
            E, A = enum_A(Pk, L)
            require(len(A) <= 2 * len(Pk) <= 12, (L, t, "A bound"))
            require(tuple(sorted(t)) in E, (L, t, "Lemma2.3 exhaustive"))
            require(len(E) <= 144, (L, t, "E bound"))
        # remainder identity (setwise): exactly one class membership
        cls = (L <= L1) + (L > L1 and len(Pk) >= 2) + (L > L1 and len(Pk) <= 1)
        require(cls == 1, (L, t, "partition"))
    return Pk


for L in (5000, 5001, 6000, 10000):
    bnd = sorted({1, 2, 3, 1999, 2000, 2001, 2002, L - 2002, L - 2001, L - 2000,
                  L - 1999, L - 3, L - 2, L - 1} & set(range(1, L)))
    nchk = 0
    for g1 in bnd:
        for g2 in bnd:
            g3 = L - g1 - g2
            if g3 >= 1:
                check_triple((g1, g2, g3), L)
                nchk += 1
    # full-range sweep with the other two gaps at boundary values
    for g2 in (1, 2, 2000, 2001, L - 2001, L - 2000):
        for g1 in range(1, L - g2):
            g3 = L - g1 - g2
            if g3 >= 1:
                check_triple((g1, g2, g3), L)
                nchk += 1
    for g1 in (1, 2000, L - 2000):
        for g2 in range(1, L - g1):
            g3 = L - g1 - g2
            if g3 >= 1:
                check_triple((g1, g2, g3), L)
                nchk += 1
    ok(True, f"[S] L={L}: boundary+full-range sweeps ({nchk} triples) Lemma 2.2/2.3/partition")

# collapse instance (Lemma 2.6, A-else): one middle gap, |Pk|=1
require(pk_of((1813, 6374, 1813), 10000) == frozenset({1813}), "collapse")
require(middle_count((1813, 6374, 1813), 10000) == 1, "collapse m")
E_col, _ = enum_A(frozenset({1813}), 10000)
require((1813, 1813, 6374) in E_col, "collapse enumerated")
ok(True, "[S] collapse (1813,6374,1813) at L=10000: Pk={1813}, m=1, enumerated by A x A")

rng = random.Random(50620261213)
for L in (10000, 10 ** 6):
    for _ in range(1000):
        p = rng.randrange(1, L - 1)
        q = rng.randrange(1, L - p)
        check_triple((p, q, L - p - q), L)
ok(True, "[S] seeded random triples at L=10000,10^6 (evidence only, seed 50620261213)")

# ---------------------------------------------------------------- [E]
for L in (5001, 10000):
    for a in range(1, 1001):
        Pk = pk_of((a, a, L - 2 * a), L)
        require(Pk == frozenset({a, 2 * a}), (L, a, Pk))
        E, _ = enum_A(Pk, L)
        require(tuple(sorted((a, a, L - 2 * a))) in E, (L, a))
ok(True, "[E] (i) a=b<=1000 at L=5001,10000: Pk={a,2a}, truth enumerated (all a)")
for a in (1, 500, 666, 667, 1000):
    E, _ = enum_A(frozenset({a, 2 * a}), 10000)
    require(((a, 2 * a, 10000 - 3 * a) in E) == (3 * a > 2000), a)
ok(True, "[E] (a,2a,L-3a) enumerated iff 3a>2000 at sampled a")

# case (ii): gap <= 8, L>5000, |Pk|=1 forces both other gaps middle.
# Exhaustive over ALL a at L=6001 (every triple with first gap gx<=8).
for gx in range(1, 9):
    for a in range(1, 6001 - gx):
        t = (gx, a, 6001 - gx - a)
        if len(pk_of(t, 6001)) <= 1:
            require(middle_count(t, 6001) == 2, t)
ok(True, "[E] (ii) L=6001 exhaustive over all a: gap<=8 with |Pk|<=1 => two middle gaps")

# ---------------------------------------------------------------- [F]
def knum(a, b):
    return 57 if a == b else 1   # K = knum/60


def weight_read(S, y):
    L = len(S)
    tot = 0
    for r in range(L):
        pr = 1
        for j in range(L):
            pr *= knum(S[(r + j) % L], y[j])
        tot += pr
    return tot  # Pr[y] = tot / (L * 60^L)


def f_stat(gaps_word, y, L):
    cs = c_positions(gaps_word)
    base = cs[0]
    u = (cs[1] - base) % L
    v = (cs[2] - base) % L
    return sum(1 for x in range(L)
               if y[x] == "C" and y[(x + u) % L] == "C" and y[(x + v) % L] == "C")


def formula_num(g, S):
    """(E[F_g] * L * 60^L) as exact Fraction from Lemma 4.1 pieces."""
    L = len(S)
    CS = c_positions(S)
    cs = c_positions(g)
    u = (cs[1] - cs[0]) % L
    v = (cs[2] - cs[0]) % L
    P = npair(CS, u, L) + npair(CS, v, L) + npair(CS, (v - u) % L, L)
    N3 = sum(1 for c in CS if (c + u) % L in set(CS) and (c + v) % L in set(CS))
    val = L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d0 ** 2 * P + d0 ** 3 * N3
    return val * L * 60 ** L, P, N3


def rotations_set(w):
    return {w[i:] + w[:i] for i in range(len(w))}


for L, ntruth in ((5, None), (6, 3)):
    reads = ["".join(t) for t in product("ACGT", repeat=L)]
    words = [word_from_gaps(t) for t in gap_triples_ordered(L)]
    truths = [w for w in words if is_primitive_literal(w)]
    if ntruth is not None:
        truths = truths[:ntruth]
    for S in truths:
        W = {y: weight_read(S, y) for y in reads}
        require(sum(W.values()) == L * 60 ** L, "weights sum")
        rots = rotations_set(S)
        for g in words:
            direct = sum(W[y] * f_stat(g, y, L) for y in reads)
            fn, P, N3 = formula_num(g, S)
            require(Fraction(direct) == fn, (L, g, S))
            require(N3 in (0, 1), (L, g, S, N3))
            require((N3 == 1) == (g in rots), (L, g, S, N3))
    ok(True, f"[F] L={L}: integer-weight brute force mean formula + anchoring (equal gaps incl.)")

maxP = 0
for L in (6, 8, 10):
    ws = [word_from_gaps(t) for t in gap_triples_ordered(L) if is_primitive_literal(word_from_gaps(t))]
    for S in ws:
        CS = c_positions(S)
        for g in ws:
            cs = c_positions(g)
            u = (cs[1] - cs[0]) % L
            v = (cs[2] - cs[0]) % L
            P = npair(CS, u, L) + npair(CS, v, L) + npair(CS, (v - u) % L, L)
            maxP = max(maxP, P)
            require(P <= 6, (L, g, S, P))
ok(True, f"[F] P(g) <= 6 census on A-else primitive truths L=6,8,10 (max {maxP})")

# ---------------------------------------------------------------- [G]
def spectrum9(w):
    L = len(w)
    return Counter("".join(w[(x + j) % L] for j in range(9)) for x in range(L))


def id9_ok(w):
    c = spectrum9(w)
    return sum(cnt * m.count("C") for m, cnt in c.items()) == 9 * w.count("C")


for L, w in [(9, word_from_gaps((1, 1, 7))), (10, word_from_gaps((2, 3, 5))),
             (30, "A" * 30), (60, "".join("ACGT"[i % 4] for i in range(60)))]:
    require(id9_ok(w), L)
ok(True, "[G] 9-mer identity sum count*#C = 9|C_S| on instances")

# ---------------------------------------------------------------- [H]
def enum_from_M(Msorted, L):
    supp = sorted(set(Msorted))
    out = set()
    for g1 in supp:
        for g2 in supp:
            g3 = L - g1 - g2
            if g3 >= 1 and sorted([g1 % L, g2 % L, g3 % L, (-g1) % L, (-g2) % L, (-g3) % L]) == Msorted:
                out.add(tuple(sorted((g1, g2, g3))))
    return out


maxcand = 0
for L in range(4, 13):
    for t in gap_triples_ordered(L):
        w = word_from_gaps(t)
        if not is_primitive_literal(w):
            continue
        M = sorted([x % L for x in t] + [(-x) % L for x in t])
        require(len(M) == 6, (L, t))
        E = enum_from_M(M, L)
        require(tuple(sorted(t)) in E, (L, t))
        maxcand = max(maxcand, len(E))
        require(len(E) <= 36, (L, t))
        # mirror order indistinguishable by M
        if len(set(t)) == 3:
            tm = (t[0], t[2], t[1])
            Mm = sorted([x % L for x in tm] + [(-x) % L for x in tm])
            require(Mm == M, (L, t))
ok(True, f"[H] L=4..12 primitive A-else: M determines gap multiset (max {maxcand}<=36), mirror shares M")

# ---------------------------------------------------------------- [X]
# F1: mode-P singleton mis-decode. S gaps (1500,2500,6000), L=10000 (A-else).
L = 10000
Sgaps = (1500, 2500, 6000)
g_gaps = (1500, 1500, 7000)
WS = word_from_gaps(Sgaps)
WG = word_from_gaps(g_gaps)
require(is_primitive_literal(WS) and is_primitive_literal(WG), "F1 primitive")
require(pk_of(Sgaps, L) == frozenset({1500}), "F1 Pk(S)")
E1, A1 = enum_A(frozenset({1500}), L)
require(E1 == {(1500, 1500, 7000)}, f"F1 E={E1}")
require(spectrum9(WS) == spectrum9(WG), "F1 spectra equal")
require(WG not in rotations_set(WS), "F1 g not rotation of S")
require(all(g >= 9 for g in Sgaps) and all(g >= 9 for g in g_gaps), "F1 gaps>=9")
ok(True, "[X/F1] L=10000 S=(1500,2500,6000): Pk={1500}, E singleton {(1500,1500,7000)}, "
         "same 9-mer spectrum, distinct primitive classes => mode-P verified wrong word (W vacuous)")

# F2: ACGT letter inside H_A breaks completeness (D(g) != D(S)).
L2 = 6001
t2 = (9, 10, 5982)
require(pk_of(t2, L2) == frozenset({9, 10, 19}), "F2 Pk")
W2 = word_from_gaps(t2, updates={100: "G"})
W2g = word_from_gaps(t2)
require(is_primitive_literal(W2), "F2 primitive")
require(spectrum9(W2) != spectrum9(W2g), "F2 spectra differ")
require(id9_ok(W2) and id9_ok(W2g), "F2 identity")
ok(True, "[X/F2] L=6001 gaps (9,10,5982) with one G: |Pk|=3 (in H_A as literally defined) "
         "but D(S)!=D(A-else g) => check_c3 rejects every emitted certificate")

# F3: mode-S equilateral C-set + one G: Lemma 4.3 / Cor 4.2 / Lemma 2.6 scope.
def equilateral_letter_instance(L):
    d = L // 3
    CS = [0, d, 2 * d]
    S = word_C_at(CS, L, {1: "G"})
    g = word_C_at(CS, L)
    return S, g, CS


S3, G3, CS3 = equilateral_letter_instance(3000)
require(is_primitive_literal(S3), "F3 primitive (letter breaks symmetry)")
require(npair(CS3, 1000, 3000) == 3, "F3 N_pair=3")
u3, v3 = 1000, 2000
P3 = npair(CS3, u3, 3000) + npair(CS3, v3, 3000) + npair(CS3, (v3 - u3) % 3000, 3000)
N33 = sum(1 for c in CS3 if (c + u3) % 3000 in set(CS3) and (c + v3) % 3000 in set(CS3))
require(P3 == 9, f"F3 P={P3}")
require(N33 == 3, f"F3 N3={N33}")
require(G3 not in rotations_set(S3), "F3 g not rotation")
M3 = sorted([1000, 1000, 1000, 2000, 2000, 2000])
require(enum_from_M(M3, 3000) == {(1000, 1000, 1000)}, "F3 singleton E_S")
ok(True, "[X/F3] L=3000 equilateral C-set + G at 1: primitive, P(g)=9>6, N3(g)=3, "
         "E_S singleton => Lemma 4.3/Cor 4.2 false without A-else restriction")

S6, G6, CS6 = equilateral_letter_instance(6000)
require(is_primitive_literal(S6), "L2.6 primitive")
require(pk_of((2000, 2000, 2000), 6000) == frozenset({2000}), "L2.6 Pk")
require(middle_count((2000, 2000, 2000), 6000) == 0, "L2.6 no middle")
ok(True, "[X] Lemma 2.6 unrestricted counterexample: L=6000 gaps (2000,2000,2000) + G letter: "
         "primitive, |Pk|=1, no middle gap")

# remainder family counts (Remark 7.2 / Section 8): exact count formula.
for Lf, xf in ((10000, 9), (10000, 1000), (10000, 1500)):
    fam = list(range(B0 + 1, Lf - xf - B0))
    require(len(fam) == Lf - xf - 2 * B0 - 1, (Lf, xf))
    require(all(pk_of((xf, a, Lf - xf - a), Lf) == frozenset({xf}) for a in fam), (Lf, xf))
ok(True, "[X] families F_x at L=10000: sizes L-x-4001, all members Pk={x} (peak-determined obstruction exact)")

# tournament vacuity arithmetic: m=1 winner condition is vacuous; Lemma 4.5.1
# union form m*2exp(...) is < 1 while the F1 event has probability >= 1-2^{-(u+1)}.
ok(Fraction(1) - Fraction(1, 2) ** 4 > Fraction(1, 8),
   "[X] F1 lower bound 1-2^{-(u+1)} > 2^-u already at u=3 (1-2^-4=15/16 > 1/8)")

print(f"OK: all x10-cand3rest audit checks passed ({CHECKS} checks)")
