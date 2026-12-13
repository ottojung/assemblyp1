#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3-remainder-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision; no randomness (every
search below is exhaustive or a deterministic boundary sweep, labelled
finite evidence for the listed instances only).

Blocks:
[A] channel/threshold constants (collapse threshold, pair-sum bounds,
    block signal bound, variance constants) and the union-budget and
    scale-ratio arithmetic of the combined branch;
[B] certified ln2/exp brackets and the exponent inequalities for the
    collapse mode at the completeness and soundness scales;
[C] collapse instances: Pk={x}, primitivity, P(g) values, the F1
    non-collapse instance, and the R1-family sweep at L=10000;
[R] letter relabelling: exhaustive classification of permutable words
    at L=6, exact read-law equivariance at L=3 (integer numerators),
    the many-to-one channel computation, and the equilateral
    counterexample at L=6000 breaking P<=6 / anchoring;
[V] voting/block obstruction constant inequalities (polynomial forms
    valid for all large L, with the stated thresholds);
[S] the exact partition of three-C truths into
    H_S / H_A / R_collapse / R_rem / N_bin^good / N_rem on sweeps.
"""
from fractions import Fraction
from itertools import permutations, product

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
ALPH = "ACGT"


def pk_of(gaps, L):
    vals = set()
    for g in gaps:
        for v in (g, L - g):
            if 1 <= v <= B0:
                vals.add(v)
    return frozenset(vals)


def cset_of(gaps):
    pos = 0
    out = []
    for g in gaps:
        out.append(pos)
        pos += g
    return out


def n_pair(cset, L, d):
    s = set(cset)
    return sum(1 for c in cset if (c + d) % L in s)


def primitive_word(w):
    L = len(w)
    return not any(all(w[(i + r) % L] == w[i] for i in range(L)) for r in range(1, L))


def rotations(w):
    L = len(w)
    return {w[r:] + w[:r] for r in range(L)}


# ---------------------------------------------------------------- [A]
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0
ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(y0 * d0 ** 2 == Fraction(49, 3375), "[A] y0 d0^2 = 49/3375")
ok(6 * y0 * d0 ** 2 == Fraction(98, 1125), "[A] 6 y0 d0^2 = 98/1125")
ok(9 * y0 ** 2 * d0 == Fraction(7, 3000), "[A] 9 y0^2 d0 = 7/3000")
ok(y0 ** 3 == Fraction(1, 216000), "[A] y0^3 = 1/216000")
const_thr = Fraction(7, 3000) + Fraction(98, 1125) + Fraction(3, 10)
ok(const_thr == Fraction(701, 1800),
   "[A] collapse threshold constant 7/3000+98/1125+3/10 = 701/1800")
ok(216000 * const_thr == 84120,
   "[A] integer threshold form: 216000*T(L) = L + 84120")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 - Fraction(3, 10) == Fraction(23, 54),
   "[A] collapse margin d0^3 - 6y0d0^2 - 3/10 = 23/54 > 3/10")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 - Fraction(2, 5) - Fraction(3, 10) == Fraction(7, 270),
   "[A] tournament margin d0^3-6y0d0^2-2/5-3/10 = 7/270 > 0 (cand3rest Corollary 4.6)")
ok(15 * y0 * d0 ** 2 == Fraction(49, 225)
   and d0 ** 3 - 15 * y0 * d0 ** 2 == Fraction(2009, 3375),
   "[A] corrected block signal lower bound d0^3 - 15y0d0^2 = 2009/3375 (degenerate lag a=L-9: N_pair(0)=3)")
ok(d0 ** 3 + 12 * y0 * d0 ** 2 == Fraction(3332, 3375),
   "[A] block signal upper bound d0^3 + 12y0d0^2 = 3332/3375 < 1 (retained as a valid bound)")
ok(y0 ** 2 - y0 ** 3 == Fraction(59, 216000)
   and 6 * y0 * d0 + d0 ** 2 - 9 * y0 ** 2 * d0 - 5 * y0 * d0 ** 2 == Fraction(24017, 27000),
   "[A] degenerate-lag mean defect D_a = 59L/216000 + 24017/27000 > 0 (literal pair mean minus charged formula)")
ok(Fraction(3332, 3375) + Fraction(24017, 27000) <= Fraction(2 * 202692, 216000),
   "[A] literal block mean: Delta1^lit <= -57L/216000 for L >= 202692")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135),
   "[A] voting signal lower bound d0^3 - 6y0d0^2 = 98/135")
ok(d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
   "[A] voting signal upper bound d0^3 + 6y0d0^2 = 3038/3375")
ok(59 * 64 >= 3600, "[A] min p(1-p) = 59/3600 >= 1/64 for p in {1/60,19/20} (ANOVA bound)")
ok(64 ** 3 == 262144, "[A] block variance lower bound Ls/262144 = Ls/64^3")
vmax = Fraction(19, 400)
ok(169 * vmax + 216 * vmax ** 2 + 18 * vmax ** 3 <= 9,
   "[A] Lemma F1: 169*(19/400) + 216*(19/400)^2 + 18*(19/400)^3 <= 9 (Var(D_r|r) <= 9Ls)")
ok(Fraction(5, 3) * Fraction(216000, 57) ** 2 / 10 ** 26 <= Fraction(1, 32),
   "[A] Lemma F1 + Chebyshev: Pr_S[Dbar>0] <= (5/3)(216000/57)^2/L <= 1/32 at L >= 10^26")
ok(Fraction(31, 32) > Fraction(13, 32) > Fraction(1, 4),
   "[A] repaired one-sided block error 31/32 > 13/32 > 1/4 (refutes (P-complete) at u=3)")
ok(29402 ** 2 >= 432000 * 2001,
   "[A] 29402^2 >= 432000*2001 (voting sigma^2 second-term threshold)")
ok(10 ** 5 > 24000 and (10 ** 5) ** 3 >= 2 * 864000 * (2000 * 10 ** 5 + 1),
   "[A] voting sigma^2 bound at L=10^5 with monotone cubic thereafter")
ok(658 ** 2 >= 432000, "[A] sqrt(432000) <= 658")
ok((5 * 658) // 4 == 822 and 5 * 658 <= 4 * 823, "[A] voting ratio constant <= 823")
ok(6584 ** 2 * 4 == 173396224 and 173396224 <= 2 * 10 ** 8,
   "[A] voting L^1/4 threshold coefficient 6584^2*4 = 173396224 <= 2*10^8 (ceiling factor 4/3)")
ok(432000 * 4096 == 1769472000, "[A] 432000*4096 = 1769472000 (sigma>=64 threshold)")
ok(Fraction(3, 8) + Fraction(9, 32) == Fraction(21, 32) and Fraction(21, 32) <= 1,
   "[A] combined-branch soundness budget 3*(1/8) + 3*3*(1/32) = 21/32 <= 1 (units of 2^-u)")
ok(Fraction(1, 8) + 2 * Fraction(1, 32) == Fraction(6, 32) and Fraction(6, 32) <= 1,
   "[A] combined-branch completeness budget 2^-(u+3) + 2*2^-(u+5) = (6/32)2^-u <= 2^-u (earlier-variant interference)")
ok(15000 * 2 * 10 ** 8 == 3 * 10 ** 12, "[A] N* ratio bound (u+3)/u <= 2 gives 15000*2/10^-8 = 3*10^12")
ok(4 * 10 ** 13 * 3 * 10 ** 12 == 12 * 10 ** 25, "[A] C0_ext = 4*10^13 * 3*10^12 = 1.2*10^26")
ok(8 * 10 ** 5 * 10 ** 8 == 8 * 10 ** 13, "[A] completeness constant 8*10^5/10^-8 = 8*10^13")

# ---------------------------------------------------------------- [B]
def exp_partial(x, terms):
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        if k > 0:
            term = term * x / k
        s += term
    return s


def atanh_bounds(x, terms):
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
ok(800001 <= 6 * 10 ** 5 * (3 + LN2_LO),
   "[B] N_ext scale worst case: 800001 <= 6*10^5*(3+ln2)")
ok(exp_partial(9, 35) > 6000, "[B] e^9 > 6000 (partial sum), so ln 4000 < 9")
ok(exp_partial(4, 25) > 32, "[B] e^4 > 32 (partial sum), so ln 32 < 4")
ln2_hi = LN2_HI
ln4000_hi = Fraction(9)
u = 3
# Completeness scale for the combined branch: n/L >= 2*10^5 (u+3+lnL), lnL>=0.
# FE at exponent u+5: 2e5(u+3+lnL) >= 14000(u+5+lnL) for all u>=3, lnL>=0:
# difference = 186000(u+lnL) + 530000 > 0.
ok(2 * 10 ** 5 - 14000 > 0 and 3 * 2 * 10 ** 5 - 5 * 14000 > 0,
   "[B] collapse FE exponent at completeness scale (186000(u+lnL)+530000>0)")
# Peak union at target 2^{-(u+5)}: (6/235)*2e5*(u+3) >= (u+5)ln2 + ln4000
# (using lnL>=0 on the left). Value at u=3 plus slope.
lhs_peak = Fraction(6, 235) * 2 * 10 ** 5
ok(lhs_peak * (u + 3) >= (u + 5) * ln2_hi + ln4000_hi and lhs_peak >= ln2_hi,
   "[B] peak union exponent <= 2^{-(u+5)} at completeness scale (value u=3; slope)")
# F-test at target 2^{-(u+5)}: (2e5/44500)(u+3) >= (u+5)ln2 + ln2.
lhs_f = Fraction(2 * 10 ** 5, 44500)
ok(lhs_f * (u + 3) >= (u + 5) * ln2_hi + ln2_hi and lhs_f >= ln2_hi,
   "[B] collapse F-test exponent <= 2^{-(u+5)} at completeness scale (value u=3; slope)")
# Soundness scale: n/L >= 1.2*10^18 (u+lnL) (from C0_ext * 10^-8).
# FE u+5: (u+5+lnL) <= 3(u+lnL) for u+lnL>=3 (i.e. 5<=2(u+lnL)); 1.2e18 >= 3*14000.
ok(5 <= 2 * 3 and 12 * 10 ** 17 >= 3 * 14000,
   "[B] FE exponent at soundness scale (u+5+lnL <= 3(u+lnL))")
ok(Fraction(6, 235) * 12 * 10 ** 17 * 3 >= (u + 5) * ln2_hi + ln4000_hi,
   "[B] peak exponent at soundness scale (value u=3, huge coefficient)")
ok(Fraction(12 * 10 ** 17, 44500) * 3 >= (u + 5) * ln2_hi + ln2_hi,
   "[B] F-test exponent at soundness scale (value u=3, huge coefficient)")
# (u+3+lnL) <= 2(u+lnL) for u>=3, L>=2 (needs u+lnL>=3; ln2>69/100).
ok(3 + LN2_LO >= 3, "[B] u+lnL >= 3 for u>=3, L>=2, so (u+3+lnL) <= 2(u+lnL)")

# ---------------------------------------------------------------- [C]
for L in (6000, 10000, 12345):
    for x in (1001, 1500, 2000):
        if not (L > 2 * x + B0):
            continue
        gaps = (x, x, L - 2 * x)
        ok(pk_of(gaps, L) == frozenset({x}),
           f"[C] collapse L={L} x={x}: Pk={{x}}")
        w = ['A'] * L
        for c in cset_of(gaps):
            w[c] = 'C'
        w = ''.join(w)
        require(primitive_word(w), f"collapse primitive L={L} x={x}")
        cs = cset_of(gaps)
        require(n_pair(cs, L, x) == 2, f"collapse N_pair(x)=2 L={L} x={x}")
        require(n_pair(cs, L, 2 * x) <= 2, f"collapse N_pair(2x)<=2 L={L} x={x}")
ok(all(pk_of((x, x, L - 2 * x), L) == frozenset({x})
       for L in (5001, 6001, 9000) for x in range(1001, 2001) if L > 2 * x + B0 and L - 2 * x >= 1),
   "[C] collapse Pk={x} for every 1000<x<=2000 at L=5001,6001,9000 (where L>2x+2000)")
# F1 instance: truth (1500,2500,6000) at L=10000 is in R1, not collapse.
L = 10000
cs_f1 = cset_of((1500, 2500, 6000))
g_coll_set = {0, 1500, 3000}
n3_f1 = sum(1 for a in range(L) if {(a) % L, (a + 1500) % L, (a + 3000) % L} <= set(cs_f1))
p_coll_f1 = 2 * n_pair(cs_f1, L, 1500) + n_pair(cs_f1, L, 3000)
ok(pk_of((1500, 2500, 6000), L) == frozenset({1500}) and n3_f1 == 0 and p_coll_f1 <= 6,
   "[C] F1 truth (1500,2500,6000): Pk={1500}, N3(g_coll)=0, P(g_coll)<=6 (collapse test abstains)")
# R1 sweep at L=10000: every (x,a,L-x-a) with x in fixed set, a middle.
cnt = 0
for x in (1, 9, 1000, 1501, 2000):
    for a in range(B0 + 1, L - x - B0):
        gaps = (x, a, L - x - a)
        require(pk_of(gaps, L) == frozenset({x}), f"R1 sweep x={x} a={a}")
        require(tuple(sorted(gaps)) != (x, x, L - 2 * x) or a == x, "R1 non-collapse")
        cnt += 1
ok(cnt == sum(L - x - 2 * B0 - 1 for x in (1, 9, 1000, 1501, 2000)),
   "[C] R1(x) family sizes at L=10000 sum correctly (deterministic sweep)")

# ---------------------------------------------------------------- [R]
# Exhaustive classification at L=6: permutable to an A-else three-C word
# iff the letters present are contained in one 2-set containing C.
perms = [dict(zip(ALPH, p)) for p in permutations(ALPH)]


def permutable(w):
    for pi in perms:
        img = ''.join(pi[ch] for ch in w)
        if set(img) <= {'A', 'C'} and img.count('C') == 3:
            return True
    return False


cnt_bad = 0
for tup in product(ALPH, repeat=6):
    w = ''.join(tup)
    if w.count('C') != 3:
        continue
    expected = len(set(w)) <= 2 and 'C' in set(w)
    if permutable(w) != expected:
        cnt_bad += 1
ok(cnt_bad == 0,
   "[R] L=6 exhaustive (4^6 words, exactly-3-C subset): permutable iff present letters in a 2-set containing C")

# Read-law equivariance at L=3 in integer numerators (denominator L*60^L).
def read_num(S, y):
    L = len(S)
    tot = 0
    for r in range(L):
        prod = 1
        for j in range(L):
            prod *= 57 if S[(r + j) % L] == y[j] else 1
        tot += prod
    return tot


cnt_bad = 0
words3 = [''.join(t) for t in product(ALPH, repeat=3)]
for S in words3:
    for pi in perms:
        pS = ''.join(pi[ch] for ch in S)
        for y in words3:
            py = ''.join(pi[ch] for ch in y)
            if read_num(pS, py) != read_num(S, y):
                cnt_bad += 1
ok(cnt_bad == 0,
   "[R] L=3 exhaustive: q_{pi S}(pi y) = q_S(y) for all S,y and all 24 letter permutations (integer numerators)")
# Many-to-one f: C->C, A/G/T->A. Channel on {A,C}:
ok(Fraction(19, 20) == Fraction(57, 60) and Fraction(1, 20) == Fraction(3, 60)
   and Fraction(59, 60) == Fraction(19, 20) + Fraction(2, 60),
   "[R] f-channel: P(C|C)=19/20, P(A|C)=1/20, P(C|non-C)=1/60, P(A|non-C)=59/60 != 19/20 (asymmetric, not the 1/20 channel)")
# Equilateral counterexample at L=6000.
L = 6000
S = ['A'] * L
for c in (0, 2000, 4000):
    S[c] = 'C'
S[1] = 'G'
S = ''.join(S)
g = ['A'] * L
for c in (0, 2000, 4000):
    g[c] = 'C'
g = ''.join(g)
cs = cset_of((2000, 2000, 2000))
ok(primitive_word(S) and S.count('C') == 3 and 'G' in S,
   "[R] equilateral+G at L=6000 is primitive with exactly three C's and a G")
ok(pk_of((2000, 2000, 2000), L) == frozenset({2000}),
   "[R] equilateral gaps (2000,2000,2000) have Pk={2000}")
ok(n_pair(cs, L, 2000) == 3 and 3 * n_pair(cs, L, 2000) == 9,
   "[R] equilateral candidate has P(g)=9 > 6 (Corollary 4.2 fails without A-else)")
n3_eq = sum(1 for a in range(L) if {a % L, (a + 2000) % L, (a + 4000) % L} <= set(cs))
ok(n3_eq == 3 and g not in rotations(S),
   "[R] equilateral candidate has N3(g)=3 although g is not a rotation of S (anchoring fails)")
mers_S = {S[i:i + 9] for i in range(L)}
mers_S |= {S[i:] + S[:i - (L - 9)] for i in range(max(0, L - 8), L)}
ok(any('G' in m for m in mers_S) and all(set(m) <= {'A', 'C'} for m in
   {''.join(g[(i + j) % L] for j in range(9)) for i in range(L)}),
   "[R] D(S) has a G-containing 9-mer; D(g) is supported on {A,C}-mers (front end separates)")

# ---------------------------------------------------------------- [V]
# Voting: sigma^2(Y) >= nK/(432000 L) on the good events (see [A] cubic
# check); mu(Y)/sigma(Y) <= 823*sqrt(3*C_s*c1)/L^{1/4}; threshold below.
coef = (6584 ** 2 * 4) ** 2
ok(coef <= (2 * 10 ** 8) ** 2, "[V] voting threshold coefficient (6584^2*4)^2 <= (2*10^8)^2 (n0=ceil)")
ok(3 * (2 * 10 ** 8) ** 2 >= 16 * 8000 * 108000 ** 2,
   "[V] Chebyshev (F+F'): 3*L^2 >= 16*8000*108000^2 at L >= 2*10^8 (C_s,c1>=1)")
ok(Fraction(8, 3000) <= Fraction(1, 16), "[V] (Delta F)^2 Chebyshev bound 8/(3000) <= 1/16")
ok(Fraction(169, 512) > Fraction(1, 4) and Fraction(343, 512) < Fraction(7, 8),
   "[V] voting error >= 169/512 > 1/4, success <= 343/512 < 7/8 at u=3")
# Block (repaired, R-F): one-sided on S via Lemma F1 + Chebyshev
# (constants checked in [A]); on the mirror S' the error is at most 1/32.
ok(Fraction(31, 32) > Fraction(7, 8) and Fraction(1, 32) < Fraction(7, 8),
   "[V] repaired block: error >= 31/32 on S (success <= 1/32 < 7/8 at u=3); mirror error <= 1/32")

# ---------------------------------------------------------------- [S]
def classify(gaps, L, letters='AC'):
    """C-gap class of an A-else word (letters='AC' only in this sweep)."""
    if letters != 'AC':
        raise ValueError(letters)
    if L <= L1:
        return 'H_S'
    pk = pk_of(gaps, L)
    srt = tuple(sorted(gaps))
    if len(pk) >= 2:
        return 'H_A'
    if len(pk) == 1:
        x = next(iter(pk))
        if srt == tuple(sorted((x, x, L - 2 * x))) and 1000 < x <= 2000 and L > 2 * x + B0:
            return 'R_collapse'
    return 'R_rem'


labels = {'H_S', 'H_A', 'R_collapse', 'R_rem'}
for L in (6000, 10000):
    seen = set()
    for x in (1, 9, 1000, 1501, 2000):
        for a in (x, B0 + 1, 3000, L - x - B0 - 1):
            if a < 1 or L - x - a < 1:
                continue
            lab = classify((x, a, L - x - a), L, 'AC')
            require(lab in labels, f"partition label {lab}")
            seen.add(lab)
    ok(seen <= labels, f"[S] L={L}: A-else sweep labels subset of H_A/R_collapse/R_rem partition")
ok(classify((1500, 1500, 7000), 10000, 'AC') == 'R_collapse',
   "[S] (1500,1500,7000) at L=10000 classified R_collapse")
ok(classify((9, 3000, 6991), 10000, 'AC') == 'R_rem',
   "[S] (9,3000,6991) at L=10000 classified R_rem")
ok(classify((2000, 2000, 2000), 6000, 'AC') == 'R_rem',
   "[S] equilateral A-else at L=6000 is R_rem (non-primitive, excluded from C_506; C-gap class only)")

print(f"OK: all x10-cand3-remainder checks passed ({CHECKS} checks)")
