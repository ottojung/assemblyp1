#!/usr/bin/env python3
"""Independent verifier for the audit of docs/research/full-read-bl-guard2-506.md.

Standard library only.  It imports nothing from the shipped verifier
verify_506_full_read_bl_guard2.py and re-derives every check from the
definitions.  Exact Fraction/integer arithmetic is used for every decision.
Decimal logarithms (100 digits, correctly rounded by the decimal module) are
used only to display KL values; those lines are labelled NUMERIC, as in the
audited note.  No randomness.
"""
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
import sys

AL = "ACGT"
getcontext().prec = 100
FAIL = []


def ok(cond, msg):
    if cond:
        print("[ok]", msg)
    else:
        print("[FAIL]", msg)
        FAIL.append(msg)


def section(name):
    print("==", name, "==")


def dec(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def ln_dec(fr):
    return (Decimal(fr.numerator) / Decimal(fr.denominator)).ln()


# ------------------------------------------------------------------ [A]
# Rigorous rational brackets for ln 2 and ln(16/7), and the two constants
# that the audited note conflates at delta = 1/8.
def atanh_bracket(z, terms=60):
    """Rigorous [lo,hi] for 2 atanh(z) = ln((1+z)/(1-z)), 0 < z < 1."""
    assert 0 < z < 1
    lo = Fraction(0)
    zk = z
    k = 1
    for _ in range(terms):
        lo += zk / k
        zk *= z * z
        k += 2
    tail = (zk / k) / (1 - z * z)
    return 2 * lo, 2 * (lo + tail)


def ln_frac_bracket(x):
    """Rigorous [lo,hi] for ln(x), x a positive Fraction, via x = 2^k m."""
    assert x > 0
    k = 0
    m = x
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    l2lo, l2hi = atanh_bracket(Fraction(1, 3))
    if m == 1:
        if k >= 0:
            return k * l2lo, k * l2hi
        return k * l2hi, k * l2lo
    z = (m - 1) / (m + 1)
    lo, hi = atanh_bracket(z)
    if k >= 0:
        return lo + k * l2lo, hi + k * l2hi
    return lo + k * l2hi, hi + k * l2lo


section("[A] two-point arithmetic and the C(1/8) display")
delta = Fraction(1, 8)
ok(1 - (1 - 2 * delta) ** 2 == Fraction(7, 16),
   "1-(1-2 delta)^2 = 7/16 at delta = 1/8")
l2lo, l2hi = atanh_bracket(Fraction(1, 3))
ok(Fraction(693147, 1000000) < l2lo and l2hi < Fraction(693148, 1000000),
   "rigorous ln 2 bracket inside (0.693147, 0.693148)")
l167lo, l167hi = ln_frac_bracket(Fraction(16, 7))
# displayed formula of Theorem A: C = 2 ln(1/(2 delta)) / ln(16/7) = 4 ln2 / ln(16/7)
Cdisp_lo = 4 * l2lo / l167hi
Cdisp_hi = 4 * l2hi / l167lo
# value printed in the note: 6 ln2 / ln(16/7)
Calt_lo = 6 * l2lo / l167hi
Calt_hi = 6 * l2hi / l167lo
ok(Cdisp_hi < 4, "Theorem A's displayed C(1/8) = 4 ln2/ln(16/7) < 4")
ok(Fraction(50308, 10000) < Calt_lo and Calt_hi < Fraction(50309, 10000),
   "the note's 5.0308... is 6 ln2/ln(16/7), not the displayed 4 ln2/ln(16/7)")
print("    NUMERIC C_displayed(1/8) in [%.6f, %.6f]" % (float(Cdisp_lo), float(Cdisp_hi)))
print("    NUMERIC 6 ln2/ln(16/7)   in [%.6f, %.6f]" % (float(Calt_lo), float(Calt_hi)))
ok(Cdisp_lo < Calt_lo, "both are valid upper bounds; the larger one is the note's value")
# the pairwise upper bound actually used by the proof of the ML test
ok(ln_frac_bracket(Fraction(1, delta))[0] > ln_frac_bracket(Fraction(1, 2 * delta))[0],
   "ln(1/delta) > ln(1/(2 delta)): the ML argument gives the larger constant")

# ------------------------------------------------------------------ [B]
# Exact full read-law KL of the dominant-run pairs at L = 4..8.
def windows(S, L):
    h = len(S)
    return [tuple(S[(r + j) % h] for j in range(L)) for r in range(h)]


def read_weights(S, L):
    """Integer A_y with q_S(y) = A_y / (|S| 60^L)."""
    h = len(S)
    ws = windows(S, L)
    out = {}
    for y in product(AL, repeat=L):
        A = 0
        for w in ws:
            m = sum(1 for j in range(L) if w[j] == y[j])
            A += 57 ** m
        out[y] = A
    return out


def full_kl_decimal(AS, AT, h, Lt, Lt2=None):
    Dl = 60 ** len(next(iter(AS)))
    tot = Decimal(0)
    for y, A in AS.items():
        B = AT[y]
        p = Fraction(A, h * Dl)
        ratio = Fraction(A * Lt, B * h)
        tot += dec(p) * ln_dec(ratio)
    return tot


section("[B] exact full read-law KL, two-run pairs, L = 4..8")
expected = {4: (1.008913, 0.882285, 0.407213),
            5: (0.838722, 0.708337, 0.292504),
            6: (0.716454, 0.591366, 0.220294),
            7: (0.624429, 0.507340, 0.171717),
            8: (0.552694, 0.444053, 0.137410)}
full_vals = {}
for L in range(4, 9):
    S = "A" * 2 + "C" * (L - 1)
    T = "A" * 2 + "C" * (L - 2)
    AS = read_weights(S, L)
    AT = read_weights(T, L)
    h = len(S)
    # exact: the read weights form a probability law
    ok(sum(AS.values()) == h * 60 ** L, f"L={L}: sum_y A_y = h 60^L exactly")
    ok(sum(AT.values()) == L * 60 ** L, f"L={L}: sum_y B_y = L 60^L exactly")
    ok(all(AT[y] > 0 for y in AS), f"L={L}: q_T > 0 on the support of q_S (K > 0)")
    kl = full_kl_decimal(AS, AT, h, len(T))
    klrev = full_kl_decimal(AT, AS, len(T), h)
    ok(kl > 0 and klrev > 0, f"L={L}: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0")
    full_vals[L] = kl
    e = expected[L]
    ok(abs(float(kl) - e[0]) < 5e-7 and abs(float(klrev) - e[1]) < 5e-7,
       f"L={L}: KL(S||T), KL(T||S) reproduce the note's table")
    print("    NUMERIC L=%d KL(S||T) = %.6f  KL(T||S) = %.6f  L^2 KL = %.3f"
          % (L, float(kl), float(klrev), float(kl) * L * L))


# exact letter-count marginal and its KL (data processing check)
def count_law(h, R, L, letter):
    """Exact noisy count law for S = A^R C^{h-R}, one letter."""
    cc = defaultdict(Fraction)
    for r in range(h):
        c = sum(1 for j in range(L) if (("A" if ((r + j) % h) < R else "C") == letter))
        cc[c] += Fraction(1, h)
    out = defaultdict(Fraction)
    for c, wt in cc.items():
        dist = {0: Fraction(1)}
        for j in range(L):
            p = Fraction(19, 20) if j < c else Fraction(1, 60)
            nd = defaultdict(Fraction)
            for k, v in dist.items():
                nd[k] += v * (1 - p)
                nd[k + 1] += v * p
            dist = nd
        for k, v in dist.items():
            out[k] += wt * v
    return out


for L in range(4, 9):
    S = "A" * 2 + "C" * (L - 1)
    T = "A" * 2 + "C" * (L - 2)
    P = count_law(L + 1, 2, L, "A")
    Q = count_law(L, 2, L, "A")
    ok(all(Q[x] > 0 for x, p in P.items() if p), f"L={L}: count support inclusion")
    kc = sum(dec(p) * ln_dec(p / Q[x]) for x, p in P.items() if p)
    ok(kc <= full_vals[L] + Decimal(10) ** -50,
       f"L={L}: KL(count) <= KL(full) (data processing)")
    ok(abs(float(kc) - expected[L][2]) < 5e-7,
       f"L={L}: count KL reproduces the note's table")
    print("    NUMERIC L=%d count KL = %.6f  full KL = %.6f" % (L, float(kc), float(full_vals[L])))

# ------------------------------------------------------------------ [C]
# L = 400 anchor pair: exact letter-count marginal KL.
section("[C] L = 400 anchor pair: exact letter-count marginal KL")


def noisy_count_law(clean):
    """Exact noisy count law given a dict clean count -> weight."""
    out = defaultdict(Fraction)
    for c, wt in clean.items():
        dist = {0: Fraction(1)}
        for j in range(400):
            p = Fraction(19, 20) if j < c else Fraction(1, 60)
            nd = defaultdict(Fraction)
            for k, v in dist.items():
                nd[k] += v * (1 - p)
                nd[k + 1] += v * p
            dist = nd
        for k, v in dist.items():
            out[k] += wt * v
    return out


L = 400
h = 401
# S = A^9 C^392: a window misses one position; 9/401 it misses an A, else a C.
cleanA_S = {9: Fraction(392, 401), 8: Fraction(9, 401)}
cleanA_T = {9: Fraction(1)}
PS = noisy_count_law(cleanA_S)
PT = noisy_count_law(cleanA_T)
ok(all(PT[x] > 0 for x, p in PS.items() if p), "A: count support inclusion")
ok(any(PS[x] != PT[x] for x in PS), "A: count laws differ exactly (=> KL > 0)")
klA = sum(dec(p) * ln_dec(p / PT[x]) for x, p in PS.items() if p)
ok(klA > 0, "KL_A > 0")
ok(abs(float(klA) - 4.15953136e-05) < 1e-12, "KL_A reproduces 4.15953136e-05")
ok(abs(float(klA) * L * L - 6.6553) < 1e-3, "L^2 KL_A reproduces 6.6553")
print("    NUMERIC L=400 KL_A = %.8e   L^2 KL_A = %.4f" % (float(klA), float(klA) * L * L))
cleanC_S = {392: Fraction(9, 401), 391: Fraction(392, 401)}
cleanC_T = {391: Fraction(1)}
PS2 = noisy_count_law(cleanC_S)
PT2 = noisy_count_law(cleanC_T)
ok(all(PT2[x] > 0 for x, p in PS2.items() if p), "C: count support inclusion")
klC = sum(dec(p) * ln_dec(p / PT2[x]) for x, p in PS2.items() if p)
ok(abs(float(klC) - 1.29464952e-05) < 1e-12, "KL_C reproduces 1.29464952e-05")
print("    NUMERIC L=400 KL_C = %.8e   L^2 KL_C = %.4f" % (float(klC), float(klC) * L * L))
n_pair = (Decimal(3) + Decimal(2).ln()) / klA
ok(abs(float(n_pair / 3) - 2.9596e4) < 1.0, "count-based requirement at u=3 is 2.9596e4 u")
ok(n_pair <= Decimal(25) * Decimal(3690), "2.9596e4 <= 25 N* (N* >= 3690)")
print("    NUMERIC count-based pairwise requirement <= (u+ln2)/KL_A = %.4e u" % float(n_pair / 3))
ok(n_pair / 3 > Decimal(24000),
   "the note's text '<= 2.4e4 u' is false; the correct value is 2.9596e4 (still <= 25 N*)")

# ------------------------------------------------------------------ [D]
# Rotation-offset decomposition; cyclic spectrum blindness; the two-term
# mixture counterexample; the general h-term census.
section("[D] rotation-offset decomposition, cyclic spectrum, two-term mixture")
for L in range(5, 9):
    hh = L + 1
    for a in range(1, L):
        S = "A" * a + "C" * (hh - a)
        T = "A" * a + "C" * (L - a)
        U = "A" * (a - 1) + "C" * (L - a + 1)
        ws = ["".join(w) for w in windows(S, L)]
        expect = ["C" * m + "A" * a + "C" * (L - a - m) for m in range(L - a + 1)]
        expect += ["A" * (a - 1 - x) + "C" * (L - a + 1) + "A" * x for x in range(a)]
        wT = ["".join(w) for w in windows(T, L)]
        expT = ["C" * m + "A" * a + "C" * (L - a - m) for m in range(L - a + 1)]
        expT += ["A" * j + "C" * (L - a) + "A" * (a - j) for j in range(1, a)]
        ok(sorted(ws) == sorted(expect), f"L={L} a={a}: S windows = C-rotations of T + U rotations")
        ok(sorted(wT) == sorted(expT), f"L={L} a={a}: T windows as displayed")
        pS = defaultdict(Fraction)
        for w in ws:
            pS[w] += Fraction(1, hh)
        pT = defaultdict(Fraction)
        for w in wT:
            pT[w] += Fraction(1, L)
        ok(pS != pT, f"L={L} a={a}: p_S != p_T exactly")
def cyc_spec(y, k):
    Lw = len(y)
    return tuple(sorted(tuple(y[(r + j) % Lw] for j in range(k)) for r in range(Lw)))


ok(all(cyc_spec(y, k) == cyc_spec(y[1:] + y[:1], k)
       for Lw in (2, 3, 4, 5) for y in ["".join(x) for x in product(AL, repeat=Lw)]
       for k in range(1, Lw + 1)),
   "cyclic k-spectrum invariant under rotating the read (all words L<=5)")

# two-term mixture counterexample: L = 5, a = 2, S = A^2 C^4, T = A^2 C^3, U = A C^4.
L5, a5 = 5, 2
S5 = "A" * a5 + "C" * (L5 + 1 - a5)
T5 = "A" * a5 + "C" * (L5 - a5)
U5 = "A" * (a5 - 1) + "C" * (L5 - a5 + 1)
pS5 = defaultdict(Fraction)
for w in ["".join(z) for z in windows(S5, L5)]:
    pS5[w] += Fraction(1, 6)
pT5 = defaultdict(Fraction)
for w in ["".join(z) for z in windows(T5, L5)]:
    pT5[w] += Fraction(1, 5)
pU5 = defaultdict(Fraction)
for w in ["".join(z) for z in windows(U5, L5)]:
    pU5[w] += Fraction(1, 5)
naive = defaultdict(Fraction)
for w, v in pT5.items():
    naive[w] += Fraction(4, 6) * v
for w, v in pU5.items():
    naive[w] += Fraction(2, 6) * v
ok(pS5["ACCCA"] == 0 and pT5["ACCCA"] == Fraction(1, 5) and pU5["ACCCA"] == 0,
   "counterexample: AC^3A has weight 1/5 under p_T, 0 under p_U and p_S")
ok(naive["ACCCA"] == Fraction(2, 15) != pS5["ACCCA"],
   "the two-term identity p_S = ((L-a+1)/h) p_T + (a/h) p_U is FALSE")
# g = 2: the deletion census already has three distinct words
Sg2 = "A" * 2 + "C" * 8
h2 = len(Sg2)
def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


delwords = {canon(tuple(Sg2[(r + j) % h2] for j in range(h2 - 2))) for r in range(h2)}
ok(len(delwords) == 3, "g=2, S=A^2 C^8: three distinct deletion words (not two)")
# general h-term census: words A^{a-j} C^{L-a+j}, j = 0..min(a,g), integer multiplicities
for (a, g, L) in ((2, 2, 7), (3, 2, 8), (2, 3, 8), (4, 3, 9), (3, 4, 10)):
    hh = L + g
    S = "A" * a + "C" * (hh - a)
    cnt = defaultdict(int)
    for r in range(hh):
        w = tuple(S[(r + j) % hh] for j in range(L))
        cnt[w] += 1
    got = defaultdict(int)
    bad = 0
    for w, m in cnt.items():
        j = a - w.count("A")          # number of A's deleted
        cw = canon(w)
        if cw != canon(tuple("A" * (a - j) + "C" * (L - a + j))) or not 0 <= j <= min(a, g):
            bad += m
        got[j] += m
    ok(bad == 0 and sum(got[j] for j in range(min(a, g) + 1)) == hh,
       f"a={a} g={g} L={L}: deletion census is A^(a-j) C^(L-a+j), j=0..{min(a, g)}, multiplicities sum to h")

# ------------------------------------------------------------------ [E]
# Proposition 3.2 constants, with the repairs.
section("[E] partial guard constants (h >= 2L)")
ok(Fraction(3, 32) - Fraction(19, 400) == Fraction(37, 800), "3/32 - 19/400 = 37/800")
ok(all(2 * (hh - Lv) >= hh - 1 for Lv in range(2, 200) for hh in range(2 * Lv - 1, 4 * Lv)),
   "(h-L)/(h-1) >= 1/2 for h >= 2L-1")
ok(all(p * (1 - p) >= Fraction(3, 16) for p in
       [Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)]),
   "p(1-p) >= 3/16 on [1/4,3/4] (checked at the corners)")

# Lemma 3.1(4) first claim is FALSE: Var(X) >= Var(clean) fails at L=2, h=1000, p=1/2.
Lv, hv, pv = 2, 1000, Fraction(1, 2)
var_clean = Lv * pv * (1 - pv) * Fraction(hv - Lv, hv - 1)
var_noisy = (Fraction(59, 3600) * Lv + Fraction(112, 3600) * Lv * pv
             + Fraction(196, 225) * var_clean)
ok(var_noisy < var_clean,
   "Lemma 3.1(4) 'Var(X) >= Var(clean)' is FALSE (L=2, h=1000, p=1/2)")

C_G = 2 ** 28
C_0 = 2 ** 28
cB = Fraction(1, 52500)
tau2 = Fraction(36) * Fraction(5, 100) / (C_0 * 16 * cB * 3)
ok(tau2 <= (Fraction(37, 800)) ** 2, "tau^2 <= (37/800)^2 at C_0 = 2^28")
ok(tau2 <= (Fraction(37, 1600)) ** 2, "tau^2 <= (37/1600)^2 at C_0 = 2^28 (sharper)")
ok(tau2 <= (Fraction(1, 369)) ** 2, "tau^2 <= (1/369)^2 at C_0 = 2^28")

# completeness exponent, with the range term L^2 tau/6 kept (tau <= 1/369).
def completeness_exponent2(Lv):
    V = Fraction(19, 400) * Lv
    n = C_G * Lv * (3 + (Lv - 1))       # ln L <= L-1, a valid lower bound on n
    tau2c = Fraction(36) * Fraction(5, 100) * Lv ** 3 / n
    return (n * tau2c) / (8 * (3 * V * V + V + Lv * Lv / (6 * 369)))


ok(all(completeness_exponent2(Lv) >= 14 for Lv in list(range(2, 60)) + [100, 400, 1000]),
   "completeness second-moment exponent >= 14 (with L^2 tau/6 term)")

# Lemma 3.1(2) is FALSE: S = A^{h-1} C is primitive with max_a p_a(1-p_a) = (h-1)/h^2.
ok(all((hv - 1) / hv ** 2 < Fraction(3, 16) for hv in range(6, 60)),
   "Lemma 3.1(2) 'max p(1-p) >= 3/16' is FALSE for S = A^(h-1) C, h >= 6")
# S = A^{h-1} C is in C_506: its L-spectrum has a unique Euler circuit up to rotation.
for Lv in (2, 3, 4):
    for hv in range(Lv, 2 * Lv + 3):
        S = "A" * (hv - 1) + "C"
        spec = defaultdict(int)
        for r in range(hv):
            spec[tuple(S[(r + j) % hv] for j in range(Lv))] += 1
        rivals = set()
        for bits in product("AC", repeat=hv):
            W = "".join(bits)
            sp = defaultdict(int)
            for r in range(hv):
                sp[tuple(W[(r + j) % hv] for j in range(Lv))] += 1
            if sp == spec:
                rivals.add(min(W[i:] + W[:i] for i in range(hv)))
        ok(len(rivals) == 1, f"L={Lv} h={hv}: A^(h-1)C has a singleton L-fibre in C_506")
# Repaired soundness margin: for a letter with maximal p >= 1/4,
#   Var(X_a) - 19L/400 = L(1-p)[-112/3600 + (196/225) p (h-L)/(h-1)]
#                     >= (7/90) L/h    (since 1-p >= 1/h and p>=1/4, (h-L)/(h-1)>=1/2).
ok(Fraction(-112, 3600) + Fraction(196, 225) * Fraction(1, 4) * Fraction(1, 2) == Fraction(7, 90),
   "repaired margin bracket at p=1/4, (h-L)/(h-1)=1/2 is exactly 7/90")
# and this exceeds tau: tau^2 <= (9/5) L^4/(C_0 c_B u h^4).
def tau2_bound(Lv, hv, u=3):
    return Fraction(9, 5) * Fraction(Lv ** 4, C_0 * cB * u * hv ** 4)


ok(all((Fraction(7, 90) * Fraction(Lv, hv)) ** 2 > tau2_bound(Lv, hv)
       for Lv in range(2, 200) for hv in (2 * Lv, 3 * Lv, Lv * Lv)),
   "repaired margin (7/90)L/h exceeds tau for h >= 2L")
# Bernstein exponent with the repaired margin and the exact mu4 bound.
worst_exp = None
for Lv in range(2, 200):
    for hv in (2 * Lv, 3 * Lv, Lv * Lv):
        margin = Fraction(7, 90) * Fraction(Lv, hv)
        tau2 = tau2_bound(Lv, hv)
        # tau <= margin/10 (ratio at least 14 h/L >= 28); use the cruder tau <= margin/10
        d = margin * Fraction(9, 10)
        mu4 = 8 * (3 * (Fraction(19, 400) * Lv) ** 2 + Fraction(19, 400) * Lv + Lv * Lv * Fraction(Lv, 4))
        n = C_0 * cB * hv ** 4 * 3 / Lv
        expo = n * d * d / (2 * (mu4 + Lv * Lv * d / 3))
        if worst_exp is None or expo < worst_exp:
            worst_exp = expo
ok(Fraction(7, 90) * Fraction(1, 2) > Fraction(37, 1600),
   "at h=2L the repaired margin 7L/180 dominates the 37L/1600 used above")
ok(worst_exp >= 40,
   f"repaired soundness Bernstein exponent >= 40 (min over grid {float(worst_exp):.3g}; need ln(2^u 2) = 2.77)")
ok(tau2_bound(2, 4) <= Fraction(1, 369) ** 2, "tau^2 <= (1/369)^2 also at h = 2L")
# centering exponent at L=2
n_min = C_G * 2 * (3 + 1)
tau2_comp = Fraction(36) * 2 * 2 * Fraction(5, 100) / n_min
ok(tau2_comp / 2 <= Fraction(1, 400) ** 2, "sqrt(tau/2) <= 1/400 at L=2")
expo_c = n_min * (tau2_comp / 2) / (2 * (Fraction(19, 400) * 2 + 2 * Fraction(1, 400) / 3))
ok(expo_c >= 18, f"centering Bernstein exponent {float(expo_c):.3g} >= 18 at L=2")

# Lemma 3.1(4) second claim: mu4 <= 2L^3 is false at L=2 (exact bound 16.9766)
mu4_bound2 = 8 * (3 * (Fraction(19, 400) * 2) ** 2 + Fraction(19, 400) * 2 + 4 * Fraction(2, 4))
ok(mu4_bound2 > 2 * 2 ** 3, "Lemma 3.1(4) 'mu4 <= 2L^3' is FALSE at L=2 (16.9766 > 16)")
# soundness exponent with the exact mu4 bound
for Lv in (2, 3, 10, 100):
    Vmax = Fraction(19, 400) * Lv
    mu4 = 8 * (3 * Vmax * Vmax + Vmax + Lv * Lv * Fraction(Lv, 4))
    taup = Fraction(37, 1600) * Lv
    nn = C_0 * 16 * cB * Lv ** 3 * 3
    expo = nn * taup * taup / (2 * (mu4 + Lv * Lv * taup / 3))
    ok(expo >= 100, f"L={Lv}: soundness Bernstein exponent {float(expo):.3g} >= 100 at h=2L (exact mu4)")

# ------------------------------------------------------------------ [F]
section("[F] composition bookkeeping")
ok(2 ** 4148 < 2 ** 4149, "2^4148 < 2^4149")
ok(125 * 14 * 10 ** 12 < 2 ** 4148, "125 * 1.4e13 < 2^4148")
ok(125 * 24 * 10 ** 11 < 2 ** 4148, "125 * 2.4e12 < 2^4148")
ok(125 * 3 * 10 ** 13 < 2 ** 4148, "125 * 3e13 < 2^4148")
ok(5 * max(24 * 10 ** 11, 2 ** 28) < 2 ** 4148, "5 max(2.4e12, C_0^g) < 2^4148")
ok(5 * max(3 * 10 ** 13, 2 ** 28) < 2 ** 4148, "5 max(3e13, C_0^g) < 2^4148")

print()
if FAIL:
    print("FAILED:", len(FAIL))
    sys.exit(1)
print("OK: all independent guard2 audit checks passed")
