#!/usr/bin/env python3
"""Independent exact re-audit verifier for the repaired three-`C` note.

Re-audits ``x10-cand3rest-506.md`` at its audit-repaired commit
(#506 milestone 2, exactly ``eps = 1/20``, Goal B).  This verifier was
written from the definitions, not from the note's verifier.

Standard library and ``fractions.Fraction`` only.  Every decision is an
exact integer or Fraction comparison; there is no floating point
anywhere (not even in display).  The structural sweeps are finite
evidence for the analytic lemmas, not proofs.  ``[finding]`` lines record
places where a displayed form of the note does not match the exact
arithmetic; the corresponding corrected form is checked immediately
before/after and must pass.

Blocks:
  [A] constants, margins, Bernstein coefficients, rounding margins, scale
  [B] certified exp/ln brackets and every exponent inequality for all
      u >= 3 (value at u = 3 plus an exact positive slope), the repaired
      budgets, the gate precision
  [S] peak-set structure: exhaustive small L, boundary/full-range sweeps at
      L = 5000, 5001, 6000, 10000; Lemmas 2.1, 2.2, 2.3, 2.5, 2.6 (R1),
      the H_S/H_A/R partition and R subset (iii)
  [E] equal bounded gaps, a gap <= 8, collapse words
  [F] brute-force mean formula / anchoring / P <= 6 census
  [G] 9-mer count identity, width-<9 rotation forcing, support forcing
  [H] histogram gap-multiset reconstruction and mirror
  [X] F1, F2, F3 and the unrestricted Lemma 2.6 instance; R2 gate
  [Z] cross-checks of the repairs (Theorem 6.2 budget, k != 3 count
      identity, Corollary 4.6 literal forms)
"""

from fractions import Fraction
from itertools import product

B0 = 2000
L1 = 5000

CHECKS = 0
FINDINGS = []


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def finding(msg):
    FINDINGS.append(msg)
    print(f"[finding] {msg}")


# ------------------------------------------------------------------ exact logs
def atanh_bracket(x, terms):
    """[lo, hi] for atanh(x), 0 <= x < 1, from the first `terms` terms."""
    require(0 <= x < 1, x)
    s = Fraction(0)
    xp = x
    for j in range(terms):
        s += xp / (2 * j + 1)
        xp *= x * x
    if x == 0:
        return s, s
    tail = (xp / (2 * terms + 1)) / (1 - x * x)
    return s, s + tail


def ln2_bracket(terms=80):
    lo, hi = atanh_bracket(Fraction(1, 3), terms)
    return 2 * lo, 2 * hi


LN2_LO, LN2_HI = ln2_bracket()


def ln_bracket(N, terms=80):
    """Certified [lo, hi] for ln N, N >= 2: ln N = e ln 2 + 2 atanh(x)."""
    require(N >= 2, N)
    e = N.bit_length() - 1
    r = Fraction(N, 2 ** e)
    x = (r - 1) / (r + 1)
    lo, hi = atanh_bracket(x, terms)
    return e * LN2_LO + lo, e * LN2_HI + hi


def ln_lo(N):
    return ln_bracket(N)[0]


def ln_hi(N):
    return ln_bracket(N)[1]


def exp_lower(a, terms=60):
    s = Fraction(0)
    t = Fraction(1)
    for k in range(terms):
        if k:
            t = t * a / k
        s += t
    return s


def exp_upper(a, terms=60):
    s = exp_lower(a, terms)
    t = Fraction(1)
    for k in range(1, terms + 1):
        t = t * a / k
    require(Fraction(a, terms + 1) < 1, "exp tail ratio")
    return s + t / (1 - Fraction(a, terms + 1))


# ------------------------------------------------------------------ combinatorics
def peaks(gaps, L):
    """Pk(S) = D(S) cap [1, B0], as a set, from a gap triple."""
    return frozenset(v for g in gaps for v in (g, L - g) if 1 <= v <= B0)


def A_set(Pk, L):
    return frozenset(x for x in (set(Pk) | {L - y for y in Pk}) if 1 <= x <= L - 1)


def enum_A(Pk, L):
    """Lemma 2.3 list E(Pk) and the set A(Pk)."""
    A = A_set(Pk, L)
    out = set()
    for g1 in A:
        for g2 in A:
            g3 = L - g1 - g2
            if g3 >= 1 and peaks((g1, g2, g3), L) == Pk:
                out.add(tuple(sorted((g1, g2, g3))))
    return out, A


def M_multiset(gaps, L):
    """Directed-distance multiset {p,q,r,-p,-q,-r} mod L."""
    return sorted([g % L for g in gaps] + [(-g) % L for g in gaps])


def enum_M(M, L):
    """Lemma 3.3 list E_S(M)."""
    supp = sorted(set(M))
    out = set()
    for g1 in supp:
        for g2 in supp:
            g3 = L - g1 - g2
            if g3 >= 1 and sorted([g1, g2, g3, (-g1) % L, (-g2) % L, (-g3) % L]) == M:
                out.add(tuple(sorted((g1, g2, g3))))
    return out


def primitive_gaps(t):
    """For an A-else three-C word: primitive iff the gaps are not all equal."""
    return len(set(t)) > 1


def primitive(w):
    L = len(w)
    return not any(all(w[(i + r) % L] == w[i] for i in range(L)) for r in range(1, L))


def word_from_gaps(gaps):
    L = sum(gaps)
    w = ["A"] * L
    pos = 0
    for g in gaps:
        w[pos] = "C"
        pos += g
    return "".join(w)


def cset(w):
    return [i for i, ch in enumerate(w) if ch == "C"]


def middle_count(gaps, L):
    return sum(1 for g in gaps if B0 < g < L - B0)


def spectrum(w, k):
    """Multiset of cyclic length-k windows (k = min(9, L) is used by callers)."""
    L = len(w)
    k = min(k, L)
    return tuple(sorted("".join(w[(x + j) % L] for j in range(k)) for x in range(L)))


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


# ================================================================== [A]
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0

ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
six = 6 * y0 * d0 ** 2
ok(six == Fraction(98, 1125), "[A] 6 y0 d0^2 = 98/1125")

margin_s = Fraction(2, 5) - six - Fraction(3, 10)
ok(margin_s == Fraction(29, 2250) and margin_s > 0,
   "[A] soundness margin 2/5 - 6 y0 d0^2 - 3/10 = 29/2250 > 0")
margin_c = d0 ** 3 - six - Fraction(2, 5) - Fraction(3, 10)
ok(margin_c == Fraction(7, 270) and margin_c > 0,
   "[A] completeness margin d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270 > 0")

# Corollary 4.6 literal forms: record the mismatch, check the corrected forms.
lit_sum = six + Fraction(3, 10)
if lit_sum != Fraction(352, 1125):
    finding(f"Corollary 4.6 literal '6 y0 d0^2 + 3/10 = 352/1125' is false: "
            f"6 y0 d0^2 + 3/10 = {lit_sum}; 352/1125 is 2/5 - 6 y0 d0^2")
lit_c = d0 ** 3 - six - Fraction(3, 10)
if lit_c != Fraction(7, 270):
    finding(f"Corollary 4.6 literal 'd0^3 - 6 y0 d0^2 - 3/10 = 7/270' is false: "
            f"it is {lit_c}; 7/270 is d0^3 - 6 y0 d0^2 - 2/5 - 3/10")
ok(Fraction(2, 5) - six == Fraction(352, 1125) and Fraction(352, 1125) > Fraction(3, 10),
   "[A] corrected: 2/5 - 6 y0 d0^2 = 352/1125 > 3/10")
ok(d0 ** 3 - six - Fraction(2, 5) == Fraction(44, 135) and Fraction(44, 135) > Fraction(3, 10),
   "[A] corrected: d0^3 - 6 y0 d0^2 - 2/5 = 44/135 > 3/10")

coef44 = Fraction(9, 100) / (2 * (2000 + 4 * Fraction(3, 10) / 3))
ok(coef44 == Fraction(3, 133360), "[A] Lemma 4.4 Bernstein coefficient (M = 4L) = 3/133360")
ok(coef44 >= Fraction(1, 44500), "[A] 3/133360 >= 1/44500 (3*44500 >= 133360)")
coef_gk = Fraction(4, 25) / (2 * (L1 + Fraction(2, 5) / 3))
ok(coef_gk == Fraction(3, 187505), "[A] general-k rounding Bernstein coefficient = 3/187505")

ok(Fraction(2, 5) * Fraction(225, 196) == Fraction(90, 196)
   and Fraction(90, 196) < Fraction(1, 2), "[A] rounding error 90/196 < 1/2")
ok(Fraction(1, 28) - Fraction(90, 196) == Fraction(-83, 196)
   and Fraction(-83, 196) > Fraction(-1, 2), "[A] k>=4: 1/28 - 90/196 > -1/2")
ok(Fraction(-1, 28) + Fraction(90, 196) == Fraction(83, 196)
   and Fraction(83, 196) < Fraction(1, 2), "[A] k<=2: -1/28 + 90/196 < 1/2")

for L in (2, 3, 5000, 10000):
    ok(3600 * (y0 ** 2 * L + 6 * y0 * d0) == L + 336
       and 3600 * (y0 ** 2 * L + 6 * y0 * d0 + Fraction(2, 5)) == L + 1776,
       f"[A] L={L}: 3600*bg = L+336, 3600*(bg+2/5) = L+1776")

ok(2 * 10 ** 5 * 2 * 3 >= 3, "[A] 2*10^5 L(u+lnL) >= 3 at L=2, u=3 (absorbs +3)")
ok(4 * 10 ** 13 * Fraction(1, 10 ** 8) == 4 * 10 ** 5, "[A] 4*10^13 * 10^-8 = 4*10^5")

# ================================================================== [B]
ok(exp_upper(8) < 5000, "[B] e^8 < 5000 (Taylor partial sum + geometric tail)")
ok(exp_lower(9) > 6000, "[B] e^9 > 6000")
ok(exp_lower(10) > 9998, "[B] e^10 > 9998")
ok(exp_lower(12) > 18000, "[B] e^12 > 18000")
ok(LN2_LO > Fraction(69, 100) and LN2_HI < Fraction(7, 10),
   "[B] 69/100 < ln 2 < 7/10 from the atanh(1/3) series")

U = 3


def family(alpha, c, const, lnvar_lo, label):
    """alpha*(u + lnvar) >= (u+c)*ln2 + ln const for all u >= 3."""
    lhs = alpha * (U + lnvar_lo)
    rhs = Fraction(U + c) * LN2_HI + ln_hi(const)
    require(lhs >= rhs, (label, lhs, rhs))
    require(alpha >= LN2_HI, (label, "slope"))
    ok(True, label)


# front end 2e5: 2e5(u+lnL) >= 14000(u+2+lnL)
require(2 * 10 ** 5 >= 14000, "front slope")
require(2 * 10 ** 5 * U >= 14000 * (U + 2), "front value, lnL >= 0")
ok(True, "[B] front end at 2e5: 2e5(u+lnL) >= 14000(u+2+lnL) (value at u=3, lnL>=0; slope)")

family(Fraction(6, 235) * 2 * 10 ** 5, 2, 4000, ln_lo(5001),
       "[B] peak union at 2e5: (6/235)2e5(u+lnL) >= (u+2)ln2 + ln4000 (L>5000)")
family(Fraction(6, 235) * 2 * 10 ** 5, 1, 2 * (L1 - 1), ln_lo(2),
       "[B] mode-S histogram at 2e5: (6/235)2e5(u+lnL) >= (u+1)ln2 + ln(2(L1-1))")
family(Fraction(2 * 10 ** 5, 44500), 2, 2 * 288, ln_lo(2),
       "[B] tournament m<=288 at 2e5: (2e5/44500)(u+lnL) >= (u+2)ln2 + ln576")
family(Fraction(2 * 10 ** 5, 44500), 2, 2 * 72, ln_lo(2),
       "[B] tournament m<=72 at 2e5 (Theorem 6.2 repair): >= (u+2)ln2 + ln144")

# general-k rounding at 4e5, every L = 2..L1
alpha_gk = Fraction(3, 187505) * 4 * 10 ** 5
require(alpha_gk >= LN2_HI, "general-k slope")
for Lg in range(2, L1 + 1):
    require(alpha_gk * (U + ln_lo(Lg)) >= Fraction(U + 2) * LN2_HI + ln_hi(2 * (Lg - 1)),
            Lg)
ok(True, "[B] general-k rounding at 4e5 for every L=2..L1: (3/187505)4e5(u+lnL) >= (u+2)ln2+ln(2(L-1))")

family(Fraction(6, 235) * 4 * 10 ** 5, 2, 2 * (L1 - 1), ln_lo(2),
       "[B] soundness histogram at 4e5: (6/235)4e5(u+lnL) >= (u+2)ln2 + ln(2(L1-1))")
family(Fraction(4 * 10 ** 5, 44500), 1, 2 * 288, ln_lo(2),
       "[B] soundness tournament m<=288 at 4e5: (4e5/44500)(u+lnL) >= (u+1)ln2 + ln576")
family(Fraction(4 * 10 ** 5, 44500), 2, 2 * 72, ln_lo(2),
       "[B] soundness tournament m<=72 at 4e5: (4e5/44500)(u+lnL) >= (u+2)ln2 + ln144")

require(4 * 10 ** 5 >= 14000 and 4 * 10 ** 5 * U >= 14000 * (U + 2),
        "front at 4e5")
ok(True, "[B] front end at 4e5: 4e5(u+lnL) >= 14000(u+2+lnL) (lnL>=0; u=3; slope)")

# gate precision: k = 2 bit_length(L) + 40, 2e5 L 2^-k < 1
require(2 ** 41 > 2 * 10 ** 5, "gate analytic: 2^41 > 2e5")
for L in (2, 3, 4, 5, 7, 4999, 5000, 5001, 10 ** 6, 2 ** 40):
    k = 2 * L.bit_length() + 40
    require(2 ** k > 2 ** 40 * L * L, (L, "2^k > 2^40 L^2"))
    ok(2 * 10 ** 5 * L * Fraction(1, 2 ** k) < 1,
       f"[B] L={L}: gate precision 2e5 L 2^-k < 1, k={k}")

# budgets
ok(Fraction(3, 4) <= 1, "[B] Theorem 6.1 budget 3 * 2^-(u+2) = 3/4 <= 1")
ok(Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 4) == 1,
   "[B] Theorem 6.2 repaired budget 1/4 + 1/2 + 1/4 = 1 (tournament at 2^-(u+2))")
finding("Theorem 6.2 as displayed takes the tournament at 2^-(u+1): "
        f"1/4 + 1/2 + 1/2 = {Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 2)} > 1; "
        "the sharp 2^-(u+2) checked above closes the budget")
ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 2) == 1,
   "[B] Theorem 6.3 mode P budget 1/4 + 1/4 + 1/2 = 1")
ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 4) == Fraction(3, 4),
   "[B] Theorem 6.3 mode S budget 1/4 + 1/4 + 1/4 = 3/4 <= 1")

# ================================================================== [S]
# Lemma 2.1: identity, disjointness for L > 2B0, and the L=2000 overlap.
for L in (5000, 5001, 6000, 10000):
    bnd = sorted({1, 2, 3, 1999, 2000, 2001, 2002, L - 2002, L - 2001, L - 2000,
                  L - 1999, L - 3, L - 2, L - 1} & set(range(1, L)))
    huge_ok = True
    for g1 in bnd:
        for g2 in bnd:
            g3 = L - g1 - g2
            if g3 < 1:
                continue
            gaps = (g1, g2, g3)
            small = {g for g in gaps if g <= B0}
            huge = {L - g for g in gaps if L - g <= B0}
            require(peaks(gaps, L) == frozenset(small | huge), ("2.1 identity", L, gaps))
            require(not (small & huge), ("2.1 disjoint", L, gaps))
            if sum(1 for g in gaps if g >= L - B0) > 1:
                huge_ok = False
    require(huge_ok, ("2.1 at most one huge", L))
ok(True, "[S] Lemma 2.1: Pk identity, disjointness and at most one huge gap on boundary sweeps at L=5000,5001,6000,10000")
L2k = 2000
t2k = (1000, 500, 500)
small2 = {g for g in t2k if g <= B0}
huge2 = {L2k - g for g in t2k if L2k - g <= B0}
ok(peaks(t2k, L2k) == frozenset(small2 | huge2) and bool(small2 & huge2),
   "[S] Lemma 2.1 scope witness: at L=2000 gaps (1000,500,500) the two displayed sets overlap at 1000 (disjointness needs L > 2*B0)")

# Lemma 2.2/2.3/2.5/2.6 and the partition on large-L sweeps.
def check_large(t, L):
    Pk = peaks(t, L)
    m = middle_count(t, L)
    require(m < 2 or len(Pk) <= 1, (L, t, "Lemma 2.2"))
    if len(Pk) >= 2:
        E, A = enum_A(Pk, L)
        require(len(A) <= 2 * len(Pk) <= 12, (L, t, "A bound"))
        require(tuple(sorted(t)) in E, (L, t, "Lemma 2.3"))
        require(len(E) <= 144, (L, t, "E bound"))
    if primitive_gaps(t) and len(Pk) <= 1:
        require(m >= 1, (L, t, "Lemma 2.6 middle"))
        if m == 1:
            a, b, c = sorted(t)
            require(a == b and a <= B0 and 2 * a > B0 and c == L - 2 * a and L > 2 * a + B0,
                    (L, t, "Lemma 2.6 collapse"))
    if len(Pk) <= 1:
        require(sum(1 for g in t if g > 1000) >= 2, (L, t, "R subset (iii)"))
    cls = (L <= L1) + (L > L1 and len(Pk) >= 2) + (L > L1 and len(Pk) <= 1)
    require(cls == 1, (L, t, "partition"))


for L in (5000, 5001, 6000, 10000):
    bnd = sorted({1, 2, 3, 8, 9, 1999, 2000, 2001, 2002, L - 2002, L - 2001,
                  L - 2000, L - 1999, L - 9, L - 8, L - 3, L - 2, L - 1}
                 & set(range(1, L)))
    nchk = 0
    for g1 in bnd:
        for g2 in bnd:
            g3 = L - g1 - g2
            if g3 >= 1:
                check_large((g1, g2, g3), L)
                nchk += 1
    for g2 in (1, 2, 8, 2000, 2001, L - 2001, L - 2000):
        for g1 in range(1, L - g2):
            check_large((g1, g2, L - g1 - g2), L)
            nchk += 1
    ok(True, f"[S] L={L}: boundary+full-range sweeps ({nchk} triples): Lemmas 2.2/2.3/2.6, R subset (iii), partition")

# Exhaustive small L: Lemma 2.2's implication is vacuous there (empty middle
# interval), but the A x A exhaustiveness and the bounds are checkable.
maxA = 0
maxE = 0
for L in range(2, 121):
    groups = {}
    for p in range(1, L):
        for q in range(1, L - p):
            r = L - p - q
            groups.setdefault(peaks((p, q, r), L), []).append((p, q, r))
    for Pk, tris in groups.items():
        if len(Pk) >= 2:
            E, A = enum_A(Pk, L)
            maxA = max(maxA, len(A))
            maxE = max(maxE, len(E))
            require(len(A) <= 2 * len(Pk) <= 12, ("A", L, Pk))
            for t in tris:
                require(tuple(sorted(t)) in E, ("2.3", L, Pk, t))
ok(True, f"[S] L=2..120 exhaustive: |Pk|>=2 => A x A exhaustive, |A|<=12, |E|<=144 (max |A|={maxA}, max |E|={maxE})")

# Collapse instance of Lemma 2.6.
tc = (1813, 6374, 1813)
ok(peaks(tc, 10000) == frozenset({1813}) and middle_count(tc, 10000) == 1,
   "[S] collapse L=10000 (1813,6374,1813): Pk={1813}, one middle gap, 2x > B0")

# Peak-determined family.
Lf = 10000
for xf in (9, 1000, 1500):
    n = Lf - xf - 4001
    family_ok = all(peaks((xf, a, Lf - xf - a), Lf) == frozenset({xf})
                    for a in range(B0 + 1, Lf - xf - B0))
    ok(family_ok, f"[S] family x={xf}: all L-x-4001 = {n} members have Pk={{{xf}}}")

# ================================================================== [E]
for L in (5000, 5001, 10000):
    good = True
    for a in range(1, 1001):
        Pk = peaks((a, a, L - 2 * a), L)
        if Pk != frozenset({a, 2 * a}):
            good = False
            break
        E, _ = enum_A(Pk, L)
        if (a, a, L - 2 * a) not in E:
            good = False
            break
    require(good, L)
ok(True, "[E] equal bounded gaps a=b<=1000 at L=5000,5001,10000: Pk={a,2a} and (a,a,L-2a) enumerated")

for L in (5001, 6001, 10000):
    good = True
    for gx in range(1, 9):
        for a in range(1, L - gx):
            t = (gx, a, L - gx - a)
            if len(peaks(t, L)) <= 1:
                if middle_count(t, L) != 2:
                    good = False
                    break
        if not good:
            break
    require(good, L)
ok(True, "[E] L=5001,6001,10000 exhaustive: a gap <= 8 with |Pk| <= 1 forces two middle gaps")

for x in (1500, 1813, 2000):
    Lc = 2 * x + 2001
    require(peaks((x, x, Lc - 2 * x), Lc) == frozenset({x}), (x, Lc))
ok(True, "[E] collapse (x,x,L-2x), 1000<x<=2000: Pk={x} (R2 abstains on the peak event)")
ok(peaks((1000, 1000, 8000), 10000) == frozenset({1000, 2000}),
   "[E] collapse x=1000: Pk={1000,2000} (H_A)")

# ================================================================== [F]
def weights_row(S, y):
    """sum over rotations r of prod_j weight(S_{r+j}, y_j), weight = 57 or 1."""
    L = len(S)
    tot = 0
    for r in range(L):
        pr = 1
        for j in range(L):
            pr *= 57 if S[(r + j) % L] == y[j] else 1
        tot += pr
    return tot


def F_stat(g, y):
    C = cset(g)
    o = [0, C[1] - C[0], C[2] - C[0]]
    return sum(1 for x in range(len(y))
               if y[x] == "C" and y[(x + o[1]) % len(y)] == "C" and y[(x + o[2]) % len(y)] == "C")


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


for L, ntruth in ((5, 6), (6, 2)):
    reads = ["".join(t) for t in product("ACGT", repeat=L)]
    triples = sorted({tuple(sorted((p, q, L - p - q)))
                      for p in range(1, L) for q in range(1, L - p)})
    words = [word_from_gaps(t) for t in triples]
    truths = [S for S in words if primitive(S)][:ntruth]
    for S in truths:
        wrow = {y: weights_row(S, y) for y in reads}
        for g in words:
            total = sum(wrow[y] * F_stat(g, y) for y in reads)
            require(Fraction(total, L * 60 ** L) == mean_formula(g, S), (L, g, S))
            n3 = N3(g, S)
            require(n3 in (0, 1) and (n3 == 1) == any(g[r:] + g[:r] == S for r in range(L)),
                    (L, g, S, n3))
ok(True, "[F] brute force 4^L reads at L=5 (all truths) and L=6 (two truths): mean formula for every g and anchoring N_3 in {0,1} iff rotation")

maxP = 0
for L in (6, 8, 10):
    for t in {tuple(sorted((p, q, L - p - q))) for p in range(1, L) for q in range(1, L - p)}:
        S = word_from_gaps(t)
        if not primitive(S):
            continue
        CS = cset(S)
        for g in [word_from_gaps(tt) for tt in {tuple(sorted((p, q, L - p - q)))
                                               for p in range(1, L) for q in range(1, L - p)}]:
            C = cset(g)
            u, v = C[1] - C[0], C[2] - C[0]
            P = N_pair(CS, u, L) + N_pair(CS, v, L) + N_pair(CS, (v - u) % L, L)
            maxP = max(maxP, P)
            require(P <= 6, (L, S, g, P))
ok(True, f"[F] P(g) <= 6 census on primitive A-else three-C truths at L=6,8,10 (max {maxP})")

# ================================================================== [G]
# width-<9 rotation forcing, exhaustive
for L in range(2, 9):
    groups = {}
    for tup in product("ACGT", repeat=L):
        w = "".join(tup)
        groups.setdefault(spectrum(w, 9), set()).add(w)
    for key, ws in groups.items():
        w0 = next(iter(ws))
        require(ws == rotations(w0), (L, key))
ok(True, "[G] L=2..8 exhaustive: equal width-L spectra => same rotation class")

# L=9 exhaustive: count identity and support forcing
groups = {}
for tup in product("ACGT", repeat=9):
    w = "".join(tup)
    wins = ["".join(w[(x + j) % 9] for j in range(9)) for x in range(9)]
    cnt = {}
    for m in wins:
        cnt[m] = cnt.get(m, 0) + 1
    require(sum(c * m.count("C") for m, c in cnt.items()) == 9 * w.count("C"), w)
    groups.setdefault(tuple(sorted(wins)), []).append(w)
for key, ws in groups.items():
    has_non_ac = any(any(ch not in "AC" for ch in w) for w in ws)
    has_ac = any(all(ch in "AC" for ch in w) for w in ws)
    require(not (has_non_ac and has_ac), key)
ok(True, "[G] L=9 exhaustive (4^9 words): sum_m count(m) #C(m) = 9|C_S|; no spectrum class mixes an {A,C}-word with a word having G/T")

# support forcing instances at L=10
for t in {tuple(sorted((p, q, 10 - p - q))) for p in range(1, 10) for q in range(1, 10 - p)}:
    g = word_from_gaps(t)
    sg = spectrum(g, 9)
    for pos in range(10):
        for letter in "GT":
            w = ["A"] * 10
            for c in cset(g):
                w[c] = "C"
            w[pos] = letter
            require(spectrum("".join(w), 9) != sg, (t, pos, letter))
ok(True, "[G] L=10 instances: an A-else three-C g never shares its 9-mer spectrum with a word carrying G/T")

# ================================================================== [H]
maxES = 0
for L in range(4, 13):
    for t in {tuple(sorted((p, q, L - p - q))) for p in range(1, L) for q in range(1, L - p)}:
        if not primitive_gaps(t):
            continue
        M = M_multiset(t, L)
        E = enum_M(M, L)
        maxES = max(maxES, len(E))
        require(tuple(sorted(t)) in E, (L, t, M, E))
        require(len(set(M)) <= 6, (L, t, M))
ok(True, f"[H] L=4..12 primitive three-C: directed-distance multiset determines the gap multiset (max {maxES} <= 36), |supp(M)| <= 6")

# ================================================================== [X]
# F1
L = 10000
Sg = word_from_gaps((1500, 2500, 6000))
Wg = word_from_gaps((1500, 1500, 7000))
require(primitive(Sg) and primitive(Wg), "F1 primitive")
require(peaks((1500, 2500, 6000), L) == frozenset({1500}), "F1 Pk")
E1, A1 = enum_A(frozenset({1500}), L)
require(E1 == {(1500, 1500, 7000)}, f"F1 E={E1}")
require(spectrum(Sg, 9) == spectrum(Wg, 9), "F1 spectra equal")
require(Wg not in rotations(Sg), "F1 not rotation")
require(len(peaks((1500, 2500, 6000), L)) < 2, "F1 R2 gate rejects on the peak event")
ok(True, "[X/F1] old refutation: L=10000 S=(1500,2500,6000), Pk={1500}, singleton E={(1500,1500,7000)} not [S], same 9-mer spectrum; R2 gate now rejects (|Pk|=1)")

# F2
L2 = 6001
w2 = list(word_from_gaps((9, 10, 5982)))
w2[100] = "G"
W2 = "".join(w2)
require(primitive(W2), "F2 primitive")
require(peaks((9, 10, 5982), L2) == frozenset({9, 10, 19}), "F2 Pk")
require(spectrum(W2, 9) != spectrum(word_from_gaps((9, 10, 5982)), 9), "F2 spectra differ")
require(any(ch not in "AC" for ch in W2), "F2 non-A-else")
ok(True, "[X/F2] old refutation: L=6001 gaps (9,10,5982)+G would be in literal H_A (|Pk|=3) but cannot share an A-else spectrum; R1 excludes it")

# F3
L3 = 3000
w3 = ["A"] * L3
for c in (0, 1000, 2000):
    w3[c] = "C"
w3[1] = "G"
S3 = "".join(w3)
g3 = word_from_gaps((1000, 1000, 1000))
require(primitive(S3), "F3 primitive")
require(N_pair(cset(S3), 1000, L3) == 3, "F3 N_pair(1000)=3")
require(N3(g3, S3) == 3, "F3 N3=3")
require(g3 not in rotations(S3), "F3 not rotation")
M3 = M_multiset((1000, 1000, 1000), L3)
require(enum_M(M3, L3) == {(1000, 1000, 1000)}, "F3 singleton E_S")
ok(True, "[X/F3] old refutation: L=3000 equilateral C-set + G at 1: primitive, N_pair(1000)=3, N3=3 for a non-rotation, E_S singleton; R1 excludes it")

# unrestricted Lemma 2.6 instance
L6 = 6000
w6 = ["A"] * L6
for c in (0, 2000, 4000):
    w6[c] = "C"
w6[1] = "G"
S6 = "".join(w6)
require(primitive(S6), "L2.6 primitive")
require(peaks((2000, 2000, 2000), L6) == frozenset({2000}), "L2.6 Pk")
require(middle_count((2000, 2000, 2000), L6) == 0, "L2.6 no middle")
ok(True, "[X] unrestricted Lemma 2.6 refuted: L=6000 equilateral C-set + G: primitive, |Pk|=1, no middle gap; R1 excludes it")

# N and the partition
require(W2.count("C") == 3 and any(ch not in "AC" for ch in W2), "N membership")
ok(True, "[X] N (non-A-else three-C truths) is disjoint from H_S u H_A u R by definition")

# ================================================================== [R]
# exact integer forms used by the branch (no rounding decisions by float)
for L in (2, 3, 9, 5000):
    for n in (1, 2, 5, 13, 1000):
        for T in (0, 1, n * L // 3, n * L):
            lhs = (Fraction(T, n) - Fraction(L + 336, 3600)) / d0 ** 2
            rhs = Fraction(3600 * T - n * (L + 336), 3136 * n)
            require(lhs == rhs, ("rounding form", L, n, T))
            require((3600 * T >= n * (L + 1776)) ==
                    (Fraction(T, n) >= Fraction(L + 336, 3600) + Fraction(2, 5)),
                    ("peak form", L, n, T))
    for a in (0, 1, 7):
        for b in (0, 2, 9):
            for n in (1, 3, 1000):
                require((5 * (a - b) >= 2 * n) ==
                        (Fraction(a, n) - Fraction(b, n) >= Fraction(2, 5)),
                        ("tournament form", a, b, n))
ok(True, "[R] exact integer forms: Nhat rounding = (3600 T - n(L+336))/(3136 n), peak threshold = bg + 2/5, tournament = 2/5")

# ================================================================== [Z]
# k != 3: the count identity forces |C_S| = 3 whenever D(g) = D(S) with g a
# three-C A-else word.  Checked exhaustively at L=9 in [G] (identity for every
# word); here check that the spectra of A-else three-C g and of words with
# k != 3 differ at L=9 by the identity's value.
for t in {tuple(sorted((p, q, 9 - p - q))) for p in range(1, 9) for q in range(1, 9 - p)}:
    g = word_from_gaps(t)
    require(9 * g.count("C") == 27, "three-C count")
for k in (0, 1, 2, 4, 5):
    w = ["A"] * 9
    for c in range(k):
        w[c] = "C"
    require(9 * ("".join(w)).count("C") != 27, k)
ok(True, "[Z] k != 3: the 9-mer count identity gives 9|C_S| = 27 = 9|C_g| only for k=3 (Theorem 6.3 mode P case split)")

# Theorem 6.2 budget as a function of the displayed exponent
ok(Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 2) > 1,
   "[Z] Theorem 6.2 with the displayed tournament 2^-(u+1) sums to 5/4 > 1 (repair needed)")
ok(Fraction(1, 4) + Fraction(1, 2) + Fraction(1, 4) == 1,
   "[Z] Theorem 6.2 with the sharp tournament 2^-(u+2) sums to 1")

print()
for msg in FINDINGS:
    print(f"finding: {msg}")
print(f"OK: all x10-cand3rest re-audit checks passed ({CHECKS} checks, {len(FINDINGS)} findings)")
