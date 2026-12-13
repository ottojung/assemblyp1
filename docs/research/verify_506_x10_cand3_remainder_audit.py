#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-cand3-remainder-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness. Every
check below recomputes the audited constants from the channel values
x0=19/20, y0=1/60, d0=14/15 (composition3 section 1.1: K(a,a)=19/20,
K(a,b)=1/60 for a!=b), rather than copying the audited verifier.

Blocks:
[A] collapse threshold constants, union budget 21/32, C0_ext and
    N_ext scale arithmetic (incl. the slope checks missing at the
    audited verifier's soundness lines, and the worst-case form of
    the N_ext<=8*10^5 L(u+ln L) inequality);
[B] Lemma 2.1 split of R by direct enumeration of gap triples;
[R] letter-permutation equivariance (exhaustive, integer numerators),
    permutability classification, the f-channel values, and the
    equilateral counterexample;
[D] the degenerate-lag defect in Section 7.3 of the audited note:
    corrected pair-sum bound (15, not 12), the exact correction
    D_a = 59L/216000 + 24017/27000, the literal block-mean intervals,
    and the constants of the repair (ANOVA variance lemma bounds,
    Minkowski fourth-moment constants, Chebyshev threshold);
[V] bounded-anchor voting (Theorem E) threshold constants, including
    the integer-ceiling factor for n0;
[S] the partition / remaining-open-set predicate algebra.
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
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0

# ---------------------------------------------------------------- [A]
ok(d0 == Fraction(14, 15), "[A] d0 = x0-y0 = 14/15")
ok(y0**3 == Fraction(1, 216000), "[A] y0^3 = 1/216000 (threshold divisor)")
const_thr = 9 * y0**2 * d0 + 6 * y0 * d0**2 + Fraction(3, 10)
ok(const_thr == Fraction(701, 1800) and 216000 * const_thr == 84120,
   "[A] T(L) constant 9y0^2d0+6y0d0^2+3/10 = 701/1800; 216000*T = L+84120")
ok(d0**3 - 6 * y0 * d0**2 - Fraction(3, 10) == Fraction(23, 54)
   and Fraction(23, 54) > Fraction(3, 10),
   "[A] collapse margin d0^3-6y0d0^2-3/10 = 23/54 > 3/10")
ok(Fraction(3, 8) + Fraction(9, 32) == Fraction(21, 32) <= 1,
   "[A] union budget 3*2^-(u+3) + 3*3*2^-(u+5) = (21/32)2^-u <= 2^-u")
ok(4 * 10**13 * 3 * 10**12 == 12 * 10**25 == int(Fraction(12, 10) * 10**26),
   "[A] C0_ext = 4*10^13 * 3*10^12 = 1.2*10^26")
ok(8 * 10**5 * 10**8 == 8 * 10**13,
   "[A] completeness constant 8*10^5 / 10^-8 = 8*10^13")
# N_ext <= 8*10^5 L(u+ln L): suffices 8*10^5 L + 2 <= 6*10^5 L(u+ln L).
# LHS <= 800001 L (L>=2); RHS >= 6*10^5 L (3 + 69/100) using ln2>69/100.
ok(800001 <= 6 * 10**5 * Fraction(369, 100),
   "[A] N_ext scale worst case: 800001 <= 6*10^5*(3+ln2 bracket)")
# Soundness-scale slope checks (audited verifier [B] checked u=3 values only):
# peak needs (6/235)*1.2e18*(u+lnL) >= (u+5)ln2 + ln4000 for all u>=3;
# slope (6/235)*1.2e18 >= ln2 (use ln2<7/10) and value at u=3, u+lnL>=3.
ok(Fraction(6, 235) * 12 * 10**17 >= Fraction(7, 10)
   and Fraction(6, 235) * 12 * 10**17 * 3 >= 8 * Fraction(7, 10) + 9,
   "[A] peak-exponent slope+value at soundness scale 1.2e18 (all u>=3)")
ok(Fraction(12 * 10**17, 44500) >= Fraction(7, 10)
   and Fraction(12 * 10**17, 44500) * 3 >= 9 * Fraction(7, 10),
   "[A] F-test-exponent slope+value at soundness scale 1.2e18 (all u>=3)")
ok(Fraction(369, 100) >= Fraction(5, 2),
   "[A] (u+5+lnL) <= 3(u+lnL) since u+lnL >= 3.69 > 5/2 (FE at soundness scale)")
ok(12 * 10**17 >= 3 * 14000,
   "[A] FE coefficient 1.2e18 >= 3*14000 at soundness scale")
# Completeness-scale exponent inequalities, value at u=3 plus slope:
ok(Fraction(6, 235) * 2 * 10**5 * 6 >= 8 * Fraction(7, 10) + 9
   and Fraction(6, 235) * 2 * 10**5 >= Fraction(7, 10),
   "[A] peak union <= 2^-(u+5) at N_A(L,u+3) scale (value u=3 + slope)")
ok(Fraction(2 * 10**5, 44500) * 6 >= 9 * Fraction(7, 10)
   and Fraction(2 * 10**5, 44500) >= Fraction(7, 10),
   "[A] F-test <= 2^-(u+5) at N_A(L,u+3) scale (value u=3 + slope)")
ok(2 * 10**5 * 6 - 14000 * 8 > 0 and 2 * 10**5 - 14000 > 0,
   "[A] FE at u+5 within N_A(L,u+3): 2e5(u+3+lnL) >= 14000(u+5+lnL)")
# Bernstein coefficient of Lemma 2.3 recomputed:
ok(Fraction(9, 100) / (2 * (500 + Fraction(1, 10))) >= Fraction(1, 44500),
   "[A] Lemma 2.3 Bernstein: (9/100)/(2(500+1/10)) >= 1/44500")

# ---------------------------------------------------------------- [B]
def pk_of(gaps, L):
    s = set()
    for g in gaps:
        for v in (g, L - g):
            if 1 <= v <= B0:
                s.add(v)
    return frozenset(s)


def middle_count(gaps, L):
    return sum(1 for g in gaps if B0 < g < L - B0)


# Lemma 2.1: every R1 triple (x small, a and L-x-a middle) has Pk={x};
# every collapse triple has Pk={x} and m=1; R0 triples (all middle) Pk empty.
bad = 0
for L in (5001, 6001, 10000):
    for x in (1, 9, 8, 1000, 1501, 2000):
        for a in range(B0 + 1, L - x - B0):
            gaps = (x, a, L - x - a)
            if pk_of(gaps, L) != frozenset({x}) or middle_count(gaps, L) != 2:
                bad += 1
ok(bad == 0, "[B] R1 sweep (L=5001,6001,10000): Pk={x}, middle count m=2")
bad = 0
for L in (5001, 6001, 9000, 10000):
    for x in range(1001, 2001):
        if L <= 2 * x + B0:
            continue
        gaps = (x, x, L - 2 * x)
        if pk_of(gaps, L) != frozenset({x}) or middle_count(gaps, L) != 1:
            bad += 1
ok(bad == 0, "[B] collapse sweep: Pk={x} and m=1 for all 1000<x<=2000, L>2x+B0")
bad = 0
for L in (6001, 10000):
    for a in range(B0 + 1, L - 2 * B0 - 1):
        for b in range(B0 + 1, L - a - B0):
            gaps = (a, b, L - a - b)
            if L - a - b <= B0 or L - a - b >= L - B0:
                continue
            if pk_of(gaps, L) != frozenset() or middle_count(gaps, L) != 3:
                bad += 1
ok(bad == 0, "[B] R0 sweep sample: all-middle triples have Pk empty, m=3")
# m=2 with huge remaining gap is impossible (arithmetic of the proof):
ok(2 * (B0 + 1) > B0 and B0 < 2 * B0,
   "[B] m=2 huge-gap exclusion arithmetic: two middle gaps (>B0 each) sum > 2*B0 > B0 >= small gap x")

# ---------------------------------------------------------------- [R]
perms = [dict(zip(ALPH, p)) for p in permutations(ALPH)]


def read_num(S, y):
    L = len(S)
    tot = 0
    for r in range(L):
        prod = 1
        for j in range(L):
            prod *= 57 if S[(r + j) % L] == y[j] else 1
        tot += prod
    return tot


words3 = [''.join(t) for t in product(ALPH, repeat=3)]
bad = 0
for S in words3:
    for pi in perms:
        pS = ''.join(pi[ch] for ch in S)
        for y in words3:
            py = ''.join(pi[ch] for ch in y)
            if read_num(pS, py) != read_num(S, y):
                bad += 1
ok(bad == 0, "[R] exhaustive L=3: q_{pi S}(pi y)=q_S(y) for all S,y,24 perms (integer numerators)")
ok(Fraction(59, 60) != Fraction(19, 20) and Fraction(59, 60) == 1 - Fraction(1, 60),
   "[R] f-channel: P(A|non-C)=59/60 != 19/20 (many-to-one map does not intertwine)")

# channels: K(a,a)=19/20=57/60, K(a,b)=1/60=1/60 -- uniform over other three letters
ok(Fraction(57, 60) == Fraction(19, 20) and 3 * Fraction(1, 60) == Fraction(1, 20),
   "[R] merged channel: P(match)=19/20, each mismatch letter 1/60 (uniform over other three)")


def permutable(w):
    for pi in perms:
        img = ''.join(pi[ch] for ch in w)
        if set(img) <= {'A', 'C'} and img.count('C') == 3:
            return True
    return False


bad = 0
for tup in product(ALPH, repeat=5):
    w = ''.join(tup)
    if w.count('C') != 3:
        continue
    expected = len(set(w)) <= 2 and 'C' in set(w)
    if permutable(w) != expected:
        bad += 1
ok(bad == 0, "[R] exhaustive L=5: permutable to A-else iff letters in a 2-set containing C")

# equilateral counterexample at L=6000 (recomputed): P(g)=9, N3(g)=3
L = 6000
cs = [0, 2000, 4000]
S = ['A'] * L
for c in cs:
    S[c] = 'C'
S[1] = 'G'
S = ''.join(S)


def primitive_word(w):
    n = len(w)
    return not any(all(w[(i + r) % n] == w[i] for i in range(n)) for r in range(1, n))


def n_pair(cset, n, d):
    s = set(cset)
    return sum(1 for c in cset if (c + d) % n in s)


ok(primitive_word(S) and S.count('C') == 3 and 'G' in S,
   "[R] equilateral C-set + one G at L=6000 is primitive with three C's")
ok(2 * n_pair(cs, L, 2000) + n_pair(cs, L, 4000) == 9,
   "[R] equilateral candidate P(g)=9 > 6 (Corollary 4.2 fails off A-else)")
n3_eq = sum(1 for a in range(L) if {a % L, (a + 2000) % L, (a + 4000) % L} <= set(cs))
ok(n3_eq == 3, "[R] equilateral candidate N3(g)=3 although g is not a rotation of S")
ok(pk_of((2000, 2000, 2000), L) == frozenset({2000}),
   "[R] equilateral gaps (2000,2000,2000) have Pk={2000}")

# ---------------------------------------------------------------- [D]
# Section 7.3 defect: lag a=L-9 in J2 has colliding offsets {0,9,0}.
# (i) Corrected pair-sum bound: sum_{a in J2} N_pair(9+a) <= 9 (not 6),
#     because a=L-9 gives N_pair(0)=3. Hence 12 -> 15 in the signal bound.
ok(15 * y0 * d0**2 == Fraction(49, 225) and d0**3 - 15 * y0 * d0**2 == Fraction(2009, 3375),
   "[D] corrected block lower signal d0^3-15y0d0^2 = 2009/3375 (audited note claims 2156/3375 via 12)")
ok(d0**3 + 12 * y0 * d0**2 == Fraction(3332, 3375),
   "[D] block upper signal d0^3+12y0d0^2 = 3332/3375 (upper bound survives)")
# (ii) Literal mean of the degenerate lag: F_{L-9}(y) = P_9(y) (pair count),
#      E = L y0^2 + 6 y0 d0 + d0^2 * N_pair(9), N_pair(9)=1 for both truths.
#      Formula value wrongly used: L y0^3 + 9 y0^2 d0 + 5 y0 d0^2.
b0 = 6 * y0 * d0 + d0**2 - 9 * y0**2 * d0 - 5 * y0 * d0**2
ok(y0**2 - y0**3 == Fraction(59, 216000) and b0 == Fraction(24017, 27000) and b0 > 0,
   "[D] degenerate correction D_a = 59L/216000 + 24017/27000 (exact)")
# Literal Delta_1 under S <= 3332/3375 - D_a <= -(57L/216000) for L >= 202692:
ok(59 * 202692 == 57 * 202692 + 2 * 202692 and Fraction(3332, 3375) + b0 <= Fraction(2 * 202692, 216000),
   "[D] |Delta_lit| >= 57L/216000 for L>=202692 (3332/3375+b0 <= 2L/216000 there)")
# (iii) Repair variance lemma constants: v = p(1-p) <= 19/400;
#       degree1 |c_i|<=13 (contrib <= 169*L*19/400), degree2 |c_S|<=6 over
#       <=6Ls pairs (contrib <= 216 Ls (19/400)^2), degree3 |c|<=2 over
#       <=2Ls triples (contrib <= 8 Ls (19/400)^3). Total <= 10 Ls.
vmax = Fraction(19, 400)
deg1 = 169 * vmax
deg2 = 216 * vmax**2
deg3 = 8 * vmax**3
ok(deg1 + deg2 + deg3 <= 9,
   "[D] ANOVA upper bound Var(D_r|r) <= (169*19/400 + 216*(19/400)^2 + 8*(19/400)^3) Ls <= 9 Ls <= 10 Ls")
ok(Fraction(59, 3600) >= Fraction(1, 64),
   "[D] min p(1-p) = 59/3600 >= 1/64 (ANOVA lower bound constant 262144=64^3)")
ok(64**3 == 262144 and 18 * 36 * 54 * 2 == 69984,
   "[D] variance lower bound Ls/262144 and connected-tuple count 69984 Ls^4")
# (iv) Fourth-moment repair constants: Minkowski shift bound
#      (139968 Ls^4)^{1/4} <= 20 L^{1/4} s; shift <= (16 s^4)^{1/4}=2s.
ok(20**4 >= 139968 and 22**4 == 234256,
   "[D] Minkowski: E[(D-Delta)^4] <= (20 L^{1/4}s + 2s)^4 <= 234256 Ls^4")
ok(1531**2 >= 10 * 234256,
   "[D] rho <= sqrt(Var * fourth) <= 1531 Ls^3 with Var(D_r)<=10Ls (BE route constant)")
ok((32 * 1531 * 2**27) ** 2 <= 3 * 10**26,
   "[D] BE error <=1/32 at L>=10^26 survives repaired rho (3L <= n0)")
# (v) Literal Chebyshev repair: Pr[Dbar>0] <= (10Ls/(3L)) / (57L/216000)^2
#     <= (5/3)(216000/57)^2 / L <= 1/32 for L>=10^26 (s<=(L)/2 used).
cheb = Fraction(5, 3) * Fraction(216000, 57) ** 2 / 10**26
ok(cheb <= Fraction(1, 32),
   "[D] literal repair: error on S >= 31/32 > 13/32 for L>=10^26 (Chebyshev, Var<=10Ls)")
ok(Fraction(31, 32) > Fraction(13, 32) > Fraction(1, 4),
   "[D] repaired one-sided error 31/32 refutes (P-complete) at u=3 (needs >=7/8 success)")
# E[F_a] <= L/108000 threshold used in m2 and fourth-moment pair bounds:
const_ef = 9 * y0**2 * d0 + 6 * y0 * d0**2 + d0**3
ok(const_ef == Fraction(24367, 27000) and const_ef * 216000 == 194936,
   "[D] E[F_a] <= L/216000 + 24367/27000 <= L/108000 for L>=194936")

# ---------------------------------------------------------------- [V]
# Theorem E constants recomputed.
ok(d0**3 - 6 * y0 * d0**2 == Fraction(98, 135)
   and d0**3 + 6 * y0 * d0**2 == Fraction(3038, 3375),
   "[V] voting signal interval [98/135, 3038/3375]")
ok(Fraction(98, 135) - Fraction(3, 10) == Fraction(115, 270) > 0,
   "[V] on G1 the conditional mean mu(Y) is positive (115/270 lower bound, per-read scale)")
ok(658**2 >= 432000 and 5 * 658 <= 4 * 823,
   "[V] sqrt(432000)<=658 and voting ratio constant <=823")
ok((6584**2 * 4) ** 2 <= (2 * 10**8) ** 2,
   "[V] ceil(n0) factor 4/3 absorbed: (6584^2*4)^2 <= (2*10^8)^2, so 4*10^16(Cs c1)^2 term covers it")
ok(3 * (2 * 10**8) ** 2 >= 16 * 8000 * 108000**2,
   "[V] Chebyshev (F+F') threshold at L>=2*10^8")
ok(432000 * 4096 == 1769472000,
   "[V] sigma>=64 threshold 432000*4096 = 1769472000")
ok(Fraction(13, 16) * Fraction(13, 32) == Fraction(169, 512)
   and Fraction(343, 512) < Fraction(7, 8),
   "[V] voting error >=169/512, success <=343/512 < 7/8")
ok(12288**4 <= 3 * 10**16,
   "[V] block ratio threshold 12288^4 <= 3*10^16 (formula-world ratio bound)")

# ---------------------------------------------------------------- [S]
# Predicate algebra of the partition on C-gap data (letter content abstracted):
# classes by (A-else?, L<=L1?, |Pk|>=2?, collapse?) must be disjoint and cover.
def classes(is_ac, L, pk_size, collapse):
    out = []
    if is_ac and L <= L1:
        out.append('H_S')
    if is_ac and L > L1 and pk_size >= 2:
        out.append('H_A')
    if is_ac and L > L1 and pk_size <= 1:
        out.append('R_collapse' if collapse else 'R_rem')
    if not is_ac:
        good = (L <= L1) or (pk_size >= 2) or collapse
        out.append('N_bin^good' if good else 'N_rem')
    return out


bad = 0
for is_ac in (True, False):
    for L in (2, 5000, 5001, 10000):
        for pk_size in (0, 1, 2, 3):
            for collapse in (True, False):
                if is_ac and collapse and pk_size != 1:
                    continue  # collapse C-gaps force |Pk|=1 (checked in [B])
                got = classes(is_ac, L, pk_size, collapse)
                if len(got) != 1:
                    bad += 1
ok(bad == 0, "[S] partition predicates: exactly one class per (content,L,Pk,collapse) cell")
ok(primitive_word('CCC') is False,
   "[S] CCC (the only all-C word with three Cs at L=3) is non-primitive, hence outside C_506 (disjointness edge case)")

print(f"OK: all x10-cand3-remainder audit checks passed ({CHECKS} checks)")
