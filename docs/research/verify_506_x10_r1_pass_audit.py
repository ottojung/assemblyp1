#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-r1-pass-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every
check is either an exact rational identity/inequality or an exhaustive
finite computation over the listed instances; labelled finite evidence
for the listed instances only.  The all-parameter statements are
argued in x10-r1-pass-audit-506.md.

Uses no code from verify_506_x10_r1_pass.py: the variance checks here
sum the *full* six-fold expansion of E_0[B_S^2] with the true moment
function (no orthogonality assumed), so they test the orthogonal
formula rather than restate it.
"""
from fractions import Fraction
from itertools import product
from math import comb

N = 0

def ok(cond, label):
    global N
    N += 1
    assert cond, f"FAIL: {label}"
    print(f"[ok] {label}")

# ---------------------------------------------------------------- channel
# P0 = K_A, R = K_C/K_A, Z = R-1:  A: 1/57-1 (19/20), C: 56 (1/60),
# G,T: 0 (1/60 each).
Z = {'A': Fraction(1, 57) - 1, 'C': Fraction(56), 'G': Fraction(0), 'T': Fraction(0)}
PR = {'A': Fraction(19, 20), 'C': Fraction(1, 60), 'G': Fraction(1, 60), 'T': Fraction(1, 60)}
EZ = {k: sum(PR[c] * Z[c] ** k for c in Z) for k in range(0, 10)}
V = EZ[2]

def moment(indices, L):
    """E_0[prod Z_i] from independence and E Z^odd = 0."""
    mult = {}
    for i in indices:
        i %= L
        mult[i] = mult.get(i, 0) + 1
    p = Fraction(1)
    for c in mult.values():
        if c % 2:
            return Fraction(0)
        p *= EZ[c]
    return p

def full_var(L, x, a):
    """Exact Var_0(B_S) = E_0[B_S^2]-1 by expanding the definition
    B_S = (1/L) sum_r prod_{c in C}(1+Z_{c-r}), keeping all cross terms."""
    C = [0, x % L, (x + a) % L]
    tot = Fraction(0)
    for r in range(L):
        base = [c - r for c in C] + C
        s = Fraction(0)
        for mask in range(1 << 6):
            s += moment([base[i] for i in range(6) if (mask >> i) & 1], L)
        tot += s
    return tot / L - 1          # (1/L^2) * L * sum_r ...

def counts(L, x, a):
    """m, r, k exactly as defined in x10-r1-pass-506.md Section 2.2."""
    D = [x % L, a % L, (x + a) % L]
    m = sum(1 for d in D if (2 * d) % L == 0)
    r = sum(1 for i in range(3) for j in range(i + 1, 3) if (D[i] + D[j]) % L == 0)
    T = {0, x % L, (x + a) % L}
    k = sum(1 for t in T if {(t + x) % L, (t + x + a) % L} == T - {t})
    return m, r, k

def closed_var(L, x, a):
    m, r, k = counts(L, x, a)
    return (9 * V + (3 + 2 * r + m) * V ** 2 + k * V ** 3) / L

def main():
    # [A] channel moments
    ok(EZ[1] == 0, "[A] E_0 Z = 0")
    ok(V == Fraction(45472, 855), "[A] v = E_0 Z^2 = 45472/855")

    # [K1] exact variance: full expansion (no orthogonality assumed) equals
    # the closed form at small L for x != a, including m = 1 and r = 1 cases.
    checked = 0
    for L in range(4, 11):
        for x in range(1, L):
            for a in range(1, L):
                if x == a or len({0, x % L, (x + a) % L}) < 3:
                    continue
                assert full_var(L, x, a) == closed_var(L, x, a), (L, x, a)
                checked += 1
    ok(checked == 200, f"[K1] full expansion = closed form on all {checked} (L,x,a), L<=10, x!=a")

    # [K2] the stated lemma has no x != a hypothesis, and it is needed:
    # at L = 5, x = a = 2 the C-set is {0,2,4} but D = {2,2,4} is a multiset.
    ok(full_var(5, 2, 2) != closed_var(5, 2, 2),
       "[K2] x = a instance (L=5,x=a=2) violates the stated formula: hypothesis x != a needed")
    ok(full_var(5, 2, 2) == (9 * V + 5 * V ** 2 + V ** 3) / 5,
       "[K2] its exact value is (9v+5v^2+v^3)/L")

    # [K3] R1-scale exact instances: r = 1 (x+2a = L) and m = 1 (2(x+a) = L).
    ok(full_var(40009, 9, 20000) == closed_var(40009, 9, 20000),
       "[K3] L=40009 x=9 a=20000: full = closed, m,r,k = %s" % (counts(40009, 9, 20000),))
    ok(counts(40009, 9, 20000) == (0, 1, 1), "[K3] that instance has r = 1, m = 0, k = 1")
    ok(full_var(40000, 1000, 19000) == closed_var(40000, 1000, 19000),
       "[K3] L=40000 x=1000 a=19000: full = closed, m,r,k = %s" % (counts(40000, 1000, 19000),))
    ok(counts(40000, 1000, 19000) == (1, 0, 1), "[K3] that instance has m = 1, r = 0, k = 1")

    # [K4] orthogonality of the three degrees (T1 linear, T2 pair, T3 triple)
    def cross(L, x, a):
        C = [x % L, a % L, (x + a) % L]
        e12 = sum(moment([t, s, s + d], L)
                  for t in range(L) for s in range(L) for d in C)
        e13 = sum(moment([t, s, s + x, s + x + a], L)
                  for t in range(L) for s in range(L))
        e23 = sum(moment([t, t + d, s, s + x, s + x + a], L)
                  for t in range(L) for s in range(L) for d in C)
        return e12, e13, e23
    for L, x, a in ((6, 1, 2), (7, 2, 3), (8, 3, 2), (9, 1, 4)):
        ok(cross(L, x, a) == (0, 0, 0), f"[K4] E[T1T2]=E[T1T3]=E[T2T3]=0 at L={L},x={x},a={a}")

    # [K5] uniform bound K = 9v+5v^2+v^3 < 2^18 and 8K < 2^21.
    K = 9 * V + 5 * V ** 2 + V ** 3
    ok(K == Fraction(103161180914848, 625026375), "[K5] K = 103161180914848/625026375")
    ok(K < 2 ** 18, "[K5] K < 2^18 = 262144")
    ok(8 * K < 2 ** 21, "[K5] 8K < 2^21 (strict improvement over the audited 2^21/L)")

    # [K6] Fano arithmetic of Theorem LOC' at n1 = 2^-20 L ln L, lnL >= 3,
    # ln2 <= 7/10.
    ratio = (K / 2 ** 20 * 3 + Fraction(7, 10)) / Fraction(3, 2)
    ok(ratio < Fraction(7, 8), f"[K6] Fano ratio {ratio} < 7/8")

    # [K7] representative count R >= (L-4010)/b >= sqrt(L) at L = 40000 b^2.
    for b in range(1, 9):
        L = 40000 * b * b
        ok(L - 4010 > 0 and (L - 4010) ** 2 >= b * b * L,
           f"[K7] (L-4010)^2 >= b^2 L at L=40000b^2, b={b}")

    # [L1] the [C2] coincidence at L=40009, x=9, a=20000 is x+2a = L,
    # not 2x+a = L as the note's Section 3 prose says.
    ok(9 + 2 * 20000 == 40009, "[L1] x+2a = L at (40009,9,20000)")
    ok(2 * 9 + 20000 != 40009, "[L1] 2x+a != L at (40009,9,20000): note's prose mislabels it")

    # [T1] Lemma THIN: triangular system has the unique solution f(k)=k/p.
    for p in (Fraction(1, 3), Fraction(1, 10), Fraction(9, 10)):
        f = {}
        for s in range(0, 7):
            acc = sum(f[k] * comb(s, k) * p ** k * (1 - p) ** (s - k) for k in range(s))
            f[s] = (s - acc) / p ** s
        ok(all(f[k] == Fraction(k, p) for k in range(7)),
           f"[T1] unbiased f(k)=k/p unique for p={p}, s<=6")
    for p in (Fraction(1, 3), Fraction(1, 10)):
        for s in range(0, 8):
            assert s * p * (1 - p) / p ** 2 == (1 - p) * s / p
    ok(True, "[T1] Var(N/p) = (1-p)s/p exactly for p in {1/3,1/10}, s < 8")

    # [T2] Tbar = E|Q||C| = L^2 y0^3 + 2L(y0^2-y0^3), by exhaustive reads at L=2,3.
    y0 = Fraction(1, 60)
    for L in (2, 3):
        tot = Fraction(0)
        for y in product('ACGT', repeat=L):
            w = Fraction(1)
            for ch in y:
                w *= PR[ch]
            Q = sum(1 for q in range(L) if y[q] == 'C' and y[(q + 1) % L] == 'C')
            C = sum(1 for c in y if c == 'C')
            tot += w * Q * C
        ok(tot == L * L * y0 ** 3 + 2 * L * (y0 ** 2 - y0 ** 3),
           f"[T2] E|Q||C| formula exact by enumeration at L={L}")

    # [P1] E|T| >= L^2/216000.
    for Lp in (2, 40000, 2 ** 58):
        ET = Fraction(Lp * (Lp - 2), 216000) + Fraction(2 * Lp, 3600)
        ok(ET >= Fraction(Lp * Lp, 216000), f"[P1] E|T| >= L^2/216000 at L={Lp}")

    # [P2] work-variance constants and the 2^58 arithmetic at C=C_W=b=1.
    ok(552960 * 216000 == 119439360000, "[P2] 552960*216000 = 119439360000")
    ok(15000 * 119439360000 == 1791590400000000, "[P2] 15000*1.1943936e11 = 1.7915904e15")
    ok(2 ** 58 >= 17915904 * 10 ** 8 * (3 + Fraction(58 * 69, 100)),
       "[P2] 2^58 >= 1.792e15 (3 + 58 ln 2), ln 2 >= 69/100")
    ok(2 ** 58 <= 2 ** 64, "[P2] 2^58 <= 2^64")

    # [P3] the Gaussian tail comparison used in the proof of Theorem PSK is
    # false: for Bin(1,1/100) at 5 standard deviations the exact tail is
    # 1/100, while Phi(-5) < 1/100 (certified via Phi(-x) <= phi(x)/x and
    # e > 68/25, sqrt(2 pi) > 2).
    p = Fraction(1, 100)
    sd2 = p * (1 - p)
    ok(25 * sd2 < (1 - p) ** 2, "[P3] p + 5 sqrt(p(1-p)) < 1 exactly (squared: 25p(1-p) < (1-p)^2)")
    ok(1 - (1 - p) == p, "[P3] for Bin(1,1/100) the exact 5-sigma tail is Pr[Z >= 1] = 1/100")
    ok(68 ** 12 > 10 * 25 ** 12, "[P3] (25/68)^12/10 < 1/100, so Phi(-5) < 1/100")

    # [P4] the note's "in particular for every L >= 2^58 C C_W/b" is not
    # implied by the displayed threshold for all C C_W/b: with K = 2^200,
    # L0 = 2^58 K, ln2 >= 69/100 gives 3 + ln L0 >= 3 + 258*(69/100) and
    # L0 <= 1.792e15 (3+ln L0) holds, so L0 is not excluded.
    ok(2 ** 58 * 100 <= 17915904 * 10 ** 8 * 18102,
       "[P4] at K=2^200, L0=2^58 K is not excluded: L0 <= 1.792e15(3+ln L0)")

    # [Q1] the Section 4.1 token definition: Q = {q: y_q = y_{q+x} = C}
    # does not reproduce the anchored triple, Q = {q: y_{q-x} = y_q = C} does.
    def anchored(y, x, a):
        L = len(y)
        return sum(1 for t in range(L) if y[t] == y[(t + x) % L] == y[(t + x + a) % L] == 'C')
    def token_count(y, x, a, sign):
        L = len(y)
        Q = [q for q in range(L) if y[q] == 'C' and y[(q + sign * x) % L] == 'C']
        C = [c for c in range(L) if y[c] == 'C']
        return sum(1 for q in Q for c in C if (c - q) % L == a)
    bad_plus = bad_minus = 0
    for y in ('AACCAC', 'CCAAAC', 'CACACA', 'ACACCA', 'AAACCC'):
        Lw = len(y)
        for x in (1, 2):
            for a in (1, 2, 3):
                if a % Lw == 0 or (a + x) % Lw == 0:
                    continue
                bad_plus += (token_count(y, x, a, +1) != anchored(y, x, a))
                bad_minus += (token_count(y, x, a, -1) != anchored(y, x, a))
    ok(bad_plus > 0, f"[Q1] Q with y_q=y_{{q+x}}=C disagrees with the anchored triple ({bad_plus} instances)")
    ok(bad_minus == 0, f"[Q1] Q with y_{{q-x}}=y_q=C agrees with the anchored triple ({bad_minus} mismatches)")

    print(f"\nOK: all x10-r1-pass audit checks passed ({N} checks)")

if __name__ == "__main__":
    main()
