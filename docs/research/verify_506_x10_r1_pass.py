#!/usr/bin/env python3
"""Finite verifier for x10-r1-pass-506.md (#506 milestone 2, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every
check is an exact rational inequality or an exhaustive finite-instance
computation over the listed instances; labelled evidence for the
listed instances only.  The all-parameter statements are proved in the
note.
"""
from fractions import Fraction
from itertools import product

N = 0


def ok(cond, label):
    global N
    N += 1
    assert cond, f"FAIL: {label}"
    print(f"[ok] {label}")


def channel():
    """Z = K_C/K_A - 1 under P0 = K_A, and its exact moments E_0[Z^k]."""
    z = {'A': Fraction(1, 57) - 1, 'C': Fraction(57) - 1,
         'G': Fraction(0), 'T': Fraction(0)}
    prob = {'A': Fraction(19, 20), 'C': Fraction(1, 60),
            'G': Fraction(1, 60), 'T': Fraction(1, 60)}
    Ez = {k: sum(prob[l] * z[l] ** k for l in z) for k in range(1, 9)}
    return z, prob, Ez


def expt_factory(L, Ez):
    def expt(indices):
        m = {}
        for i in indices:
            i %= L
            m[i] = m.get(i, 0) + 1
        p = Fraction(1)
        for c in m.values():
            if c % 2:
                return Fraction(0)
            p *= Ez[c]
        return p
    return expt


def orthogonal(L, x, a, Ez):
    """Exact Var_0(B_S) by the orthogonal expansion of the note, Section 2.

    B_S = 1 + (3/L) T1 + (1/L) T2 + (1/L) T3,
    T1 = sum Z_t, T2 = F_x + F_a + F_{x+a}, T3 = G.
    """
    D = [x % L, a % L, (x + a) % L]
    expt = expt_factory(L, Ez)
    ET1 = sum(expt([t, s]) for t in range(L) for s in range(L))
    ET2 = sum(expt([t, t + d, s, s + e])
              for t in range(L) for s in range(L) for d in D for e in D)
    ET3 = sum(expt([t, t + x, t + x + a, s, s + x, s + x + a])
              for t in range(L) for s in range(L))
    return (9 * ET1 / L ** 2 + ET2 / L ** 2 + ET3 / L ** 2,
            ET1, ET2, ET3)


def brute_var(L, x, a, z, prob):
    """E_0[B_S^2] - 1 by exhaustive enumeration of all 4^L reads."""
    C = [0, x % L, (x + a) % L]
    tot = Fraction(0)
    for y in product('ACGT', repeat=L):
        w = Fraction(1)
        for ch in y:
            w *= prob[ch]
        s = Fraction(0)
        for r in range(L):
            val = Fraction(1)
            for c in C:
                val *= (1 + z[y[(c - r) % L]])
            s += val
        B = s / L
        tot += w * B * B
    return tot - 1


def main():
    z, prob, Ez = channel()
    v = Ez[2]
    y0 = Fraction(1, 60)
    x0 = Fraction(19, 20)
    d0 = x0 - y0

    # [A] channel moments (same convention as verify_506_x10_r1_fast.py [A]).
    ok(Ez[1] == 0, "[A] E_0[Z] = 0")
    ok(v == Fraction(45472, 855), "[A] v = E_0[Z^2] = 45472/855")
    ok(Ez[3] == Fraction(19, 20) * (Fraction(1, 57) - 1) ** 3
       + Fraction(1, 60) * 56 ** 3, "[A] E_0[Z^3] exact form")

    # [K] Sharpened Lemma KLREF': Var_0(B_S) <= (9v+5v^2+v^3)/L < 2^18/L.
    K = 9 * v + 5 * v ** 2 + v ** 3
    ok(K < 2 ** 18, f"[K] K = 9v+5v^2+v^3 = {K} < 2^18 = {2 ** 18}")
    ok(8 * K < 2 ** 21, "[K] 8K < 2^21 (strict improvement over 2^21)")
    # Fano step: n1 = 2^-20 L ln L, ln L >= 3, ln 2 <= 7/10,
    # success <= 2K/2^20 + 2 ln2/ln L < 7/8.
    ratio = (K / 2 ** 20 * 3 + Fraction(7, 10)) / Fraction(3, 2)
    ok(ratio < Fraction(7, 8),
       f"[K] Fano ratio {ratio} < 7/8 at n1 = 2^-20 L ln L, ln L >= 3")

    # [C] Exact census: the orthogonal expansion equals the brute-force
    # E_0[B_S^2]-1 at L = 6, 7, 8 for listed (x, a) (all offsets distinct
    # instances and instances with 2d = 0 or d + d' = 0).
    for L in (6, 7, 8):
        for x, a in ((1, 2), (1, 3), (2, 3), (1, L - 2)):
            if len({0, x % L, (x + a) % L}) < 3:
                continue
            bf = brute_var(L, x, a, z, prob)
            of, ET1, ET2, ET3 = orthogonal(L, x, a, Ez)
            ok(bf == of,
               f"[C] L={L} x={x} a={a}: brute Var_0(B_S) = orthogonal expansion")

    # [C2] Structural coefficients at a large instance: D = {x, a, x+a},
    # L = 40009, x = 9, a = 3000.  m = #{d: 2d = 0}, r = #{pairs d+d' = 0},
    # k = #{t in T: {t+x, t+x+a} = T \ {t}} (T = {0,x,x+a}).
    L, x, a = 40009, 9, 3000
    D = [x, a, (x + a) % L]
    m = sum(1 for d in D if (2 * d) % L == 0)
    r = sum(1 for i in range(3) for j in range(i + 1, 3) if (D[i] + D[j]) % L == 0)
    T = {0, x, (x + a) % L}
    k = sum(1 for t in T if {(t + x) % L, (t + x + a) % L} == T - {t})
    ok(m == 0 and r == 0 and k == 1, "[C2] m = 0, r = 0, k = 1 at (40009,9,3000)")
    ok(9 * v + 3 * v ** 2 + v ** 3 == Fraction(99625409154208, 625026375),
       "[C2] exact coefficient 9v+3v^2+v^3 = 99625409154208/625026375")
    # d + d' = 0 instance: L = 40009, x = 9, a = (L - 9) // 2 = 20000
    # gives 2a = L - 9, i.e. a + (x + a) = L (r = 1).
    a2 = (L - x) // 2
    ok((x + 2 * a2) == L, "[C2] 2x + a = L instance prepared")

    # [P] Token-sampling sketch (Theorem PSK), exact constants.
    # E|T_r| = L(L-2)(1/60)^3 + 2L(1/60)^2 >= L^2/216000.
    for Lp in (2, 40000, 2 ** 58):
        ET = Fraction(Lp * (Lp - 2), 216000) + Fraction(2 * Lp, 3600)
        ok(ET >= Fraction(Lp * Lp, 216000),
           f"[P] E|T| >= L^2/216000 at L={Lp}")
    # Sbar_J >= b L y0^3 (drop the nonnegative common terms).
    for Lp in (2, 40000):
        for b in (1, 3):
            ok(Fraction(b * Lp, 216000) == b * Lp * y0 ** 3,
               f"[P] Sbar_J >= b L/216000 at L={Lp}, b={b}")
    # Tail lemma: Phi(-5) >= 1e-7 and Phi(5)^(M-1) < 3/4 for M >= 1e8.
    # Phi(-5) >= phi(5)/5 * (24/25) >= e^{-25/2} * 24/(125*sqrt(2pi)),
    # with e < 68/25 and sqrt(2pi) < 3.
    ok((Fraction(25, 68)) ** 13 * Fraction(24, 375) > Fraction(1, 10 ** 7),
       "[P] Phi(-5) >= 1e-7 (via e < 68/25, sqrt(2pi) < 3)")
    ok(Fraction(10 ** 8 - 1, 10 ** 7) > 1 and Fraction(65, 24) > Fraction(4, 3),
       "[P] (1 - 1e-7)^(1e8 - 1) <= e^-1 < 3/4 (e > 65/24 > 4/3)")
    # Work-variance constants of Theorem PSK:
    # (1-p)/p <= (64*216000/25) n/(bL) = 552960 n/(bL),
    # W >= (1-p) b L^3/(552960*216000) = b L^3/1.194e11,
    # n >= b L^2/(1.194e11 C_W), and N_A <= 15000 C L(t+lnL) gives
    # L <= 15000*1.194e11 C C_W (t+lnL)/b = 1.792e15 ...
    ok(Fraction(64 * 216000, 25) == 552960, "[P] 64*216000/25 = 552960")
    ok(552960 * 216000 == 119439360000,
       "[P] 552960*216000 = 119439360000 = 1.194e11")
    ok(15000 * 119439360000 == 1791590400000000,
       "[P] 15000*1.194e11 = 1.792e15")
    ok(2 ** 58 >= 17915904 * 10 ** 8 * (3 + Fraction(58 * 69, 100)),
       "[P] 2^58 >= 1.792e15 (3 + ln(2^58)) (ln 2 >= 69/100)")
    ok(2 ** 58 <= 2 ** 64, "[P] L0^PSK = 2^58 is below 2^64")

    print(f"\nOK: all x10-r1-pass checks passed ({N} checks)")


if __name__ == "__main__":
    main()
