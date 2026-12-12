#!/usr/bin/env python3
"""Independent exact verifier for the re-audit of the repaired guard2 note (#506).

Standard library only.  Every decision uses exact integers/Fractions; decimal
logarithms (90 significant digits) are used only to display and compare the
KL values that the note labels NUMERIC.  This file imports nothing from
`verify_506_full_read_bl_guard2.py`; every check is re-derived here.

Checked here:
  [A] the 5% channel constants and its inverse;
  [B] the two-point constants C_s(1/8) and C_ML(1/8) with a rigorous
      rational bracket for ln 2 and ln(16/7);
  [C] the exact full read-law KL of the two-run dominant-run pairs at
      L = 4..8, and the letter-count marginal with KL(count) <= KL(full);
  [D] the L = 400 anchor letter-count marginal and the 2.96e4 u repair;
  [E] the rotation-offset decomposition for every a, and cyclic-spectrum
      invariance under rotation;
  [F] the repaired Lemma 3.1(2)/(4) algebra, including the exact L = 2
      constants; the former false claims are checked to be false;
  [G] the Proposition 3.2 constants (tau, the correct deviation
      bound (13019/180000)(L/h) in place of the note's false L/28,
      Bernstein exponents including the centring split that the note's
      soundness proof leaves implicit);
  [J] the completeness scaling defect: at L=2 the Bernstein exponent is
      bounded by a constant asymptote for every u, and (by CLT, in the
      note text) the rejection probability tends to a positive constant;
  [H] an exhaustive small-L check over every C_506 truth and every
      length-L candidate for L = 2, 3, 4 at h >= 2L;
  [I] the composition bookkeeping (tag 8 constant, 2^4149).
"""

from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import isqrt
import sys

DNA = "ACGT"
getcontext().prec = 90
FAILS = []


def check(cond, label):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILS.append(label)


def header(name):
    print("==", name, "==")


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def ln_frac(x):
    """High-precision NUMERIC ln of a positive Fraction (not a proof object)."""
    return dec(x).ln()


# ------------------------------------------------------------------ [A]
def section_channel():
    header("[A] channel constants")
    K = {}
    for a in DNA:
        for b in DNA:
            K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
    check(all(sum(K[(a, b)] for b in DNA) == 1 for a in DNA),
          "K is a stochastic matrix (rows sum to 1)")
    M = {(a, b): (Fraction(59, 56) if a == b else Fraction(-1, 56))
         for a in DNA for b in DNA}
    check(all(sum(K[(y, a)] * M[(y, c)] for y in DNA) == (1 if a == c else 0)
              for a in DNA for c in DNA), "K M = I on the simplex")
    lam = Fraction(14, 15)
    check(lam == 1 - Fraction(4, 3) * Fraction(1, 20),
          "lambda = 1 - 4 eps/3 = 14/15 at eps = 1/20")
    return K


# ------------------------------------------------------------------ [B]
def atanh_bracket(x, terms=60):
    """Rational [lo,hi] with lo <= ln((1+x)/(1-x)) = 2 atanh x <= hi, 0<x<1."""
    s = Fraction(0)
    xk = x
    k = 1
    for _ in range(terms):
        s += xk / k
        xk *= x * x
        k += 2
    tail = xk / (k * (1 - x * x))
    return 2 * s, 2 * (s + tail)


def section_two_point():
    header("[B] two-point information constants")
    d = Fraction(1, 8)
    check(1 - (1 - 2 * d) ** 2 == Fraction(7, 16),
          "1-(1-2 delta)^2 = 7/16 at delta = 1/8")
    l2lo, l2hi = atanh_bracket(Fraction(1, 3))
    check(Fraction(693147, 10 ** 6) < l2lo and l2hi < Fraction(693148, 10 ** 6),
          "rigorous ln 2 bracket inside (0.693147, 0.693148)")
    # ln(16/7) = ln 2 + ln(8/7) = ln 2 + 2 atanh(1/15)
    a_lo, a_hi = atanh_bracket(Fraction(1, 15))
    l167lo, l167hi = l2lo + a_lo, l2hi + a_hi
    # C_s = 2 ln(1/(2d))/ln(1/(1-(1-2d)^2)) = 4 ln 2 / ln(16/7)
    cs_lo, cs_hi = 4 * l2lo / l167hi, 4 * l2hi / l167lo
    check(cs_hi < Fraction(3354, 1000) and cs_lo > Fraction(3353, 1000),
          "C_s(1/8) = 4 ln2 / ln(16/7) in (3.353, 3.354)")
    print("    NUMERIC C_s(1/8) in [%.6f, %.6f]" % (float(cs_lo), float(cs_hi)))
    cml_lo, cml_hi = 6 * l2lo / l167hi, 6 * l2hi / l167lo
    check(cml_hi < Fraction(5032, 1000) and cml_lo > Fraction(5030, 1000),
          "C_ML(1/8) = 6 ln2 / ln(16/7) in (5.030, 5.032)")
    print("    NUMERIC C_ML(1/8) in [%.6f, %.6f]" % (float(cml_lo), float(cml_hi)))
    # both are exactly the constants displayed in Theorem A
    check(6 * l2lo / l167hi - 4 * l2lo / l167hi >= 2 * l2lo / l167hi,
          "C_ML = C_s + 2 ln2 / ln(16/7), and C_ML/C_s = 3/2")


# ------------------------------------------------------------------ [C]
def circular_windows(S, L):
    h = len(S)
    return [tuple(S[(r + j) % h] for j in range(L)) for r in range(h)]


def read_integer_weights(S, L):
    """A_y with q_S(y) = A_y / (|S| 60^L)."""
    h = len(S)
    ws = circular_windows(S, L)
    out = {}
    for y in product(DNA, repeat=L):
        tot = 0
        for w in ws:
            m = 0
            for j in range(L):
                if w[j] == y[j]:
                    m += 1
            tot += 57 ** m
        out[y] = tot
    return out


def kl_of_weight_pair(WA, WB, hA, hB, L):
    """KL(q_A||q_B) from integer weights, grouped by (A,B) to limit ln calls."""
    groups = defaultdict(int)
    for y, A in WA.items():
        groups[(A, WB[y])] += 1
    denom = 60 ** L
    tot = Decimal(0)
    for (A, B), mult in groups.items():
        p = Fraction(A, hA * denom)
        ratio = Fraction(A * hB, B * hA)
        tot += mult * dec(p) * ln_frac(ratio)
    return tot


def clean_count_law(h, R, L):
    """Law of the number of A's in a clean length-L window of A^R C^{h-R}."""
    out = defaultdict(Fraction)
    for r in range(h):
        c = sum(1 for j in range(L) if (r + j) % h < R)
        out[c] += Fraction(1, h)
    return out


def noisy_count_law(clean, L):
    """Convolve the clean count with the substitution channel (exactly)."""
    out = defaultdict(Fraction)
    for c, wt in clean.items():
        dist = {0: Fraction(1)}
        for j in range(L):
            p = Fraction(19, 20) if j < c else Fraction(1, 60)
            nd = defaultdict(Fraction)
            for x, v in dist.items():
                nd[x] += v * (1 - p)
                nd[x + 1] += v * p
            dist = nd
        for x, v in dist.items():
            out[x] += wt * v
    return out


def kl_of_laws(P, Q):
    groups = defaultdict(int)
    for x, p in P.items():
        if p:
            groups[(p, Q[x])] += 1
    tot = Decimal(0)
    for (p, q), mult in groups.items():
        tot += mult * dec(p) * (ln_frac(p) - ln_frac(q))
    return tot


EXPECTED_KL = {4: "1.008913", 5: "0.838722", 6: "0.716454",
               7: "0.624429", 8: "0.552694"}
EXPECTED_KL_REV = {4: "0.882285", 5: "0.708337", 6: "0.591366",
                   7: "0.507340", 8: "0.444053"}
EXPECTED_COUNT_KL = {4: "0.407213", 5: "0.292504", 6: "0.220294",
                     7: "0.171717", 8: "0.137410"}

SMALL_KL = {}


def section_exact_kl():
    header("[C] exact full read-law KL of the two-run pairs, L = 4..8")
    for L in range(4, 9):
        S = "A" * 2 + "C" * (L - 1)
        T = "A" * 2 + "C" * (L - 2)
        check(len(S) == L + 1 and len(T) == L, f"L={L}: |S| = L+1, |T| = L")
        # the sufficient singleton-fibre condition used by the note: all
        # cyclic (L-1)-mers distinct
        check(len({tuple(S[(r + j) % len(S)] for j in range(len(S) - 1))
                   for r in range(len(S))}) == len(S),
              f"L={L}: S has distinct cyclic (L-1)-mers (singleton L-fibre)")
        check(len({tuple(T[(r + j) % len(T)] for j in range(len(T) - 1))
                   for r in range(len(T))}) == len(T),
              f"L={L}: T has distinct cyclic (L-1)-mers (singleton L-fibre)")
        WA = read_integer_weights(S, L)
        WB = read_integer_weights(T, L)
        # exact normalization: sum_y A_y = h 60^L
        check(sum(WA.values()) == len(S) * 60 ** L,
              f"L={L}: sum_y A_y = h 60^L exactly (q_S normalized)")
        kl = kl_of_weight_pair(WA, WB, len(S), len(T), L)
        kl_rev = kl_of_weight_pair(WB, WA, len(T), len(S), L)
        SMALL_KL[L] = kl
        check(f"{float(kl):.6f}" == EXPECTED_KL[L],
              f"L={L}: KL(q_S||q_T) reproduces {EXPECTED_KL[L]}")
        check(f"{float(kl_rev):.6f}" == EXPECTED_KL_REV[L],
              f"L={L}: KL(q_T||q_S) reproduces {EXPECTED_KL_REV[L]}")
        check(kl > 0 and kl_rev > 0, f"L={L}: both KLs positive")
        print("    NUMERIC L=%d KL(S||T) = %.6f  KL(T||S) = %.6f  L^2 KL = %.3f"
              % (L, float(kl), float(kl_rev), float(kl) * L * L))
        P = noisy_count_law(clean_count_law(L + 1, 2, L), L)
        Q = noisy_count_law(clean_count_law(L, 2, L), L)
        check(all(Q[x] > 0 for x, p in P.items() if p),
              f"L={L}: count support inclusion")
        kc = kl_of_laws(P, Q)
        check(kc <= kl, f"L={L}: KL(count) <= KL(full) (data processing)")
        check(f"{float(kc):.6f}" == EXPECTED_COUNT_KL[L],
              f"L={L}: count KL reproduces {EXPECTED_COUNT_KL[L]}")


# ------------------------------------------------------------------ [D]
KL_A = None
KL_C = None


def section_anchor():
    global KL_A, KL_C
    header("[D] L = 400 anchor pair: exact letter-count marginal")
    L, a = 400, 9
    PS = noisy_count_law(clean_count_law(L + 1, a, L), L)
    PT = noisy_count_law(clean_count_law(L, a, L), L)
    check(all(PT[x] > 0 for x, p in PS.items() if p), "A: count support inclusion")
    check(any(PS[x] != PT.get(x, 0) for x in PS), "A: count laws differ exactly")
    KL_A = kl_of_laws(PS, PT)
    check(f"{float(KL_A):.8e}" == "4.15953136e-05", "KL_A reproduces 4.15953136e-05")
    print("    NUMERIC L=400 KL_A = %.8e   L^2 KL_A = %.4f"
          % (float(KL_A), float(KL_A) * L * L))
    # letter C: the clean C-count is L - c_A
    cleanC = defaultdict(Fraction)
    for c, wt in clean_count_law(L + 1, a, L).items():
        cleanC[L - c] += wt
    PS2 = noisy_count_law(cleanC, L)
    cleanCT = defaultdict(Fraction)
    for c, wt in clean_count_law(L, a, L).items():
        cleanCT[L - c] += wt
    PT2 = noisy_count_law(cleanCT, L)
    check(all(PT2[x] > 0 for x, p in PS2.items() if p), "C: count support inclusion")
    KL_C = kl_of_laws(PS2, PT2)
    check(f"{float(KL_C):.8e}" == "1.29464952e-05", "KL_C reproduces 1.29464952e-05")
    print("    NUMERIC L=400 KL_C = %.8e   L^2 KL_C = %.4f"
          % (float(KL_C), float(KL_C) * L * L))
    # (u + ln 2)/KL_A at u = 3
    l2lo, l2hi = atanh_bracket(Fraction(1, 3))
    n_pair_lo = (Decimal(3) + dec(l2lo)) / KL_A
    n_pair_hi = (Decimal(3) + dec(l2hi)) / KL_A
    check(n_pair_hi / 3 <= Decimal(29600),
          "pairwise requirement per u <= 2.96e4 at u = 3 (repaired)")
    check(n_pair_lo / 3 > Decimal(24000),
          "the old 2.4e4 display is false at u = 3")
    check(n_pair_hi <= Decimal(25) * Decimal(3690),
          "pairwise requirement at L=400 is <= 25 N* (N* >= 3690)")
    print("    NUMERIC (u+ln2)/KL_A at u=3 = %.4e  (2.96e4 u = %.4e)"
          % (float(n_pair_hi), float(Decimal(29600) * 3)))


# ------------------------------------------------------------------ [E]
def section_rotation():
    header("[E] rotation-offset decomposition and cyclic-spectrum blindness")
    for L in (5, 6, 7, 8):
        h = L + 1
        for a in range(1, L):
            S = "A" * a + "C" * (h - a)
            T = "A" * a + "C" * (L - a)
            ws = ["".join(w) for w in circular_windows(S, L)]
            expected = ["C" * m + "A" * a + "C" * (L - a - m)
                        for m in range(L - a + 1)]
            expected += ["A" * (a - 1 - x) + "C" * (L - a + 1) + "A" * x
                         for x in range(a)]
            check(sorted(ws) == sorted(expected),
                  f"L={L} a={a}: S-window multiset = C-start rotations of T + U rotations")
            pS = defaultdict(Fraction)
            for w in ws:
                pS[w] += Fraction(1, h)
            pT = defaultdict(Fraction)
            for w in ["".join(z) for z in circular_windows(T, L)]:
                pT[w] += Fraction(1, L)
            check(pS != pT, f"L={L} a={a}: p_S != p_T exactly")

    def cyc_spec(y, k):
        n = len(y)
        return tuple(sorted(tuple(y[(r + j) % n] for j in range(k))
                            for r in range(n)))

    check(all(cyc_spec(y, k) == cyc_spec(y[1:] + y[:1], k)
              for n in (2, 3, 4, 5)
              for y in ("".join(x) for x in product(DNA, repeat=n))
              for k in range(1, n + 1)),
          "cyclic k-spectrum invariant under rotation (all DNA words, n <= 5)")


# ------------------------------------------------------------------ [F]
def section_lemma31():
    header("[F] repaired Lemma 3.1(2)/(4) algebra")
    # (2): Var(X_a) - 19L/400 = L(1-p)[-112/3600 + (196/225) p r],
    #     r = (h-L)/(h-1) >= 1/2, p >= 1/4, 1-p >= 1/h.
    check(Fraction(196, 225) * Fraction(1, 4) * Fraction(1, 2)
          - Fraction(112, 3600) == Fraction(7, 90),
          "margin coefficient at (p,r)=(1/4,1/2) is exactly 7/90")
    check(all(Fraction(196, 225) * p * r - Fraction(112, 3600) >= Fraction(7, 90)
              for p in (Fraction(1, 4), Fraction(1, 3), Fraction(1, 2),
                        Fraction(3, 4), Fraction(1))
              for r in (Fraction(1, 2), Fraction(2, 3), Fraction(1))),
          "the bracket is >= 7/90 on the grid (it is increasing in p and r)")
    check(all(2 * (h - L) >= h - 1 for L in range(2, 300)
              for h in range(2 * L, 4 * L + 1)),
          "(h-L)/(h-1) >= 1/2 for h >= 2L (checked L <= 299)")
    # (4): mu4 <= 8(3(19L/400)^2 + 19L/400 + L^3/4) <= 2.2 L^3.
    def mu4_rhs(L):
        return 8 * (3 * Fraction(19, 400) ** 2 * L ** 2
                    + Fraction(19, 400) * L + Fraction(1, 4) * L ** 3)

    check(all(Fraction(22, 10) * L ** 3 - mu4_rhs(L) >= 0
              for L in range(2, 500)), "mu4 <= 2.2 L^3 for L = 2..499")
    # all-L certificate: 2.2L^3 - mu4_rhs(L) = L(0.2L^2 - 0.05415L - 0.38);
    # the quadratic is positive at L=2 and increasing for L >= 2.
    q = lambda L: Fraction(2, 10) * L * L - Fraction(5415, 100000) * L - Fraction(38, 100)
    check(q(2) > 0 and 2 * Fraction(2, 10) * 2 - Fraction(5415, 100000) > 0,
          "q(2) > 0 and q'(L) = 0.4L - 0.05415 > 0 for L >= 2 (all-L mu4 bound)")
    check(mu4_rhs(2) == Fraction(84883, 5000), "mu4 RHS at L=2 is 16.9766")
    check(mu4_rhs(2) <= Fraction(22, 10) * 8, "16.9766 <= 17.6 = 2.2 * 2^3")
    check(Fraction(191, 720) <= Fraction(27, 100),
          "Var(X_a) <= 191L/720 <= 0.27 L")
    # the former claims are false
    h = 1000
    p = Fraction(1, 2)
    L = 2
    var_clean = L * p * (1 - p) * Fraction(h - L, h - 1)
    var_noisy = (Fraction(59, 3600) * L + Fraction(112, 3600) * L * p
                 + Fraction(196, 225) * var_clean)
    check(var_noisy < var_clean,
          "former 'Var(X) >= Var(clean)' is FALSE (L=2, h=1000, p=1/2)")
    check(mu4_rhs(2) > 2 * 2 ** 3,
          "former 'mu4 <= 2L^3' is FALSE at L=2 (16.9766 > 16)")
    # S = A^{h-1} C: max p(1-p) = (h-1)/h^2 < 3/16 for h >= 6
    check(all(Fraction(hh - 1, hh * hh) < Fraction(3, 16) for hh in range(6, 200)),
          "former 'max p(1-p) >= 3/16' is FALSE for A^{h-1}C, h >= 6")


# ------------------------------------------------------------------ [G]
C_G = 2 ** 28
C_0 = 2 ** 28
C_B = Fraction(1, 52500)


def section_prop32_constants():
    header("[G] Proposition 3.2 constants")
    # tau^2 = 1.8 L^3/n <= 1.8 L^4/(C_0 c_B u h^4) at u >= 3, B >= h
    tau2_coef = Fraction(18, 10) / (C_0 * C_B * 3)
    check(tau2_coef <= Fraction(109, 10000) ** 2,
          "tau <= 0.0109 L^2/h^2 at C_0 = 2^28, c_B = 1/52500, u = 3")
    check(Fraction(109, 10000) * Fraction(1, 2) <= Fraction(109, 20000),
          "tau <= 0.00545 L/h for h >= 2L")
    check(Fraction(7, 90) - Fraction(109, 20000) == Fraction(13019, 180000),
          "7/90 - 0.00545 = 13019/180000 exactly")
    # The margin bound is (7/90)L/h (a constant at h = 2L), so the
    # deviation bound is tau'' >= (13019/180000)(L/h), which at h = 2L is
    # the constant 13019/360000 >= 1/28 -- NOT L/28.  The note's
    # "tau'' >= L/28" is false already at L = 2 (bound 0.0362 < 1/14).
    kk = Fraction(13019, 180000)
    check(kk * Fraction(1, 2) >= Fraction(1, 28),
          "correct deviation at h=2L: tau'' >= 13019/360000 >= 1/28 (constant)")
    check(kk * Fraction(1, 2) < Fraction(2, 28),
          "the note's 'tau'' >= L/28' is FALSE at L=2 (0.0362 < 1/14)")
    # exact margin for S = A^19 C (L=10, h=20, in C_506: its own-length
    # spectrum has exactly L windows containing the unique C, so any word
    # with that spectrum has exactly one C and is a rotation of S)
    Lx, hx = 10, 20
    px = Fraction(19, 20)
    rx = Fraction(hx - Lx, hx - 1)
    margin_x = Lx * (1 - px) * (Fraction(196, 225) * px * rx
                               - Fraction(112, 3600))
    check(margin_x == Fraction(91, 450),
          "exact margin of A^19C at L=10,h=20 is 91/450 = 0.2022")
    check(margin_x < Fraction(Lx, 28),
          "exact margin 0.2022 < L/28 = 0.3571: 'tau'' >= L/28' refuted")
    # completeness exponent: n tau^2 = 1.8 L^3, tau^2 <= tcoef L^2 with
    # tcoef = 0.6/2^28 and sqrt(tcoef) <= 0.775/16384.
    tcoef = Fraction(6, 10) / 2 ** 28
    sq_hi = Fraction(775, 1000) / 16384
    check(sq_hi ** 2 >= tcoef, "0.775/16384 >= sqrt(0.6/2^28)")
    # denominator <= 8(3(19/400)^2 L^2 + (19/800)L^2 + (1+19/800) sq_hi L^3/6)
    dcoef = 8 * (3 * Fraction(19, 400) ** 2 + Fraction(19, 800)
                 + (1 + Fraction(19, 800)) * sq_hi / 6)
    check(Fraction(18, 10) / dcoef >= 7,
          "completeness exponent >= 7L >= 14 for L >= 2")
    # centring term at L=2: exponent n (tau/2)/(2(V + L sqrt(tau/2)/3))
    n_min = C_G * 2 * 3  # n >= C_G L(u+ln L) >= C_G*2*3
    tau_half_lo = Fraction(945, 2 * 10 ** 7)
    sqrt_tau_half_hi = Fraction(688, 100000)
    check(tau_half_lo ** 2 <= Fraction(18, 10) * 8 / n_min,
          "tau/2 >= (945/2e7)^2 at L=2")
    check(sqrt_tau_half_hi ** 2 >= Fraction(18, 10) * 8 / n_min,
          "sqrt(tau/2) <= 0.00688 at L=2")
    expo_c = n_min * tau_half_lo / (2 * (Fraction(38, 400) + 2 * sqrt_tau_half_hi / 3))
    check(expo_c >= 10 ** 4, f"centring exponent {float(expo_c):.3g} >= 1e4 at L=2")
    # Soundness exponent at u=3, h=2L: n >= C_0 16 c_B L^3 u, deviation
    # bound tau'' >= kk/2 >= 1/28 (constant), mu4 <= 2.2L^3, Var <= 0.27L.
    # The empirical variance also needs the mean-centring split (the
    # note's one-sided step applied to the centred sum does not by itself
    # bound Var_hat from below); with deviation tau''/2 the exponent
    # quarters to ~4.4, still far above ln 8 at u=3 and scaling like u.
    dev = kk / 2
    for Lv in (2, 3, 10, 100, 1000):
        n3 = C_0 * 16 * C_B * Lv ** 3 * 3
        mu4 = Fraction(22, 10) * Lv ** 3
        sig2 = Fraction(27, 100) * Lv
        expo = n3 * dev ** 2 / (8 * (mu4 + (Lv ** 2 + sig2) * dev / 6))
        check(expo >= 17,
              f"L={Lv}: centred soundness exponent at u=3 = {float(expo):.2f} >= 17")
        expo_split = (n3 * (dev / 2) ** 2
                      / (8 * (mu4 + (Lv ** 2 + sig2) * (dev / 2) / 6)))
        check(expo_split >= 4,
              f"L={Lv}: split soundness exponent = {float(expo_split):.2f} >= 4")
    # All-L/h chains (deviation kkL/h, n >= C_0 c_B h^4 u/L):
    #   centred exponent >= (3/2) u (h/L)^2 >= 6u,
    #   split exponent   >= (3/8) u (h/L)^2 >= (3/2)u.
    D_c = 8 * (Fraction(22, 10) + Fraction(227, 200) * kk / 12)
    coeff_c = Fraction(2 ** 28, 52500) * kk * kk / D_c
    check(coeff_c >= Fraction(3, 2),
          "centred all-L/h exponent coefficient >= 3/2 (hence >= 6u)")
    D_s = 8 * (Fraction(22, 10) + Fraction(227, 200) * kk / 24)
    coeff_s = Fraction(2 ** 28, 52500) * (kk / 2) ** 2 / D_s
    check(coeff_s >= Fraction(3, 8),
          "split all-L/h exponent coefficient >= 3/8 (hence >= 3u/2)")


# ------------------------------------------------------------------ [H]
def is_primitive(w):
    n = len(w)
    return all(w != w[:d] * (n // d) for d in range(1, n) if n % d == 0)


def canonical_rotation(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def singleton_fibre_representatives(L, h):
    """One representative per rotation class with singleton L-spectrum fibre."""
    groups = defaultdict(list)
    for w in ("".join(x) for x in product(DNA, repeat=h)):
        key = tuple(sorted("".join(w[(r + j) % h] for j in range(L))
                           for r in range(h)))
        groups[key].append(w)
    reps = []
    for key, words in groups.items():
        classes = {canonical_rotation(w) for w in words}
        if len(classes) == 1:
            w = words[0]
            if is_primitive(w):
                reps.append(w)
    return reps


def section_exhaustive():
    header("[H] exhaustive small-L check over C_506, h >= 2L")
    for L in (2, 3, 4):
        # every length-L candidate g: V_a(g) <= 19L/400, with equality at a^L
        Vmax = Fraction(0)
        for g in ("".join(x) for x in product(DNA, repeat=L)):
            for a in DNA:
                c = sum(1 for ch in g if ch == a)
                V = (Fraction(19, 400) * c
                     + Fraction(59, 3600) * (L - c))
                Vmax = max(Vmax, V)
        check(Vmax == Fraction(19, 400) * L,
              f"L={L}: max over (g,a) of V_a(g) is 19L/400, attained at g = a^L")
        hmax = {2: 6, 3: 8, 4: 9}[L]
        for h in range(2 * L, hmax + 1):
            reps = singleton_fibre_representatives(L, h)
            bad_margin = 0
            bad_sep = 0
            min_expo = None
            min_split = None
            # smallest n the soundness exponent may use (B = h, u = 3),
            # and a rational upper bound T >= tau at that n, by integer sqrt
            n_min = -(-C_0 * C_B * h ** 4 * 3 // L)  # ceil
            tau2 = Fraction(18, 10) * L ** 3 / n_min
            need = -(-tau2.numerator * 10 ** 18 // tau2.denominator)
            q = isqrt(need)
            if q * q < need:
                q += 1
            T = Fraction(q, 10 ** 9)
            assert T * T >= tau2
            for S in reps:
                counts = [S.count(a) for a in DNA]
                p = [Fraction(c, h) for c in counts]
                am = max(range(4), key=lambda i: p[i])
                pa = p[am]
                r = Fraction(h - L, h - 1)
                V = (Fraction(59, 3600) * L + Fraction(112, 3600) * L * pa
                     + Fraction(196, 225) * L * pa * (1 - pa) * r)
                margin = V - Fraction(19, 400) * L
                if margin < Fraction(7, 90) * L / h:
                    bad_margin += 1
                taup = margin - T
                if taup <= 0:
                    bad_sep += 1
                    continue
                mu4 = Fraction(22, 10) * L ** 3
                sig2 = Fraction(27, 100) * L
                expo = n_min * taup ** 2 / (8 * (mu4 + (L ** 2 + sig2) * taup / 6))
                split = n_min * (taup / 2) ** 2 / (8 * (mu4 + (L ** 2 + sig2) * (taup / 2) / 6))
                min_expo = expo if min_expo is None else min(min_expo, expo)
                min_split = split if min_split is None else min(min_split, split)
            check(bad_margin == 0,
                  f"L={L} h={h}: {len(reps)} C_506 truths, all have margin >= (7/90)L/h")
            check(bad_sep == 0,
                  f"L={L} h={h}: all thresholds separated (tau'' > 0)")
            check(min_expo is not None and min_expo >= 70,
                  f"L={L} h={h}: min soundness exponent {float(min_expo):.2f} >= 70")
            check(min_split is not None and min_split >= Fraction(70, 4),
                  f"L={L} h={h}: min split exponent {float(min_split):.2f} >= 17.5")


# ------------------------------------------------------------------ [J]
def section_completeness_scaling():
    header("[J] completeness does not scale with u (new finding)")
    # L=2, S=g=AC (primitive, singleton fibre: its circular 2-spectrum is
    # {AC,CA}, realised only by the rotation class of AC), letter A.
    fibre = {w for w in ("".join(x) for x in product(DNA, repeat=2))
             if sorted([w, w[1:] + w[:1]]) == ["AC", "CA"]}
    check(fibre == {"AC", "CA"}, "L=2: only AC (up to rotation) has spectrum {AC,CA}")
    # X = Bern(19/20) + Bern(1/60) exactly
    P = {2: Fraction(19, 20) * Fraction(1, 60),
         1: Fraction(19, 20) * Fraction(59, 60) + Fraction(1, 20) * Fraction(1, 60),
         0: Fraction(1, 20) * Fraction(59, 60)}
    check(sum(P.values()) == 1, "L=2 AC letter-A read-count law normalized")
    mu = sum(x * p for x, p in P.items())
    V = sum(p * (x - mu) ** 2 for x, p in P.items())
    mu4 = sum(p * (x - mu) ** 4 for x, p in P.items())
    sigW2 = mu4 - V * V
    check(V == Fraction(23, 360), "L=2 AC: V_A = 23/360 exactly")
    check(sigW2 > 0, "L=2 AC: Var((X-mu)^2) > 0 exactly")
    # tau(n)^2 * n = 1.8 L^3 = 72/5 for every n; hence the Bernstein
    # exponent in the note is at most its range-free asymptote, for
    # every u.  The displayed bound 8 exp(-14u/3) cannot follow.
    asym = Fraction(72, 5) / (8 * (3 * V * V + V))
    check(asym < 24,
          f"completeness Bernstein exponent <= {float(asym):.2f} for all n,u (asymptote)")
    check(asym < Fraction(14 * 30, 3),
          "at u=30 the claimed exponent 14u/3 = 140 exceeds the asymptote")
    ratio2 = Fraction(72, 5) / sigW2
    print("    NUMERIC sigma_W^2 = %.6f, (tau sqrt(n)/sigma_W)^2 = %.2f, ratio = %.2f"
          % (float(sigW2), float(ratio2), float(ratio2) ** 0.5))
    check(ratio2 > 100, "(tau sqrt(n)/sigma_W)^2 > 100 (finite CLT ratio)")
    # Repair tau_{n,u} = 6L sqrt(0.05 L u/n): u cancels in the soundness
    # bound, leaving tau <= 0.0188 L^2/h^2 (not 0.0109), deviation
    # coefficient k' = 7/90 - 47/5000, centred/split coefficients >= 4/3, 1/3.
    check(Fraction(94, 5000) ** 2 >= Fraction(18, 10) / (C_0 * C_B),
          "repair: tau_{n,u} <= 0.0188 L^2/h^2 at C_0 = 2^28 (u cancels)")
    kp = Fraction(7, 90) - Fraction(47, 5000)
    check(kp == Fraction(3077, 45000), "repair deviation coefficient k' = 3077/45000")
    Dp = 8 * (Fraction(22, 10) + Fraction(227, 200) * kp / 12)
    check(Fraction(2 ** 28, 52500) * kp * kp / Dp >= Fraction(4, 3),
          "repair centred coefficient >= 4/3 (exponent >= 16u/3)")
    Dp2 = 8 * (Fraction(22, 10) + Fraction(227, 200) * kp / 24)
    check(Fraction(2 ** 28, 52500) * (kp / 2) ** 2 / Dp2 >= Fraction(1, 3),
          "repair split coefficient >= 1/3 (exponent >= 4u/3)")
    check(Fraction(82, 10 ** 6) ** 2 >= Fraction(18, 10) / 2 ** 28,
          "repair completeness: tau_{n,u}/L <= 8.2e-5 at C_G = 2^28")


# ------------------------------------------------------------------ [I]
def section_composition():
    header("[I] composition bookkeeping")
    check(2 ** 4148 < 2 ** 4149, "2^4148 < 2^4149")
    check(125 * (14 * 10 ** 11) < 2 ** 4148, "125 * 1.4e12 < 2^4148 (tag 8 slice)")
    check(125 * (24 * 10 ** 11) < 2 ** 4148, "125 * 2.4e12 < 2^4148")
    check(125 * (3 * 10 ** 13) < 2 ** 4148, "125 * 3e13 < 2^4148")
    check(14000 * 10 ** 8 == 14 * 10 ** 11,
          "C_0^slice = 14000/10^-8 = 1.4e12 (dispatch table entry)")


def main():
    section_channel()
    section_two_point()
    section_exact_kl()
    section_anchor()
    section_rotation()
    section_lemma31()
    section_prop32_constants()
    section_exhaustive()
    section_completeness_scaling()
    section_composition()
    print()
    if FAILS:
        print("FAILED:", len(FAILS))
        for f in FAILS:
            print("  -", f)
        return 1
    print("OK: all independent guard2 re-audit checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
