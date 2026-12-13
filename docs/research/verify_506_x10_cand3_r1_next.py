#!/usr/bin/env python3
"""Exact finite verifier for x10-cand3-r1-next-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision; no randomness (every
search below is a deterministic finite instance check, labelled finite
evidence for the listed instances only).

Blocks:
[A] channel/sign constants at eps=1/20: d0^3, the exact-lag signal
    interval, E|C_r| coefficient, and the uniform-C weighted-mean
    constant 161121 = 161000 + 121;
[B] ln2 < 7/10 by the Taylor series sum 1/(k 2^k) with rational tail,
    and the sqrt thresholds behind exp(-L/400) <= L^-3 for L >= 10^9;
[V] threshold inequalities in polynomial form: sqrt(432000) <= 658,
    the ratio-1 condition (16*A1)^4 <= 10^40 with A1 = 161121*658*2,
    the sigma bracket threshold 242*432000, the sigma>=64 threshold
    432000*4096, the Chebyshev coefficients for G_G/G_H/G_W, and
    Var(H) coefficient 14400*2001+1 <= 30000000;
[S] final fractions: per-lag beat bound 91/256, Markov shortlist bound
    10K*165/(256*(9K+1)) <= 275/384 for all K>=1 (coefficient identity),
    275/384 < 7/8, 165/256 < 7/8, 1/363+1/16 < 1/8;
[C] finite instances: the R1 mirror pair at L=10000 and L=20000
    (gaps, R1 inequalities, Pk={9}, C-set non-invariance hence
    primitivity for these A-else words, subfamily lags in A_9
    distinct from a0 and c0).  Evidence for those instances only.
"""
from fractions import Fraction

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


B0 = 2000
L1 = 5000

# ---------------------------------------------------------------- [A]
y0 = Fraction(1, 60)
x0 = Fraction(19, 20)
d0 = x0 - y0
ok(d0 == Fraction(14, 15), "[A] d0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(6 * y0 * d0 ** 2 == Fraction(98, 1125), "[A] 6y0d0^2 = 98/1125")
ok(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135),
   "[A] signal lower bound d0^3-6y0d0^2 = 98/135")
ok(d0 ** 3 + 6 * y0 * d0 ** 2 == Fraction(3038, 3375),
   "[A] signal upper bound d0^3+6y0d0^2 = 3038/3375")
ok(Fraction(3038, 3375) < 1, "[A] |E[F_a]-E[F_a*]| <= 3038/3375 < 1")
ok(y0 ** 3 == Fraction(1, 216000), "[A] y0^3 = 1/216000, E[F]/L >= 1/216000")
# E|C_r| = 3*x0 + (L-3)*y0 = L/60 + 14/5  (coefficient of L and constant)
ok(3 * x0 - 3 * y0 == Fraction(14, 5), "[A] E|C_r| = L/60 + 14/5")
ok(y0 == Fraction(1, 60), "[A] mu >= L/60, 2/mu <= 120/L")
ok(2 * 60 == 120, "[A] 2/mu <= 120/L coefficient")
ok(161000 + 121 == 161121, "[A] weighted-mean constant 161121 = 161000+121")
ok(60 ** 4 == 12960000, "[A] mu^4 >= L^4/12960000 (60^4)")
ok(12960000 + 4 == 12960004, "[A] Var(w) <= 12960004/L^3 coefficient")
ok(161000 ** 2 == 25921000000 and 2000 * 12960004 == 25920008000,
   "[A] 161000^2 >= 2000*12960004 (sqrt bound for Cov term)")

# ---------------------------------------------------------------- [B]
# ln 2 = sum_{k>=1} 1/(k 2^k); partial to k=10 plus tail
# sum_{k>=11} 1/(k 2^k) <= (1/11) * 2^-10.
s10 = sum(Fraction(1, k * 2 ** k) for k in range(1, 11))
tail = Fraction(1, 11) * Fraction(1, 2 ** 10)
ok(s10 + tail < Fraction(7, 10), "[B] ln2 < 7/10 (series partial+tail)")
ok(Fraction(1, 2) - Fraction(7, 20) == Fraction(3, 20),
   "[B] Chernoff coefficient 1/2-(ln2)/2 >= 3/20")
ok(2400 ** 2 <= 10 ** 9, "[B] sqrt(L)>=2400 at L>=10^9 (exp(-L/400)<=1/L^3 via lnL<=2sqrtL)")
ok(1600 ** 2 <= 10 ** 9, "[B] sqrt(L)>=1600 at L>=10^9 (exp(-L/400)<=1/L^2)")

# ---------------------------------------------------------------- [V]
ok(658 ** 2 >= 432000, "[V] sqrt(432000) <= 658")
A1 = 161121 * 658 * 2
ok(A1 == 212035236, "[V] A1 = 161121*658*2 = 212035236")
ok((16 * A1) ** 4 <= 10 ** 40,
   "[V] (16*A1)^4 <= 10^40 (ratio-1 term at L>=10^40 (J*C_s)^2)")
ok(242 * 432000 == 104544000, "[V] sigma bracket threshold 242*432000")
ok(432000 * 4096 == 1769472000, "[V] sigma>=64 threshold 432000*4096")
ok(4 * 216000 ** 2 == 186624000000, "[V] G_G Chebyshev numerator 4*216000^2")
ok(Fraction(186624000000, 3) == 62208000000, "[V] G_G bound 62208000000/L (n0>=3L)")
ok(30000000 * 256 * 432000 == 3317760000000000,
   "[V] G_H Chebyshev coefficient 30000000*256*432000")
ok(14400 * 2001 == 28814400 and 28814400 + 1 <= 30000000,
   "[V] Var(H) <= 28814401/L <= 30000000/L")
ok(Fraction(1, 363) < Fraction(1, 16), "[V] G_W failure <= 1/363 < 1/16")
ok(Fraction(1, 363) + Fraction(1, 16) < Fraction(1, 8),
   "[V] good-event total failure < 1/8")

# ---------------------------------------------------------------- [S]
ok(Fraction(7, 8) * Fraction(13, 32) == Fraction(91, 256),
   "[S] per-lag beat probability >= (7/8)(13/32) = 91/256")
ok(Fraction(9, 16) + Fraction(1, 32) == Fraction(19, 32),
   "[S] Phi(1/8)+1/32 <= 19/32, so P(D>0|Y) >= 13/32 on good event")
ok(1 - Fraction(91, 256) == Fraction(165, 256), "[S] 1-91/256 = 165/256")
# Markov bound: 10K*165/(256*(9K+1)) <= 275/384 for all K>=1 iff
# 633600K <= 633600K+70400 after cross-multiplication.
ok(10 * 165 * 384 == 633600, "[S] Markov numerator coefficient 633600")
ok(275 * 256 * 9 == 633600 and 275 * 256 == 70400,
   "[S] Markov bound 275/384 coefficient identity")
ok(Fraction(275, 384) < Fraction(7, 8), "[S] 275/384 < 7/8")
ok(Fraction(165, 256) < Fraction(7, 8), "[S] 165/256 < 7/8 (K=1 case)")
ok(Fraction(10 * 1 * 165, 256 * (9 * 1 + 1)) == Fraction(165, 256),
   "[S] K=1 Markov bound equals 165/256")

# ---------------------------------------------------------------- [C]
def directed_distances(cpos, L):
    return sorted({(b - a) % L for a in cpos for b in cpos if a != b})


def cset_invariant_shifts(cpos, L):
    s = set(cpos)
    return [sh for sh in range(1, L)
            if {(p + sh) % L for p in cpos} == s]


for L in (10000, 20000):
    c0 = L - 3009
    gaps = (9, 3000, c0)
    ok(gaps[0] == 9 and B0 < gaps[1] < L - B0 and B0 < gaps[2] < L - B0,
       f"[C] L={L}: mirror gaps (9,3000,{c0}) satisfy R1 inequalities")
    ok(len(set(gaps)) == 3, f"[C] L={L}: gaps pairwise distinct")
    cpos = [0, 9, 3009]
    pk = sorted(d for d in directed_distances(cpos, L) if d <= B0)
    ok(pk == [9], f"[C] L={L}: Pk = {{9}}")
    ok(cset_invariant_shifts(cpos, L) == [],
       f"[C] L={L}: no nontrivial shift preserves C-set (primitive A-else)")
    # R-B1: the mirror truth S' = (9,c0,3000) has the different C-set
    # {0, 9, L-3000}; check it too.
    cpos_m = [0, 9, L - 3000]
    pk_m = sorted(d for d in directed_distances(cpos_m, L) if d <= B0)
    ok(pk_m == [9], f"[C] L={L}: mirror Pk = {{9}}")
    ok(cset_invariant_shifts(cpos_m, L) == [],
       f"[C] L={L}: no nontrivial shift preserves mirror C-set")
    # subfamily lags 4000..4009 (M'=10, K=1 instance) in A_9, != a0, c0
    sub = list(range(4000, 4010))
    ok(all(a != L - 9 and a != 3000 and a != c0 for a in sub),
       f"[C] L={L}: subfamily lags in A_9, distinct from spike/mirror")
    ok(all((9 + a) % L != 0 and a % L != 0 for a in sub),
       f"[C] L={L}: candidate offsets {{0,9,9+a}} distinct for subfamily")

print(f"OK: all x10-cand3-r1-next checks passed ({CHECKS} checks)")
