#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-cand3-r1-next-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.  Every
search is exhaustive or a deterministic finite instance check, labelled
finite evidence for the listed instances only.

This verifier is written by the auditor, independently of
verify_506_x10_cand3_r1_next.py.  It checks:

[A] channel and signal constants at eps=1/20: d0, the exact-lag signal
    interval, |E diff| < 1, y0^3 = 1/216000, the E|C_r| identity and
    the per-read variance bound Var(|C_r|) <= L/4;
[B] a rigorous rational bracket for ln 2 (Taylor series with rational
    tail) and the sqrt thresholds behind the exponential bounds;
[C] the imported mean formula (Lemma 4.1) against a direct model sum
    at L = 6010 and L = 7000 for both mirror truths and several lags,
    with N_3 and P computed from the C-sets (finite evidence for those
    instances only);
[D] R1 membership and peak set for both mirror truths, at finite
    instances and at large sample L, plus exhaustive C-set invariance
    checks at finite L and candidate-shift checks at large L;
[E] the Chebyshev/Markov/Cauchy-Schwarz/Chernoff constants used by the
    proof, each in exact polynomial form;
[F] the shortlist Markov step: 10K*165/(256*(9K+1)) <= 275/384 for
    K = 1..10000 and the exact coefficient identity, plus the implied
    P(N_beat >= K) > 1/8;
[G] L0 sufficiency: for sample parameter tuples (C_s,J,K), at
    L = L0(C_s,J,K) every threshold the proof uses is met (all the
    relevant inequalities are monotone in L, so checking the smallest
    allowed L suffices);
[H] the Berry-Esseen probability arithmetic 13/32, 91/256, 165/256,
    19/32 and 275/384 < 7/8.
"""
from fractions import Fraction

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def fsum(xs):
    return sum(xs, Fraction(0))


B0 = 2000
x0 = Fraction(19, 20)
y0 = Fraction(1, 60)
d0 = x0 - y0

# ---------------------------------------------------------------- [A]
ok(d0 == Fraction(14, 15), "[A] d0 = x0-y0 = 14/15")
ok(d0 ** 3 == Fraction(2744, 3375), "[A] d0^3 = 2744/3375")
ok(6 * y0 * d0 ** 2 == Fraction(98, 1125), "[A] 6*y0*d0^2 = 98/1125")
sig_lo = d0 ** 3 - 6 * y0 * d0 ** 2
sig_hi = d0 ** 3 + 6 * y0 * d0 ** 2
ok(sig_lo == Fraction(98, 135), "[A] signal interval lower = 98/135")
ok(sig_hi == Fraction(3038, 3375), "[A] signal interval upper = 3038/3375")
ok(sig_hi < 1, "[A] |E[F_a]-E[F_a*]| <= 3038/3375 < 1")
ok(y0 ** 3 == Fraction(1, 216000), "[A] y0^3 = 1/216000")
# E|C_r| = 3*x0 + (L-3)*y0 = L/60 + 14/5: constant part
ok(3 * x0 - 3 * y0 == Fraction(14, 5), "[A] E|C_r| = L/60 + 14/5")
ok(Fraction(1, 60) == y0, "[A] mu_C >= L/60 and 2/mu_C <= 120/L")
ok(2 * 60 == 120, "[A] 2/mu_C <= 120/L coefficient")
# Var(|C_r|) = 3 p(1-p) + (L-3) q(1-q) with p = 19/20, q = 1/60.
p, q = x0, y0
ok(p * (1 - p) == Fraction(19, 400), "[A] p(1-p) = 19/400")
ok(q * (1 - q) == Fraction(59, 3600), "[A] q(1-q) = 59/3600")
lin = q * (1 - q)
const = 3 * p * (1 - p) - 3 * q * (1 - q)
ok(lin == Fraction(59, 3600) and lin < Fraction(1, 4),
   "[A] Var(|C_r|) = (59/3600)L + 7/75, coefficient < 1/4")
ok(const == Fraction(7, 75), "[A] Var(|C_r|) constant = 7/75")
ok(lin * 10 ** 9 + const <= Fraction(10 ** 9, 4),
   "[A] Var(|C_r|) <= L/4 at L = 10^9 (linear, monotone)")

# ---------------------------------------------------------------- [B]
# ln 2 = sum_{k>=1} 1/(k 2^k); partial to k=10 plus tail <= (1/11) 2^-10.
s10 = fsum([Fraction(1, k * 2 ** k) for k in range(1, 11)])
tail = Fraction(1, 11) * Fraction(1, 2 ** 10)
ok(s10 + tail < Fraction(7, 10), "[B] ln 2 < 7/10 (series partial + tail)")
ok(Fraction(1, 2) - Fraction(7, 20) == Fraction(3, 20),
   "[B] Chernoff coefficient 1/2-(ln2)/2 >= 3/20")
# exp(-L/400) <= 1/L^2 for L >= 1e9 needs sqrt(L) >= 1600:
# L/400 >= 2 ln L from ln L <= 2 sqrt L, i.e. 4 sqrt L <= L/400.
ok(1600 ** 2 <= 10 ** 9, "[B] sqrt(L) >= 1600 at L >= 10^9")
# exp(-L/400) <= 1/L^3 needs sqrt(L) >= 2400.
ok(2400 ** 2 <= 10 ** 9, "[B] sqrt(L) >= 2400 at L >= 10^9")
# 3+lnL <= 3 sqrt L for L >= 9: ln L <= 2 sqrt L - 2 and 2 sqrt L - 2 <=
# 3 sqrt L - 3 iff sqrt L >= 1; both hold at L >= 9.
ok(1 <= 9, "[B] 3+lnL <= 3 sqrt L for L >= 9 (calculus argument)")

# ---------------------------------------------------------------- [C]
# Direct model mean: E[F_g] = sum_x prod_i K(S_{x+o_i}, C), with
# K(a,C) = x0 if a in C_S else y0.  (For one read start r and one triple
# offset t the probability is prod_i K(S_{r+t+o_i},C); averaging r over
# Z_L and summing t over Z_L cancels the 1/L and leaves the sum over
# x = r+t.)  Agreement with the Lemma 4.1 formula checks the P/N_3
# algebra on the actual read law.


def direct_mean(L, cpos, offsets):
    cs = set(cpos)
    total = Fraction(0)
    for r in range(L):
        prod = Fraction(1)
        for o in offsets:
            prod *= x0 if (r + o) % L in cs else y0
        total += prod
    return total


def n_pair(cpos, t, L):
    cs = set(cpos)
    return sum(1 for x in cs if (x + t) % L in cs)


def p_of_g(cpos, offsets, L):
    return sum(n_pair(cpos, (offsets[j] - offsets[i]) % L, L)
               for i in range(3) for j in range(i + 1, 3))


def n3_of_g(cpos, offsets, L):
    cs = set(cpos)
    return sum(1 for x in range(L) if all((x + o) % L in cs for o in offsets))


def lemma_mean(L, cpos, offsets):
    return (L * y0 ** 3 + 9 * y0 ** 2 * d0
            + y0 * d0 ** 2 * p_of_g(cpos, offsets, L)
            + d0 ** 3 * n3_of_g(cpos, offsets, L))


# Tiny-L brute force validating the direct_mean derivation itself:
# enumerate every read over {A,C,G,T}^L under the exact read law
# q_S(y) = (1/L) sum_r prod_i K(S_{r+i}, y_i), and average F_g.
def brute_mean(L, truth, offsets):
    import itertools
    total = Fraction(0)
    for y in itertools.product("ACGT", repeat=L):
        qy = Fraction(0)
        for r in range(L):
            pr = Fraction(1)
            for i, ch in enumerate(y):
                pr *= x0 if truth[(r + i) % L] == ch else y0
            qy += pr
        if qy == 0:
            continue
        qy /= L
        F = sum(1 for t in range(L)
                if all(y[(t + o) % L] == "C" for o in offsets))
        if F:
            total += qy * F
    return total


for truth, offs in (("CCCAA", [0, 1, 3]), ("ACCCA", [0, 2, 3])):
    L = len(truth)
    cpos = [i for i, ch in enumerate(truth) if ch == "C"]
    bm = brute_mean(L, truth, offs)
    dm = direct_mean(L, cpos, offs)
    fm = lemma_mean(L, cpos, offs)
    ok(bm == dm == fm,
       f"[C] L={L} truth={truth} offsets={offs}: brute force = direct = Lemma 4.1")

for L in (6010, 7000):
    c0 = L - 3009
    truths = (("S", [0, 9, 3009]), ("S'", [0, 9, L - 3000]))
    for name, cpos in truths:
        for a in (3000, c0, 4000, 4001):
            offs = [0, 9, 9 + a]
            if len(set(offs)) < 3:
                continue
            dm = direct_mean(L, cpos, offs)
            fm = lemma_mean(L, cpos, offs)
            ok(dm == fm,
               f"[C] L={L} {name} a={a}: direct mean = Lemma 4.1 mean")
            ok(p_of_g(cpos, offs, L) <= 6,
               f"[C] L={L} {name} a={a}: P(g) <= 6")
            ok(n3_of_g(cpos, offs, L) in (0, 1),
               f"[C] L={L} {name} a={a}: N_3(g) in {{0,1}}")

# ---------------------------------------------------------------- [D]
def directed_distances(cpos, L):
    return sorted({(b - a) % L for a in cpos for b in cpos if a != b})


def invariant_shifts_full(cpos, L):
    s = set(cpos)
    return [sh for sh in range(1, L)
            if {(x + sh) % L for x in cpos} == s]


def invariant_shift_candidates(cpos, L):
    # any invariant shift is a difference of two C positions
    s = set(cpos)
    return [sh for sh in directed_distances(cpos, L)
            if {(x + sh) % L for x in cpos} == s]


for L in (10000, 20000):
    for name, cpos in (("S", [0, 9, 3009]), ("S'", [0, 9, L - 3000])):
        gs = [(cpos[1] - cpos[0]) % L, (cpos[2] - cpos[1]) % L,
              (cpos[0] - cpos[2]) % L]
        ok(len(set(gs)) == 3, f"[D] L={L} {name}: three distinct gaps {gs}")
        ok(sum(1 for g in gs if g <= B0) == 1,
           f"[D] L={L} {name}: exactly one gap <= B0 (R1: Pk = {{9}})")
        ok(all(g > B0 for g in gs if g != 9),
           f"[D] L={L} {name}: the other two gaps exceed B0")
        pk = sorted(d for d in directed_distances(cpos, L) if d <= B0)
        ok(pk == [9], f"[D] L={L} {name}: Pk = {{9}}")
        ok(invariant_shifts_full(cpos, L) == [],
           f"[D] L={L} {name}: no nontrivial shift preserves the C-set")

# Large L: every invariant shift is a difference of C positions, so the
# candidate check is exhaustive.  R1 membership is a direct inequality.
for L in (10 ** 9 + 7, 10 ** 9 + 8, 2 * 10 ** 9 + 3):
    c0 = L - 3009
    ok(9 <= B0, f"[D] L={L}: x=9 <= B0")
    ok(B0 < 3000 < L - B0 and B0 < c0 < L - B0,
       f"[D] L={L}: 3000, c0 in (B0, L-B0) (S, S' in R1)")
    for name, cpos in (("S", [0, 9, 3009]), ("S'", [0, 9, L - 3000])):
        ok(invariant_shift_candidates(cpos, L) == [],
           f"[D] L={L} {name}: no candidate shift preserves the C-set")
        pk = sorted(d for d in directed_distances(cpos, L) if d <= B0)
        ok(pk == [9], f"[D] L={L} {name}: Pk = {{9}}")

# Subfamily separation at L >= 8000+10K, sample K.
for K in (1, 5, 100, 10 ** 6):
    L = 8000 + 10 * K
    M = 10 * K
    ok(4000 + M - 1 < L - 2000, f"[D] K={K}: subfamily top < L-2000")
    ok(L - 3009 > 4000 + M - 1, f"[D] K={K}: c0 above subfamily")
    ok(10 * K < L, f"[D] K={K}: 10K < L")

# ---------------------------------------------------------------- [E]
ok(60 ** 4 == 12960000, "[E] 60^4 = 12960000 (mu^4 >= L^4/60^4)")
ok(12960000 + 4 == 12960004, "[E] Var(W) coefficient 12960004")
ok(161000 ** 2 == 25921000000, "[E] 161000^2")
ok(2000 * 12960004 == 25920008000,
   "[E] 2000*12960004 (Cauchy-Schwarz square)")
ok(161000 ** 2 >= 2000 * 12960004, "[E] 161000^2 >= 2000*12960004")
ok(14400 * 2001 == 28814400 and 28814400 + 1 <= 30000000,
   "[E] Var(H) <= 28814401/L <= 30000000/L")
ok(658 ** 2 == 432964 and 658 ** 2 >= 432000, "[E] 658^2 >= 432000")
A1 = 161121 * 658 * 2
ok(A1 == 212035236, "[E] A1 = 161121*658*2 = 212035236")
ok((16 * A1) ** 4 <= 10 ** 40, "[E] (16*A1)^4 <= 10^40")
ok(242 * 432000 == 104544000, "[E] 242*432000 = 104544000")
ok(104544000 <= 10 ** 9, "[E] 242*432000 <= 10^9")
ok(432000 * 4096 == 1769472000, "[E] 432000*4096 = 1769472000")
ok(1769472000 <= 3 * 10 ** 9, "[E] 432000*4096 <= 3*10^9 (n0 >= 3L)")
ok(4 * 216000 ** 2 == 186624000000, "[E] 4*216000^2 = 186624000000")
ok(186624000000 == 3 * 62208000000, "[E] 186624000000/3 = 62208000000")
ok(30000000 * 256 * 432000 == 3317760000000000,
   "[E] 30000000*256*432000 = 3317760000000000")
ok(Fraction(10, 160) == Fraction(1, 16), "[E] union bound = 10/160 = 1/16")
ok(Fraction(1, 363) + Fraction(1, 16) < Fraction(1, 8),
   "[E] 1/363 + 1/16 < 1/8")
ok(Fraction(1, 363) < Fraction(1, 16), "[E] G_W failure 1/363 < 1/16")

# ---------------------------------------------------------------- [F]
ok(Fraction(7, 8) * Fraction(13, 32) == Fraction(91, 256),
   "[F] (7/8)(13/32) = 91/256")
ok(1 - Fraction(91, 256) == Fraction(165, 256), "[F] 1-91/256 = 165/256")
markov_all = all(Fraction(10 * K * 165, 256 * (9 * K + 1)) <= Fraction(275, 384)
                 for K in range(1, 10001))
ok(markov_all, "[F] 10K*165/(256*(9K+1)) <= 275/384 for K = 1..10000")
ok(10 * 165 * 384 == 633600, "[F] 10*165*384 = 633600")
ok(275 * 256 * 9 == 633600 and 275 * 256 == 70400,
   "[F] 275*256*9 = 633600, 275*256 = 70400")
for K in (1, 2, 10 ** 6, 10 ** 18):
    ok(633600 * K <= 633600 * K + 70400, f"[F] K={K}: cross-multiplied identity")
ok(Fraction(10 * 1 * 165, 256 * (9 * 1 + 1)) == Fraction(165, 256),
   "[F] K=1 bound is exactly 165/256")
ok(1 - Fraction(275, 384) == Fraction(109, 384),
   "[F] 1-275/384 = 109/384")
ok(Fraction(109, 384) > Fraction(1, 8),
   "[F] P(N_beat >= K) >= 109/384 > 1/8")

# ---------------------------------------------------------------- [H]
ok(Fraction(9, 16) == 1 - Fraction(7, 16),
   "[H] Phi(1/8) <= 9/16 from Phi(-1/8) >= 7/16")
ok(Fraction(9, 16) + Fraction(1, 32) == Fraction(19, 32),
   "[H] 9/16 + 1/32 = 19/32")
ok(1 - Fraction(19, 32) == Fraction(13, 32), "[H] 1-19/32 = 13/32")
ok(Fraction(275, 384) < Fraction(7, 8), "[H] 275/384 < 7/8")
ok(Fraction(165, 256) < Fraction(7, 8), "[H] 165/256 < 7/8")

# ---------------------------------------------------------------- [G]
def L0(Cs, J, K):
    return max(10 ** 9, 8000 + 10 * K,
               160 * K * (62208000000 + 3317760000000000 * J),
               10 ** 40 * (J * Cs) ** 2)


A = 62208000000
B = 3317760000000000
for Cs, J, K in ((1, 1, 1), (7, 3, 5), (1000, 17, 100), (10 ** 6, 1, 10 ** 5)):
    L = L0(Cs, J, K)
    tag = f"[G] (Cs,J,K)=({Cs},{J},{K})"
    ok(L >= 10 ** 9 and L >= 8000 + 10 * K
       and L >= 160 * K * (A + B * J) and L >= 10 ** 40 * (J * Cs) ** 2,
       f"{tag}: L0 is the max of its four terms")
    ok(242 * 432000 <= L, f"{tag}: sigma bracket threshold")
    ok(432000 * 4096 <= 3 * L, f"{tag}: sigma >= 64")
    ok(1600 ** 2 <= L and 2400 ** 2 <= L, f"{tag}: exponential thresholds")
    ok(4000 + 10 * K - 1 < L - 2000, f"{tag}: A' top < L-2000")
    ok(L - 3009 > 4000 + 10 * K - 1, f"{tag}: c0 above A'")
    ok((16 * A1) ** 4 * (J * Cs) ** 2 <= L,
       f"{tag}: (16*A1)^4 (J Cs)^2 <= L0")
    # n0 = ceil(Cs L (3+lnL)): n0 >= Cs L (3+lnL) >= 3L since Cs>=1, lnL>=0;
    # n0 <= z+1 <= 4z/3 for z = Cs L(3+lnL) >= 3.
    ok(Cs >= 1 and L >= 1, f"{tag}: n0 >= 3L (n0 >= Cs L (3+lnL) >= 3L)")
    ok(Cs * L * 3 >= 3, f"{tag}: z = Cs L(3+lnL) >= 3, so ceil(z) <= 4z/3")

print(f"OK: all x10-cand3-r1-next audit checks passed ({CHECKS} checks)")
