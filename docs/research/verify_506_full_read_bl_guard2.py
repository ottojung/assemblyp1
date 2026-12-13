#!/usr/bin/env python3
"""Exact finite verifier for docs/research/full-read-bl-guard2-506.md.

Standard library only.  Exact Fraction/integer arithmetic for every decision.
Decimal logarithms (correctly rounded at 80 digits) are used only to display
values and to compare KL sums with an explicit error budget; those lines are
labelled NUMERIC in the note.  No randomness, no binary floating point in any
decision.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from collections import defaultdict
import sys

AL = "ACGT"
getcontext().prec = 80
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
    """Decimal ln of a positive Fraction (correctly rounded at 80 digits)."""
    return (Decimal(fr.numerator) / Decimal(fr.denominator)).ln()


def kl_num(P, Q):
    """KL(P||Q) in Decimal with rigorous error budget 10^-60; requires Q>0 on supp P."""
    tot = Decimal(0)
    for x, p in P.items():
        if p:
            tot += dec(p) * (ln_dec(p) - ln_dec(Q[x]))
    return tot


def ln_bracket(x, terms=40):
    """Rigorous rational bracket [lo,hi] for ln((1+x)/(1-x)), 0<x<1, atanh series."""
    # 2 atanh(x) = 2 sum_{k odd} x^k/k ; odd terms decrease by factor x^2
    lo = Fraction(0)
    xk = x
    k = 1
    for _ in range(terms):
        lo += xk / k
        xk *= x * x
        k += 2
    tail = (xk / k) / (1 - x * x)
    return 2 * lo, 2 * (lo + tail)


def ln2_bracket():
    return ln_bracket(Fraction(1, 3))


# ---------------------------------------------------------------- [A] channel
section("[A] channel constants")
K = {}
for a in AL:
    for b in AL:
        K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
ok(all(sum(K[(a, b)] for b in AL) == 1 for a in AL), "K row sums to 1")
M = {}
for a in AL:
    for b in AL:
        M[(a, b)] = Fraction(59, 56) if a == b else Fraction(-1, 56)
ok(all(sum(K[(y, a)] * M[(y, c)] for y in AL) == (1 if a == c else 0)
       for a in AL for c in AL), "K M = I on the 4-letter simplex")
ok(all(56 * M[(a, b)] == (59 if a == b else -1) for a in AL for b in AL),
   "Mtilde = 56 M has entries 59 diagonal, -1 off")
lam = Fraction(14, 15)
ok(lam == 1 - Fraction(4, 3) * Fraction(1, 20), "lambda = 1 - eps*4/3 = 14/15")

# ------------------------------------------------------------ [B] two-point
section("[B] two-point information constants")
delta = Fraction(1, 8)
ok(1 - (1 - 2 * delta) ** 2 == Fraction(7, 16), "1-(1-2 delta)^2 = 7/16 at delta = 1/8")
l2lo, l2hi = ln2_bracket()
ok(Fraction(693147, 1000000) < l2lo and l2hi < Fraction(693148, 1000000),
   "rigorous ln 2 bracket inside (0.693147, 0.693148)")
# ln(16/7) = ln 2 + ln(8/7) = ln 2 + 2 atanh(1/15)
a_lo, a_hi = ln_bracket(Fraction(1, 15))
l167_lo = l2lo + a_lo
l167_hi = l2hi + a_hi
C_lo = 6 * l2lo / l167_hi
C_hi = 6 * l2hi / l167_lo
ok(C_hi < Fraction(5032, 1000), "C_ML(1/8) = 6 ln2 / ln(16/7) < 5.032")
print("    NUMERIC C_ML(1/8) in [%.6f, %.6f]" % (float(C_lo), float(C_hi)))
Cs_lo = 4 * l2lo / l167_hi
Cs_hi = 4 * l2hi / l167_lo
ok(Cs_hi < Fraction(3354, 1000), "C_s(1/8) = 4 ln2 / ln(16/7) < 3.354")
print("    NUMERIC C_s(1/8) in [%.6f, %.6f]" % (float(Cs_lo), float(Cs_hi)))
# Pinsker form used in the note: n KL >= 2(1-2delta)^2
ok(2 * (1 - 2 * delta) ** 2 == Fraction(9, 8), "Pinsker two-point constant 2(1-2delta)^2 = 9/8 at delta=1/8")

# --------------------------------------------------- [C] exact read-law KL
section("[C] exact full read-law KL, two-run pairs, L = 4..8")
# q_S(y) = A_y / (h * 180^L) with A_y = sum_w 19^{m_w(y)} 3^{L-m_w(y)}.
# KL(q_S||q_T) = sum_y p_y ln( (A_y * L) / (B_y * h) ), p_y = A_y/(h*180^L).


def windows(S, L):
    h = len(S)
    return [tuple(S[(r + j) % h] for j in range(L)) for r in range(h)]


def int_weights(S, L):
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


def full_kl(S, T, L):
    h = len(S)
    AS = int_weights(S, L)
    AT = int_weights(T, L)
    D = 60 ** L
    tot = Decimal(0)
    for y, A in AS.items():
        B = AT[y]
        assert A > 0 and B > 0
        p = Fraction(A, h * D)
        ratio = Fraction(A * len(T), B * h)
        tot += dec(p) * ln_dec(ratio)
    return tot, all(AT[y] > 0 for y in AS)


small = {}
for L in range(4, 9):
    S = "A" * 2 + "C" * (L - 1)
    T = "A" * 2 + "C" * (L - 2)
    ok(len(S) == L + 1 and len(T) == L, f"L={L}: |S| = L+1, |T| = L")
    ok(len({tuple(S[(r + j) % len(S)] for j in range(len(S) - 1)) for r in range(len(S))}) == len(S),
       f"L={L}: S primitive with singleton L-fibre (all (L-1)-mers distinct)")
    ok(len({tuple(T[(r + j) % len(T)] for j in range(len(T) - 1)) for r in range(len(T))}) == len(T),
       f"L={L}: T primitive with singleton L-fibre")
    kl, supp = full_kl(S, T, L)
    kl_rev, supp_rev = full_kl(T, S, L)
    small[L] = kl
    ok(supp, f"L={L}: support of q_S inside support of q_T")
    ok(supp_rev, f"L={L}: support of q_T inside support of q_S")
    ok(kl > 0 and kl_rev > 0, f"L={L}: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0")
    print("    NUMERIC L=%d KL(S||T) = %.6f  KL(T||S) = %.6f  L^2 KL = %.3f"
          % (L, float(kl), float(kl_rev), float(kl) * L * L))

# count marginal (exact Fractions) and data-processing check
def count_law_two_run(h, R, L, letter):
    cc = defaultdict(Fraction)
    for r in range(h):
        c = 0
        for j in range(L):
            x = "A" if ((r + j) % h) < R else "C"
            if x == letter:
                c += 1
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
    P = count_law_two_run(L + 1, 2, L, "A")
    Q = count_law_two_run(L, 2, L, "A")
    ok(all(Q[x] > 0 for x, p in P.items() if p), f"L={L}: count support inclusion")
    kc = kl_num(P, Q)
    ok(kc <= small[L] + Decimal(10) ** -50,
       f"L={L}: KL(count) <= KL(full) (data processing, margin > 1e-50)")
    print("    NUMERIC L=%d count KL = %.6f  full KL = %.6f" % (L, float(kc), float(small[L])))

# ------------------------------------------------------- [D] L = 400 anchor
section("[D] L = 400 anchor pair: exact letter-count marginal KL")
L = 400
a = 9
PS = count_law_two_run(L + 1, a, L, "A")
PT = count_law_two_run(L, a, L, "A")
ok(all(PT[x] > 0 for x, p in PS.items() if p), "count support of q_S inside that of q_T")
ok(any(PS[x] != PT.get(x, 0) for x in PS), "count laws differ exactly (=> KL > 0)")
klA = kl_num(PS, PT)
ok(klA > 0, "KL_A > 0")
print("    NUMERIC L=400 KL_A = %.8e   L^2 KL_A = %.4f" % (float(klA), float(klA) * L * L))
PS2 = count_law_two_run(L + 1, a, L, "C")
PT2 = count_law_two_run(L, a, L, "C")
ok(all(PT2[x] > 0 for x, p in PS2.items() if p), "C: count support inclusion")
klC = kl_num(PS2, PT2)
print("    NUMERIC L=400 KL_C = %.8e   L^2 KL_C = %.4f" % (float(klC), float(klC) * L * L))
# the pairwise test at this instance
n_pair = (Decimal(3) + Decimal(2).ln()) / klA
print("    NUMERIC count-based pairwise requirement <= (u+ln2)/KL_A = %.4e u" % float(n_pair / 3))
ok(n_pair / 3 <= Decimal(29600), "pairwise requirement per u <= 2.96e4 at u = 3 (repaired)")
ok(n_pair / 3 > Decimal(24000), "the old 2.4e4 display is false at u = 3")
ok(n_pair <= Decimal(25) * Decimal(3690), "pairwise requirement at L=400 is <= 25 N* (N* >= 3690)")

# ------------------------------------ [E] rotation-offset decomposition
section("[E] rotation-offset decomposition and cyclic-spectrum blindness")


def noisy_law(S, L):
    h = len(S)
    ws = windows(S, L)
    law = defaultdict(Fraction)
    for y in product(AL, repeat=L):
        p = Fraction(0)
        for w in ws:
            q = Fraction(1)
            for j in range(L):
                q *= K[(w[j], y[j])]
            p += q
        law[y] = p / h
    return law


for L in (5, 6, 7):
    h = L + 1
    for a in range(2, L - 1):
        S = "A" * a + "C" * (h - a)
        T = "A" * a + "C" * (L - a)
        ws = ["".join(w) for w in windows(S, L)]
        expect = ["C" * m + "A" * a + "C" * (L - a - m) for m in range(L - a + 1)]
        expect += ["A" * (a - 1 - x) + "C" * (L - a + 1) + "A" * x for x in range(a)]
        ok(sorted(ws) == sorted(expect),
           f"L={L} a={a}: window multiset of S = C-start rotations of T + all U-rotations")
        pS = defaultdict(Fraction)
        for w in ws:
            pS[w] += Fraction(1, h)
        pT = defaultdict(Fraction)
        for w in ["".join(z) for z in windows(T, L)]:
            pT[w] += Fraction(1, L)
        ok(pS != pT, f"L={L} a={a}: p_S != p_T exactly (=> q_S != q_T)")


def cyc_spec(y, k):
    L = len(y)
    return tuple(sorted(tuple(y[(r + j) % L] for j in range(k)) for r in range(L)))


ok(all(cyc_spec(y, k) == cyc_spec(y[1:] + y[:1], k)
       for Lw in (4, 5) for y in ["".join(x) for x in product(AL, repeat=Lw)]
       for k in range(1, Lw + 1)), "cyclic k-spectrum invariant under rotation (all words L<=5)")

# ----------------------------------------------------------------- [F] constants
section("[F] partial guard constants (h >= 2L), re-repaired after b68bf2b")
# Lemma 3.1(2): Var(X_a) - 19L/400 >= (7/90) L/h at h >= 2L
ok(Fraction(196, 225) * Fraction(1, 4) * Fraction(1, 2) - Fraction(112, 3600) == Fraction(7, 90),
   "margin coefficient -112/3600 + (196/225)(1/4)(1/2) = 7/90")
ok(all(2 * (h - L) >= h - 1 for L in range(2, 200) for h in range(2 * L, 3 * L + 1)),
   "(h-L)/(h-1) >= 1/2 for 2L <= h, L <= 199 (algebra: 2(h-L) >= h-1 iff h >= 2L-1)")
C_G = 2 ** 28
C_0 = 2 ** 28
c_B = Fraction(1, 52500)
# N1: tau_{n,u}^2 = 1.8 L^3 u/n; at n >= C_0 c_B h^4 u/L the u cancels
tau2_coef = Fraction(18, 10) / (C_0 * c_B)
ok(tau2_coef <= Fraction(188, 10000) ** 2,
   "tau <= 0.0188 L^2/h^2 at C_0 = 2^28, c_B = 1/52500 (u cancels)")
ok(Fraction(188, 10000) * Fraction(1, 2) == Fraction(94, 10000),
   "tau <= 0.0094 L/h for h >= 2L (L/h <= 1/2)")
# N2: the correct deviation with the u-dependent threshold
kprime = Fraction(7, 90) - Fraction(94, 10000)
ok(kprime == Fraction(3077, 45000), "7/90 - 0.0094 = 3077/45000")
ok(kprime / 2 < Fraction(1, 28),
   "k'/2 = 3077/90000 < 1/28: the old tau'' >= L/28 is false at h = 2L")
# exact margin counterexample: L = 10, h = 20, S = A^19 C in C_506
Lv, hv = 10, 20
pa = Fraction(19, 20)
Vc = Fraction(Lv) * pa * (1 - pa) * Fraction(hv - Lv, hv - 1)
VarX = Fraction(59 * Lv, 3600) + Fraction(112, 3600) * Lv * pa + Fraction(196, 225) * Vc
margin = VarX - Fraction(19 * Lv, 400)
ok(margin == Fraction(91, 450),
   "L=10,h=20,S=A^19C: exact margin Var(X_A) - 19L/400 = 91/450")
ok(margin < Fraction(Lv, 28), "91/450 < L/28 = 10/28: the old deviation display is refuted")
ws10 = ["".join(w) for w in windows("A" * 19 + "C", 10)]
ok(sum(1 for w in ws10 if "C" in w) == 10, "A^19 C: exactly L = 10 windows contain a C")
ok(sum(w.count("C") for w in ws10) == 10,
   "A^19 C: C-incidence 10 = L c_C forces c_C = 1")
ok(sum(1 for w in ws10 if w == "A" * 10) == 10,
   "A^19 C: A^10 has multiplicity 10 = h - L, forcing h' = h")
# Lemma 3.1(4)
ok(all(Fraction(22, 10) * L ** 3
       - 8 * (3 * Fraction(19, 400) ** 2 * L ** 2 + Fraction(19, 400) * L + Fraction(1, 4) * L ** 3) >= 0
       for L in range(2, 200)),
   "mu4 <= 2.2 L^3 for L = 2..199")
ok(Fraction(11, 5) * 8 - Fraction(1083, 20000) * 4 - Fraction(19, 50) * 2 > 0, "f(2) > 0")
ok(Fraction(33, 5) * 4 - Fraction(1083, 10000) * 2 - Fraction(19, 50) > 0,
   "f'(2) > 0 and f''(L) = 1.2L - 0.1083 > 0 for L >= 2")
ok(Fraction(191, 720) <= Fraction(27, 100), "Var(X_a) <= 191L/720 <= 0.27 L")
# soundness: tau'' >= k' L/h; 8(mu4 + (L^2+Var)tau''/6) <= 8 L^3 (2.2 + 1.135 k'/12)
den = 8 * (Fraction(22, 10) + Fraction(1135, 1000) * kprime / 12)
coef_c = C_0 * c_B * kprime ** 2 / den
ok(coef_c >= Fraction(4, 3),
   "centred coefficient C_0 c_B k'^2/(8(2.2 + 1.135 k'/12)) >= 4/3")
ok(4 * Fraction(4, 3) == Fraction(16, 3),
   "centred exponent >= (4/3)u(h/L)^2 >= 16u/3 (h-monotonicity: h >= 2L)")
coef_s = C_0 * c_B * kprime ** 2 / (4 * den)
ok(coef_s >= Fraction(1, 3), "split coefficient (deviation tau''/2) >= 1/3")
ok(4 * Fraction(1, 3) == Fraction(4, 3), "split exponent >= (1/3)u(h/L)^2 >= 4u/3")
ok(9 * Fraction(4, 3) / 4 == 3,
   "arithmetic only (not a valid split): (9/4)(4/3) = 3 for deviation 3tau''/2 scaling")
ok(Fraction(7, 180) <= Fraction(198, 1000) ** 2, "sqrt(tau''/2) <= sqrt(7/180) <= 0.198")
mean_coef = (C_0 * c_B * kprime / 2) / (2 * (Fraction(27, 100) + Fraction(198, 1000) / 3))
ok(mean_coef >= 260, "mean-term coefficient >= 260")
ok(260 * 8 * 4 == 8320, "mean exponent >= 260u h^3/L >= 260*8uL^2 >= 8320u")
# e >= 2.7 from 1 + 1 + 1/2 + 1/6 + 1/24
ok(1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24) > Fraction(27, 10), "e >= 2.7 > 2")
ok(Fraction(16, 3) * 3 >= 3 + 1, "16u/3 >= u+1 at u >= 3: exp(-16u/3) <= 2^(-u-1)")
ok(8320 * 3 >= 3 + 2, "8320u >= u+2 at u >= 3: 2exp(-8320u) <= 2^(-u-1)")
# N1 completeness: tau^2 <= 1.8 L^2/C_G at n >= C_G L(u + ln L)
sqrt_t_coef = Fraction(82, 1000000)
ok(sqrt_t_coef ** 2 >= Fraction(18, 10) / C_G, "8.2e-5 >= sqrt(1.8/C_G): tau/L <= 8.2e-5")
Cq = sqrt_t_coef / 6
Dq = 3 * Fraction(19, 400) ** 2 + Fraction(19, 400) * sqrt_t_coef / 6
Eq = Fraction(19, 400)
g2 = Fraction(18, 10) * 4 / (8 * (4 * Cq + 2 * Dq + Eq))
ok(g2 >= 14, f"completeness exponent >= 1.8L^2u/(8(C L^2 + D L + E)) >= {float(g2):.3f}u >= 14u")
ok(Dq * 4 + 2 * Eq * 2 > 0, "completeness exponent ratio increasing in L (D L^2 + 2 E L > 0)")
ok(14 * 3 >= 3 + 4, "14u >= u+4 at u >= 3: 16 exp(-14u) <= 2^-u")
# centering: n tau >= 6 L^2 u sqrt(0.05 C_G), sqrt(tau/2) <= sqrt(4.1e-5 L) <= 0.00641 L
ok(Fraction(3663) ** 2 <= Fraction(5, 100) * C_G, "3663 <= sqrt(0.05 C_G)")
ok(Fraction(45, 100) / C_G <= Fraction(41, 1000000) ** 2, "3 sqrt(0.05)/sqrt(C_G) <= sqrt(4.1e-5)")
ok(Fraction(641, 100000) ** 2 >= Fraction(41, 1000000), "0.00641 >= sqrt(4.1e-5)")
ctr = Fraction(10989 * 2) / (Fraction(95, 1000) + Fraction(42734, 10000000) * 2)
ok(ctr >= 10 ** 4,
   f"centering exponent >= 10989 L u/(0.095 + 0.0042734 L) >= {float(ctr):.3g}u >= 1e4")
# the old u-free tau: n tau^2 = 1.8 L^3 is constant in n
V_2 = Fraction(19, 200)
ok(Fraction(18, 10) * 8 / (8 * (3 * V_2 ** 2 + V_2)) < 24,
   "u-free tau: Bernstein asymptote at L=2 is 14.745 < 24 (no u-scaling)")
kold = Fraction(7, 90) - Fraction(545, 100000)
ok(kold == Fraction(13019, 180000), "u-free tau: 7/90 - 0.00545 = 13019/180000")
den_old = 8 * (Fraction(22, 10) + Fraction(1135, 1000) * kold / 12)
ok(C_0 * c_B * kold ** 2 / den_old >= Fraction(3, 2),
   "u-free tau: centred coefficient >= 3/2 (exponent >= 6u)")
ok(C_0 * c_B * kold ** 2 / (4 * den_old) >= Fraction(3, 8),
   "u-free tau: split coefficient >= 3/8 (exponent >= 3u/2)")
p1, p2 = Fraction(19, 20), Fraction(1, 60)
V1, V2 = p1 * (1 - p1), p2 * (1 - p2)
m4_1 = p1 * (1 - p1) * (1 - 3 * p1 * (1 - p1))
m4_2 = p2 * (1 - p2) * (1 - 3 * p2 * (1 - p2))
Vt = V1 + V2
sigmaW2 = m4_1 + m4_2 + 6 * V1 * V2 - Vt ** 2
ok(Fraction(56903, 1000000) <= sigmaW2 <= Fraction(56904, 1000000),
   "L=2, S=AC: sigma_W^2 = 0.056903...")
ok(Fraction(253) <= Fraction(144, 10) / sigmaW2 <= Fraction(254),
   "14.4/sigma_W^2 = 253.06 in [253, 254]")
print("    NUMERIC sigma_W^2 = %.6f  sqrt(14.4/sigma_W^2) = %.2f"
      % (float(sigmaW2), float(Fraction(144, 10) / sigmaW2) ** 0.5))

# Second re-audit at 50c1a65b, Section 2.3: correct tau''/2 split.
# The former 3tau''/2 split is false: with sigma^2 = 10, tau'' = 2,
# S_2 = 15/2 and D = (bar X_a - mu_a)^2 = 1/2, both former "good"
# conditions S_2 > sigma^2 - 3tau''/2 (= 7) and D <= tau''/2 (= 1) hold,
# yet Var_hat = S_2 - D = 7 <= 8 = sigma^2 - tau'' (the bad event).
sig2_ce, taupp_ce, S2_ce, D_ce = Fraction(10), Fraction(2), Fraction(15, 2), Fraction(1, 2)
ok(S2_ce > sig2_ce - 3 * taupp_ce / 2 and D_ce <= taupp_ce / 2
   and S2_ce - D_ce == Fraction(7) and S2_ce - D_ce <= sig2_ce - taupp_ce,
   "counterexample to 3tau''/2 split: S2=15/2 > 7 and D=1/2 <= 1, yet Var_hat=7 <= sigma^2-tau''=8")
ok(sig2_ce - 2 * taupp_ce == Fraction(6),
   "3tau''/2 split would only prove Var_hat > sigma^2-2tau''=6 (does not beat threshold)")
# Correct split containment on a small exact grid:
# {S_2 - D <= sigma^2 - tau''} subset {S_2 <= sigma^2 - tau''/2} union {D > tau''/2}.
grid_ok = True
grid_cases = 0
grid_bad = 0
for sig2_g in [Fraction(i, 2) for i in range(0, 21)]:
    for t_g in [Fraction(i, 2) for i in range(1, 7)]:
        for S2_g in [Fraction(i, 2) for i in range(0, 21)]:
            for D_g in [Fraction(i, 2) for i in range(0, 11)]:
                grid_cases += 1
                if S2_g - D_g <= sig2_g - t_g:
                    grid_bad += 1
                    if not (S2_g <= sig2_g - t_g / 2 or D_g > t_g / 2):
                        grid_ok = False
ok(grid_ok and grid_bad > 0,
   "correct tau''/2 split containment on exact grid (%d cases, %d bad): "
   "{Var_hat <= sigma^2-tau''} subset {S_2 <= sigma^2-tau''/2} union {D > tau''/2}"
   % (grid_cases, grid_bad))
ok(coef_c >= Fraction(4, 3), "re-audit2 check: centred coefficient coef_c >= 4/3")
ok(coef_c / 4 >= Fraction(1, 3),
   "re-audit2 check: split coefficient coef_c/4 >= 1/3 (deviation tau''/2, exponent >= 4u/3)")
ok(mean_coef >= 260, "re-audit2 check: mean-term coefficient >= 260 (exponent >= 8320u)")
ok(Fraction(8320) >= Fraction(4, 3),
   "re-audit2 check: mean exponent 8320u dominates split exponent 4u/3")
# Final union bound: 2exp(-4u/3) + 2exp(-8320u) <= 4exp(-4u/3) <= 2^-u for u >= 3.
# The last step, by cubing, is 64 <= (e^4/8)^u; e >= 27/10 from the check above
# gives (e^4/8) >= (27/10)^4/8 > 6 with cube >= 64, and u >= 3 finishes it.
base_e = Fraction(27, 10) ** 4 / 8
ok(base_e > 6 and base_e ** 3 >= 64,
   "final union bound <= 2^-u for u >= 3: (e^4/8) >= (27/10)^4/8 > 6 and its cube >= 64")

# ------------------------------------------------------------ [G] composition
section("[G] composition bookkeeping")
ok(2 ** 4148 < 2 ** 4149, "2^4148 < 2^4149")
ok(125 * (14 * 10 ** 11) < 2 ** 4148, "125 * 1.4e12 < 2^4148")
ok(125 * (24 * 10 ** 11) < 2 ** 4148, "125 * 2.4e12 < 2^4148")
ok(125 * (3 * 10 ** 13) < 2 ** 4148, "125 * 3e13 < 2^4148")

print()
if FAIL:
    print("FAILED:", len(FAIL))
    sys.exit(1)
print("OK: all full-read B=L guard2 checks passed")
