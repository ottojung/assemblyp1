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
ok(C_hi < Fraction(5032, 1000), "C(1/8) = 6 ln2 / ln(16/7) < 5.032")
print("    NUMERIC C(1/8) in [%.6f, %.6f]" % (float(C_lo), float(C_hi)))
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
section("[F] partial guard constants (h >= 2L)")
ok(Fraction(3, 32) - Fraction(19, 400) == Fraction(37, 800), "3/32 - 19/400 = 37/800")
ok(all(2 * (h - L) >= h - 1 for L in range(2, 200) for h in range(2 * L, 3 * L + 1)),
   "(h-L)/(h-1) >= 1/2 for 2L <= h, L <= 199 (algebra: 2(h-L) >= h-1 iff h >= 2L-1)")
ok(all(p * (1 - p) >= Fraction(3, 16) for p in [Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)]),
   "p(1-p) >= 3/16 on [1/4,3/4] (checked at the corners of the two monotone pieces)")
C_G = 2 ** 28
C_0 = 2 ** 28
tau2 = Fraction(36) * Fraction(5, 100) / (C_0 * 16 * Fraction(1, 52500) * 3)
ok(tau2 <= (Fraction(37, 800)) ** 2, "tau^2 <= (37/800)^2 at C_0 = 2^28 (soundness gap half)")
# completeness Bernstein exponent: n tau^2 / (8 mu4) with mu4 <= 3V^2+V, V = 0.0475 L
for Lv in (2, 3, 10, 100):
    V = Fraction(19, 400) * Lv
    ntau2 = Fraction(18, 10) * Lv ** 3
    expo = ntau2 / (8 * (3 * V * V + V))
    ok(expo >= 14, f"L={Lv}: completeness Bernstein exponent 1.8L^3/(8 mu4) = {float(expo):.2f} >= 14")
# centering term exponent (Bernstein on Xbar) at L = 2
n_min = C_G * 2 * (3 + 2)  # n >= C_G L (u+ln L) >= C_G*2*5 for u>=3, ln 2 <= 1
# centering term: need |Xbar-mu| <= sqrt(tau/2); Bernstein exponent
#   n*(tau/2) / (2(V + L*sqrt(tau/2)/3)) at L = 2, V <= 19/400*2, sqrt(tau/2) <= 1/400
tau2_comp = Fraction(36) * 2 * 2 * Fraction(5, 100) / n_min  # tau^2 = 36 L^2 *0.05L/n
ok(tau2_comp / 2 <= Fraction(1, 400) ** 2, "sqrt(tau/2) <= 1/400 at L=2, n >= C_G L(u+ln L)")
expo_c = n_min * (tau2_comp / 2) / (2 * (Fraction(19, 400) * 2 + 2 * Fraction(1, 400) / 3))
ok(expo_c >= 18, f"centering Bernstein exponent {float(expo_c):.3g} >= 18 at L=2")
# soundness exponent: n tau''^2/(2(2L^3 + L^2 tau''/3)), tau'' >= 37L/1600
for Lv in (2, 10, 100):
    taup = Fraction(37, 1600) * Lv
    nn = C_0 * 16 * Fraction(1, 52500) * Lv ** 3 * 3
    expo = nn * taup * taup / (2 * (2 * Lv ** 3 + Lv * Lv * taup / 3))
    ok(expo >= 100, f"L={Lv}: soundness Bernstein exponent {float(expo):.3g} >= 100")

# ------------------------------------------------------------ [G] composition
section("[G] composition bookkeeping")
ok(2 ** 4148 < 2 ** 4149, "2^4148 < 2^4149")
ok(125 * (14 * 10 ** 12) < 2 ** 4148, "125 * 1.4e13 < 2^4148")
ok(125 * (24 * 10 ** 11) < 2 ** 4148, "125 * 2.4e12 < 2^4148")
ok(125 * (3 * 10 ** 13) < 2 ** 4148, "125 * 3e13 < 2^4148")

print()
if FAIL:
    print("FAILED:", len(FAIL))
    sys.exit(1)
print("OK: all full-read B=L guard2 checks passed")
