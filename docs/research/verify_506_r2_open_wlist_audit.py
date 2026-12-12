#!/usr/bin/env python3
"""Independent verifier for the audit of docs/research/r2-open-wlist-506.md.

Written by the auditor of the W* list note (#506 milestone 2, X8'); it imports
no shipped verifier and re-derives every finite claim from the definitions.

Checks, in order:

  A. channel constants (rows, diagonal/off-diagonal form, q0 moments);
  B. the exact read law, in Fraction and integer form, its normalization
     and rotation invariance;
  C. R1: the comparable-reduced-length ratio 2 lambda^4 (max(a,b)/min(a,b))^2;
  D. R2: rotations have equal read laws, and the equal-length and
     letter-matching bounds cover c_W;
  E. R3: the full letter l1 of F_L and T_L is 8/lcm, split 4/lcm + 4/lcm;
  F. R4: the displayed two-point bound is positive while a rotation pair has
     C = 0, and t/(t+ln L) >= 3/(3+ln L) for t >= 3;
  G. exhaustive two-block search at L = 2..7 and equal-frequency search at
     L = 2..5 (all 4^L reads, exact integer window sums, 60-digit Decimal
     Chernoff exponent, no sampling);
  H. the window-variance identity by direct enumeration, and the two-block
     Theta(L^2) variance values;
  I. the lag-pair projection identity, the two-block difference d/lcm, and
     the Corollary 3.3 arithmetic.

Standard library only.  A-F, H and I are exact int/Fraction.  G enumerates
the finite read space exactly but the Chernoff exponent is a transcendental
function of exact rationals, so G is high-precision numeric evidence for the
finite instances, not a proof of any asymptotic statement.
"""

import itertools
import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60

ALPH = "ACGT"
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# --------------------------------------------------------------------------
# channel
# --------------------------------------------------------------------------
LAM = Fraction(14, 15)


def K(a, b):
    """Substitution probability of observing b given truth a (symmetric)."""
    return Fraction(19, 20) if a == b else Fraction(1, 60)


KA = {a: K("A", a) for a in ALPH}

for a in ALPH:
    check(sum(K(a, b) for b in ALPH) == 1, f"channel row {a} sums to one")
    check(K(a, a) == LAM + (1 - LAM) / 4, f"diagonal form at {a}")
    for b in ALPH:
        if b != a:
            check(K(a, b) == (1 - LAM) / 4, f"off-diagonal form at {a},{b}")

for a in ALPH:
    e1 = sum(KA[y] * K(y, a) / KA[y] for y in ALPH)
    check(e1 == 1, f"E_q0 r^{a} = 1")
    e2 = sum(KA[y] * (K(y, a) / KA[y]) ** 2 for y in ALPH)
    check(e2 == (Fraction(46327, 855) if a != "A" else 1),
          f"E_q0 (r^{a})^2")
check(Fraction(46327, 855) <= 55, "second moment <= 55")


# --------------------------------------------------------------------------
# read law
# --------------------------------------------------------------------------
def residual(w, y):
    """R_w(y) = prod_i K(y_i|w_i)/K(y_i|A), exact."""
    r = Fraction(1)
    for wi, yi in zip(w, y):
        r *= K(wi, yi) / K("A", yi)
    return r


def window_sum(W, y):
    """S_W(y) = sum_x R_{W_x}(y), exact."""
    h = len(W)
    L = len(y)
    total = Fraction(0)
    for x in range(h):
        total += residual("".join(W[(x + i) % h] for i in range(L)), y)
    return total


def q0(y):
    r = Fraction(1)
    for yy in y:
        r *= KA[yy]
    return r


def read_law(W, y):
    return q0(y) * window_sum(W, y) / len(W)


def all_reads(L):
    for tup in itertools.product(ALPH, repeat=L):
        yield "".join(tup)


def pair_freq(W, d, a):
    h = len(W)
    return Fraction(sum(1 for x in range(h) if W[x] == a and W[(x + d) % h] == a), h)


def window_num(W, y, pow57):
    """57^L * S_W(y), an integer (57^L R_w(y) = 57^{L + eq - nA})."""
    L = len(y)
    h = len(W)
    tot = 0
    for x in range(h):
        eq = nA = 0
        for i in range(L):
            wi = W[(x + i) % h]
            if wi != "A":
                if y[i] == wi:
                    eq += 1
                elif y[i] == "A":
                    nA += 1
        tot += pow57[L + eq - nA]
    return tot


for W, L in (("AC", 2), ("AAC", 2), ("AACC", 3), ("ACGT", 3)):
    pow57 = [57 ** j for j in range(2 * L + 1)]
    for y in all_reads(L):
        check(window_num(W, y, pow57) == 57 ** L * window_sum(W, y),
              f"integer read-law form for W={W}, y={y}")

for W, L in (("AC", 2), ("AAC", 2), ("ACGT", 3)):
    total = sum(q0(y) * window_sum(W, y) for y in all_reads(L))
    check(total == len(W), f"read-law normalization for {W}, L={L}")

S0 = "AACC"
for shift in range(1, len(S0)):
    R0 = S0[shift:] + S0[:shift]
    check(all(window_sum(S0, y) == window_sum(R0, y) for y in all_reads(3)),
          f"rotation invariance of S_W at shift {shift}")
    check(all(read_law(S0, y) == read_law(R0, y) for y in all_reads(3)),
          f"rotation invariance of q_W at shift {shift}")


# --------------------------------------------------------------------------
# C. R1: comparable reduced lengths
# --------------------------------------------------------------------------
TWO_LAM4 = 2 * LAM ** 4


def ratio_direct(a, b):
    """(2 lambda^4/lcm^2)/(g^2/H^4) at g = 1, coprime a,b."""
    lcm = a * b
    H = max(a, b)
    return (TWO_LAM4 / lcm ** 2) / (Fraction(1) / H ** 4)


def ratio_reduced(a, b):
    return TWO_LAM4 * Fraction(max(a, b) ** 2, min(a, b) ** 2)


for a, b in ((1, 2), (2, 3), (5, 7), (1000, 1001), (3, 11)):
    check(math.gcd(a, b) == 1, f"reduced pair coprime {a},{b}")
    check(ratio_direct(a, b) == ratio_reduced(a, b),
          f"ratio algebra at {a},{b}")

check(ratio_reduced(1000, 1001) < Fraction(102, 100) * TWO_LAM4,
      "comparable a=1000,b=1001 below 1.02 * 2lambda^4")
check(ratio_reduced(1, 1000) > 10 ** 6, "a=1,b=1000 above 10^6")
for L in (2, 3, 5, 12, 100, 400):
    check(math.gcd(L, 2 * L - 1) == 1, f"gcd(L,2L-1)=1 at L={L}")
    check(ratio_reduced(L, 2 * L - 1) == TWO_LAM4 * Fraction((2 * L - 1) ** 2, L ** 2),
          f"two-block ratio formula at L={L}")
    check(ratio_reduced(L, 2 * L - 1) < 8 * TWO_LAM4,
          f"two-block ratio below 8lambda^4 at L={L}")
check(ratio_reduced(1, 2) == 4 * TWO_LAM4, "a=1,b=2 ratio is 8 lambda^4")


# --------------------------------------------------------------------------
# D. R2: rotations and the bounds covering c_W
# --------------------------------------------------------------------------
S1, T1 = "AAC", "ACA"
check(all(read_law(S1, y) == read_law(T1, y) for y in all_reads(2)),
      "rotation pair has identical read laws")
C_W = Fraction(49, 43200)
for L in (400, 401, 1000):
    check(Fraction(98, 225 * (2 * L) ** 2) >= C_W / (L * (2 * L) ** 2),
          f"equal-length lcm covers c_W at L={L}")
    check(TWO_LAM4 / (2 * L) ** 2 >= C_W / (L * (2 * L) ** 2),
          f"letter-matching closure covers c_W at L={L}")
check(all(read_law(S1, y) > 0 for y in all_reads(2)),
      "read laws strictly positive on every read")


# --------------------------------------------------------------------------
# E. R3: full letter l1
# --------------------------------------------------------------------------
def letter_diff(W, V):
    return {a: Fraction(W.count(a), len(W)) - Fraction(V.count(a), len(V))
            for a in ALPH}


for L in (12, 400):
    FL = "A" * (L - 1) + "CGT" + "A" * (L - 3) + "C"
    TL = "A" * L + "CGT" + "A" * (L - 3) + "C"
    check(len(FL) == 2 * L and len(TL) == 2 * L + 1, f"F_L/T_L lengths at L={L}")
    lcm = 2 * L * (2 * L + 1)
    diff = letter_diff(FL, TL)
    check(sum(abs(d) for d in diff.values()) == Fraction(8, lcm),
          f"full letter l1 = 8/lcm at L={L}")
    check(abs(diff["A"]) == Fraction(4, lcm), f"A part 4/lcm at L={L}")
    check(sum(abs(diff[a]) for a in "CGT") == Fraction(4, lcm),
          f"C+G+T part 4/lcm at L={L}")
    check(diff["A"] < 0, f"A difference negative at L={L}")


# --------------------------------------------------------------------------
# F. R4: non-rotation quantifier
# --------------------------------------------------------------------------
for L in (2, 3, 10, 400):
    bound = Decimal(2).ln() / (Decimal(30000) * Decimal(L) * (Decimal(3) + Decimal(L).ln()))
    check(bound > 0, f"displayed lower bound positive at L={L}")
    for t in (3, 4, 10, 100):
        lhs = Decimal(t) / (Decimal(t) + Decimal(L).ln())
        rhs = Decimal(3) / (Decimal(3) + Decimal(L).ln())
        check(lhs >= rhs, f"t/(t+ln L) >= 3/(3+ln L) at L={L}, t={t}")
# algebraic reason: t/(t+c) >= 3/(3+c)  <=>  (t-3)c >= 0 for c > 0.
for c in (Fraction(1), Fraction(7, 3), Fraction(1000)):
    for t in (3, 4, 10, 100):
        check(t * (3 + c) >= 3 * (t + c), f"cross-multiplied monotonicity at t={t}, c={c}")
# A rotation pair has q_S = q_T, hence BC_s = sum_y q_S(y) = 1 and C = 0.
def frac_dec(f):
    return Decimal(f.numerator) / Decimal(f.denominator)


for s in (Fraction(1, 3), Fraction(1, 2), Fraction(4, 5)):
    sD = frac_dec(s)
    bc = sum(frac_dec(read_law(S1, y)) ** (1 - sD)
             * frac_dec(read_law(T1, y)) ** sD for y in all_reads(2))
    check(abs(bc - 1) < Decimal("1e-50"), f"rotation pair BC_s = 1 at s={s}")


# --------------------------------------------------------------------------
# G. exhaustive two-block and equal-frequency search
# --------------------------------------------------------------------------
def groups_for(S, T, L):
    hS, hT = len(S), len(T)
    pow57 = [57 ** j for j in range(2 * L + 1)]
    d = {}
    for y in all_reads(L):
        key = (y.count("A"), window_num(S, y, pow57), window_num(T, y, pow57))
        d[key] = d.get(key, 0) + 1
    return d, hS, hT, pow57


def bc_decimal(d, hS, hT, L, pow57, s):
    sD = Decimal(s)
    den = Decimal(57) ** L
    qpow = {nA: (Decimal(19) / 20) ** nA * (Decimal(1) / 60) ** (L - nA)
            for nA in range(L + 1)}
    tot = Decimal(0)
    for (nA, sS, sT), cnt in d.items():
        a = Decimal(sS) / (den * Decimal(hS))
        b = Decimal(sT) / (den * Decimal(hT))
        tot += Decimal(cnt) * qpow[nA] * (a.ln() * (1 - sD)).exp() * (b.ln() * sD).exp()
    return tot


def chernoff(d, hS, hT, L, pow57, iters=100):
    lo, hi = Decimal("1e-20"), Decimal(1) - Decimal("1e-20")

    def f(s):
        return -bc_decimal(d, hS, hT, L, pow57, s).ln()

    for _ in range(iters):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if f(m1) < f(m2):
            lo = m1
        else:
            hi = m2
    s = (lo + hi) / 2
    return f(s), s


def two_block(L):
    return "A" * L + "C" * L, "A" * L + "C" * L + "A" * (L - 1) + "C" * (L - 1)


def equal_freq(L):
    return "A" * L + "C" * L, "A" * (L + 2) + "C" * (L - 2) + "A" * (L - 2) + "C" * (L + 2)


TWO_BLOCK_C = {
    2: 0.011706570, 3: 0.009577336, 4: 0.007744766,
    5: 0.006468358, 6: 0.005537577, 7: 0.004834158,
}
TWO_BLOCK_OVER_LCM = {
    2: 0.8429, 3: 2.873, 4: 6.072, 5: 10.479, 6: 16.081, 7: 22.875,
}
EQUAL_FREQ_C = {
    2: 0.027720891, 3: 0.070296227, 4: 0.054064584, 5: 0.042825409,
}
EQUAL_FREQ_OVER_LCM = {2: 0.8871, 3: 3.374, 4: 3.460, 5: 3.426}

prev = None
TWO_BLOCK_ROWS = []
for L in range(2, 8):
    S, T = two_block(L)
    g = math.gcd(len(S), len(T))
    lcm = len(S) * len(T) // g
    d, hS, hT, pow57 = groups_for(S, T, L)
    c, s = chernoff(d, hS, hT, L, pow57)
    cf = float(c)
    check(abs(cf - TWO_BLOCK_C[L]) < 1e-6, f"two-block C at L={L}")
    ratio = cf / (L / lcm ** 2)
    check(abs(ratio - TWO_BLOCK_OVER_LCM[L]) < 5e-3,
          f"two-block C/(L/lcm^2) at L={L}")
    check(0 < s < 1, f"two-block maximizing s interior at L={L}")
    if prev is not None:
        check(ratio > prev, f"two-block ratio increasing at L={L}")
    prev = ratio
    TWO_BLOCK_ROWS.append((L, cf, ratio))
    if L >= 3:
        check(ratio > 1, f"two-block ratio above 1 at L={L}")

EQUAL_FREQ_ROWS = []
for L in range(2, 6):
    S, T = equal_freq(L)
    g = math.gcd(len(S), len(T))
    lcm = len(S) * len(T) // g
    d, hS, hT, pow57 = groups_for(S, T, L)
    c, s = chernoff(d, hS, hT, L, pow57)
    cf = float(c)
    check(abs(cf - EQUAL_FREQ_C[L]) < 1e-6, f"equal-frequency C at L={L}")
    ef_ratio = cf / (L / lcm ** 2)
    check(abs(ef_ratio - EQUAL_FREQ_OVER_LCM[L]) < 5e-3,
          f"equal-frequency C/(L/lcm^2) at L={L}")
    EQUAL_FREQ_ROWS.append((L, cf, ef_ratio))

# Cross-check the analytic bounds against the exact exhaustive separations.
for L, cf, ratio in TWO_BLOCK_ROWS:
    S, T = two_block(L)
    g = math.gcd(len(S), len(T))
    lcm = len(S) * len(T) // g
    d = L // 2
    D = pair_freq(S, d, "A") - pair_freq(T, d, "A")
    check(D == Fraction(d, lcm), f"two-block D = d/lcm at L={L}")
    check(Decimal(cf) >= frac_dec(LAM ** 4 * D * D / 8),
          f"exact C above the lag-pair bound lambda^4 D^2/8 at L={L}")
    check(Decimal(cf) >= frac_dec((LAM ** 4 * L / 72) * Fraction(L, lcm * lcm)),
          f"exact C above the Corollary 3.3 display at L={L}")
for L, cf, _ in EQUAL_FREQ_ROWS:
    S, T = equal_freq(L)
    g = math.gcd(len(S), len(T))
    lcm = len(S) * len(T) // g
    check(Decimal(cf) >= frac_dec(TWO_LAM4 / lcm ** 2),
          f"exact C above 2lambda^4/lcm^2 at L={L}")


# --------------------------------------------------------------------------
# H. window-variance identity and the two-block obstruction
# --------------------------------------------------------------------------
def var_direct(W, a, L):
    h = len(W)
    vals = []
    for X in range(h):
        vals.append(sum(1 for i in range(L) if W[(X + i) % h] == a))
    mean = Fraction(sum(vals), h)
    return sum((Fraction(v) - mean) ** 2 for v in vals) / h


def var_identity(W, a, L):
    h = len(W)
    f = Fraction(W.count(a), h)
    var = L * f * (1 - f)
    for d in range(1, L):
        p = Fraction(sum(1 for s in range(h) if W[s] == a and W[(s + d) % h] == a), h)
        var += 2 * (L - d) * (p - f * f)
    return var


for W in ("AACC", "ACGTACGT", "AAAAC", "AACCAA", "ACGT", "A" * 7 + "C"):
    for L in range(2, len(W) + 4):
        for a in ALPH:
            check(var_direct(W, a, L) == var_identity(W, a, L),
                  f"window-variance identity W={W}, a={a}, L={L}")


def two_block_var(L):
    return var_identity("A" * L + "C" * L, "A", L)


def two_block_bigram_var(L):
    W = "A" * L + "C" * L
    h = len(W)
    vals = [sum(1 for i in range(L - 1)
                if W[(X + i) % h] == "A" and W[(X + i + 1) % h] == "A")
            for X in range(h)]
    mean = Fraction(sum(vals), h)
    return sum((Fraction(v) - mean) ** 2 for v in vals) / h


for L in (4, 8, 16, 32, 64):
    v = two_block_var(L)
    check(v == Fraction(L * L + 2, 12), f"two-block window variance (L^2+2)/12 at L={L}")
    check(v >= Fraction(L * L, 24), f"two-block window variance >= L^2/24 at L={L}")
    check(two_block_bigram_var(L) >= Fraction(L * L, 24),
          f"two-block AA-bigram variance >= L^2/24 at L={L}")


# --------------------------------------------------------------------------
# I. lag-pair projection and Corollary 3.3
# --------------------------------------------------------------------------
for L in (3,):
    S, T = two_block(L)
    d = 1
    for W in (S, T):
        direct = sum(read_law(W, y) for y in all_reads(L)
                     if y[0] == "A" and y[d] == "A")
        formula = (Fraction(1, 3600)
                   + 2 * LAM * Fraction(W.count("A"), len(W)) / 60
                   + LAM ** 2 * pair_freq(W, d, "A"))
        check(direct == formula, f"pair-projection identity for {W}")

for L in (3, 4, 5, 6, 8, 12):
    S, T = two_block(L)
    g = math.gcd(len(S), len(T))
    lcm = len(S) * len(T) // g
    for d in (1, L // 2, L - 1):
        check(pair_freq(S, d, "A") - pair_freq(T, d, "A") == Fraction(d, lcm),
              f"two-block pair difference d/lcm at L={L}, d={d}")
    d = L // 2
    check(d >= Fraction(L, 3), f"floor(L/2) >= L/3 at L={L}")
    check(LAM ** 4 * d * d / (8 * lcm * lcm)
          >= (LAM ** 4 * L / 72) * Fraction(L, lcm * lcm),
          f"Corollary 3.3 display at L={L}")
    H = max(len(S), len(T))
    check(Fraction(L, lcm * lcm) >= Fraction(L * g * g, H ** 4),
          f"L/lcm^2 >= L g^2/H^4 at L={L}")
check(LAM ** 4 * 400 / 72 >= 1, "lambda^4 L/72 >= 1 at L=400")

print("two-block (L, C, C/(L/lcm^2)):",
      ", ".join(f"({L}, {c:.9f}, {r:.4f})" for L, c, r in TWO_BLOCK_ROWS))
print("equal-frequency (L, C, C/(L/lcm^2)):",
      ", ".join(f"({L}, {c:.9f}, {r:.4f})" for L, c, r in EQUAL_FREQ_ROWS))
print(f"r2-open-wlist audit checks passed ({CHECKS} checks; A-F, H, I exact; "
      f"G exhaustive enumeration with 60-digit Decimal Chernoff exponents)")
