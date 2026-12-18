#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-law4-506.md (#506 milestone 2, eps = 1/20, O4).

Written from the definitions by the auditor; no code is shared with the
target verifier verify_506_x10_o4_law4.py or with any earlier 506 verifier.
Standard library only. Exact integer/rational arithmetic
(fractions.Fraction) in every check; no randomness; no floating point
anywhere in a check (floats appear only in printed summaries).

Blocks:
  [A] the m = 4 chain laws from a brute-force enumeration of the 4^4 noisy
      words (not the target's two-state DP); the zero atom over all 256
      truth chains; the refuted product identity of Lemma Z3
  [B] polynomial powers by direct convolution and by Kronecker substitution
      (not the target's derivative recurrence)
  [C] the Riccati recurrence for rho(k) = A_{k-1}/A_k against the ratios of
      the direct powers, for N = 1..20, 50, 100 (the target checks N <= 10)
  [D] the binomial comparison (Lemma Q2): rho_A <= rho_B, E_k nondecreasing
      from E_0 = 1, A_k >= s^N B_k, and the exact counterexample to the
      reverse inequality at N = 2
  [E] the j = 0 row (Lemma Z0): the identity T_{0,j} = 1 - tau_j, the
      coefficient bound, the exact counterexample to N tau_j <= 1 at
      j > M, and N tau_j <= 1 for j <= min(9, M)
  [F] the Chebyshev lower half (Lemma Z2) for every pair j, j' <= 9 on the
      whole computed range (the target checks j, j' <= 4 at N <= 8), and
      the monotonicity of R_j
  [G] the diagonal table N (T_{j,j} - 1), its 6-significant-digit
      roundings, the supremum location, and the two-sided (MI) on the
      computed range for both bulk laws gA_4 and gT_4 (the target checks
      gA_4 only)
  [H] U'_0, V'_0 at e = 8, 16, 32, 64 by the full-product route (the full
      pooled zero atom divided by the bulk zero atom), the exact e = 64
      values, the trend, and the proved lower bound
  [I] the e = 512 coefficients c_j, (d_V)_j and the sums S_c, S_v
      (Section 7's explicit constants)
  [J] text facts of the repaired note
  [M] mutation tests of this verifier (run with --mutations)

Usage: python3 verify_506_x10_o4_law4_audit.py [--mutations] [--quick]
"""
import sys
from fractions import Fraction

LETTERS = "ACGT"
COMP = {"A": "T", "T": "A", "C": "G", "G": "C"}
S4 = 60 ** 4
PA = [12949201, 10798, 1]       # gA_4 * 60^4
PT = [12347649, 609102, 3249]   # gT_4 * 60^4
JMAX = 9
N_RANGE = list(range(3, 21)) + [50, 100]

CHECKS = [0]


def check(cond, what):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("FAILED: " + what)


# ------------------------------------------------------------------ helpers

def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def poly_pow_conv(p, n):
    out = [1]
    for _ in range(n):
        out = conv(out, p)
    return out


def poly_pow_packed(p, n):
    """p(x)^n by big-integer packing: X = 2^shift with no carries."""
    shift = (max(p).bit_length() + n.bit_length()) * n + 8
    val = 0
    for i, c in enumerate(p):
        val |= c << (shift * i)
    pw = val ** n
    out = [((pw >> (shift * k)) & ((1 << shift) - 1))
           for k in range((len(p) - 1) * n + 1)]
    check(pw >> (shift * ((len(p) - 1) * n + 1)) == 0,
          "[B] packing shift large enough")
    return out


def T_entry(A, j, jp):
    """T_{j,j'} = sum_k A_{k-j} A_{k-j'} / A_k, exact Fraction."""
    tot = Fraction(0)
    for k in range(max(j, jp), len(A)):
        if A[k]:
            tot += Fraction(A[k - j] * A[k - jp], A[k])
    return tot


def T_all(A, jmax=JMAX):
    out = {}
    for j in range(jmax + 1):
        for jp in range(j, jmax + 1):
            out[(j, jp)] = T_entry(A, j, jp)
    return out


def tau(A, n, j):
    """P_A(X > M - j), M = 2n, exact; tau_j = 1 for j > M."""
    M = 2 * n
    if j > M:
        return Fraction(1)
    return Fraction(sum(A[M - l] for l in range(0, min(j, M + 1))), S4 ** n)


def parse_dec(s):
    """Exact Fraction of a decimal string such as '1201.32' or '1.31062e+06',
    together with the ulp of its last digit."""
    if "e" in s or "E" in s:
        mant, exp = s.lower().split("e")
        exp = int(exp)
    else:
        mant, exp = s, 0
    if "." in mant:
        ip, fp = mant.split(".")
    else:
        ip, fp = mant, ""
    val = Fraction(int(ip + fp), 10 ** len(fp)) * Fraction(10) ** exp
    ulp = Fraction(10) ** (exp - len(fp))
    return val, ulp


def rounds_to(x, s):
    """True iff the exact x rounds to the displayed decimal s (half-up)."""
    val, ulp = parse_dec(s)
    return abs(x - val) <= ulp / 2


def _isqrt(n):
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_upper(x):
    """A rational upper bound of sqrt(x), exact comparisons only."""
    num = _isqrt(x.numerator * x.denominator * 10 ** 20)
    return Fraction(num, x.denominator * 10 ** 10)


def _binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def _fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


# ------------------------------------------- [A] chain laws by brute force

CHAIN_CACHE = {}


def chain_law_int(truth):
    """Exact chain law (denominator 60^m) by enumerating every noisy word."""
    key = tuple(truth)
    if key in CHAIN_CACHE:
        return CHAIN_CACHE[key]
    m = len(truth)
    out = [0] * (m + 1)
    for w in range(4 ** m):
        word = [LETTERS[(w >> (2 * i)) & 3] for i in range(m)]
        num = 1
        for b, y in zip(truth, word):
            num *= 57 if y == b else 1
        cnt = sum(1 for i in range(m - 1) if word[i] == "T" and word[i + 1] == "C")
        out[cnt] += num
    while out and out[-1] == 0:
        out.pop()
    CHAIN_CACHE[key] = out
    return out


def block_A():
    check(chain_law_int("AAAA") == PA, "[A] gA_4 = [12949201, 10798, 1]/60^4")
    check(chain_law_int("TTTT") == PT, "[A] gT_4 = [12347649, 609102, 3249]/60^4")
    best = None
    for w in range(4 ** 4):
        truth = "".join(LETTERS[(w >> (2 * i)) & 3] for i in range(4))
        law = chain_law_int(truth)
        check(sum(law) == 60 ** 4, "[A] chain law sums to 1: " + truth)
        v = Fraction(law[0], 60 ** 4)
        if best is None or v < best[0]:
            best = (v, truth)
    check(best[1] == "TCTC", "[A] the m = 4 zero-atom minimum is at TCTC")
    check(best[0] == Fraction(13289, 1440000), "[A] min zero atom = 13289/1440000")
    check(best[0] >= Fraction(39, 400) ** 3, "[A] min zero atom >= (39/400)^3")
    # the product identity of Lemma Z3 is FALSE; exact counterexample
    truth = "TCT"
    law = chain_law_int(truth)
    prod = Fraction(1)
    for i in range(len(truth) - 1):
        t = Fraction(19, 20) if truth[i] == "T" else Fraction(1, 60)
        c = Fraction(19, 20) if truth[i + 1] == "C" else Fraction(1, 60)
        prod *= 1 - t * c
    check(Fraction(law[0], 60 ** 3) == Fraction(7, 72), "[A] TCT zero atom = 7/72")
    check(prod == Fraction(140361, 1440000),
          "[A] product formula at TCT = 140361/1440000")
    check(Fraction(law[0], 60 ** 3) < prod, "[A] the product identity is false")


# --------------------------------------------------- [B] powers, two ways

def block_B():
    for n in list(range(1, 21)) + [50, 100]:
        a = poly_pow_conv(PA, n)
        b = poly_pow_packed(PA, n)
        check(a == b, "[B] direct convolution equals Kronecker packing at N = %d" % n)
        check(len(a) == 2 * n + 1, "[B] support {0,...,2N} at N = %d" % n)
        check(sum(a) == S4 ** n, "[B] p(1)^N = 60^(4N) at N = %d" % n)


# --------------------------------------------------------- [C] Riccati

def block_C():
    p0, p1, p2 = PA
    for n in list(range(1, 21)) + [50, 100]:
        A = poly_pow_conv(PA, n)
        rho = {1: Fraction(A[0], A[1])}
        check(rho[1] == Fraction(p0, n * p1), "[C] rho(1) = p_0/(N p_1) at N = %d" % n)
        for k in range(2, 2 * n + 1):
            rho[k] = Fraction(A[k - 1], A[k])
            ric = Fraction(k * p0) / (p1 * (n - k + 1)
                                      + p2 * (2 * n - k + 2) * rho[k - 1])
            check(ric == rho[k], "[C] Riccati N = %d, k = %d" % (n, k))


# ------------------------------------------------ [D] binomial comparison

def binom_law(n, p, q):
    out = []
    c = 1
    for k in range(n + 1):
        out.append(Fraction(c) * p ** k * q ** (n - k))
        c = c * (n - k) // (k + 1)
    return out


def block_D():
    p0, p1, p2 = PA
    s = Fraction(p0 + p1, S4)
    p = Fraction(p1, p0 + p1)
    q = Fraction(p0, p0 + p1)
    for n in range(1, 21):
        A = poly_pow_conv(PA, n)
        B = binom_law(n, p, q)
        for k in range(1, n + 1):
            check(Fraction(A[k - 1], A[k]) <= Fraction(k) * q / (p * (n - k + 1)),
                  "[D] rho_A <= rho_B at N = %d, k = %d" % (n, k))
        prev = None
        for k in range(n + 1):
            E = Fraction(A[k], S4 ** n) / (s ** n * B[k])
            if prev is None:
                check(E == 1, "[D] E_0 = 1 at N = %d" % n)
            else:
                check(prev <= E, "[D] E_k nondecreasing at N = %d, k = %d" % (n, k))
            prev = E
        for k in range(n + 1):
            check(Fraction(A[k], S4 ** n) >= s ** n * B[k],
                  "[D] A_k >= s^N B_k at N = %d, k = %d" % (n, k))
    A2 = poly_pow_conv(PA, 2)
    check(A2[2] == p1 * p1 + 2 * p0 * p2, "[D] A_2 = p_1^2 + 2 p_0 p_2")
    check(A2[2] > p1 * p1, "[D] A_2 > p_1^2 = s^2 B_2 at N = 2")
    check(A2[2] == 142495206 and p1 * p1 == 116596804,
          "[D] exact integers at N = 2: 142495206 > 116596804")


# ---------------------------------------------------- [E] the j = 0 row

def block_E():
    for n in N_RANGE:
        A = poly_pow_conv(PA, n)
        M = 2 * n
        for j in range(JMAX + 1):
            check(T_entry(A, 0, j) == S4 ** n * (1 - tau(A, n, j)),
                  "[E] T_{0,%d} = 1 - tau_%d at N = %d" % (j, j, n))
        for l in range(n + 1):
            check(A[M - l] <= 2 ** l * _binom(n, l) * PA[0] ** l * PA[2] ** (n - l),
                  "[E] A_{M-l} coefficient bound at N = %d, l = %d" % (n, l))
        for j in range(1, min(JMAX, M) + 1):
            check(n * tau(A, n, j) <= 1, "[E] N tau_j <= 1 at N = %d, j = %d" % (n, j))
    A = poly_pow_conv(PA, 3)
    check(tau(A, 3, 9) == 1 and 3 * tau(A, 3, 9) == 3,
          "[E] N tau_9 = 3 > 1 at N = 3 (j = 9 > M = 6)")
    for name, P in (("gA_4", PA), ("gT_4", PT)):
        for n in (10, 20, 100):
            tot = sum(Fraction((2 * P[0]) ** l * n ** (l + 1) * P[2] ** (n - l),
                               _fact(l) * S4 ** n) for l in range(9))
            check(tot < 1, "[E] the Lemma Z0 sum < 1 for %s at N = %d" % (name, n))
        for n in range(10, 30):
            t1 = Fraction((2 * P[0]) ** 8 * n ** 9 * P[2] ** (n - 8), _fact(8) * S4 ** n)
            t2 = Fraction((2 * P[0]) ** 8 * (n + 1) ** 9 * P[2] ** (n + 1 - 8),
                          _fact(8) * S4 ** (n + 1))
            check(t2 <= t1, "[E] the l = 8 term decreases at N = %d for %s" % (n, name))


# -------------------------------------------- [F] Chebyshev lower half

def block_F():
    for n in N_RANGE:
        A = poly_pow_conv(PA, n)
        M = 2 * n
        T = T_all(A)
        for j in range(JMAX + 1):
            for jp in range(j, JMAX + 1):
                check(T[(j, jp)] >= S4 ** n * (1 - tau(A, n, j)) * (1 - tau(A, n, jp)),
                      "[F] Chebyshev at N = %d, j = %d, j' = %d" % (n, j, jp))
        for j in range(1, JMAX + 1):
            if j > M:
                continue
            prev = None
            for k in range(j, M + 1):
                R = Fraction(A[k - j], A[k])
                if prev is not None:
                    check(prev <= R, "[F] R_%d nondecreasing at N = %d, k = %d"
                          % (j, n, k))
                prev = R


# ------------------------------- [G] the diagonal table and (MI)

def block_G():
    b2 = {0: Fraction(1)}
    sup_at = {}
    for j in range(1, JMAX + 1):
        best = None
        for n in N_RANGE:
            A = poly_pow_conv(PA, n)
            v = n * (T_entry(A, j, j) / S4 ** n - 1)
            if best is None or v > best[0]:
                best = (v, n)
        b2[j] = best[0]
        sup_at[j] = best[1]
    note_b2 = ["1201.32", "1.31062e+06", "3.20289e+09", "1.80095e+13",
               "2.41249e+17", "6.49777e+21", "3.84237e+24", "1.12094e+29",
               "6.50934e+31"]
    for j in range(1, JMAX + 1):
        check(rounds_to(b2[j], note_b2[j - 1]),
              "[G] b_%d^2 rounds to %s" % (j, note_b2[j - 1]))
    for j in range(1, 7):
        check(sup_at[j] == 3, "[G] sup of N(T_%d%d-1) at N = 3" % (j, j))
    check(sup_at[7] == 4 and sup_at[8] == 4 and sup_at[9] == 5,
          "[G] sup at N = 4, 4, 5 for j = 7, 8, 9")
    expect = {3: "1201.32", 4: "1201.15", 5: "1201.07", 10: "1200.91",
              20: "1200.84", 50: "1200.80", 100: "1200.79"}
    prev = None
    for n in [3] + list(range(4, 21)) + [50, 100]:
        A = poly_pow_conv(PA, n)
        v = n * (T_entry(A, 1, 1) / S4 ** n - 1)
        if prev is not None:
            check(v < prev, "[G] the j = 1 row strictly decreases at N = %d" % n)
        prev = v
        if n in expect:
            check(rounds_to(v, expect[n]),
                  "[G] N(T_11-1) at N = %d rounds to %s" % (n, expect[n]))
    table = {
        3: ["1.311e+06", "3.203e+09", "1.801e+13", "2.412e+17", "6.498e+21"],
        4: ["9.041e+05", "1.328e+09", "3.615e+12", "1.841e+16", "1.803e+20"],
        5: ["6.907e+05", "7.240e+08", "1.279e+12", "3.719e+15", "1.790e+19"],
        10: ["3.185e+05", "1.373e+08", "8.684e+10", "7.607e+13", "8.934e+16"],
        20: ["1.553e+05", "3.091e+07", "8.571e+09", "3.109e+12", "1.419e+15"],
        50: ["6.355e+04", "4.931e+06", "5.182e+08", "6.923e+10", "1.129e+13"],
        100: ["3.394e+04", "1.345e+06", "7.128e+07", "4.755e+09", "3.832e+11"],
    }
    for n, row in table.items():
        A = poly_pow_conv(PA, n)
        for idx, s in enumerate(row):
            j = idx + 2
            v = n * (T_entry(A, j, j) / S4 ** n - 1)
            check(rounds_to(v, s),
                  "[G] N(T_%d%d-1) at N = %d rounds to %s" % (j, j, n, s))
    for name, P in (("gA_4", PA), ("gT_4", PT)):
        for n in N_RANGE:
            A = poly_pow_conv(P, n)
            T = T_all(A)
            for j in range(JMAX + 1):
                for jp in range(j, JMAX + 1):
                    x = T[(j, jp)] / S4 ** n - 1
                    check(x * x <= b2[j] * b2[jp] / n ** 2,
                          "[G] two-sided (MI) for %s at N = %d, j = %d, j' = %d"
                          % (name, n, j, jp))


# ------------------------------------------------------ [H] U'_0, V'_0

def full_zero_atom(L, e, d, orient):
    """sum over starts of the full pooled zero atom (integer numerator,
    denominator 60^(4e)); orient 0 forward, 1 reverse."""
    m = L // e
    truth = ["A"] * L
    truth[0] = "T"
    truth[d % L] = "C"
    truth[(d + 1) % L] = "G"
    tot = 0
    for t in range(L):
        if orient == 0:
            window = [truth[(t + i) % L] for i in range(L)]
        else:
            window = [COMP[truth[(t - 1 - i) % L]] for i in range(L)]
        prod = 1
        for r in range(e):
            letters = [window[r + i * e] for i in range(m)]
            prod *= chain_law_int(letters)[0]
        tot += prod
    return tot


def uv0(L, e, d):
    """u_d(0) = (sum over starts of the full zero atom) / (L gA_4(0)^(e-3)):
    the bulk zero atoms are divided out instead of being recomputed from
    the marker chains."""
    m = L // e
    gA0 = chain_law_int("A" * m)[0]
    gT0 = chain_law_int("T" * m)[0]
    u = Fraction(full_zero_atom(L, e, d, 0), L * 60 ** 12 * gA0 ** (e - 3))
    v = Fraction(full_zero_atom(L, e, d, 1), L * 60 ** 12 * gT0 ** (e - 3))
    return u, v


def block_H():
    vals = {}
    for e in (8, 16, 32, 64):
        L = 4 * e
        for d in (e, e + 1):
            vals[(e, d)] = uv0(L, e, d)
            check(vals[(e, d)][0] >= Fraction(39, 400) ** 9,
                  "[H] u_d(0) >= (39/400)^9 at e = %d, d = %d" % (e, d))
            check(vals[(e, d)][1] >= Fraction(39, 400) ** 9,
                  "[H] v_d(0) >= (39/400)^9 at e = %d, d = %d" % (e, d))
    for got, want in ((vals[(64, 64)][0], "0.322088"), (vals[(64, 64)][1], "0.286460"),
                      (vals[(64, 65)][0], "0.974392"), (vals[(64, 65)][1], "0.286521")):
        check(rounds_to(got, want), "[H] e = 64 value rounds to %s" % want)
    es = (8, 16, 32, 64)
    check(len({vals[(e, e)][0] for e in es}) == 1, "[H] u_e(0) constant in e")
    for what, get in (("v_e", lambda e: vals[(e, e)][1]),
                      ("u_{e+1}", lambda e: vals[(e, e + 1)][0]),
                      ("v_{e+1}", lambda e: vals[(e, e + 1)][1])):
        seq = [get(e) for e in es]
        check(all(seq[i] < seq[i + 1] for i in range(3)),
              "[H] %s increases in e" % what)
    return vals


# ------------------------------- [I] the e = 512 coefficients and S_c, S_v

def marker_law_int(L, e, d, orient):
    m = L // e
    fill = PA if orient == 0 else PT
    letters = "TCG" if orient == 0 else "ACG"
    truth = ["A"] * L
    truth[0] = "T"
    truth[d % L] = "C"
    truth[(d + 1) % L] = "G"
    out = [0] * 10
    for t in range(L):
        if orient == 0:
            window = [truth[(t + i) % L] for i in range(L)]
        else:
            window = [COMP[truth[(t - 1 - i) % L]] for i in range(L)]
        chains = sorted({p % e for p in range(L) if window[p] in letters})
        prod = [1]
        for r in chains:
            ch = [window[r + i * e] for i in range(m)]
            prod = conv(prod, chain_law_int(ch))
        for _ in range(3 - len(chains)):
            prod = conv(prod, fill)
        for k, w in enumerate(prod):
            out[k] += w
    return out, L * 60 ** 12


def block_I():
    e = 512
    L = 4 * e
    coeffs = {}
    for name, orient in (("c", 0), ("dV", 1)):
        hi, den = marker_law_int(L, e, e + 1, orient)
        lo, den2 = marker_law_int(L, e, e, orient)
        check(den == den2, "[I] common denominator for " + name)
        coeffs[name] = {k: Fraction(hi[k] - lo[k], den) for k in range(10)}
    c = coeffs["c"]
    dv = coeffs["dV"]
    check(rounds_to(c[0], "0.652305"), "[I] c_0 = 0.652305")
    check(rounds_to(-c[1], "0.651278"), "[I] c_1 = -0.651278")
    check(max(abs(c[k]) for k in range(2, 10)) <= Fraction(103, 100000),
          "[I] |c_j| <= 1.03*10^-3 for j >= 2")
    check(rounds_to(-c[2], "0.00102690"), "[I] c_2 = -0.00102690")
    check(abs(c[3]) < Fraction(1, 10 ** 6), "[I] |c_3| < 10^-6")
    check(abs(c[4]) < Fraction(2, 10 ** 10), "[I] |c_4| < 2*10^-10")
    check(all(c[k] == 0 for k in range(7, 10)), "[I] c_7 = c_8 = c_9 = 0")
    b = {0: Fraction(1)}
    for j in range(1, JMAX + 1):
        best = None
        for n in N_RANGE:
            A = poly_pow_conv(PA, n)
            v = n * (T_entry(A, j, j) / S4 ** n - 1)
            if best is None or v > best:
                best = v
        b[j] = sqrt_upper(best)
    Sc = sum(abs(c[k]) * b[k] for k in range(10))
    Sv = sum(abs(dv[k]) * b[k] for k in range(10))
    check(Fraction(2443, 100) < Sc < Fraction(2444, 100), "[I] S_c is about 24.43")
    check(Fraction(1723, 100) < Sv < Fraction(1724, 100), "[I] S_v is about 17.23")
    check(abs(c[1]) * b[1] > sum(abs(c[k]) * b[k] for k in range(2, 10)),
          "[I] the c sum is dominated by j = 1, not j = 9")
    u0 = Fraction(39, 400) ** 9
    with_proved = 8 * (Sc ** 2 / u0 + Sv ** 2 / u0)
    with_exact = 8 * (Sc ** 2 / Fraction(322088, 10 ** 6)
                     + Sv ** 2 / Fraction(286460, 10 ** 6))
    check(Fraction(89, 10) * 10 ** 11 < with_proved < 9 * 10 ** 12,
          "[I] L chi^2 <= about 9*10^12 with the proved u_0")
    check(20000 < with_exact < 25000,
          "[I] L chi^2 <= about 2.3*10^4 with the exact U'_0, V'_0")


# ---------------------------------------------------------- [J] text facts

def block_J(path):
    txt = open(path).read()
    for needle in ("O4 stays **OPEN**", "(Info-Upper)", "conjecture",
                   "not proved", "Lemma Q1", "Lemma Q2", "Lemma Z0",
                   "Lemma Z2", "Lemma Z3", "R-X4-1", "R-X4-7",
                   "computed exact", "R-X3-8"):
        check(needle in txt, "[J] the repaired note contains %r" % needle)


# ------------------------------------------------------------ [M] mutations

MUTATIONS = [
    ("[A] chain weight 19 -> 18",
     "num *= 57 if y == b else 1",
     "num *= 56 if y == b else 1"),
    ("[C] Riccati sign",
     "+ p2 * (2 * n - k + 2) * rho[k - 1])",
     "- p2 * (2 * n - k + 2) * rho[k - 1])"),
    ("[D] binomial p and q swapped",
     "p = Fraction(p1, p0 + p1)",
     "p = Fraction(p0, p0 + p1)"),
    ("[F] Chebyshev direction",
     "check(T[(j, jp)] >= S4 ** n * (1 - tau(A, n, j)) * (1 - tau(A, n, jp)),",
     "check(T[(j, jp)] <= S4 ** n * (1 - tau(A, n, j)) * (1 - tau(A, n, jp)),"),
    ("[G] sup location",
     "check(sup_at[j] == 3, \"[G] sup of N(T_%d%d-1) at N = 3\" % (j, j))",
     "check(sup_at[j] == 4, \"[G] sup of N(T_%d%d-1) at N = 3\" % (j, j))"),
    ("[H] lower bound too strong",
     "check(vals[(e, d)][0] >= Fraction(39, 400) ** 9,",
     "check(vals[(e, d)][0] >= Fraction(1, 1),"),
]


def run_mutations():
    import os
    import subprocess
    src = os.path.abspath(__file__)
    caught = 0
    for name, old, new in MUTATIONS:
        txt = open(src).read()
        if old not in txt:
            print("MUTATION NOT APPLICABLE:", name)
            continue
        tmp = os.path.join(os.path.dirname(src), "._audit_mutation_tmp.py")
        with open(tmp, "w") as f:
            f.write(txt.replace(old, new, 1))
        r = subprocess.run([sys.executable, tmp, "--quick"], capture_output=True, text=True)
        os.unlink(tmp)
        ok = r.returncode != 0
        caught += 1 if ok else 0
        print("%-40s %s" % (name, "caught" if ok else "SURVIVED"))
    print("mutations caught: %d of %d" % (caught, len(MUTATIONS)))
    return caught


# ------------------------------------------------------------------- main

def main():
    quick = "--quick" in sys.argv
    import os
    note = os.path.join(os.path.dirname(os.path.abspath(__file__)), "x10-o4-law4-506.md")
    block_A()
    print("[A] chain laws OK; min zero atom = 13289/1440000 at TCTC; product identity refuted",
          flush=True)
    block_B()
    print("[B] powers agree (direct convolution = Kronecker packing)", flush=True)
    block_C()
    print("[C] Riccati recurrence OK for N = 1..20, 50, 100", flush=True)
    block_D()
    print("[D] binomial comparison OK; A_2 > s^2 B_2 at N = 2", flush=True)
    block_E()
    print("[E] j = 0 row OK; N tau_j <= 1 for j <= min(9, M); counterexample at j > M",
          flush=True)
    block_F()
    print("[F] Chebyshev lower half OK for all j, j' <= 9 on the range", flush=True)
    block_G()
    print("[G] diagonal table, b_j^2, sup location and (MI) for gA_4 and gT_4 OK",
          flush=True)
    vals = block_H()
    print("[H] U'_0, V'_0 OK; e = 64:",
          [(d, str(vals[(64, d)][0].limit_denominator(10 ** 9)),
            str(vals[(64, d)][1].limit_denominator(10 ** 9))) for d in (64, 65)],
          flush=True)
    block_I()
    print("[I] e = 512 coefficients and S_c, S_v OK", flush=True)
    if not quick:
        block_J(note)
        print("[J] text facts OK", flush=True)
    if "--mutations" in sys.argv:
        run_mutations()
    print("OK: %d exact checks passed" % CHECKS[0])


if __name__ == "__main__":
    main()
